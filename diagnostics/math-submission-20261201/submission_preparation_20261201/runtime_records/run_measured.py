#!/usr/bin/env python3
"""Run one checker and sample its descendants in the same process namespace."""

import argparse
import datetime
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def write_json(path, data):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n")
    temporary.replace(path)


def process_snapshot(root_pid):
    processes = {}
    for directory in Path("/proc").iterdir():
        if not directory.name.isdigit():
            continue
        try:
            stat = (directory / "stat").read_text()
            tail = stat[stat.rfind(")") + 2:].split()
            status = (directory / "status").read_text().splitlines()
            values = {}
            for line in status:
                if line.startswith(("VmRSS:", "VmHWM:")):
                    values[line.split(":", 1)[0]] = int(line.split()[1])
            processes[int(directory.name)] = {
                "pid": int(directory.name),
                "ppid": int(tail[1]),
                "comm": (directory / "comm").read_text().strip(),
                "state": tail[0],
                "cpu_ticks": int(tail[11]) + int(tail[12]),
                "start_ticks": int(tail[19]),
                "rss_kib": values.get("VmRSS", 0),
                "peak_rss_kib": values.get("VmHWM", 0),
            }
        except (OSError, ValueError, IndexError):
            continue
    descendants = {root_pid}
    while True:
        extended = descendants | {
            pid for pid, row in processes.items() if row["ppid"] in descendants
        }
        if extended == descendants:
            break
        descendants = extended
    return [processes[pid] for pid in sorted(descendants) if pid in processes]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cwd", required=True)
    parser.add_argument("--out-dir", required=True)
    parser.add_argument("--metadata")
    parser.add_argument("--interval", type=float, default=10.0)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        parser.error("a command is required")
    if args.interval <= 0:
        parser.error("the sampling interval must be positive")

    output = Path(args.out_dir)
    output.mkdir(parents=True, exist_ok=True)
    metadata = json.loads(Path(args.metadata).read_text()) if args.metadata else {}
    record = {
        **metadata,
        "command": command,
        "cwd": str(Path(args.cwd).resolve()),
        "started_utc": utc_now(),
        "status": "running",
        "sampling_interval_seconds": args.interval,
        "clock_ticks_per_second": os.sysconf("SC_CLK_TCK"),
    }
    write_json(output / "run.json", record)
    started = time.monotonic()
    previous_rows = {}
    previous_time = started
    sampled_peak_sum_rss = 0
    samples = 0
    with (output / "stdout.log").open("w") as stdout, \
         (output / "stderr.log").open("w") as stderr, \
         (output / "resource_samples.jsonl").open("w") as sample_log:
        process = subprocess.Popen(
            command, cwd=args.cwd, stdout=stdout, stderr=stderr,
            start_new_session=True,
        )
        try:
            while True:
                now = time.monotonic()
                rows = process_snapshot(process.pid)
                for row in rows:
                    key = (row["pid"], row["start_ticks"])
                    old = previous_rows.get(key)
                    row["cpu_seconds"] = row["cpu_ticks"] / record["clock_ticks_per_second"]
                    row["interval_cpu_percent"] = (
                        100 * (row["cpu_ticks"] - old["cpu_ticks"])
                        / record["clock_ticks_per_second"] / (now - previous_time)
                        if old is not None and now > previous_time else None
                    )
                sum_rss = sum(row["rss_kib"] for row in rows)
                sampled_peak_sum_rss = max(sampled_peak_sum_rss, sum_rss)
                sample = {
                    "observed_utc": utc_now(),
                    "elapsed_seconds": round(now - started, 3),
                    "processes": rows,
                    "sum_rss_kib": sum_rss,
                    "note": "Summed RSS can double-count pages shared across processes.",
                }
                sample_log.write(json.dumps(sample) + "\n")
                sample_log.flush()
                write_json(output / "resource_latest.json", sample)
                samples += 1
                previous_rows = {(row["pid"], row["start_ticks"]): row for row in rows}
                previous_time = now
                code = process.poll()
                if code is not None:
                    break
                try:
                    code = process.wait(timeout=args.interval)
                except subprocess.TimeoutExpired:
                    continue
                break
        except BaseException:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            raise

    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    record.update({
        "status": "completed",
        "exit_code": code,
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "finished_utc": utc_now(),
        "maxrss_kib": usage.ru_maxrss,
        "total_child_user_cpu_seconds": usage.ru_utime,
        "total_child_system_cpu_seconds": usage.ru_stime,
        "resource_sample_count": samples,
        "sampled_peak_sum_rss_kib": sampled_peak_sum_rss,
        "sampled_sum_rss_note": "May double-count pages shared by concurrent processes.",
    })
    write_json(output / "run.json", record)
    print(json.dumps(record, indent=2))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
