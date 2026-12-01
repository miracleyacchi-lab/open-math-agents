#!/usr/bin/env python3
"""Put one frozen source snapshot in a local research commit and Git bundle.

The ordinary Git worktree and index remain unchanged. No network request,
push, PR creation, credential lookup, or force update is performed.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, required=True)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--base", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--branch", default="research/math-results-submission-20261201")
    args = parser.parse_args()
    snapshot = args.snapshot.resolve()
    repo = args.repository.resolve()
    output = args.output.resolve()
    if output == snapshot or snapshot in output.parents:
        raise ValueError("Publication metadata must be outside the frozen snapshot")
    if output.exists() and any(output.iterdir()):
        raise ValueError("Choose an empty publication output directory")
    output.mkdir(parents=True, exist_ok=True)
    manifest_path = snapshot / "MANIFEST.json"
    manifest_bytes = manifest_path.read_bytes()
    manifest = json.loads(manifest_bytes)
    expected_paths = {row["path"] for row in manifest["files"]}
    observed_paths = {path.relative_to(snapshot).as_posix()
                      for path in snapshot.rglob("*") if path.is_file()
                      and path not in {manifest_path, snapshot / "SHA256SUMS"}}
    assert len(expected_paths) == len(manifest["files"]), "Duplicate manifest paths"
    assert expected_paths == observed_paths, {
        "missing": sorted(expected_paths - observed_paths),
        "extra": sorted(observed_paths - expected_paths),
    }
    for row in manifest["files"]:
        path = snapshot / row["path"]
        assert path.stat().st_size == row["bytes"], path
        assert hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"], path
    expected_sums = "".join(row["sha256"] + "  " + row["path"] + "\n"
                            for row in manifest["files"])
    assert (snapshot / "SHA256SUMS").read_text() == expected_sums

    def git(*arguments: str, data: bytes | None = None,
            env: dict[str, str] | None = None, check: bool = True) -> subprocess.CompletedProcess:
        return subprocess.run(["git", *arguments], cwd=repo, input=data,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              env=env, check=check)

    base = git("rev-parse", args.base + "^{commit}").stdout.decode().strip()
    worktree_head_before = git("rev-parse", "HEAD").stdout.decode().strip()
    worktree_status_before = git("status", "--porcelain=v1", "-z").stdout
    index_path = Path(git("rev-parse", "--git-path", "index").stdout.decode().strip())
    if not index_path.is_absolute():
        index_path = repo / index_path
    index_before = index_path.read_bytes() if index_path.exists() else None
    ref = "refs/heads/" + args.branch
    if git("show-ref", "--verify", "--quiet", ref, check=False).returncode == 0:
        raise ValueError("Local publication branch already exists; no overwrite performed")
    prefix = "diagnostics/math-submission-20261201/"
    paths = sorted(p for p in snapshot.rglob("*") if p.is_file())
    indexed = []
    for offset in range(0, len(paths), 256):
        batch = paths[offset:offset + 256]
        if any("\n" in str(p) or '"' in str(p) for p in batch):
            raise ValueError("Unsupported newline or quote in snapshot filename")
        result = git("hash-object", "-w", "--stdin-paths",
                     data=("\n".join(map(str, batch)) + "\n").encode())
        blobs = result.stdout.decode().splitlines()
        assert len(blobs) == len(batch)
        for path, blob in zip(batch, blobs, strict=True):
            data = path.read_bytes()
            expected = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            assert expected == blob, path
            indexed.append((prefix + path.relative_to(snapshot).as_posix(), blob))

    with tempfile.TemporaryDirectory(prefix="math-publication-index-") as temporary:
        env = dict(os.environ)
        env["GIT_INDEX_FILE"] = str(Path(temporary) / "index")
        git("read-tree", base, env=env)
        entries = b"".join(f"100644 {blob}\t{path}".encode() + b"\0"
                           for path, blob in indexed)
        git("update-index", "--add", "-z", "--index-info", data=entries, env=env)
        tree = git("write-tree", env=env).stdout.decode().strip()
        message = (
            "Package mathematics sources and explicit verification records\n\n"
            "Preserve the Erdős 1052 and Friedland reductions, independent Lean\n"
            "results, recovered earlier research, certificates, and provenance.\n"
            "Keep fresh kernel checks, historical records, and open obligations\n"
            "separate. The original conjectures remain open.\n"
            "This is a research snapshot, not a one-file formal submission.\n"
        )
        commit = git("commit-tree", tree, "-p", base, data=message.encode()).stdout.decode().strip()
        changed = git("diff-tree", "--no-commit-id", "--name-status", "-r", "-z",
                      base, commit).stdout.split(b"\0")
        changed = [part for part in changed if part]
        assert len(changed) == 2 * len(paths)
        assert all(changed[i] == b"A" for i in range(0, len(changed), 2))
        assert {changed[i].decode() for i in range(1, len(changed), 2)} == {p for p, _ in indexed}
        git("update-ref", ref, commit, "0" * 40)

    bundle = output / "research.bundle"
    git("bundle", "create", str(bundle), ref, "^" + base)
    verified = git("bundle", "verify", str(bundle))
    assert git("rev-parse", "HEAD").stdout.decode().strip() == worktree_head_before
    assert git("status", "--porcelain=v1", "-z").stdout == worktree_status_before
    assert (index_path.read_bytes() if index_path.exists() else None) == index_before
    (output / "bundle_verify.log").write_bytes(verified.stdout + verified.stderr)
    record = {
        "created_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "base_commit": base, "local_branch": args.branch, "local_commit": commit,
        "tree": tree, "snapshot_prefix_in_repository": prefix,
        "snapshot_files": len(paths),
        "snapshot_manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
        "bundle": "research.bundle", "bundle_bytes": bundle.stat().st_size,
        "bundle_sha256": hashlib.sha256(bundle.read_bytes()).hexdigest(),
        "bundle_verify_exit": verified.returncode,
        "existing_worktree_head": worktree_head_before,
        "existing_head_status_and_index_unchanged": True,
        "remote_branch_created": False, "remote_pr_created": False,
        "intended_remote": "https://github.com/miracleyacchi-lab/open-math-agents.git",
        "formal_upstream_submission": False,
    }
    (output / "PUBLICATION.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n")
    readme = f"""# 成果一式の Git 受渡し

この bundle は、同梱の数学資料の固定スナップショットを、研究 branch の実 commit にしたものです。
GitHub 上での公開成功は確認されていません。正式還元の一ファイル PR は、本文書の研究 branch と別です。

- local commit: `{commit}`
- branch: `{args.branch}`
- base: `{base}`
- source snapshot: `{prefix}`
- source files: {len(paths)}
- bundle SHA-256: `{record['bundle_sha256']}`

## 取り込みと公開

手元の `open-math-agents` clone 内で実行します。最初の変数だけを、展開した `publication/research.bundle` の絶対パスに置き換えてください。
既存の認証設定を利用し、branch の強制上書きは行いません。

```bash
math_research_bundle='/absolute/path/to/publication/research.bundle'
math_research_branch='{args.branch}'
git fetch https://github.com/lefttosolve2/open-math-agents.git main
git bundle verify "$math_research_bundle"
git fetch "$math_research_bundle" "refs/heads/$math_research_branch"
git show --stat {commit}
git push https://github.com/miracleyacchi-lab/open-math-agents.git \\
  "{commit}:refs/heads/$math_research_branch"
```

この commit を元問題の解決として上流へ投稿する形式にはしていません。
Erdős と Friedland の正式還元には、同梱 `math_submission_20261201/submission_preparation_20261201/submissions/` の各一ファイルと対応する PR 本文を使います。
新しい source snapshot 内の `STATUS.json` と各 `verification.json` に、実際に確認した検証範囲を記録しています。
"""
    (output / "README.md").write_text(readme, encoding="utf-8")
    print(json.dumps(record, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
