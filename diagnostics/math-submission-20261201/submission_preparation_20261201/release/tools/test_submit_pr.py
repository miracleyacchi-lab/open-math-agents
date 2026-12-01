"""Regression checks for the exact empty-body/5xx failures seen in submission."""

import json
import unittest

from submit_pr import Reply, decode_response, operate


CONFIG = {"repository": "upstream/repo", "head_repository": "author/repo", "branch": "reduction/example",
          "base": "main", "expected_head_sha": "a" * 40, "title": "Example.R2", "draft": False}
PR = {"head": {"ref": CONFIG["branch"], "repo": {"full_name": CONFIG["head_repository"]}},
      "base": {"ref": "main"}, "html_url": "https://github.com/upstream/repo/pull/1",
      "number": 1, "state": "open", "draft": False, "merged_at": None}


def response(status, data=None, *, raw=None, code=0):
    body = json.dumps(data).encode() if raw is None else raw
    return Reply(code, f"HTTP/2.0 {status} Status\r\nContent-Type: application/json\r\n\r\n".encode() + body)


class Cases(unittest.TestCase):
    def run_sequence(self, replies, *, submit=True):
        seen = []
        queue = list(replies)
        def call(method, endpoint, payload):
            seen.append(method)
            self.assertTrue(queue, "Unexpected additional request")
            return queue.pop(0)
        result = operate(CONFIG, "body\nwith newlines\n", submit, call)
        self.assertFalse(queue, "Expected reply not consumed")
        self.assertLessEqual(seen.count("POST"), 1)
        return result, seen

    def test_empty_list_is_successful_inspection(self):
        result, seen = self.run_sequence([response(200, [])], submit=False)
        self.assertEqual(result["status"], "not_found")
        self.assertEqual(seen, ["GET"])

    def test_empty_500_get_never_posts(self):
        result, seen = self.run_sequence([response(500, raw=b"", code=1)])
        self.assertEqual(result["status"], "inspection_failed")
        self.assertEqual(seen, ["GET"])

    def test_429_html_get_never_posts(self):
        result, seen = self.run_sequence([response(429, raw=b"<html>queue timeout</html>", code=1)])
        self.assertEqual(result["status"], "inspection_failed")
        self.assertEqual(seen, ["GET"])

    def test_existing_closed_pr_is_not_recreated(self):
        result, seen = self.run_sequence([response(200, [{**PR, "state": "closed"}])])
        self.assertEqual(result["status"], "already_exists")
        self.assertEqual(seen, ["GET"])

    def test_changed_head_never_posts(self):
        result, seen = self.run_sequence([response(200, []), response(200, {"object": {"sha": "b" * 40}})])
        self.assertEqual(result["status"], "head_check_failed")
        self.assertEqual(seen, ["GET", "GET"])

    def test_created_exact_pr(self):
        result, seen = self.run_sequence([response(200, []), response(200, {"object": {"sha": "a" * 40}}), response(201, PR)])
        self.assertEqual(result["status"], "created")
        self.assertEqual(seen.count("POST"), 1)

    def test_502_post_is_read_back(self):
        result, seen = self.run_sequence([response(200, []), response(200, {"object": {"sha": "a" * 40}}),
                                          response(502, raw=b"", code=1), response(200, [PR])])
        self.assertEqual(result["status"], "observed_after_post")
        self.assertEqual(seen, ["GET", "GET", "POST", "GET"])

    def test_201_malformed_post_does_not_repeat_write(self):
        result, seen = self.run_sequence([response(200, []), response(200, {"object": {"sha": "a" * 40}}),
                                          response(201, raw=b"{", code=1), response(200, [])])
        self.assertEqual(result["status"], "post_outcome_unconfirmed")
        self.assertEqual(seen.count("POST"), 1)

    def test_wrong_pr_in_201_not_confirmed(self):
        wrong = {**PR, "head": {"ref": "another", "repo": {"full_name": "author/repo"}}}
        result, _ = self.run_sequence([response(200, []), response(200, {"object": {"sha": "a" * 40}}),
                                       response(201, wrong), response(200, [])])
        self.assertEqual(result["status"], "post_outcome_unconfirmed")

    def test_interim_headers_and_empty_json_error(self):
        reply = Reply(0, b"HTTP/1.1 100 Continue\r\n\r\nHTTP/2.0 200 OK\r\n\r\n[]")
        self.assertEqual(decode_response(reply), (200, [], None))
        self.assertEqual(decode_response(response(500, raw=b""))[2], "empty HTTP body")


if __name__ == "__main__":
    unittest.main()
