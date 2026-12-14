"""Run with python3 -m unittest discover -s tests -p test_wiki_goal.py."""
import json
import unittest
from unittest.mock import patch

from tools.wiki_goal import lookup


@patch("tools.wiki_goal.http.client.HTTPSConnection")
class WikiGoalTest(unittest.TestCase):
    def test_skip_invalid_input(self, client):
        for goal in ["", "x" * 4097]:
            self.assertEqual(lookup(goal, "p"), [])
        client.assert_not_called()

    def test_private_context_is_not_forwarded(self, client):
        conn = client.return_value
        response = conn.getresponse.return_value
        response.status = 200
        response.read.return_value = json.dumps({"results": [{"id": 9, "extra": "omit"}] * 5})
        with patch.dict("os.environ", {"OMA_ATTEMPT": "private", "OMA_MODEL": "private", "LTS_WIKI_RETRIEVE_TOKEN": "unused"}):
            self.assertEqual(lookup("⊢ True", "p"), [{"id": 9}] * 3)
        client.assert_called_once_with("lefttoask.com", timeout=5)
        method, path, body, headers = conn.request.call_args.args
        self.assertEqual((method, path), ("POST", "/api/retrieve"))
        self.assertEqual(json.loads(body), {"goal": "⊢ True", "problem": "p"})
        self.assertEqual(headers, {"Content-Type": "application/json"})
        conn.close.assert_called_once()

    def test_no_redirects_retries_or_unhandled_bad_data(self, client):
        conn = client.return_value
        response = conn.getresponse.return_value
        for status in (301, 401, 422, 429, 503):
            response.status = status
            self.assertEqual(lookup("True", ""), [])
        response.status = 200
        response.read.return_value = b"invalid"
        self.assertEqual(lookup("True", ""), [])
        conn.request.side_effect = TimeoutError()
        self.assertEqual(lookup("True", ""), [])
        self.assertEqual(conn.request.call_count, 7)
