"""verdict_one.sh, site submissions step 3 (tools/site_receipt.sh): with .github/merger-site-yield "on" on main and the
site's live switch on, an accepted pull request yields to an earlier receipt of the site on the same path. Held, never
rejected; one waiting comment per pull request; a failed read holds only while the live switch is (last known) on;
the live switch off means no receipt question at all; a bot author holds no receipt (asked with a handle no account
has); "no receipt" is cached 60 s, a receipt never. Switch off or missing: the site is never asked. curl and gh are
stubs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest

REPO = Path(__file__).resolve().parents[1]
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/commits?"*) echo "1 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" ;;
  "api repos/example/test/commits/"*"/pulls?per_page=100") echo '[]' ;;
  "api -X PUT repos/example/test/pulls/7/merge"*) echo '{"sha": "0000000000000000000000000000000000000001"}' ;;
  *"/comments -f body="*) [ -z "$GH_COMMENT_FAIL" ] || exit 1 ;;
  *"/labels -f labels[]="*|"api -X PATCH repos/example/test/pulls/7 -f state=closed") ;;
  *) exit 1 ;;
esac
"""
# One answer per call, in order: "<http code>[:<Retry-After, "_" for a space>] <body>" or "exit <curl exit code>". The live switch
# (GET /api/queue) reads $CURL_LIVE, the receipts (?view=earliest) $CURL_SCRIPT; each URL is logged. $CURL_DELAY: seconds
# each answer takes.
CURL = """#!/bin/bash
out=""; url=""; hdr=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out=$2; shift 2 ;;
    -D) hdr=$2; shift 2 ;;
    -w|--max-time|--max-filesize|-H) shift 2 ;;
    -*) shift ;;
    *) url=$1; shift ;;
  esac
done
printf '%s\\n' "$url" >> "$CURL_LOG"
case "$url" in *"/api/queue") script=$CURL_LIVE; k=live ;; *) script=$CURL_SCRIPT; k=earliest ;; esac
n=$(( $(cat "$CURL_LOG.$k" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$CURL_LOG.$k"
line=$(sed -n "${n}p" "$script")
[ -n "$line" ] || { echo "curl stub: no $k answer $n" >&2; exit 7; }
[ -z "$CURL_DELAY" ] || sleep "$CURL_DELAY"
code=${line%% *}; body=${line#* }
if [ "$code" = exit ]; then exit "$body"; fi
ra=""; case "$code" in *:*) ra=$(printf '%s' "${code#*:}" | tr _ ' '); code=${code%%:*} ;; esac
if [ -n "$hdr" ]; then
  { printf 'HTTP/1.1 %s x\r\n' "$code"; [ -z "$ra" ] || printf 'Retry-After: %s\r\n' "$ra"; printf '\r\n'; } > "$hdr"
fi
printf '%s' "$body" > "$out"; printf '%s' "$code"
"""
CREATED = "2026-12-01T20:00:00Z"
LIVE = '200 {"enabled": true, "live": true, "counts": {}}'
NOT_LIVE = '200 {"enabled": true, "live": false, "counts": {}}'
NONE = '200 {"enabled": true, "live": true, "earliest": {}}'


def receipt(path, seq=42, at="2026-12-01T19:59:59.500Z"):
    return "200 " + json.dumps({"enabled": True, "live": True, "earliest": {path: {"seq": seq, "handle": "bob", "receivedAt": at}}})


class SiteReceiptYieldTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.slot, self.bin = self.root / "origin", self.root / "work_1", self.root / "bin"
        self.marks, self.cache = self.root / "done", self.root / "siteyield"
        for d in (self.source, self.slot / "artifact", self.bin):
            d.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@example.com")
        self.git("config", "user.name", "t")
        (self.source / "statements").mkdir()
        (self.source / "statements/mo-9.lean").write_text("statement\n")
        self.git("add", ".")
        self.git("commit", "-qm", "main")
        for name, text in (("gh", GH), ("curl", CURL), ("flock", "#!/bin/sh\nexit 0\n")):
            (self.bin / name).write_text(text)
            (self.bin / name).chmod(0o755)
        self.path = "proofs/mo-9.lean"

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.source), *args], text=True).strip()

    def run_verdict(self, answers=(), live=(LIVE,), switch="on", author="alice", extra_env=None, fresh=True, title=None):
        if fresh:
            main = self.git("rev-parse", "main")
            self.git("checkout", "-q", "-B", "pr")
            (self.source / "proofs").mkdir(exist_ok=True)
            (self.source / self.path).write_text("proof\n")
            self.git("add", ".")
            self.git("commit", "-qm", "proof")
            self.head = self.git("rev-parse", "HEAD")
            merge = self.git("commit-tree", "HEAD^{tree}", "-p", main, "-p", self.head, "-m", "merge")
            self.git("update-ref", "refs/pull/7/merge", merge)
            self.git("checkout", "-q", "main")
            shutil.rmtree(self.slot / "base", ignore_errors=True)
            subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=self.slot, check=True)
            (self.slot / "base/data").mkdir()
            (self.slot / "base/data/catalog.json").write_text('{"problems": []}')
            (self.slot / "base/tools").mkdir()
            (self.slot / "base/tools/lint.py").write_text(
                'import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "open"}))\n')
            (self.slot / "artifact/pr.txt").write_text("7\n")
            (self.slot / "artifact/verdict.json").write_text(json.dumps({"verdict": "accepted", "reason": "kernel accepted"}))
            pr = {"number": 7, "state": "open", "base": {"ref": "main"}, "head": {"sha": self.head}, "changed_files": 1,
                  "created_at": CREATED, "draft": False, "labels": [], "user": {"login": author}}
            if title is not None:
                pr["title"] = title
            (self.root / "pr.json").write_text(json.dumps(pr))
        control = self.slot / "base/.github/merger-site-yield"
        control.parent.mkdir(exist_ok=True)
        if switch is None:
            control.unlink(missing_ok=True)
        else:
            control.write_text(switch + "\n")
        for name in ("reason.txt", "decision.txt", "order_hold.flag"):
            (self.slot / name).unlink(missing_ok=True)
        (self.root / "answers").write_text("".join(a + "\n" for a in answers))
        (self.root / "live").write_text("".join(a + "\n" for a in live))
        for f in ("gh.log", "curl.log"):
            (self.root / f).write_text("")
        for f in ("curl.log.live", "curl.log.earliest"):
            (self.root / f).unlink(missing_ok=True)
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": self.head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "GH_LOG": str(self.root / "gh.log"), "PR_JSON": str(self.root / "pr.json"),
               "CURL_LOG": str(self.root / "curl.log"), "CURL_SCRIPT": str(self.root / "answers"),
               "CURL_LIVE": str(self.root / "live"),
               "PATH": str(self.bin) + os.pathsep + os.environ["PATH"], "OMA_FILED_EARLY_RULE_AT": "2000-01-01T00:00:00Z",
               "OMA_SITE": "https://site.invalid", "OMA_SITE_RECEIPT_RETRY_SLEEP": "0", "OMA_COMMENT_EVERY": "0",
               "OMA_SITE_YIELD_MARKS": str(self.marks), "OMA_SITE_YIELD_DIR": str(self.cache),
               "RELINT": str(self.root / "relint.json")}   # (this test's own: /tmp/relint.json is shared)
        for k in ("GITHUB_WORKSPACE", "OMA_PREREQ_CACHE", "RUNNER_TEMP", "OMA_ORDER_TICKET"):
            env.pop(k, None)
        env.update(extra_env or {})
        env = {k: v for k, v in env.items() if v is not None}
        r = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=self.slot, env=env, text=True, capture_output=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.out = r.stdout + r.stderr
        self.calls = (self.root / "gh.log").read_text()
        urls = (self.root / "curl.log").read_text().splitlines()
        self.live_urls = [u for u in urls if u.endswith("/api/queue")]
        self.urls = [u for u in urls if not u.endswith("/api/queue")]
        return self

    def assert_merged(self):
        self.assertIn("api -X PUT repos/example/test/pulls/7/merge", self.calls, self.out)
        self.assertFalse((self.slot / "order_hold.flag").exists())

    def assert_held(self, comment=False):
        self.assertTrue((self.slot / "order_hold.flag").exists(), self.out)
        self.assertNotIn("/merge", self.calls)
        self.assertNotIn("state=closed", self.calls)
        self.assertNotIn("labels", self.calls)
        self.assertFalse((self.slot / "reason.txt").exists())     # held, not rejected
        self.assertEqual("/comments -f body=" in self.calls, comment, self.calls)
        self.assertRegex(self.out, r"(?m)^held: site receipt ")    # merger_loop.sh site_hold_save keys on this

    # a title shaped like the site batch job's landings ("[site] ...", tools/site_batch.sh) is never merged from here,
    # whatever its case or leading blanks and control characters: skipped like [infra] and [batch]
    def test_site_title_never_merged(self):
        for title in ("[site] 1 files (claim c900)", "[SITE] 1 files", "  [site] x", "\n[site] 1 files (claim c9)\n\nReceipt: 1 p a",
                      "\r\x01[Site] y"):
            with self.subTest(title=title):
                (self.marks / "sitetitle.7").unlink(missing_ok=True)
                self.run_verdict(answers=[NONE], switch=None, title=title)
                self.assertIn("skip: title starts with [site]", self.out)
                self.assertNotIn("/merge", self.calls)
                self.assertNotIn("state=closed", self.calls)
                # its author is told why, and what to do, once
                self.assertIn("/comments -f body=Not checked: a title starting with `[site]`", self.calls)
                self.run_verdict(answers=[NONE], switch=None, title=title, fresh=False)
                self.assertIn("skip: title starts with [site]", self.out)
                self.assertNotIn("/comments", self.calls)
                self.assertNotIn("/merge", self.calls)
        # the comment gate closed: held (no verdict), the comment tried again at the next pass
        (self.marks / "sitetitle.7").unlink(missing_ok=True)
        (self.bin / "flock").write_text("#!/bin/sh\nexit 1\n")
        self.run_verdict(answers=[NONE], switch=None, title="[site] x")
        self.assertTrue((self.slot / "order_hold.flag").exists(), self.out)
        self.assertIn("its comment deferred (gate)", self.out)
        self.assertNotIn("/comments", self.calls)
        self.assertNotIn("/merge", self.calls)
        (self.bin / "flock").write_text("#!/bin/sh\nexit 0\n")
        self.run_verdict(answers=[NONE], switch=None, title="[site] x", fresh=False)
        self.assertFalse((self.slot / "order_hold.flag").exists())
        self.assertIn("/comments -f body=Not checked", self.calls)
        self.assertIn("skip: title starts with [site]", self.out)
        self.run_verdict(answers=[NONE], switch=None, title="[infra] tools")
        self.assertIn("skip: infrastructure proposal or batch", self.out)
        self.assertNotIn("/comments", self.calls)
        self.run_verdict(answers=[NONE], switch=None, title="proof of mo-9 [site]")
        self.assert_merged()

    # switch off (the default on main), missing or expired: nothing changes, the site is never asked
    def test_switch_off(self):
        for switch in (None, "off", "", "on 1000000000", "on soon", "yes", "on 9999999999 extra"):
            with self.subTest(switch=switch):
                self.run_verdict(answers=[receipt(self.path)], switch=switch)
                self.assert_merged()
                self.assertEqual(self.urls + self.live_urls, [])

    def test_switch_on_until(self):
        self.run_verdict(answers=[receipt(self.path)], switch="on 9999999999")
        self.assert_held(comment=True)

    def test_switch_file_on_main(self):
        self.assertEqual((REPO / ".github/merger-site-yield").read_text().split(), ["off"])

    def test_request_shape(self):
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        self.assertEqual(self.live_urls, ["https://site.invalid/api/queue"])
        # many paths at once and no author (the answer serves every author)
        self.assertEqual(self.urls, ["https://site.invalid/api/queue?view=earliest&paths=proofs%2Fmo-9.lean"])

    def test_live_switch_off_no_receipt_question(self):
        # queued receipts are not claimed while the site is not live: they hold nothing
        self.run_verdict(answers=[receipt(self.path)], live=[NOT_LIVE])
        self.assert_merged()
        self.assertEqual(self.urls, [])
        self.run_verdict(answers=[receipt(self.path)], live=['200 {"enabled": false, "live": false}'])
        self.assert_merged()

    def test_live_state_cached(self):
        self.run_verdict(answers=[NONE])
        self.assertEqual(len(self.live_urls), 1)
        self.run_verdict(answers=[NONE], author="carol")
        self.assertEqual(self.live_urls, [])           # within 300 s: the saved state
        self.run_verdict(answers=[NONE], author="dave", extra_env={"OMA_SITE_LIVE_TTL": "0"})
        self.assertEqual(len(self.live_urls), 1)

    def test_earlier_receipt_holds_with_one_comment(self):
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=True)
        self.assertIn("held: site receipt 42", self.out)
        self.assertIn("Waiting: an earlier submission received by the site (receipt 42, [/r/42](https://site.invalid/r/42))"
                      " has `proofs/mo-9.lean`", self.calls)
        self.assertTrue((self.marks / "siteyield.7").exists())
        # its next turn: still held, asked again (a receipt is never cached), no second comment
        self.run_verdict(answers=[receipt(self.path)], fresh=False)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 1)

    def test_receipt_rejected_meanwhile_then_merges(self):
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=True)
        self.run_verdict(answers=[NONE], fresh=False)
        self.assert_merged()

    def test_switch_turned_off_releases(self):
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=True)
        self.run_verdict(answers=[receipt(self.path)], switch="off", fresh=False)
        self.assert_merged()

    def test_tie_goes_to_the_pull_request(self):
        self.run_verdict(answers=[receipt(self.path, at="2026-12-01T20:00:00.000Z")])
        self.assert_merged()

    def test_later_receipt_does_not_hold(self):
        self.run_verdict(answers=[receipt(self.path, at="2026-12-01T20:00:01Z")])
        self.assert_merged()

    def test_offset_time(self):
        self.run_verdict(answers=[receipt(self.path, at="2026-12-01T21:59:59+02:00")])
        self.assert_held(comment=True)

    def test_receipt_on_another_path(self):
        self.run_verdict(answers=[receipt("proofs/mo-10.lean")])
        self.assert_merged()

    def test_404_holds(self):
        # (a 404 is not an answer: a site that is not there, or not in use, is the yield switch off)
        self.run_verdict(answers=['404 {"error": "not found"}'])
        self.assert_held(comment=False)
        self.assertIn("held: site receipt check failed", self.out)

    # failures: held only while the live switch is (last known) on
    def test_5xx_holds_while_live(self):
        self.run_verdict(answers=['503 oops'] * 3)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 3)
        self.assertIn("held: site receipt check failed for proofs/mo-9.lean (live switch on)", self.out)

    def test_timeout_holds_while_live(self):
        self.run_verdict(answers=['exit 28'] * 3)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 3)

    def test_unparsable_json_holds_while_live(self):
        for body in ('200 <html>', '200 {"earliest": {}}', '200 {"enabled": true}'):
            with self.subTest(body=body):
                self.run_verdict(answers=[body], live=[LIVE], extra_env={"OMA_SITE_LIVE_TTL": "0"})
                self.assert_held(comment=False)
                self.assertEqual(len(self.urls), 1)        # a 200 is not retried

    def test_malformed_receipt_holds_while_live(self):
        bad = json.dumps({"enabled": True, "earliest": {self.path: {"seq": "42", "receivedAt": "yesterday"}}})
        self.run_verdict(answers=['200 ' + bad])
        self.assert_held(comment=False)

    def test_400_holds_without_retry_while_live(self):
        # (a 400 to the many-paths form: a site from before it, asked in the older form; refused again: held)
        self.run_verdict(answers=['400 {"error": "bad_request"}'] * 2)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 2)

    def test_older_site_asked_in_the_older_form(self):
        self.run_verdict(answers=['400 {"error": "bad_request"}', receipt(self.path)])
        self.assert_held(comment=True)
        self.assertEqual(self.urls, ["https://site.invalid/api/queue?view=earliest&paths=proofs%2Fmo-9.lean",
                                     "https://site.invalid/api/queue?view=earliest&paths=proofs%2Fmo-9.lean&by=alice"])
        self.run_verdict(answers=['400 {"error": "bad_request"}', NONE], fresh=False)
        self.assert_merged()

    # a 429 (the site's per-IP limit): not retried at once; the answer is unknown, so held while live, and the merger
    # asks again soon (merger_loop.sh site_hold_save: "check busy", no growing wait)
    def test_429_is_unknown_and_asked_again_soon(self):
        self.run_verdict(answers=['429 {"error": "rate limited"}'] * 3)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 1)
        self.assertRegex(self.out, r"(?m)^held: site receipt check busy for proofs/mo-9\.lean ")
        # asked again within the busy time the 429 left: held as busy, and the site is not asked at all (not even the
        # live switch: the last known state serves)
        self.run_verdict(answers=['429 x'], live=[LIVE], switch="on", extra_env={"OMA_SITE_LIVE_TTL": "0"}, fresh=False)
        self.assert_held(comment=False)
        self.assertRegex(self.out, r"(?m)^held: site receipt check busy for proofs/mo-9\.lean ")
        self.assertEqual((self.urls, self.live_urls), ([], []))
        # once that time has passed: live switch off (last known): a 429 does not hold
        (self.cache / "busy").unlink()
        self.run_verdict(answers=['429 x'], live=[NOT_LIVE], extra_env={"OMA_SITE_LIVE_TTL": "0"}, fresh=False)
        self.assert_merged()

    def test_retry_then_answer(self):
        self.run_verdict(answers=['502 x', 'exit 28', NONE])
        self.assert_merged()
        self.assertEqual(len(self.urls), 3)

    def test_site_down_last_known_live_holds(self):
        # the live switch was read on before; the site now fails both reads: still held (the last known state)
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        self.run_verdict(answers=['503 x'] * 3, live=['503 x'] * 3, author="carol",
                         extra_env={"OMA_SITE_LIVE_TTL": "0", "OMA_SITE_RECEIPT_TTL": "0"})
        self.assert_held(comment=False)
        self.assertEqual(len(self.live_urls), 3)

    def test_site_down_last_known_off_long_ago(self):
        self.run_verdict(answers=[], live=[NOT_LIVE])
        self.assert_merged()
        self.assertEqual(self.urls, [])                 # off, just read: no receipt question
        # off was read longer ago than OMA_SITE_LIVE_TTL and the switch cannot be read now: not known, so the receipts
        # are asked; a site answering 5xx there holds the pull request (asked again soon)
        self.run_verdict(answers=['503 x'] * 3, live=['503 x'] * 3, extra_env={"OMA_SITE_LIVE_TTL": "0"})
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 3)
        self.assertRegex(self.out, r"(?m)^held: site receipt check busy for proofs/mo-9\.lean ")
        # its answer says the site is not live: it goes on
        (self.cache / "busy").unlink()
        self.run_verdict(answers=['200 {"enabled": true, "live": false, "earliest": {}}'], live=['503 x'] * 3,
                         extra_env={"OMA_SITE_LIVE_TTL": "0"}, fresh=False)
        self.assert_merged()

    def test_site_down_never_read(self):
        # live switch never read (no saved state either): whatever the failure, held (asked again soon)
        for answers in (['503 x'] * 3, ['exit 7'] * 3, ['exit 6'] * 3, ['exit 28'] * 3, ['403 <html>blocked</html>'],
                        ['401 {"error": "unauthorized"}'], ['200 <html>challenge</html>'], ['404 x']):
            with self.subTest(answers=answers[0]):
                (self.cache / "busy").unlink(missing_ok=True)
                self.run_verdict(answers=answers, live=[answers[0]] * 3)
                self.assert_held(comment=False)
                self.assertIn("live switch not known: held", self.out)
                self.assertRegex(self.out, r"(?m)^held: site receipt check busy for proofs/mo-9\.lean ")
                self.assertFalse((self.marks / "sitelive.on").exists())
        # a site not there, or not in use, is the yield switch off: merged, nothing asked
        self.run_verdict(answers=['exit 7'] * 3, live=['exit 7'] * 3, switch="off")
        self.assert_merged()
        self.assertEqual(self.urls + self.live_urls, [])

    # the last state read is kept with the merger's saved state (done/): a new run (an empty cache directory) that
    # cannot read the switch knows a site last seen live as live (a failed check, the growing wait), and one never seen
    # live as not known (busy)
    def test_live_state_kept_across_merger_runs(self):
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        self.assertTrue((self.marks / "sitelive.on").exists())
        shutil.rmtree(self.cache)
        self.run_verdict(answers=['403 x'], live=['exit 28'] * 3)
        self.assert_held(comment=False)
        self.assertIn("held: site receipt check failed for proofs/mo-9.lean (live switch on)", self.out)
        # read off later: the marker follows (off is not assumed from an old read: not known, busy)
        shutil.rmtree(self.cache)
        self.run_verdict(answers=[], live=[NOT_LIVE], fresh=False)
        self.assert_merged()
        self.assertEqual(((self.marks / "sitelive.on").exists(), (self.marks / "sitelive.off").exists()), (False, True))
        shutil.rmtree(self.cache)
        self.run_verdict(answers=['403 x'], live=['exit 28'] * 3, fresh=False)
        self.assert_held(comment=False)
        self.assertRegex(self.out, r"(?m)^held: site receipt check busy for proofs/mo-9\.lean ")

    # (the review's case: a fresh merger, 16 slots reading the live switch at once, refused by the per-IP rule with a
    # long Retry-After) the failed live read never stops the receipts read: the earlier receipt holds
    def test_live_read_refused_never_skips_the_receipt_read(self):
        early = "200 " + json.dumps({"enabled": True, "live": True, "earliest": {self.path: {
            "seq": 5, "handle": "bob", "receivedAt": "2026-12-01T19:00:00Z"}}})
        self.run_verdict(answers=[early], live=['429:600 x'])
        self.assert_held(comment=True)
        self.assertIn("held: site receipt 5", self.out)
        self.assertEqual(len(self.urls), 1)
        self.assertFalse((self.cache / "busy").exists())
        self.run_verdict(answers=[early], live=['429:600 x'], fresh=False)
        self.assert_held(comment=False)
        self.assertEqual(len(self.urls), 1)

    def test_never_read_live_but_receipt_answer_holds(self):
        self.run_verdict(answers=[receipt(self.path)], live=['exit 28'] * 3)
        self.assert_held(comment=True)

    def test_no_receipt_is_cached(self):
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_merged()                       # within 60 s: the cached answer, no request
        self.assertEqual(self.urls, [])
        self.run_verdict(answers=[receipt(self.path)], extra_env={"OMA_SITE_RECEIPT_TTL": "0"})
        self.assert_held(comment=True)             # expired: asked again

    def test_cache_is_per_path_for_every_author(self):
        # one answer: bob's receipt first, then carol's; for bob (his own receipt first) carol's counts
        both = "200 " + json.dumps({"enabled": True, "live": True, "earliest": {self.path: {
            "seq": 41, "handle": "bob", "receivedAt": "2026-12-01T19:00:00Z",
            "other": {"seq": 43, "handle": "carol", "receivedAt": "2026-12-01T21:00:00Z"}}}})
        self.run_verdict(answers=[both], author="bob")
        self.assert_merged()                       # carol's receipt is later than the pull request
        self.assertEqual(len(self.urls), 1)
        self.run_verdict(answers=[], author="Bob")
        self.assert_merged()                       # the kept answer serves (none or later), whatever the case
        self.assertEqual(self.urls, [])
        self.run_verdict(answers=[both], author="alice")
        self.assert_held(comment=True)             # for alice, bob's is earlier: a hold is decided on a fresh read
        self.assertIn("held: site receipt 41", self.out)
        self.assertEqual(len(self.urls), 1)

    def test_kept_answer_only_for_pull_requests_opened_before_it(self):
        self.run_verdict(answers=[NONE])
        self.assert_merged()
        pr = json.loads((self.root / "pr.json").read_text())
        pr["created_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 10))
        (self.root / "pr.json").write_text(json.dumps(pr))
        self.run_verdict(answers=[receipt(self.path, at=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 30)))], fresh=False)
        self.assert_held(comment=True)             # opened after the kept answer was read: asked again
        self.assertEqual(len(self.urls), 1)

    def test_comment_gate_closed_defers_the_comment(self):
        (self.bin / "flock").write_text("#!/bin/sh\nexit 1\n")
        self.run_verdict(answers=[receipt(self.path)])
        self.assert_held(comment=False)
        self.assertFalse((self.marks / "siteyield.7").exists())
        (self.bin / "flock").write_text("#!/bin/sh\nexit 0\n")
        self.run_verdict(answers=[receipt(self.path)], fresh=False)
        self.assert_held(comment=True)

    def test_comment_refused_still_held_and_not_repeated(self):
        self.run_verdict(answers=[receipt(self.path)], extra_env={"GH_COMMENT_FAIL": "1"})
        self.assertTrue((self.slot / "order_hold.flag").exists())
        self.assertNotIn("/merge", self.calls)
        self.assertTrue((self.marks / "siteyield.7").exists())

    def test_no_marker_directory_no_comment(self):
        self.run_verdict(answers=[receipt(self.path)], extra_env={"OMA_SITE_YIELD_MARKS": None})
        self.assert_held(comment=False)

    # a bot (or no login) holds no receipt: asked with a handle no GitHub account has, so nothing is left out
    def test_bot_author_asked_without_exclusion(self):
        self.run_verdict(answers=[NONE], author="some-app[bot]")
        self.assert_merged()
        self.assertEqual(self.urls, ["https://site.invalid/api/queue?view=earliest&paths=proofs%2Fmo-9.lean"])
        # its older form (a site from before the many-paths one): by a handle no account has
        self.run_verdict(answers=['400 x', NONE], author="some-app[bot]", extra_env={"OMA_SITE_RECEIPT_TTL": "0"})
        self.assertEqual(self.urls[1], "https://site.invalid/api/queue?view=earliest&paths=proofs%2Fmo-9.lean&by=no-author-")

    def test_bot_author_yields_to_earlier_receipt_then_merges(self):
        self.run_verdict(answers=[receipt(self.path)], author="some-app[bot]")
        self.assert_held(comment=True)
        self.run_verdict(answers=[NONE], fresh=False)
        self.assert_merged()                       # never held forever

    def test_no_login(self):
        self.run_verdict(answers=[receipt(self.path)], author="")
        self.assert_held(comment=True)             # an author with no login holds no receipt: it yields
        self.run_verdict(answers=['400 x', NONE], author="", extra_env={"OMA_SITE_RECEIPT_TTL": "0"})
        self.assert_merged()
        self.assertTrue(self.urls[1].endswith("&by=no-author-"))

    def test_order_ticket_released_on_hold(self):
        ticket = self.root / "ticket"
        self.run_verdict(answers=[receipt(self.path)], extra_env={"OMA_ORDER_TICKET": str(ticket), "OMA_ORDER_MODE": "use"})
        self.assert_held(comment=True)
        self.assertEqual((self.root / "ticket.path").read_text(), "none\n")


class BatchTest(unittest.TestCase):
    """The merger's slots share one read: every wanted path in one request (200 at most), each answer kept per path."""
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.bin, self.dir = self.root / "bin", self.root / "siteyield"
        self.bin.mkdir()
        (self.bin / "curl").write_text(CURL)
        (self.bin / "curl").chmod(0o755)

    def check(self, path, answers, author="alice", live=(LIVE,), extra_env=None):
        (self.root / "answers").write_text("".join(a + "\n" for a in answers))
        (self.root / "live").write_text("".join(a + "\n" for a in live))
        (self.root / "curl.log").write_text("")
        for f in ("curl.log.live", "curl.log.earliest"):
            (self.root / f).unlink(missing_ok=True)
        env = {**os.environ, "PATH": str(self.bin) + os.pathsep + os.environ["PATH"], "OMA_SITE": "https://site.invalid",
               "OMA_SITE_YIELD_DIR": str(self.dir), "CURL_LOG": str(self.root / "curl.log"),
               "CURL_SCRIPT": str(self.root / "answers"), "CURL_LIVE": str(self.root / "live"), "OMA_SITE_RECEIPT_RETRY_SLEEP": "0",
               "OMA_SITE_YIELD_MARKS": str(self.root / "done")}
        env.update(extra_env or {})
        r = subprocess.run(["bash", "-c", 'source "$1"; site_receipt_check "$2" "$3" "$4"', "_", REPO / "tools/site_receipt.sh",
                            path, author, CREATED], text=True, capture_output=True, env=env)
        logged = (self.root / "curl.log").read_text().splitlines()
        self.urls = [u for u in logged if not u.endswith("/api/queue")]
        self.live_urls = [u for u in logged if u.endswith("/api/queue")]
        return r.returncode, r.stdout.strip()

    def want(self, *paths):
        (self.dir / "want").mkdir(parents=True, exist_ok=True)
        for p in paths:
            (self.dir / "want" / hashlib.sha256(p.encode()).hexdigest()).write_text(p + "\n")

    def test_wanted_paths_in_one_read(self):
        self.want("proofs/b.lean", "statements/c.lean", "tools/x.sh")
        ans = "200 " + json.dumps({"enabled": True, "live": True, "earliest": {
            "proofs/b.lean": {"seq": 7, "handle": "bob", "receivedAt": "2026-12-01T19:00:00Z"}}})
        self.assertEqual(self.check("proofs/a.lean", [ans]), (0, "none"))
        self.assertEqual(len(self.urls), 1)
        base, q = self.urls[0].split("paths=", 1)
        self.assertEqual(base, "https://site.invalid/api/queue?view=earliest&")
        q = q.split(",")
        self.assertEqual((q[0], sorted(q[1:])), ("proofs%2Fa.lean", ["proofs%2Fb.lean", "statements%2Fc.lean"]))
        self.assertEqual(list((self.dir / "want").iterdir()), [])   # every wanted path answered (a non-path dropped)
        # the other paths are answered from what was kept: no request (a receipt from the other author: none)
        self.assertEqual(self.check("statements/c.lean", []), (0, "none"))
        self.assertEqual(self.check("proofs/b.lean", [], author="bob"), (0, "none"))
        self.assertEqual(self.urls, [])
        # a hold (bob's receipt, for alice) is always decided on a fresh read
        self.assertEqual(self.check("proofs/b.lean", [ans]), (0, "earlier 7 2026-12-01T19:00:00Z"))
        self.assertEqual(len(self.urls), 1)

    def test_at_most_200_paths_a_read(self):
        self.want(*[f"proofs/p{i}.lean" for i in range(250)])
        self.assertEqual(self.check("proofs/a.lean", [NONE]), (0, "none"))
        q = self.urls[0].split("paths=", 1)[1].split(",")
        self.assertEqual((len(q), q[0]), (200, "proofs%2Fa.lean"))
        self.assertEqual(len(list((self.dir / "want").iterdir())), 51)   # asked at the next read

    def test_at_most_8000_bytes_a_read(self):
        long = [f"proofs/{'x' * 70}{i:03d}.lean" for i in range(150)]
        self.want(*long)
        self.assertEqual(self.check("proofs/a.lean", [NONE]), (0, "none"))
        self.assertLessEqual(len(self.urls[0]), 8000)
        n = len(self.urls[0].split("paths=", 1)[1].split(","))
        self.assertTrue(80 < n < 150, n)
        self.assertEqual(len(list((self.dir / "want").iterdir())), 150 - (n - 1))   # the rest: asked at the next read
        self.assertEqual(self.check(long[-1], [NONE]), (0, "none"))
        self.assertLessEqual(len(self.urls[0]), 8000)

    def busy_for(self):
        return int((self.dir / "busy").read_text()) - int(time.time())

    def test_429_exit_code(self):
        self.assertEqual(self.check("proofs/a.lean", ['429 x'])[0], 2)
        self.assertEqual(len(self.urls), 1)
        self.assertTrue(55 <= self.busy_for() <= 60, self.busy_for())
        # busy: no slot asks (any path), every check is a 429 until then
        rc, _ = self.check("proofs/b.lean", [NONE])
        self.assertEqual((rc, self.urls), (2, []))
        (self.dir / "busy").unlink()
        # a 5xx after its retries: a failure (1), and the site is left alone for a while too
        self.assertEqual(self.check("proofs/a.lean", ['503 x'] * 3)[0], 1)
        self.assertEqual(len(self.urls), 3)
        self.assertEqual(self.check("proofs/a.lean", [NONE]), (2, ""))
        self.assertEqual(self.urls, [])
        # expired: asked again
        (self.dir / "busy").write_text(f"{int(time.time()) - 1}\n")
        self.assertEqual(self.check("proofs/a.lean", [NONE]), (0, "none"))
        self.assertEqual(len(self.urls), 1)

    def test_429_retry_after(self):
        self.assertEqual(self.check("proofs/a.lean", ['429:120 x'])[0], 2)
        self.assertTrue(115 <= self.busy_for() <= 120, self.busy_for())
        (self.dir / "busy").unlink()
        self.assertEqual(self.check("proofs/a.lean", ['429:86400 x'])[0], 2)    # at most 600 s
        self.assertTrue(595 <= self.busy_for() <= 600, self.busy_for())
        (self.dir / "busy").unlink()
        when = time.strftime("%a, %d %b %Y %H:%M:%S GMT", time.gmtime(time.time() + 300))
        self.assertEqual(self.check("proofs/a.lean", [f'429:{when.replace(" ", "_")} x'])[0], 2)   # an HTTP date
        self.assertTrue(290 <= self.busy_for() <= 300, self.busy_for())
        (self.dir / "busy").unlink()
        self.assertEqual(self.check("proofs/a.lean", ['429:3 x'])[0], 2)        # never less than 60 s
        self.assertTrue(55 <= self.busy_for() <= 60, self.busy_for())

    def test_concurrent_checks_against_a_429_make_one_request(self):
        # every slot waiting on the lock while the first one is answered 429 finds the site busy once it has the lock
        for slots in (4, 16):
            with self.subTest(slots=slots):
                shutil.rmtree(self.dir, ignore_errors=True)
                self.dir.mkdir()
                (self.dir / "live").write_text(f"{int(time.time())} on\n")
                (self.root / "answers").write_text("429 x\n" * slots)
                (self.root / "curl.log").write_text("")
                (self.root / "curl.log.earliest").unlink(missing_ok=True)
                env = {**os.environ, "PATH": str(self.bin) + os.pathsep + os.environ["PATH"], "OMA_SITE": "https://site.invalid",
                       "OMA_SITE_YIELD_DIR": str(self.dir), "CURL_LOG": str(self.root / "curl.log"), "CURL_DELAY": "0.5",
                       "CURL_SCRIPT": str(self.root / "answers"), "CURL_LIVE": str(self.root / "live"), "OMA_SITE_RECEIPT_RETRY_SLEEP": "0"}
                procs = [subprocess.Popen(["bash", "-c", 'source "$1"; site_receipt_check "$2" "$3" "$4"', "_",
                                           REPO / "tools/site_receipt.sh", f"proofs/c{i}.lean", "alice", CREATED],
                                          env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE) for i in range(slots)]
                codes = [p.wait(timeout=60) for p in procs]
                for p in procs:
                    p.stdout.close(); p.stderr.close()
                urls = (self.root / "curl.log").read_text().splitlines()
                self.assertEqual(codes, [2] * slots)
                self.assertEqual(len(urls), 1, urls)
                self.assertNotIn("/api/queue\n", "\n".join(urls) + "\n")   # (the live switch: read from the shared state)

    def test_busy_never_shortened(self):
        def busy_set(until):
            self.dir.mkdir(exist_ok=True)
            (self.dir / "busy").write_text(f"{until}\n")
            subprocess.run(["bash", "-c", 'source "$1"; site_yield_busy_set "$2"', "_", REPO / "tools/site_receipt.sh", str(self.dir)],
                           check=True, env={**os.environ, "OMA_SITE_BUSY_SECONDS": "60"})
            return self.busy_for()
        now = int(time.time())
        self.assertTrue(495 <= busy_set(now + 500) <= 500)    # a later time stays
        self.assertTrue(55 <= busy_set(now + 30) <= 60)       # an earlier one is pushed out
        self.assertTrue(55 <= busy_set(now - 5) <= 60)

    # the decision for each state of the live switch and each answer: never "none" from a busy site unless the switch
    # was just read off, and a failed read of the switch never skips the receipts read
    def test_matrix(self):
        path = "proofs/m.lean"
        early = "200 " + json.dumps({"enabled": True, "live": True, "earliest": {path: {
            "seq": 5, "handle": "bob", "receivedAt": "2026-12-01T19:00:00Z"}}})
        none = '200 {"enabled": true, "live": true, "earliest": {}}'
        states = {"never read": None, "on, read long ago": "on", "off, read long ago": "off", "on, just read": "on now",
                  "off, just read": "off now", "on in an earlier run": "saved on", "off in an earlier run": "saved off"}
        def setup(state, busy=False):
            for d in (self.dir, self.root / "done"):
                shutil.rmtree(d, ignore_errors=True)
                d.mkdir()
            now = int(time.time())
            if state is not None and state.startswith("saved "):
                (self.root / "done" / f"sitelive.{state[6:]}").touch()
            elif state is not None:
                st, _, recent = state.partition(" ")
                (self.dir / "live").write_text(f"{now - (5 if recent else 1000)} {st}\n")
            if busy:
                (self.dir / "busy").write_text(f"{now + 300}\n")
        EARLY = (0, "earlier 5 2026-12-01T19:00:00Z")
        for name, state in states.items():
            off, on = state == "off now", state in ("on", "on now", "saved on")
            for live in (['429 x'], ['429:600 x'], ['503 x'] * 3, ['503:600 x'] * 3, ['exit 7'] * 3):
                for ans, want in ((early, EARLY), (none, (0, "none"))):
                    with self.subTest(state=name, live=live[0], answer=want[1]):
                        setup(state)
                        got = self.check(path, [ans], live=live)
                        self.assertEqual(got, (0, "none") if off else want)
                        self.assertEqual(len(self.urls), 0 if off else 1)
                        self.assertFalse((self.dir / "busy").exists())   # a failed live read writes nothing
            for ans, want in ((['429 x'], 2), (['429:600 x'], 2), (['503 x'] * 3, 1 if on else 2),
                              (['exit 7'] * 3, 1 if on else 2), (['exit 6'] * 3, 1 if on else 2), (['exit 28'] * 3, 1 if on else 2),
                              (['200 <html>'], 1 if on else 2), (['403 <html>'], 1 if on else 2), (['401 x'], 1 if on else 2),
                              (['404 x'], 1 if on else 2)):
                with self.subTest(state=name, answer=ans[0]):
                    setup(state)
                    rc, out = self.check(path, ans, live=['503 x'] * 3)
                    self.assertEqual((rc, out), (0, "none") if off else (want, ""))
            with self.subTest(state=name, busy=True):
                setup(state, busy=True)
                self.assertEqual(self.check(path, [early], live=[LIVE]), (0, "none") if off else (2, ""))
                self.assertEqual((self.urls, self.live_urls), ([], []))   # nothing asked while busy

    def test_kept_only_when_live(self):
        # a live site's answer is kept (no second request); a site not live, one that does not say, or a 404: not kept
        self.assertEqual(self.check("proofs/a.lean", [NONE]), (0, "none"))
        self.assertEqual(self.check("proofs/a.lean", []), (0, "none"))
        self.assertEqual(self.urls, [])
        for i, ans in enumerate(('200 {"enabled": true, "live": false, "earliest": {}}', '200 {"enabled": true, "earliest": {}}',
                                 '200 {"enabled": false, "live": false, "earliest": {}}')):
            with self.subTest(ans=ans):
                p = f"proofs/n{i}.lean"
                self.assertEqual(self.check(p, [ans]), (0, "none"))
                self.assertEqual(len(self.urls), 1)
                self.assertEqual(self.check(p, [ans]), (0, "none"))
                self.assertEqual(len(self.urls), 1)          # asked again


class ParseTest(unittest.TestCase):
    """site_receipt_parse alone: the one place that knows the answer's format."""
    def parse(self, body, created=CREATED, path="proofs/a.lean"):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            f.write(body)
        self.addCleanup(os.unlink, f.name)
        r = subprocess.run(["bash", "-c", 'source "$1"; site_receipt_parse "$2" "$3" "$4"', "_",
                            REPO / "tools/site_receipt.sh", f.name, path, created], text=True, capture_output=True)
        return r.returncode, r.stdout.strip()

    def r(self, at, seq=5):
        return json.dumps({"enabled": True, "earliest": {"proofs/a.lean": {"seq": seq, "handle": "b", "receivedAt": at}}})

    def test_cases(self):
        self.assertEqual(self.parse(self.r("2026-12-01T19:59:59.999Z")), (0, "earlier 5 2026-12-01T19:59:59.999Z"))
        self.assertEqual(self.parse(self.r("2026-12-01T20:00:00Z")), (0, "later 5 2026-12-01T20:00:00Z"))
        self.assertEqual(self.parse(self.r("2026-12-01T20:00:00.000001Z")), (0, "later 5 2026-12-01T20:00:00.000001Z"))
        self.assertEqual(self.parse('{"enabled": false, "earliest": {}}'), (0, "none"))
        self.assertEqual(self.parse('{"enabled": false}'), (0, "none"))
        self.assertEqual(self.parse('{"enabled": true, "earliest": {}}'), (0, "none"))
        for bad in ("", "[]", '{"enabled": "yes"}', '{"enabled": true, "earliest": []}', self.r("2026-12-01 19:00:00"),
                    self.r("2026-12-01T19:00:00"), self.r("2026-12-01T19:00:00Z", seq=0), self.r("2026-12-01T19:00:00Z", seq=True),
                    '{"enabled": true, "earliest": {"proofs/a.lean": 5}}'):
            self.assertEqual(self.parse(bad)[0], 3, bad)
        self.assertEqual(self.parse(self.r("2026-12-01T19:00:00Z"), created="2026-12-01")[0], 3)


class SwitchTest(unittest.TestCase):
    def on(self, text):
        with tempfile.NamedTemporaryFile("w", delete=False) as f:
            f.write(text)
        self.addCleanup(os.unlink, f.name)
        return subprocess.run(["bash", "-c", 'source "$1"; site_yield_on "$2"', "_", REPO / "tools/site_receipt.sh", f.name]).returncode == 0

    def test_values(self):
        self.assertTrue(self.on("on\n"))
        self.assertTrue(self.on("on"))                  # no final newline
        self.assertTrue(self.on("on 9999999999\n"))
        for text in ("off\n", "", "\n", "On\n", "on 1000000000\n", "on 12\n", "on 9999999999 x\n", "use\n"):
            self.assertFalse(self.on(text), text)
        self.assertFalse(subprocess.run(["bash", "-c", 'source "$1"; site_yield_on /nonexistent', "_",
                                         REPO / "tools/site_receipt.sh"]).returncode == 0)


if __name__ == "__main__":
    unittest.main()
