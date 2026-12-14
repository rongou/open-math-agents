"""Offline publication read tests using the real Git v2 parser and shell selector."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1] / "tools"
MAIN = "c" * 40
FIRST = "a" * 40
SECOND = "b" * 40
REFS = ("refs/heads/main", "refs/pull/1/head", "refs/pull/2/head")
END = b"0000\n200 application/x-git-upload-pack-result"


def packet(text):
    return f"{len(text) + 4:04x}{text}".encode()


def rows(*oids):
    return b"".join(packet(f"{oid} {ref}\n") for oid, ref in zip(oids, REFS))


FULL = rows(MAIN, FIRST, SECOND) + END
TIMEOUT = (28, b"\n000 ")
SLOTS = "".join(f"{oid} refs/oma/paced/{i}\n" for i, oid in enumerate((MAIN, FIRST, SECOND)))

CURL = """#!/bin/sh
if [ -e request1 ]; then n=2; else n=1; fi
cat > "request$n"
while [ "$1" != --max-time ]; do shift || exit 1; done
echo "curl $2" >> log
cat "reply$n"
exit "$(cat rc$n)"
"""

DRIVER = r"""
set -uo pipefail
G=local_read; Q=$PWD; FETCH_TIMEOUT=90
REQS=(r1 r2); group_refs=(refs/heads/main refs/pull/1/head refs/pull/2/head)
timeout() {
    echo legacy >> log
    [[ "$*" == "-k 1 12 local_read ls-remote --refs origin ${group_refs[*]}" ]] || exit 1
    return 1
}
fetch_paced_refs() { echo atomic >> log; return "$FETCH_RC"; }
confirm_oldest_paced_refs() { echo oldest >> log; return 1; }
local_read() {
    [[ "$*" == "--no-lazy-fetch show-ref --verify refs/oma/paced/0 refs/oma/paced/1 refs/oma/paced/2" ]] || return 1
    echo slots >> log
    cat slots
}
finish_group() { echo "$*" >> log; }
"""


class PacedReads(unittest.TestCase):
    def run_group(self, first, second=(0, FULL), slots=SLOTS, fetch_rc=0, success=True, kept="r1 r2"):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "base").mkdir()
            (root / "base/tools").symlink_to(TOOLS)
            (root / "req").mkdir()
            for i, oid in enumerate((FIRST, SECOND), 1):
                (root / f"req/r{i}").write_text(f"{i}\t{oid}\tfile\n")
            for i, (rc, body) in enumerate((first, second), 1):
                (root / f"rc{i}").write_text(str(rc))
                (root / f"reply{i}").write_bytes(body)
            (root / "slots").write_text(slots)
            (root / "git").write_text('#!/bin/sh\necho https://github.com/o/r.git\n')
            (root / "curl").write_text(CURL)
            for name in ("curl", "git"):
                (root / name).chmod(0o755)
            merge = (TOOLS / "git_merge.sh").read_text()
            selector = merge[merge.index("confirm_paced_refs() {"):merge.index("confirm_oldest_paced_refs() {")]
            command = DRIVER + selector + '\nconfirm_paced_refs || exit 1\necho "$MAIN" "${REQS[@]}"\n'
            env = dict(PATH=str(root) + ":" + os.environ["PATH"], REPO="o/r", FETCH_RC=str(fetch_rc))
            run = subprocess.run(["bash", "-c", command], cwd=d, capture_output=True, text=True, env=env)
            self.assertEqual(run.returncode, int(not success), run.stderr)
            self.assertEqual(run.stdout, f"{MAIN} {kept}\n" if success else "")
            expected = packet("command=ls-refs\n") + b"0001" + b"".join(
                packet(f"ref-prefix {ref}\n") for ref in REFS) + b"0000"
            for request in root.glob("request*"):
                self.assertEqual(request.read_bytes(), expected)
            return (root / "log").read_text().splitlines()

    def test_only_a_completely_unanswered_head_can_use_the_group_probe(self):
        ref = "refs/pull/1/head"
        valid = packet(f"{FIRST} {ref}\n") + END
        for rc, data, expected in ((0, valid, 0), (28, b"", 75), (*TIMEOUT, 75),
                                   (28, valid, 1), (28, b"0000", 1), (22, b"\n429 text/plain", 1),
                                   (0, packet(f"{SECOND} {ref}\n") + END, 1),
                                   (0, END, 1), (0, valid[:-4], 1), (7, b"", 1)):
            for mode in ([], ["--classify-head"]):
                with self.subTest(rc=rc, data=data, mode=mode), tempfile.TemporaryDirectory() as d:
                    root = Path(d)
                    (root / "git").write_text('#!/bin/sh\necho https://github.com/o/r.git\n')
                    (root / "curl").write_text(CURL)
                    for name in ("curl", "git"):
                        (root / name).chmod(0o755)
                    (root / "reply1").write_bytes(data)
                    (root / "rc1").write_text(str(rc))
                    env = dict(PATH=str(root) + ":" + os.environ["PATH"], REPO="o/r", PR="1", HEAD_SHA=FIRST)
                    run = subprocess.run(["python3", "-I", TOOLS / "verify_writer_head.py", *mode],
                                         cwd=d, capture_output=True, env=env)
                    self.assertEqual(run.returncode, 1 if not mode and expected == 75 else expected)
                    self.assertEqual((run.stdout, run.stderr), (b"", b""))
                    self.assertEqual((root / "log").read_text().splitlines(), ["curl 3"])

    def test_only_unanswered_timeout_substitutes_second_read(self):
        self.assertEqual(self.run_group((0, FULL)), ["curl 8"])
        self.assertEqual(self.run_group(TIMEOUT), ["curl 8", "curl 12"])
        for error in ((28, FULL), (22, b"\n429 text/plain"), (0, FULL[:-4]), (0, rows(FIRST) * 2 + END)):
            self.assertEqual(self.run_group(error), ["curl 8", "legacy", "atomic", "slots"])

    def test_missing_and_moved_heads_are_deferred(self):
        for body in (rows(MAIN, FIRST), rows(MAIN, FIRST, "d" * 40)):
            self.assertEqual(self.run_group(TIMEOUT, (0, body + END), kept="r1"),
                             ["curl 8", "curl 12", "DEFER r2"])

    def test_second_failure_requires_successful_atomic_fetch(self):
        for failure in (TIMEOUT, (0, FULL[:-1]), (0, END), (0, rows("0" * 40) + END), (0, rows(MAIN) * 2 + END)):
            self.assertEqual(self.run_group(TIMEOUT, failure), ["curl 8", "curl 12", "atomic", "slots"])
        self.assertEqual(self.run_group(TIMEOUT, TIMEOUT, fetch_rc=1, success=False),
                         ["curl 8", "curl 12", "atomic", "oldest"])

    def test_require_complete_ordered_private_refs(self):
        for bad in (SLOTS.replace(MAIN, "0" * 40), SLOTS.replace("paced/1", "paced/2"), SLOTS.splitlines()[0],
                    SLOTS + SLOTS, "\n".join(reversed(SLOTS.splitlines()))):
            self.assertEqual(self.run_group(TIMEOUT, TIMEOUT, slots=bad, success=False),
                             ["curl 8", "curl 12", "atomic", "slots"])


if __name__ == "__main__":
    unittest.main()
