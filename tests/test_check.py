#!/usr/bin/env python3
"""Exercise tools/check.sh with real lint and deterministic compiler output."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
ACCEPTED = "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
STATEMENT_ACCEPTED = "the statement compiles; it now needs a human review of the translation"
NO_AXIOMS = "'OMA.solution' does not depend on any axioms\n"
ALLOWED_AXIOMS = "'OMA.solution' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
LONG_WARNINGS = "Fixture.lean:1:1: warning: λ from fake Lean\n" * 5120
# check.sh prints a random marker right before the axiom report and reads only what follows it. The fake Lean prints
# that marker where a log says @NONCE@, or as its first line.
NONCE = "@NONCE@"

# The fake Lean answers `lean --json` like the real one: one JSON message per line on stdout. A log line
# `<file>:<line>:<col>: warning|error: <text>` is that diagnostic; any other line is an information message (a line
# starting with a space continues the previous one), placed on the marker's line for the marker, on the last line of
# the file after it, and on line 1 before it. A diagnostic of file @SUB@ is one of the compiled file. Lines starting with @RAW@ go to stdout as they are, @ERR@ to stderr.
FAKE_LEAN_JSON = r"""
import json, re, sys
src, log = sys.argv[1], open(sys.argv[2], encoding="utf-8").read()
nonce = re.findall(r"OMA_AUDIT_[0-9a-f]*", open(src, encoding="utf-8").read())[-1]
last = open(src, encoding="utf-8").read().count("\n")
if "@NONCE@" not in log:
    log = nonce + "\n" + log
log = log.replace("@NONCE@", nonce)
seen, msgs, err = False, [], []
# the statement guard (tools/oma_guard.lean) says ok on its own line, unless the log says @NOGUARD@
lines = open(src, encoding="utf-8").read().split("\n")
guard = [i + 1 for i, l in enumerate(lines) if l.startswith("#oma_guard ")]
if guard and "@NOGUARD@" not in log:
    msgs.append({"caption": "", "data": "OMA guard: ok", "fileName": src, "pos": {"line": guard[-1], "column": 0},
                 "severity": "information"})
log = log.replace("@NOGUARD@\n", "")
for line in log.split("\n")[:-1] if log.endswith("\n") else log.split("\n"):
    if line.startswith("@RAW@"):
        msgs.append(line[5:]); continue
    if line.startswith("@ERR@"):
        err.append(line[5:]); continue
    if line.startswith(" ") and msgs and isinstance(msgs[-1], dict):
        msgs[-1]["data"] += "\n" + line; continue
    d = re.fullmatch(r"(\S+?):(\d+):(\d+): (warning|error): (.*)", line)
    if d:
        file, row, col, sev, text = d.group(1), int(d.group(2)), int(d.group(3)), d.group(4), d.group(5)
        file = src if file == "@SUB@" else file
    else:
        file, col, sev, text = src, 0, "information", line
        row = last - 1 if line == nonce else last if seen else 1
        seen = seen or line == nonce
    msgs.append({"caption": "", "data": text, "fileName": file, "pos": {"line": row, "column": col},
                 "severity": sev})
for m in msgs:
    print(m if isinstance(m, str) else json.dumps(m, ensure_ascii=False))
for line in err:
    print(line, file=sys.stderr)
"""

FAKE_LAKE = """#!/usr/bin/env bash
if [[ $1 == build ]]; then exit 0; fi
src="${@: -1}"
[[ $1 == env && $2 == lean && $3 == --json && -s $src ]] || exit 97
printf '%s\\n' "${*:4:$#-4}" > "$OMA_TEST_COMPILED.flags"
if [[ -n "$OMA_TEST_AUDIT_LINE" ]]; then
  [[ $(tail -n 1 "$src") == "$OMA_TEST_AUDIT_LINE" ]] || exit 98
fi
: > "$OMA_TEST_COMPILED"
cp "$src" "$OMA_TEST_COMPILED.src"
"$OMA_TEST_PYTHON" -I "$OMA_TEST_FAKE_LEAN" "$src" "$OMA_TEST_LOG"
exit "$OMA_TEST_COMPILER_EXIT"
"""

PYTHON_LAUNCHER = """#!/usr/bin/env bash
if [[ $1 == -I ]] && { [[ $2 == - ]] || [[ $2 == -c && $3 == *"does not depend on any axioms"* ]]; }; then
  case "$OMA_TEST_AUDIT_RESULT" in
    failed) printf '%s\\n' OK; exit 7 ;;
    empty) exit 0 ;;
    unrecognized) printf '%s\\n' 'unexpected audit result'; exit 0 ;;
  esac
fi
exec "$OMA_TEST_PYTHON" "$@"
"""

GREP_LAUNCHER = """#!/usr/bin/env bash
if [[ "$OMA_TEST_SCAN_FAILS" == 1 && "$*" == *": error"* ]]; then
  cat > /dev/null
  exit 2
fi
exec "$OMA_TEST_GREP" "$@"
"""


class CheckTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory()
        cls.addClassCleanup(scratch.cleanup)
        temp = Path(scratch.name)
        cls.root, cls.fc, cls.bin = (temp / name for name in ("repo", "fc", "bin"))
        for directory in ("data", "tools", "proofs", "statements"):
            (cls.root / directory).mkdir(parents=True)
        cls.bin.mkdir()
        subprocess.run(["git", "init", "-q", "--template=", cls.fc], check=True)
        git_fc = ["git", "-C", cls.fc]
        subprocess.run(
            git_fc + [
                "-c", "user.name=Checker Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "--allow-empty", "--no-gpg-sign", "-qm", "checker fixture",
            ],
            check=True,
        )
        pin = subprocess.check_output(git_fc + ["rev-parse", "HEAD"], text=True).strip()
        (cls.fc / "lakefile.toml").touch()

        for path in ("tools/check.sh", "tools/lint.py", "tools/oma_audit.lean", "tools/oma_guard.lean",
                     "data/extra.json", "data/placeholders.json"):
            shutil.copy2(ROOT / path, cls.root / path)
        catalog = json.loads((ROOT / "data/catalog.json").read_text(encoding="utf-8"))
        catalog["meta"]["upstreamCommit"] = pin
        (cls.root / "data/catalog.json").write_text(json.dumps(catalog), encoding="utf-8")
        problems = {p["id"]: p for p in catalog["problems"]}
        proof = problems["Erdos3.erdos_3.variants.gowers"]
        cls.proof = f"proofs/{proof['id']}.lean"
        (cls.root / cls.proof).write_text(
            f"import {proof['module']}\n\n"
            f"theorem OMA.solution : type_of% @{proof['decl']} := by\n  exact?\n",
            encoding="utf-8",
        )
        value = problems["BusyBeaver.BB_6"]
        cls.value = f"proofs/{value['id']}.lean"
        cls.placeholder = "BusyBeaver.BB_6.answer"
        (cls.root / cls.value).write_text(
            f"import {value['module']}\n\ndef OMA.answer : ℕ := 0\n\n"
            f"theorem OMA.solution : {cls.placeholder} = OMA.answer → type_of% @{value['decl']} := by\n  exact?\n",
            encoding="utf-8",
        )
        statement = json.loads((cls.root / "data/extra.json").read_text(encoding="utf-8"))["problems"][0]["id"]
        namespace = "OMA.S_" + "".join(c if c.isalnum() else "_" for c in statement)
        cls.statement = f"statements/{statement}.lean"
        (cls.root / cls.statement).write_text(
            f"import Mathlib\n\nnamespace {namespace}\n\n"
            f"theorem main : ∀ n : ℕ, n + 0 = n := by\n  sorry\n\nend {namespace}\n",
            encoding="utf-8",
        )
        for command, body in (("lake", FAKE_LAKE), ("python3", PYTHON_LAUNCHER), ("grep", GREP_LAUNCHER)):
            (cls.bin / command).write_text(body, encoding="utf-8")
            (cls.bin / command).chmod(0o755)
        (cls.bin / "fake_lean.py").write_text(FAKE_LEAN_JSON, encoding="utf-8")

    def check(
        self, log, status, verdict, reason, *,
        submission=None, audit_line="", compiler_exit=0, audit_result="", scan_fails=False, stdout=False,
        fc=None, template=None, shared_sources=False, shown_log=None, extra_env=None,
    ):
        submission = submission or self.proof
        with tempfile.TemporaryDirectory(dir=self.root) as tmp:
            work = Path(tmp)
            log_file = work / "compiler.log"
            log_file.write_text(log, encoding="utf-8")
            compiled = work / "compiled"
            verdict_file = work / "verdict.json"
            env = dict(
                os.environ,
                PATH=str(self.bin) + os.pathsep + os.environ["PATH"],
                LC_ALL="C.UTF-8",
                OMA_FC=str(fc or self.fc),
                OMA_TEST_COMPILED=str(compiled),
                OMA_TEST_LOG=str(log_file),
                OMA_TEST_COMPILER_EXIT=str(compiler_exit),
                OMA_TEST_AUDIT_LINE=audit_line,
                OMA_TEST_AUDIT_RESULT=audit_result,
                OMA_TEST_SCAN_FAILS=str(int(scan_fails)),
                OMA_TEST_PYTHON=sys.executable,
                OMA_TEST_GREP=shutil.which("grep"),
                OMA_TEST_FAKE_LEAN=str(self.bin / "fake_lean.py"),
            )
            if template is not None:
                env["OMA_FC_TEMPLATE"] = str(template)
            if shared_sources:
                env["OMA_FC_SHARED_SOURCES"] = "1"
            env.update(extra_env or {})
            command = ["bash", "tools/check.sh", submission]
            if not stdout:
                command.append(str(verdict_file.relative_to(self.root)))
            result = subprocess.run(
                command, cwd=self.root, env=env, capture_output=True, text=True, encoding="utf-8", timeout=20,
            )
            output = result.stdout if stdout else verdict_file.read_text(encoding="utf-8")
            data = json.loads(output)
            context = f"{data['verdict']} ({data['reason']!r}), stderr: {result.stderr!r}"
            self.assertTrue(data["ok"], context)
            self.assertTrue(compiled.is_file(), context)
            self.assertEqual(data["file"], submission)
            self.assertEqual(data["errors"], [])
            self.assertEqual(result.returncode, status, context)
            self.assertEqual(data["verdict"], verdict, context)
            self.assertEqual(data["reason"], reason)
            expected = log if shown_log is None else shown_log
            nonce = re.findall(r"OMA_AUDIT_[0-9a-f]+", (work / "compiled.src").read_text(encoding="utf-8"))[-1]
            if NONCE not in log:
                expected = NONCE + "\n" + expected
            # the fake Lean's statement guard message comes first (see FAKE_LEAN_JSON)
            if "#oma_guard " in (work / "compiled.src").read_text(encoding="utf-8"):
                expected = expected.replace("@NOGUARD@\n", "") if "@NOGUARD@" in log else "OMA guard: ok\n" + expected
            shown = re.sub(r"OMASubmission_[0-9]+\.lean", "@SUB@", data["log"])
            self.assertEqual(shown, expected.replace(NONCE, nonce).rstrip("\n")[-6000:])
            if not stdout:
                self.assertEqual(result.stdout, "")
            data["_flags"] = (work / "compiled.flags").read_text(encoding="utf-8").strip()
            data["_src"] = (work / "compiled.src").read_text(encoding="utf-8")
            return data

    def test_lint_failure_skips_batch_project_setup(self):
        with tempfile.TemporaryDirectory() as tmp:
            scratch = Path(tmp)
            output = scratch / "verdict.json"
            submission = self.root / "proofs" / "Unknown.proof.lean"
            submission.write_text("import Mathlib\n", encoding="utf-8")
            self.addCleanup(submission.unlink)
            result = subprocess.run(
                ["bash", "tools/check.sh", str(submission.relative_to(self.root)), str(output)],
                cwd=self.root, env=dict(os.environ, OMA_FC=str(scratch / "private"),
                                        OMA_FC_TEMPLATE=str(scratch / "missing-template")),
                capture_output=True, text=True, timeout=20,
            )
            data = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(data["verdict"], "rejected")
            self.assertTrue(data["reason"].startswith("lint:"), data)
            self.assertFalse((scratch / "private").exists())

    def test_batch_project_copies_trusted_build_and_writes_privately(self):
        for shared in (False, True) if sys.platform == "linux" else (False,):
            with self.subTest(shared=shared), tempfile.TemporaryDirectory() as tmp:
                scratch = Path(tmp)
                template, private = scratch / "template", scratch / "private"
                shutil.copytree(self.fc, template)
                (template / "lakefile.toml").write_text("[package]\n", encoding="utf-8")
                (template / "FormalConjectures").mkdir()
                (template / ".lake" / "build").mkdir(parents=True)
                (template / ".lake" / "build" / "marker").write_bytes(b"pinned build")
                (private / ".lake" / "packages").mkdir(parents=True)
                if shared:
                    # Stand-ins for the bind mounts made by Bubblewrap.
                    for name in (".git", "FormalConjectures"):
                        (private / name).symlink_to(template / name)
                self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, fc=private, template=template, shared_sources=shared)
                self.assertEqual((private / ".lake" / "build" / "marker").read_bytes(), b"pinned build")
                self.assertEqual((private / "FormalConjectures").is_symlink(), shared)
                self.assertIn("OMAStatements", (private / "lakefile.toml").read_text(encoding="utf-8"))
                self.assertEqual((template / "lakefile.toml").read_text(encoding="utf-8"), "[package]\n")

    def test_long_clean_log(self):
        self.check(LONG_WARNINGS + NONCE + "\n" + ALLOWED_AXIOMS, 0, "accepted", ACCEPTED)

    def test_value_question_report_before_tail(self):
        data = self.check(
            ALLOWED_AXIOMS + LONG_WARNINGS, 0, "accepted", ACCEPTED, submission=self.value,
            audit_line=f"#oma_axioms _root_.OMA.solution skipping _root_.{self.placeholder}",
        )
        self.assertEqual(data["skipAxiomsOf"], [self.placeholder])

    def test_value_audit_is_elaborated_before_the_submission(self):
        # tools/oma_audit.lean goes between the imports and the first declaration; only its command is at the end.
        # (with tools/oma_guard.lean, its `import Lean` dropped, right before it: both are trusted)
        guard = (ROOT / "tools/oma_guard.lean").read_text(encoding="utf-8").removeprefix("import Lean\n")
        audit = guard + (ROOT / "tools/oma_audit.lean").read_text(encoding="utf-8")
        original = (self.root / self.value).read_text(encoding="utf-8")
        head, body = original.split("\n", 1)
        variants = {
            "plain": original,
            "comments around the import": f"/- a header /- nested -/ comment -/\n{head} -- trailing\n-- line\n{body}",
            "doc comment after the import": f"{head}\n/-- the answer -/\n{body.lstrip()}",
        }
        try:
            for name, text in variants.items():
                with self.subTest(name=name):
                    (self.root / self.value).write_text(text, encoding="utf-8")
                    src = self.check(
                        ALLOWED_AXIOMS, 0, "accepted", ACCEPTED, submission=self.value,
                        audit_line=f"#oma_axioms _root_.OMA.solution skipping _root_.{self.placeholder}",
                    )["_src"]
                    at = src.index(audit)
                    before, after = src[:at], src[at + len(audit):]
                    self.assertEqual(before.rstrip("\n"), text[: text.index(head) + len(head)])
                    self.assertTrue(after.lstrip("\n").startswith(text[text.index(head) + len(head):].lstrip("\n")))
                    self.assertNotIn("def OMA.answer", before)
                    last = [line for line in after.splitlines() if line.strip()][-3:]
                    self.assertEqual(last[0], f'#oma_guard value OMA.solution @BusyBeaver.BB_6 {self.placeholder}')
                    self.assertRegex(last[1], r'^#print "OMA_AUDIT_[0-9a-f]{32}"$')
                    self.assertEqual(last[2], f"#oma_axioms _root_.OMA.solution skipping _root_.{self.placeholder}")
        finally:
            (self.root / self.value).write_text(original, encoding="utf-8")

    def test_log_shows_submitted_line_numbers(self):
        # The audit inserted after the imports of a value proof does not move the line numbers shown in the log.
        guard = (ROOT / "tools/oma_guard.lean").read_text(encoding="utf-8").removeprefix("import Lean\n")
        added = (guard + (ROOT / "tools/oma_audit.lean").read_text(encoding="utf-8")).count("\n") + 2
        line = 3  # the line of OMA.answer in the fixture, below the import on line 1
        diagnostic = "@SUB@:%d:4: error: boom\n"
        data = self.check(diagnostic % (line + added), 1, "rejected", "compiler reported errors", submission=self.value,
                          shown_log=diagnostic % line)
        self.assertEqual(data["_src"].splitlines()[line + added - 1], "def OMA.answer : ℕ := 0")
        # without an inserted audit, positions are shown as Lean reports them
        self.check(diagnostic % line, 1, "rejected", "compiler reported errors")

    def test_forbidden_axiom(self):
        self.check(
            LONG_WARNINGS + NONCE + "\n'OMA.solution' depends on axioms: [Classical.choice, sorryAx]\n",
            1, "rejected", "uses forbidden axioms: sorryAx",
        )

    def test_missing_report(self):
        self.check(
            "'OMAxsolution' does not depend on any axioms\n", 1, "rejected", "no axiom report for OMA.solution",
        )

    def test_early_compiler_error(self):
        diagnostic = "Fixture.lean:2:3: error: an error even though Lean exited zero\n"
        for submission, report in ((self.proof, ALLOWED_AXIOMS), (self.statement, "")):
            with self.subTest(submission=submission):
                self.check(
                    diagnostic + LONG_WARNINGS + report, 1, "rejected", "compiler reported errors",
                    submission=submission,
                )

    def test_audit_process_failure(self):
        for output, reason in (
            ("failed", "axiom audit failed"),
            ("empty", "axiom audit returned an unexpected result"),
            ("unrecognized", "axiom audit returned an unexpected result"),
        ):
            with self.subTest(output=output):
                self.check(NO_AXIOMS, 2, "fault", reason, audit_result=output)

    def test_diagnostic_scan_failure(self):
        self.check(NO_AXIOMS, 2, "fault", "compiler diagnostic scan failed", scan_fails=True)

    def test_no_axioms(self):
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, audit_line="#print axioms _root_.OMA.solution")

    def test_report_on_another_declaration(self):
        # Only a whole line starting with the exact name is the report on OMA.solution.
        for line in ("'b'OMA.solution' does not depend on any axioms\n",
                     "'b'OMA.solution' depends on axioms: [propext]\n",
                     "info: 'OMA.solution' does not depend on any axioms\n",
                     "'OMA.solution' does not depend on any axioms, really\n"):
            with self.subTest(line=line):
                self.check(line, 1, "rejected", "no axiom report for OMA.solution")
        # Two report-shaped lines after the marker: no report is trusted.
        self.check("'b'OMA.solution' does not depend on any axioms\n'OMA.solution' depends on axioms: [sorryAx]\n",
                   1, "rejected", "no axiom report for OMA.solution")

    def test_report_is_the_message_of_the_audit_command(self):
        # Only Lean's own message from the last line of the file is the report, and it must be the only report-shaped
        # line after the marker.
        def msg(line, text):
            return json.dumps({"caption": "", "data": text, "fileName": "@SUB@", "pos": {"line": line, "column": 0},
                               "severity": "information"})
        report = NO_AXIOMS.rstrip("\n")
        cases = {
            # printed on stderr by code running during the compilation
            "stderr only": ("@ERR@" + report + "\n", "no axiom report for OMA.solution"),
            "stderr and a real report": ("@ERR@" + report + "\n'OMA.solution' depends on axioms: [sorryAx]\n",
                                         "uses forbidden axioms: sorryAx"),
            # written straight to stdout, next to the real report
            "raw line before the report": ("@RAW@" + report + "\n" + "'OMA.solution' depends on axioms: [sorryAx]\n",
                                           "no axiom report for OMA.solution"),
            "raw line after the report": ("'OMA.solution' depends on axioms: [sorryAx]\n@RAW@" + report + "\n",
                                          "no axiom report for OMA.solution"),
            "message on another line": ("@RAW@" + msg(3, report) + "\n", "no axiom report for OMA.solution", report),
            "report-shaped message in between": ("'OMA.solution' depends on axioms: [sorryAx]\n" + report + "\n",
                                                 "no axiom report for OMA.solution"),
            # a linter can still report on the last commands
            "warning in between": ("x.lean:9:0: warning: no module docstring\n" + report + "\n", ACCEPTED),
            "garbage in between": ("@RAW@garbage\n" + report + "\n", ACCEPTED),
        }
        for name, (log, reason, *shown) in cases.items():
            with self.subTest(name=name):
                lines = log.rstrip("\n").split("\n")
                shown = shown[0] if shown else "\n".join(
                    [line.removeprefix("@RAW@") for line in lines if not line.startswith("@ERR@")] +
                    [line[5:] for line in lines if line.startswith("@ERR@")]).strip("\n")
                verdict, status = ("accepted", 0) if reason == ACCEPTED else ("rejected", 1)
                self.check(log.replace("@SUB@", "x"), status, verdict, reason, shown_log=shown.replace("@SUB@", "x"))
        # stderr output is shown after the messages
        self.check("@ERR@note\n" + NO_AXIOMS, 0, "accepted", ACCEPTED, shown_log=NO_AXIOMS + "note\n")

    def test_report_before_marker_is_ignored(self):
        self.check(NO_AXIOMS + NONCE + "\n", 1, "rejected", "no axiom report for OMA.solution")

    @unittest.skipUnless(sys.platform == "linux", "verify stdout redirection on the Linux runner")
    def test_stdout_verdict(self):
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, stdout=True)

    def test_statement(self):
        data = self.check("warning: declaration uses sorry\n", 0, "accepted", STATEMENT_ACCEPTED, submission=self.statement)
        # built later as a library with formal-conjectures' leanOptions: compiled here with the same (#126030)
        self.assertEqual(data["_flags"], "-DautoImplicit=false -DrelaxedAutoImplicit=false")

    def test_merged_libraries_keep_submission_options(self):
        # merged files were checked with autoImplicit on: their library build must not be stricter (#44017)
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        lakefile = (self.fc / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\n'
                      'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n', lakefile)
        # a checkout prepared by the previous check.sh (library without options) is upgraded, once
        (self.fc / "lakefile.toml").write_text('[package]\n\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\n',
                                               encoding="utf-8")
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        lakefile = (self.fc / "lakefile.toml").read_text(encoding="utf-8")
        self.assertEqual(lakefile.count("leanOptions"), 1, lakefile)
        self.assertIn('globs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n', lakefile)

    def test_merged_files_are_linted_on_a_contributors_machine(self):
        # tools/oma.sh sets OMA_LINT_MERGED=1: the merged statements and reductions a submission imports are linted
        # (tools/lint.py --merged) before anything compiles; CI (no variable) compiles them as before.
        statement_id = Path(self.statement).stem
        module = "OMAStatements.S_" + re.sub(r"[^A-Za-z0-9]", "_", statement_id)
        namespace = "OMA.S_" + "".join(c if c.isalnum() else "_" for c in statement_id)
        proof = f"proofs/{statement_id}.lean"
        (self.root / proof).write_text(f"import {module}\n\ntheorem OMA.solution : type_of% @{namespace}.main := by\n  exact?\n",
                                       encoding="utf-8")
        self.addCleanup((self.root / proof).unlink)
        clean = (self.root / self.statement).read_text(encoding="utf-8")
        self.addCleanup((self.root / self.statement).write_text, clean, encoding="utf-8")
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, submission=proof, extra_env={"OMA_LINT_MERGED": "1"})
        staged = self.fc / module.replace(".", "/")
        (self.root / self.statement).write_text(clean.replace("theorem main", "#eval 1\n\ntheorem main"), encoding="utf-8")
        with tempfile.TemporaryDirectory(dir=self.root) as tmp:
            work = Path(tmp)
            env = dict(os.environ, PATH=str(self.bin) + os.pathsep + os.environ["PATH"], OMA_FC=str(self.fc),
                       OMA_TEST_COMPILED=str(work / "compiled"), OMA_TEST_PYTHON=sys.executable,
                       OMA_TEST_GREP=shutil.which("grep"), OMA_LINT_MERGED="1")
            result = subprocess.run(["bash", "tools/check.sh", proof, str(work / "verdict.json")], cwd=self.root, env=env,
                                    capture_output=True, text=True, timeout=20)
            data = json.loads((work / "verdict.json").read_text(encoding="utf-8"))
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(data["verdict"], "fault", data)
            self.assertEqual(data["reason"], f"lint refused merged files that {module} imports, so nothing was compiled: "
                                             f"{module.replace('.', '/')}.lean: forbidden: '#eval'")
            self.assertFalse((work / "compiled").exists())
        self.assertIn("#eval", Path(str(staged) + ".lean").read_text(encoding="utf-8"))
        # CI: unchanged, the merged file is compiled as it is (in its sandbox)
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, submission=proof)

    def test_statement_guard(self):
        # tools/oma_guard.lean right after the imports; its command on the line before the marker, and its "ok" must be
        # the message of that line (the fake Lean says it unless the log has @NOGUARD@)
        guard = (ROOT / "tools/oma_guard.lean").read_text(encoding="utf-8").removeprefix("import Lean\n")
        src = self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)["_src"]
        head = (self.root / self.proof).read_text(encoding="utf-8").split("\n", 1)[0]
        self.assertTrue(src.startswith(head + "\n" + guard), src[:200])
        self.assertNotIn("import Lean", src)
        last = [line for line in src.splitlines() if line.strip()][-3]
        self.assertRegex(last, r'^#oma_guard proof OMA\.solution @\S+$')
        self.assertNotIn("example :", src)
        self.check("@NOGUARD@\n" + NO_AXIOMS, 1, "rejected",
                   "the statement guard did not confirm OMA.solution: it must prove the catalogued statement")
        # "OMA guard: ok" on another line (the file running the command itself) does not count: before the marker (line 1)
        # or after it (the audit's line)
        self.check("@NOGUARD@\nOMA guard: ok\n@NONCE@\n" + NO_AXIOMS, 1, "rejected",
                   "the statement guard did not confirm OMA.solution: it must prove the catalogued statement")
        self.check("@NOGUARD@\nOMA guard: ok\n" + NO_AXIOMS, 1, "rejected",
                   "the statement guard did not confirm OMA.solution: it must prove the catalogued statement")
        # a name lint prints with characters Lean reads as syntax (a comment) is a fault, never a guard line
        prog = re.search(r"GUARD=\"\$\(python3 -I -c '(.*?)' \"\$LINT\" 2>&1\)\"", (ROOT / "tools/check.sh").read_text(encoding="utf-8"), re.S).group(1)
        for bad in ("type_of% @X.y--z", "type_of% @X./-y", "type_of% @X.y z", "type_of% @X.1", "type_of% @X.«y\nz»"):
            r = subprocess.run([sys.executable, "-I", "-c", prog, json.dumps({"target": bad, "theorem": "OMA.solution", "type": "proof"})],
                               capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0, bad)
        for good in ("type_of% @X.y₃", "type_of% @X.fixed_ε", "type_of% @X.«a b»", "type_of% @Arxiv.«2406.10319».y\x27", "type_of% @X.HasGδ.z"):
            r = subprocess.run([sys.executable, "-I", "-c", prog, json.dumps({"target": good, "theorem": "OMA.solution", "type": "proof"})],
                               capture_output=True, text=True)
            self.assertEqual(r.stdout.strip(), "#oma_guard proof OMA.solution @" + good[len("type_of% @"):], good)
        # the guard's own error is the file's: a rejection
        self.check("@NOGUARD@\n@SUB@:1:0: error: OMA guard: OMA.solution does not have the catalogued statement's type\n"
                   + NO_AXIOMS, 1, "rejected", "compiler reported errors")
        # every form of the spec (reduction, value, disproof, proof, step target): the GUARD program, run alone
        text = (ROOT / "tools/check.sh").read_text(encoding="utf-8")
        program = re.search(r"GUARD=\"\$\(python3 -I -c '(.*?)' \"\$LINT\" 2>&1\)\"", text, re.S).group(1)
        cases = {
            "reduction": ({"type": "reduction", "target": "type_of% @X.y", "theorem": "OMA.R_x.main",
                           "hypotheses": ["a", "b"]}, '#oma_guard reduction OMA.R_x.main @X.y OMA.R_x.H1 OMA.R_x.H2'),
            "reduction without hypotheses": ({"type": "reduction", "target": "type_of% @X.y", "theorem": "OMA.R_x.main"},
                                             '#oma_guard reduction OMA.R_x.main @X.y'),
            "step target": ({"type": "reduction", "target": "OMA.R_z.H1", "theorem": "OMA.R_x.main"},
                            '#oma_guard reduction OMA.R_x.main OMA.R_z.H1'),
            "value": ({"type": "proof", "target": "type_of% @X.y", "theorem": "OMA.solution", "skipAxiomsOf": ["X.a"]},
                      '#oma_guard value OMA.solution @X.y X.a'),
            "disproof": ({"type": "proof", "target": "type_of% @X.y", "theorem": "OMA.disproof"},
                         '#oma_guard disproof OMA.disproof @X.y'),
            "proof": ({"type": "proof", "target": "type_of% @_root_.X.y", "theorem": "_root_.OMA.solution"},
                      '#oma_guard proof OMA.solution @X.y'),
            "statement": ({"type": "statement", "target": "type_of% @X.y", "theorem": "OMA.S_x.main"}, ""),
        }
        for name, (lint, want) in cases.items():
            with self.subTest(name=name):
                out = subprocess.run([sys.executable, "-I", "-c", program, json.dumps(lint)], capture_output=True,
                                     text=True, encoding="utf-8", check=True).stdout.strip()
                self.assertEqual(out, want)
        bad = subprocess.run([sys.executable, "-I", "-c", program, json.dumps(
            {"type": "proof", "target": "type_of% @X.y z", "theorem": "OMA.solution"})], capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0)

    def test_proof_keeps_default_options(self):
        self.assertEqual(self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)["_flags"], "")

    def test_infrastructure_exit_1_is_a_fault(self):
        # Lean's exit 1 caused by the checker, not the file: a fault (tried again), never "does not compile"
        cases = {
            "out of memory": ("@ERR@INTERNAL PANIC: out of memory\n", "INTERNAL PANIC: out of memory",
                              "checker infrastructure: Lean ran out of memory (Lean exit 1)"),
            # (Lean 4.33's own wording, the path quoted: a module whose source is in its package, not built)
            "missing olean": ("@SUB@:1:0: error: object file '@PKG@/.lake/build/lib/lean/Mathlib/Foo.olean' of module Mathlib.Foo does not exist\n",
                              "@SUB@:1:0: error: object file '@PKG@/.lake/build/lib/lean/Mathlib/Foo.olean' of module Mathlib.Foo does not exist",
                              "checker infrastructure: an imported module's compiled file (.olean) is missing or unreadable (Lean exit 1)"),
            "unreadable olean": ("@SUB@:1:0: error: failed to read file '/x/Mathlib/Foo.olean', invalid header\n",
                                 "@SUB@:1:0: error: failed to read file '/x/Mathlib/Foo.olean', invalid header",
                                 "checker infrastructure: an imported module's compiled file (.olean) is missing or unreadable (Lean exit 1)"),
        }
        pkg = Path(tempfile.mkdtemp(dir=self.root))
        (pkg / "Mathlib").mkdir()
        (pkg / "Mathlib" / "Foo.lean").write_text("-- a module of the package\n", encoding="utf-8")
        for name, (log, shown, reason) in cases.items():
            with self.subTest(name):
                self.check(log.replace("@PKG@", str(pkg)), 2, "fault", reason, compiler_exit=1, shown_log=shown.replace("@PKG@", str(pkg)) + "\n")
        # the same words from the file itself (an identifier, a message of another file) are the file's own error
        for log in ("@SUB@:3:0: error: unknown identifier '«INTERNAL PANIC: out of memory»'\n",
                    "other.lean:1:0: error: object file '/x/Mathlib/Foo.olean' of module Mathlib.Foo does not exist\n"):
            with self.subTest(log):
                self.check(log, 1, "rejected", "does not compile", compiler_exit=1)
        # a module that does not exist (no source in its package either) is the file's own error, whatever imports it
        log = f"@SUB@:2:0: error: object file '{pkg}/.lake/build/lib/lean/Mathlib/NoSuchModule.olean' of module Mathlib.NoSuchModule does not exist\n"
        self.check(log, 1, "rejected", "does not compile", compiler_exit=1)
        # a relative path to a package-local module is read the same way (the workspace itself)
        (Path(self.fc) / "Rel").mkdir(exist_ok=True)
        (Path(self.fc) / "Rel" / "Foo.lean").write_text("-- a module of the workspace\n", encoding="utf-8")
        try:
            log = "@SUB@:1:0: error: object file '.lake/build/lib/lean/Rel/Foo.olean' of module Rel.Foo does not exist\n"
            self.check(log, 2, "fault", "checker infrastructure: an imported module's compiled file (.olean) is missing or unreadable (Lean exit 1)",
                       compiler_exit=1)
        finally:
            shutil.rmtree(Path(self.fc) / "Rel")
        # a whole library not built (an empty Mathlib cache): Lean's "unknown module prefix" for a root the checker
        # provides (Lean's own, or a source tree of a package) is ours; for a root nothing provides, the file's own error
        lib = Path(self.fc) / ".lake" / "packages" / "testpkg"
        (lib / "TestLib").mkdir(parents=True, exist_ok=True)
        try:
            for root in ("Init", "TestLib", "«TestLib»"):
                with self.subTest(root=root):
                    log = f"@SUB@:1:0: error: unknown module prefix '{root}'\n\nNo directory '{root}' or file '{root}.olean' in the search path entries:\n/x\n"
                    self.check(log, 2, "fault", "checker infrastructure: an imported module's compiled file (.olean) is missing or unreadable (Lean exit 1)",
                               compiler_exit=1, shown_log=log.replace("\n\nNo directory", "\n\nNo directory"))
            for log in ("@SUB@:1:0: error: unknown module prefix 'NoSuchLib'\n",
                        "other.lean:1:0: error: unknown module prefix 'Init'\n"):
                with self.subTest(log):
                    self.check(log, 1, "rejected", "does not compile", compiler_exit=1)
        finally:
            shutil.rmtree(Path(self.fc) / ".lake" / "packages" / "testpkg")

    def test_compiler_exit(self):
        for code, reason in ((1, "does not compile"), (124, "timeout: over 30 minutes"), (137, "does not compile (exit 137: killed)"), (2, "does not compile (exit 2)")):
            with self.subTest(code=code):
                self.check("compiler output\n", 1, "rejected", reason, compiler_exit=code)


if __name__ == "__main__":
    unittest.main()
