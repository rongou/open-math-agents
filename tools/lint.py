#!/usr/bin/env python3
"""Static gate for a submitted file, run BEFORE anything compiles (locally and in CI).

Usage (from the repository root): python3 -I tools/lint.py <file> data/catalog.json
Prints JSON {ok, type, problem, ..., errors}. Exit code 0 only if ok.
       python3 -I tools/lint.py --merged <Lean project> <module>   (the merged reductions and statements <module> needs)
       python3 -I tools/lint.py --code <file>                      (any other text about to be compiled)
These two apply only the rules shared by every file (what could run code while it compiles) and need no catalogue:
tools/check.sh runs --merged before compiling merged files on a contributor's machine (tools/oma.sh), and
tools/oma.sh bundle runs --code on the lemmas it downloads.

Four kinds of file:
  proofs/<problem id>.lean      proves (or refutes) a catalogue problem: OMA.solution / OMA.disproof
  proofs/<X>.R<n>.H<k>.lean     proves or refutes step H<k> of the merged reduction reductions/<X>.R<n>.lean
  reductions/<X>.R<n>.lean      splits X (a problem or a step) into 2 to 4 hypotheses H1..Hk with H1 → … → Hk → X
  statements/<id>.lean          states, for the first time, a problem that had no Lean statement (data/extra.json);
                                compiles with exactly one sorry (the body of main); merged only after human review

Why so strict: Lean can run arbitrary code while it compiles (#eval, macros, elab, initialize, run_tac, run_meta, simprocs ...).
A submission must not be able to touch the CI runner or forge its own verdict, so everything that could
execute code at compile time is refused outright. Keep the naming rules identical to lib/steps.ts.
"""
from functools import lru_cache
import gzip
import hashlib
import json
import os
import re
import sys
import tempfile
from pathlib import Path
import signal

# Backstop (12 Dec): lint runs on the trusted merger, often with no timeout around it. Nothing a valid file needs takes
# more than a few seconds, so a file that keeps lint busy for 120 s is refused instead of hanging the merger.
def _lint_timeout(*_):
    print(json.dumps({**globals().get("out", {}), "ok": False, "errors": ["lint took more than 120 seconds on this file"]}, ensure_ascii=False))
    sys.stdout.flush()
    os._exit(1)
if hasattr(signal, "SIGALRM"):
    signal.signal(signal.SIGALRM, _lint_timeout)
    signal.alarm(120)

MODE = sys.argv[1] if len(sys.argv) > 2 and sys.argv[1] in ("--merged", "--code") else ""
path, catalog_path = (sys.argv[2], None) if MODE else (sys.argv[1], sys.argv[2])
rel = os.path.relpath(path).replace(os.sep, "/")
errors = []
out: dict[str, object] = {"file": rel}

cat = json.load(open(catalog_path, encoding="utf-8")) if catalog_path else {"problems": []}
PROBLEMS = {p["id"]: p for p in cat["problems"]}
# formal-conjectures can lag behind erdosproblems.com: a main statement (not a variant) still tagged "research open"
# whose Erdős problem is proved, disproved or solved is a known result. Same rule in scripts/build_data.mjs.
for _p in PROBLEMS.values():
    if _p["kind"] == "open" and re.match(r"(proved|disproved|solved)\b", _p.get("erdosState") or "") and not re.search(r"\.variants?\.", _p["id"]):
        _p["kind"] = "known"
_extra_path = os.path.join(os.path.dirname(os.path.abspath(catalog_path or __file__)), "extra.json")
EXTRA = {p["id"] for p in json.load(open(_extra_path, encoding="utf-8"))["problems"]} if os.path.exists(_extra_path) else set()
# The long tail waits for statements too: OEIS / MathOverflow / Math.SE / curated (extra2.json) and the MathOverflow
# dump (extra3.json.gz). Only their ids matter here.
_data_dir = Path(os.path.abspath(catalog_path or __file__)).parent
_extra2 = _data_dir / "extra2.json"
_extra3 = _data_dir / "extra3.json.gz"



# Vacuous statements (29 Nov 2026). Splits only at the top level, so a nested (P → Q) or (a = b) is left alone.
def _top_split(s, sep):
    out, depth, cur, i = [], 0, "", 0
    while i < len(s):
        c = s[i]
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩": depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur); cur = ""; i += len(sep); continue
        cur += c; i += 1
    return out + [cur]
def _unwrap(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")") and len(_top_split(s[1:-1], ")")) == 1 and s[1:-1].count("(") == s[1:-1].count(")"):
        s = s[1:-1].strip()
    return s
def trivially_true(stmt):
    core = " ".join(stmt.split())
    while True:  # leading binders "∀ x y, " at the top level
        m = re.match(r"∀[^,]*,\s*", core)
        if not m or "(" in m.group(0) and m.group(0).count("(") != m.group(0).count(")"): break
        core = core[m.end():]
    parts = [_unwrap(p) for p in _top_split(core, "→")]
    last = parts[-1]
    if last in parts[:-1]: return True
    eq = _top_split(last, "=")
    return len(eq) == 2 and _unwrap(eq[0]) == _unwrap(eq[1])

# Uninterpreted notions (12 Dec 2026). wpc-hilbert-twelfth-problem carried "is a number field", "is analytic" and "its
# special values generate all abelian extensions" as structure fields of type Prop; the merged proof is
# ⟨⟨fun z => z, True, True⟩, True.intro, True.intro⟩. wpc-final-state-conjecture and wpc-local-langlands carried their key
# notions as predicate fields of a "model" structure that main quantifies over; both were "refuted" by a model with
# fun _ => True / fun _ => False. oeis-a131396 defined its two notions as `Prop := True`. opg-realisation-… asked for
# `Nonempty (Decidable …)`, which classical logic always gives. A notion Mathlib lacks must be defined from Mathlib, not
# left as a free field the prover (or refuter) picks; otherwise the problem is not ready to be stated.
_PROPERTY_NAME = re.compile(r"^(is|Is|has|Has|satisfies|Satisfies|admits|Admits|generates|Generates)(?=[A-Z_])")


def _struct_fields(body):
    """(name, type text) of each field of a structure/class body (the text after `where`)."""
    fields, cur = [], None
    for ln in body.split("\n"):
        fm = re.match(r"^\s{1,8}([A-Za-z_][\w']*)\s*((?:(?:\([^()]*\)|\{[^{}]*\}|\[[^\[\]]*\]|⦃[^⦃⦄]*⦄)\s*)*):\s*(.*)$", ln)
        if fm:
            cur = [fm.group(1), (fm.group(2) + " : " + fm.group(3)).strip()]
            fields.append(cur)
        elif cur and ln.strip() and re.match(r"^\s{3,}", ln):
            cur[1] += " " + ln.strip()
    return fields


def vacuity_issues(code):
    """Statement shapes that a prover or refuter can satisfy without touching the problem."""
    issues = []
    # A nullary placeholder (def P : Prop := True), or a property-named one with parameters (def IsPerm (a) : Prop := True).
    # Not every predicate defined as True: mo-509294's InFm2 K c := True is the top step F^{-2} of a filtration.
    for m in re.finditer(r"^(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev)\s+([^\s:({\[⦃]+)([^\n]*?):\s*Prop\s*:=\s*(True|False)\s*$",
                         code, re.M):
        if not re.search(r"[(⦃]", m.group(2)) or _PROPERTY_NAME.match(m.group(1).split(".")[-1]):
            issues.append(f"{m.group(1)} is defined as {m.group(3)}: define the notion itself (a placeholder Prop makes the statement vacuous)")
    if re.search(r"\b(Nonempty|Inhabited)\s*\(?\s*(Decidable|DecidableEq|DecidablePred|DecidableRel)\b", code):
        issues.append("Nonempty (Decidable …) holds for every proposition in classical logic: "
                      "state decidability with ComputablePred / Computable instead")
    heads = list(re.finditer(r"^(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(structure|class|def|abbrev|theorem|inductive|instance|variable|end|namespace|open|section)\b[ \t]*([^\s:({\[⦃]*)",
                             code, re.M))
    seg = lambda j: code[heads[j].start():heads[j + 1].start() if j + 1 < len(heads) else len(code)]
    structs = []          # (structure name, segment index, fields, header up to `where`)
    for j, h in enumerate(heads):
        if h.group(1) in ("structure", "class"):
            w = re.search(r"\bwhere\b", seg(j))
            if w:
                structs.append((h.group(2).split(".{")[0].rstrip("."), j, _struct_fields(seg(j)[w.end():]), seg(j)[:w.start()]))
    # Where a prover or refuter picks a value of the structure: a binder or ascription `: S` in main, in a Prop-valued
    # def, or in a field of another structure. mo-451791's Info (size, free variables, well : Prop, holds) is a record
    # that only its defs build: its fields are computed, not chosen.
    chosen_in = [seg(j) for j, h in enumerate(heads) if h.group(1) == "theorem" or
                 (h.group(1) in ("def", "abbrev") and re.split(r":=|\n\s*\|", seg(j), maxsplit=1)[0].rstrip().endswith("Prop"))]
    chosen = set()
    for t in chosen_in + [t for _, _, f, _ in structs for _, t in f]:
        chosen.update(n.rsplit(".", 1)[-1] for n in re.findall(r":\s*@?([A-Za-z_][\w'.]*?)(?=\.\{|[^\w'.]|$)", t))
    # Fields of a structure that extends this one constrain it as its own fields do. A structure that only bundles it
    # (Sch : SchemeCat, with axioms on Sch.IsSmooth) does not: mo-368079's witness took IsSmooth := fun _ => True.
    heirs, parents = {}, {}
    for sname, _, f, hd in structs:
        for parent in re.findall(r"[A-Za-z_][\w'.]*", hd.split("extends", 1)[1] if re.search(r"\bextends\b", hd) else ""):
            heirs.setdefault(parent.rsplit(".", 1)[-1], []).extend(t for _, t in f)
            parents.setdefault(sname.rsplit(".", 1)[-1], []).append(parent.rsplit(".", 1)[-1])
    todo = list(chosen)   # a value of a structure that is chosen carries a chosen value of each structure it extends
    while todo:
        for parent in parents.pop(todo.pop(), []):
            if parent not in chosen:
                chosen.add(parent)
                todo.append(parent)
    for sname, j, fields, _ in structs:
        if sname.rsplit(".", 1)[-1] not in chosen:
            continue
        # identifiers each field mentions (not after a dot): one pass, so a file with thousands of fields stays linear
        mentions = [set(re.findall(r"(?<![\w.'])[A-Za-z_][\w']*", t)) for _, t in fields]
        inherited = set(re.findall(r"(?<![\w.'])[A-Za-z_][\w']*", " ".join(heirs.get(sname.rsplit(".", 1)[-1], []))))
        named = {}
        for i, s in enumerate(mentions):
            for n in s:
                named[n] = named.get(n, 0) + 1
        for i, (name, ty) in enumerate(fields):
            ty = ty.split(":=")[0].strip()
            if not re.search(r"(^|[\s→>:])Prop\s*$", ty):
                continue
            used = named.get(name, 0) > (name in mentions[i]) or name in inherited
            nullary = re.fullmatch(r":\s*Prop", ty) is not None
            if nullary or (_PROPERTY_NAME.match(name) and not used):
                issues.append(f"{sname}.{name} is a free {'proposition' if nullary else 'predicate'} field"
                              f"{'' if nullary else ' that no other field constrains'}: a prover or refuter can set it to "
                              f"True or False. Define the notion from Mathlib (or release the lease: reason other, note: missing definitions)")
    return issues


def secondary_ids():
    if _extra2.exists():
        with _extra2.open(encoding="utf-8") as source:
            for row in json.load(source)["rows"]:
                yield row[0]


def mathoverflow_ids():
    if _extra3.exists():
        with gzip.open(_extra3, "rt", encoding="utf-8") as source:
            for row in json.load(source)["rows"]:
                yield f"mo-{row[0]}"


def long_tail_ids():
    yield from secondary_ids()
    yield from mathoverflow_ids()


def cached_long_tail_ids(cache):
    # The merger gives us a private job-local file. Hash the actual inputs in this
    # slot; its data checkout can be newer than its tools checkout. Optional files
    # which disappear must invalidate the index too.
    keys = []
    try:
        for source in (Path(__file__), _extra2, _extra3):
            try:
                with source.open("rb") as handle:
                    digest = hashlib.sha256()
                    for block in iter(lambda: handle.read(256 * 1024), b""):
                        digest.update(block)
                    keys.append(digest.hexdigest())
            except FileNotFoundError:
                keys.append("-")
    except OSError:
        return long_tail_ids()
    key = " ".join(keys).encode("ascii")
    try:
        stored_key, checksum, payload = cache.read_bytes().split(b"\n", 2)
        if stored_key == key and hashlib.sha256(payload).hexdigest().encode("ascii") == checksum:
            return json.loads(payload)
    except (OSError, ValueError):
        pass
    ids = list(long_tail_ids())
    payload = json.dumps(ids, separators=(",", ":")).encode("utf-8")
    # Concurrent slots may build different snapshots. Each reader checks the key
    # and sees a complete file; a failed write still uses the authoritative IDs.
    try:
        with tempfile.TemporaryDirectory(dir=cache.parent) as scratch:
            staged = Path(scratch) / "ids"
            staged.write_bytes(b"\n".join((key, hashlib.sha256(payload).hexdigest().encode("ascii"), payload)))
            os.replace(staged, cache)
    except OSError:
        pass
    return ids


use_id_cache = len(sys.argv) == 5 and sys.argv[3] == "--id-cache"
if use_id_cache:
    EXTRA.update(cached_long_tail_ids(Path(sys.argv[4])))


@lru_cache(maxsize=1)
def secondary_index():
    return set(secondary_ids())


@lru_cache(maxsize=1)
def mathoverflow_index():
    return set(mathoverflow_ids())


def is_extra(problem):
    if problem in EXTRA or use_id_cache:
        return problem in EXTRA
    # Every ID constructed by mathoverflow_ids starts with mo-. Check the
    # other catalogs first because a proposal or secondary row can use any ID.
    return problem in secondary_index() or (problem.startswith("mo-") and problem in mathoverflow_index())


# Community proposals accepted by the vote (content/proposals/<id>.json on main) wait for a statement too.
_proposals = _data_dir.parent / "content" / "proposals"
if _proposals.is_dir():
    for _f in _proposals.glob("*.json"):
        if re.fullmatch(r"[a-z0-9][a-z0-9-]{4,70}", _f.stem):
            EXTRA.add(_f.stem)

STEP_RE = re.compile(r"^(.+)\.R(\d{1,2})\.H([1-4])$")


def san(rid):
    return "R_" + re.sub(r"[^A-Za-z0-9]", "_", rid)


def module_of(rid):
    return "OMAReductions." + san(rid)


def ns_of(rid):
    return "OMA." + san(rid)


def ssan(pid):
    return "S_" + re.sub(r"[^A-Za-z0-9]", "_", pid)


# ---- Lean 4 lexer (begin; kept identical in tools/lint.py and tools/prooflen.py, tests/test_leanlex.py checks) ----
# Splits Lean source into the text Lean compiles and the comments it skips, following Lean 4.33's own lexer
# (Lean/Parser/Basic.lean: whitespace, finishCommentBlock, tokenFnAux, identFnAux, numberFnAux, charLitFnAux,
# strLitFnAux, rawStrLitFnAux; Init/Meta/Defs.lean: isIdFirst, isIdRest). 12 Dec: simpler scanners read
# `'«'`, `'"'`, `r"\"`, `s!"{"/-"}"`, `/-/-/`, `/--/` or `//-` differently from Lean and took real code for a comment.
# Where Lean's reading depends on its token table or grammar, which a text scanner cannot know, the scan reports it:
#   "char"      a character literal ('a', '\n')
#   "char?"     a quote after a symbol that may be a character literal or the end of a token such as ∑'
#               (not after ( [ { ⟨ , where it is a character literal, nor after ], where it is the token ]', nor
#               for 'c' with c a letter followed by whitespace, ) ] } ⟩ or a comma, which reads the same either way)
#   "comment?"  -- or /- right after a symbol, which may be a comment or part of a token such as // or <-
#               (not after brackets or a comma, which no token continues with - or /)
#   "interp?"   a string with { that an s!/m!/f! interpolation would read differently
#   "raw?"      r"..." right after a symbol or numeral, where Lean may read a raw string or not
#   "open"      an unterminated comment, string, raw string or «» identifier (Lean refuses the file)
#   "badchar"   a quote that must start a character literal but does not (Lean refuses the file)
#   "badesc"    an invalid escape in a string, such as \q, or a string gap with two newlines (Lean refuses the file)
# Lean refusing a file is not enough: it reports the error and parses on from where the error was found, which can be
# inside what a scanner took for a token, and runs any #eval it then finds. So each error that can put Lean somewhere
# else than this scan is reported, and lint refuses all of them.
_LEAN_WS = " \t\r\n"
# Symbols after which Lean's token table has no token going on with ' (openers) or with - or / (all of them), so these
# need no "?": ('a', ['a', 'b'], rw [h]-- note, (-- note. The one token that does is ]' (xs[i]'h), read as such.
_LEAN_OPEN, _LEAN_CLOSE = "([{\u27e8,", ")]}\u27e9"
_LEAN_LETTERLIKE = ((0x3b1, 0x3c9), (0x391, 0x3a9), (0x3ca, 0x3fb), (0x1f00, 0x1ffe), (0x2100, 0x214f),
                    (0x1d49c, 0x1d59f), (0xc0, 0xff), (0x100, 0x17f))
_LEAN_SUBSCRIPT = ((0x2080, 0x2089), (0x2090, 0x209c), (0x1d62, 0x1d6a), (0x2c7c, 0x2c7c))


def _lean_letterlike(c):
    v = ord(c)
    if v in (0x3bb, 0x3a0, 0x3a3, 0xd7, 0xf7):     # λ Π Σ × ÷ are symbols
        return False
    return any(a <= v <= b for a, b in _LEAN_LETTERLIKE)


def _lean_id_first(c):
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_" or (c > "\x7f" and _lean_letterlike(c))


def _lean_id_rest(c):
    return (_lean_id_first(c) or "0" <= c <= "9" or c in "'!?"
            or (c > "\x7f" and any(a <= ord(c) <= b for a, b in _LEAN_SUBSCRIPT)))


def _lean_number_end(s, j):
    """End of the numeral that starts at s[j] (an ASCII digit), as numberFnAux reads it (an exponent sign is taken
    only when a digit follows, so `2e--x` keeps its comment)."""
    n, digits = len(s), "0123456789"
    if s[j] == "0" and j + 1 < n and s[j + 1] in "bBoOxX":
        digits = {"b": "01", "o": "01234567", "x": "0123456789abcdefABCDEF"}[s[j + 1].lower()]
        j += 2
        while j < n and (s[j] == "_" or s[j] in digits):
            j += 1
        return j
    j += 1
    while j < n and (s[j] == "_" or s[j] in digits):
        j += 1
    if s.startswith("..", j):
        return j
    if s.startswith(".", j):
        j += 1
        while j < n and (s[j] == "_" or s[j] in digits):
            j += 1
    if j < n and s[j] in "eE":
        k = j + 2 if j + 1 < n and s[j + 1] in "+-" else j + 1
        if k < n and s[k] in digits:
            j = k
            while j < n and (s[j] == "_" or s[j] in digits):
                j += 1
    return j


def _lean_before(s, i, p, prev):
    """What Lean has just read when it reaches s[p], given that the scan emitted s[i:p] as plain code and that `prev`
    ("start", "ident" or "symbol") ended at i: "space" (s[p] starts a token), "ident" (s[p] would continue an
    identifier), "number" (a numeral ends at p) or "symbol" (a symbol ends at p: Lean's token table decides whether
    s[p] continues it, as in ∑' or //)."""
    if p == 0 or s[p - 1] in _LEAN_WS:
        return "space"
    if p == i:
        return "space" if prev == "start" else prev
    k = p
    while k > i and (_lean_id_rest(s[k - 1]) or s[k - 1] == "."):
        k -= 1
    if k == p:
        return "symbol"
    last, j = ("space" if prev == "start" else prev) if k == i else "symbol", k
    while j < p:
        c = s[j]
        if _lean_id_first(c):
            j += 1
            while j < len(s) and (_lean_id_rest(s[j]) or (s[j] == "." and j + 1 < len(s) and _lean_id_first(s[j + 1]))):
                j += 1
            if j > p:
                return "ident"
            last = "ident"
        elif "0" <= c <= "9":
            j, last = _lean_number_end(s, j), "number"
        else:
            j, last = j + 1, "symbol"
    return last


_LEAN_HEX = "0123456789abcdefABCDEF"


def _lean_char_lit_end(s, p):
    """End of the character literal 'c' or '\\e' starting at s[p] == "'", or -1 if there is none (charLitFnAux)."""
    n, j = len(s), p + 1
    if j >= n:
        return -1
    if s[j] == "\\":
        j += 1
        if j < n and s[j] in "\\\"'rnt":
            j += 1
        elif s.startswith("x", j) and len(s[j + 1:j + 3]) == 2 and all(c in _LEAN_HEX for c in s[j + 1:j + 3]):
            j += 3
        elif s.startswith("u", j) and len(s[j + 1:j + 5]) == 4 and all(c in _LEAN_HEX for c in s[j + 1:j + 5]):
            j += 5
        else:
            return -1
    else:
        j += 1
    return j + 1 if s.startswith("'", j) else -1


def _lean_char_error_at(s, p):
    """Where charLitFnAux stops with an error on a quote at s[p] that starts no character literal: after the quote,
    one character or escape, and the character that should have been the closing quote (Lean parses on from there)."""
    n, j = len(s), p + 1
    if j >= n:
        return n
    j += 1
    if s[j - 1] == "\\":
        if j >= n:
            return n
        if s[j] in "\\\"'rnt":
            j += 1
        elif s[j] in "xu":
            for j in range(j + 1, j + (3 if s[j] == "x" else 5)):
                if j >= n or s[j] not in _LEAN_HEX:
                    return min(j, n)
            j += 1
        else:
            return j
    return min(j + 1, n)


def _lean_starts_special(s, a, b):
    """True if the scan would start a comment, literal or «» identifier at some position in a..b-1. (A
    backslash outside a literal starts nothing, for the scan as for Lean: in ⁻¹' V' \\ it is the token \\.)"""
    for q in range(a, min(b, len(s))):
        c = s[q]
        if c in "'\"\u00ab\u00bb`" or s.startswith(("--", "/-"), q):
            return True
        if c == "r":
            k = q + 1
            while s.startswith("#", k):
                k += 1
            if s.startswith('"', k):
                return True
    return False


def _lean_same_after(s, p, e, budget=None):
    """For a quote at s[p] after a symbol that starts no character literal: Lean goes on at p + 1 if the quote ends a
    token (∑') and at e if it read it as a failed character literal. True if both readings meet again: nothing
    special is skipped, and from e on Lean reads the same tokens or pieces of the scan's identifier (⁻¹' s2, '' K').
    Where the scan is between tokens at e, it reads s[e] afresh as Lean does, and is at least as wary as Lean there."""
    budget = budget or [64]       # bounds the work on runs such as x'
    n = len(s)
    while True:
        budget[0] -= 1
        if budget[0] < 0 or _lean_starts_special(s, p + 1, e):
            return False
        if e >= n:
            return True
        c = s[e]
        if not (_lean_id_rest(s[e - 1]) and _lean_id_rest(c)):
            return True           # between tokens
        # the scan reads on in the identifier it is in; Lean starts a token at e
        if c == "'":
            if s.startswith("''", e):   # the token '' (Mathlib), or without it a failure that skips one quote
                return (_lean_same_after(s, e + 1, e + 2, budget) and _lean_char_lit_end(s, e + 1) < 0
                        and _lean_same_after(s, e + 1, _lean_char_error_at(s, e + 1), budget))
            if _lean_char_lit_end(s, e) > 0:
                return False
            p, e = e, _lean_char_error_at(s, e)
        elif c == "r" and s[e + 1:e + 2] in ("#", '"'):
            return False          # a raw string for Lean, the scan's identifier then a plain string
        elif _lean_id_first(c):
            return True           # Lean reads the rest of the identifier
        elif "0" <= c <= "9":     # Lean reads a numeral, then the rest of the identifier
            e = _lean_number_end(s, e)
            p = e - 1
        else:                     # x₂, x!: Lean reads ₂ or ! as a token of its own or fails and skips it
            p, e = e, e + 1


def _lean_bad_escape(s, j):
    """For a backslash at s[j] inside a plain string: None if Lean accepts the escape (quotedStringFn), else the kind
    of issue ("badesc", or "interp?" for \\{ which only an s!/m!/f! string takes). Returns (kind, end)."""
    n = len(s)
    c = s[j + 1] if j + 1 < n else ""
    if c and c in "\\\"'rnt":
        return None, j + 2
    if c in ("x", "u") and c:
        k = j + (4 if c == "x" else 6)
        return (None if len(s[j + 2:k]) == k - j - 2 and all(d in _LEAN_HEX for d in s[j + 2:k]) else "badesc"), k
    if c == "\n":                # a string gap: whitespace holding exactly this one newline
        k = j + 2
        while k < n and s[k] in _LEAN_WS:
            if s[k] == "\n":
                return "badesc", k
            k += 1
        return None, k
    return ("interp?" if c == "{" else "badesc"), j + 2


def _lean_interp_differs(body):
    """True if a string body (read as a plain string) could read differently as an s!/m!/f! interpolated string: a {
    left open, or code in braces holding a quote, «, \\ or a comment marker."""
    depth, i, n = 0, 0, len(body)
    while i < n:
        c = body[i]
        if c == "\\":
            if depth:
                return True
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}" and depth:
            depth -= 1
        elif depth and (c in "'«" or body.startswith("--", i) or body.startswith("/-", i)):
            return True
        i += 1
    return depth > 0


def lean_scan(s):
    """Returns (spans, issues): the code Lean compiles is "".join(s[a:b] for a, b in spans) (comments left out,
    everything else verbatim); issues lists (kind, position in s, number of spans before it), kinds as above."""
    import re
    interest, closing = re.compile("--|/-|[\"'«]|r#*\""), re.compile("/-|-/")
    spans, issues, n, i, prev = [], [], len(s), 0, "start"
    while i < n:
        m = interest.search(s, i)
        if not m:
            spans.append((i, n))
            break
        p, t = m.start(), m.group()
        if p > i:
            spans.append((i, p))
        if t in ("--", "/-"):
            if _lean_before(s, i, p, prev) == "symbol" and s[p - 1] not in _LEAN_OPEN + _LEAN_CLOSE:
                issues.append(("comment?", p, len(spans)))
            if t == "--":
                j = s.find("\n", p)
                i, prev = (n if j < 0 else j), "start"
                continue
            # /- skips one more character before its body (whitespace in Basic.lean), and /-- and /-! are tokens: in
            # every case the body starts three characters in. Inside it, /- nests and -/ closes.
            j, depth = p + 3, 1
            while depth:
                k = closing.search(s, j) if j <= n else None
                if not k:
                    issues.append(("open", p, len(spans)))
                    j = n
                    break
                depth += 1 if k.group() == "/-" else -1
                j = k.end()
            i, prev = j, "start"
        elif t == "«":
            j = s.find("»", p + 1)
            if j < 0:
                issues.append(("open", p, len(spans)))
                spans.append((p, n))
                break
            spans.append((p, j + 1))
            i, prev = j + 1, "start"
        elif t == "'" or t[0] == "r" and _lean_before(s, i, p, prev) == "ident":
            before = _lean_before(s, i, p, prev)
            if before == "ident":         # h', x'', f'' ...: the identifier goes on
                j = p + 1
                while j < n and _lean_id_rest(s[j]):
                    j += 1
                spans.append((p, j))
                i, prev = j, "ident"
                continue
            if s.startswith("''", p):     # '' is no character literal: it is a token (f '' s) where Mathlib is
                # imported, and without it Lean fails, skips the first quote and reads a character literal from the next
                if _lean_char_lit_end(s, p + 1) > 0 or not _lean_same_after(s, p + 1, _lean_char_error_at(s, p + 1)):
                    issues.append(("char?", p, len(spans)))
                spans.append((p, p + 2))
                i, prev = p + 2, "symbol"
                continue
            if before == "symbol" and s[p - 1] == "]":   # the ]' token of xs[i]'h
                spans.append((p, p + 1))
                i, prev = p + 1, "symbol"
                continue
            if before == "symbol" and s[p - 1] in _LEAN_OPEN:
                before = "space"
            j = _lean_char_lit_end(s, p)
            if j < 0:                     # Lean either fails here or has read the ' as part of a token (∑')
                if before == "space":
                    issues.append(("badchar", p, len(spans)))
                elif not _lean_same_after(s, p, _lean_char_error_at(s, p)):
                    issues.append(("char?", p, len(spans)))
                spans.append((p, p + 1))
                i, prev = p + 1, "symbol"
                continue
            # After a symbol, 'c' with c a letter and then whitespace, a closing bracket or a comma reads the same either
            # way: a character literal, or the quote ends a token (∑') and c' is an identifier; both end there (tag='D' then).
            plain = (before == "symbol" and j == p + 3 and _lean_id_first(s[p + 1]) and j < n
                     and s[j] in _LEAN_WS + _LEAN_CLOSE + ",")
            issues.append(("char" if before == "space" or plain else "char?", p, len(spans)))
            spans.append((p, j))
            i, prev = j, "start"
        else:  # a string: " or r#*"
            if t[0] == "r":
                if _lean_before(s, i, p, prev) != "space":
                    issues.append(("raw?", p, len(spans)))
                close = '"' + "#" * (len(t) - 2)
                j = s.find(close, p + len(t))
                j = j + len(close) if j >= 0 else -1
            else:
                j = p + 1
                while j < n and s[j] != '"':
                    if s[j] == "\\":
                        bad, j = _lean_bad_escape(s, j)
                        if bad:
                            issues.append((bad, p, len(spans)))
                    else:
                        j += 1
                if j >= n:
                    j = -1
                elif "{" in s[p + 1:j] and _lean_interp_differs(s[p + 1:j]):
                    issues.append(("interp?", p, len(spans)))
                if j >= 0:
                    j += 1
            if j < 0:
                issues.append(("open", p, len(spans)))
                spans.append((p, n))
                break
            spans.append((p, j))
            i, prev = j, "start"
    return spans, issues
# ---- Lean 4 lexer (end) ----


def strip_comments(s):
    """The text Lean compiles, comments left out (lean_scan above). A file whose reading Lean decides by its token table
    or grammar rather than by the text alone is refused: a quote, a comment marker or a «» identifier read differently
    here than by Lean once hid a sorry, a forged axiom line or an #eval from this linter (1 and 12 Dec). So is a file with
    a lexical error, as Lean still runs the #eval commands it finds after one, reading on from where the error was."""
    spans, issues = lean_scan(s)
    said = set()
    for kind, pos, _ in issues:
        what = ("unterminated block comment" if s.startswith("/-", pos) else
                "unterminated \u00ab...\u00bb identifier" if s.startswith("\u00ab", pos) else
                "unterminated string literal") if kind == "open" else {
            "char?": "a quote that Lean may read either as a character literal or as part of a token (\u2211', '') is not allowed",
            "comment?": "a comment right after a symbol is not allowed: put a space before -- or /-",
            "raw?": "raw string literals are not allowed",
            "interp?": "a string with { that an s!/m!/f! interpolation would read differently is not allowed",
            "badchar": "a quote that starts no valid character literal (Lean fails there and reads on from a different place)",
            "badesc": "an invalid escape sequence in a string (Lean fails there and reads on from a different place)",
        }.get(kind, "text Lean may read differently from this linter" if kind != "char" else None)
        if what and what not in said:
            said.add(what)
            errors.append(f"{what} (line {s.count(chr(10), 0, pos) + 1})")
    return "".join(s[a:b] for a, b in spans)


def hypotheses(code):
    """H1..Hk definitions of a reduction file, in order."""
    found = {}
    for m in re.finditer(r"^def\s+H([1-9])\s*:\s*Prop\s*:=\s*(.*?)(?=^\s*(?:def|theorem|lemma|end|namespace|open|section|variable|@\[)\b|\Z)",
                         code, re.S | re.M):
        found[int(m.group(1))] = m.group(2).strip()
    return found


def read_code(p):
    """A merged file on main (read for its H definitions): what the lexer reports there is not this submission's fault."""
    raw = open(p, "rb").read()
    n = len(errors)
    code = strip_comments(raw.decode("utf-8", "replace"))
    del errors[n:]
    return code


def describe_target(tid):
    """What a reduction or a step may target: a catalogue problem, or a step of a merged reduction."""
    if tid in PROBLEMS:
        p = PROBLEMS[tid]
        return {"kind": p["kind"], "import": p["module"], "statement": f"type_of% @{p['decl']}", "decl": p["decl"]}
    if is_extra(tid):
        # provable only once its statement is merged
        statement_file = f"statements/{tid}.lean"
        if not os.path.exists(statement_file):
            return None
        decl = f"OMA.{ssan(tid)}.main"
        return {"kind": "open", "import": f"OMAStatements.{ssan(tid)}", "statement": f"type_of% @{decl}", "decl": decl,
                "prerequisite": statement_file}
    m = STEP_RE.match(tid)
    if m:
        rid = f"{m.group(1)}.R{m.group(2)}"
        rfile = f"reductions/{rid}.lean"
        if not os.path.exists(rfile):
            return None
        hs = hypotheses(read_code(rfile))
        k = int(m.group(3))
        if k not in hs:
            return None
        root = describe_target(m.group(1))
        return {"kind": root["kind"] if root else "step", "import": module_of(rid), "statement": f"{ns_of(rid)}.H{k}", "decl": None,
                "reduction": rid, "prerequisite": rfile}
    return None


# ---- rules shared by every file ----------------------------------------------------------------
def shared_rules(code, ftype):
    """What could run code while the file compiles, and what Lean may read differently from this linter (with
    strip_comments): every file, and with --merged / --code the files a check compiles beside the submission."""
    if '"' in code:
        errors.append("no double-quote characters (string literals) allowed")
    if "\u0000" in code:
        errors.append("NUL byte")

    BANNED = [
        r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\baxioms\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b",
        r"\bopaque\b", r"\bimplemented_by\b", r"\bextern\b", r"\bmacro\w*", r"\bsyntax\w*", r"\belab\w*", r"\bnotation\w*",
        r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b", r"\binitialize\b", r"\bbuiltin_initialize\b",
        r"\brun_(cmd|elab|meta|tac)\w*", r"(?m)^run_\w+", r"\bin\s+run_\w+", r"\bby_elab\b", r"\battribute\b", r"\bdeclare_\w+",
        r"\bmeta\b", r"\bIO\b", r"\bd?simproc\w*", r"\bregister_\w+",
        r"\baddDecl\w*", r"\bwithOptions\b", r"\bskipKernel\w*", r"\bdebug\.", r"\bsorryAx\b",
        r"\b(Base|E)IO\b", r"\bunsafe\w*IO\b", r"MessageData", r"\b(MonadLog|logMessage)\b",
        r"\b(CommandElabM|CoreM|TermElabM|MetaM|TacticM)\b", r"\b(Repr|ToString|ToFormat)\s*\(?\s*((List|Array)\s*\(?\s*)?(Lean\.)?Name\b",
        r"\bexport\b[^()]*«", r"\bexport\b[^()]*\([^)]*(«|\b(solution|disproof|main)\b)",
        r"\bdbg\w*", r"\b(reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler)\b", r"\bElab\.",
        r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)", r"\bdecide\s*:=\s*true", r"\bimport\s+Lean\b",
        r"#(eval|print|check|reduce|exit|guard|help|lint|find|synth|where|show|time|output|widget|html|norm_num|simp|conv|"
        r"parse|test|explode|long_names|search|loogle|leansearch|moogle|import|min_imports|unused|sample|allow|define|stop|"
        r"count_heartbeats|adaptation_note|align|mathlib|tactic|kernel|compile|leanchecker|version|guard_msgs|trans|redundant)\w*",
    ]
    if ftype == "statement":
        BANNED = [b for b in BANNED if b != r"\bsorry\b"]
    for pat in BANNED:
        m = re.search(pat, code)
        if m:
            errors.append(f"forbidden: {m.group(0)!r}")

    for m in re.finditer(r"@\[([^\]]*)\]", code):
        if m.group(1).strip() not in ("simp", "local simp"):
            errors.append(f"attribute @[{m.group(1)}] not allowed (only @[simp], @[local simp])")

    for m in re.finditer(r"\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?", code):
        name, val, has_in = m.group(2) or "", m.group(3) or "", m.group(4)
        if name not in ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize") or not val.isdigit() or not has_in:
            errors.append(f"set_option {name} {val} not allowed (only numeric maxHeartbeats/maxRecDepth/synthInstance.* with `in`)")


def merged_imports(text):
    """Every merged module a file may import, read generously (comments too): Lake builds what Lean's header names."""
    return sorted({(m.group(1), m.group(2)) for m in
                   re.finditer(r"\b(OMAReductions|OMAStatements)\s*\.\s*\u00ab?([A-Za-z0-9_]+)\u00bb?", text)})


def lint_merged_or_code():
    """--merged <project> <module>: lint the merged reductions and statements <module> imports, directly or not, as the
    project holds them; --code <file>: lint one file. Rules shared by every file, plus imports from Mathlib,
    FormalConjectures and the merged libraries only. Prints {ok, checked, errors}; exit code 0 only if ok."""
    if MODE == "--code":
        todo, project = [(None, path)], None
    else:
        project, module = sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else ""
        todo = [tuple(module.split(".", 1))] if re.fullmatch(r"(OMAReductions|OMAStatements)\.[A-Za-z0-9_]+", module) else []
    seen, checked, problems = set(), [], []
    while todo:
        item = todo.pop()
        if item in seen:
            continue
        seen.add(item)
        name = item[1] if MODE == "--code" else f"{item[0]}/{item[1]}.lean"
        file = name if MODE == "--code" else os.path.join(project, name)
        try:
            raw = open(file, "rb").read()
        except FileNotFoundError:
            continue  # not staged: Lake fails on it, nothing of it compiles
        except OSError as e:
            problems.append(f"{name}: unreadable ({e.strerror})")
            continue
        checked.append(name)
        n = len(errors)
        try:
            src = raw.decode("utf-8")
        except UnicodeDecodeError:
            src = ""
            errors.append("file is not UTF-8")
        code = strip_comments(src)
        shared_rules(code, "statement" if name.startswith("OMAStatements/") else "")
        for m in re.finditer(r"(?m)^\s*import\s+(\S+)", code):
            if not re.fullmatch(r"(Mathlib|FormalConjectures|OMAReductions|OMAStatements)(\.[^\s.]+)*", m.group(1)):
                errors.append(f"import {m.group(1)} not allowed")
        problems += [f"{name}: {e}" for e in errors[n:]]
        del errors[n:]
        if MODE == "--merged":
            todo += merged_imports(src)
    print(json.dumps({"ok": not problems, "checked": checked, "errors": problems}, ensure_ascii=False))
    sys.exit(1 if problems else 0)


if MODE:
    lint_merged_or_code()


# ---- which kind of file ------------------------------------------------------------------------
ms = re.fullmatch(r"statements/([A-Za-z0-9_.'\-]+)\.lean", rel)
mp = re.fullmatch(r"proofs/([A-Za-z0-9_.'\-]+)\.lean", rel)
mr = re.fullmatch(r"reductions/([A-Za-z0-9_.'\-]+)\.R(\d{1,2})\.lean", rel)
if ms:
    pid = ms.group(1)
    ftype = "statement"
    target = {"kind": "statement", "import": "Mathlib", "statement": "", "decl": None}
    if not is_extra(pid):
        errors.append(f"{pid} is not a problem waiting for a statement")
elif mp:
    pid = mp.group(1)
    target = describe_target(pid)
    ftype = "proof" if (pid in PROBLEMS or is_extra(pid)) else "step"
    if target is None:
        if is_extra(pid):
            out["missingPrerequisite"] = f"statements/{pid}.lean"
            errors.append(f"{pid} has no Lean statement yet: send statements/{pid}.lean first (it must be reviewed and merged)")
        elif step := STEP_RE.fullmatch(pid):
            parent_file = f"reductions/{step[1]}.R{step[2]}.lean"
            if os.path.exists(parent_file):
                errors.append(f"{parent_file} does not declare H{step[3]}: check the target step")
            else:
                out["missingPrerequisite"] = parent_file
                errors.append(f"a step needs its reduction merged first: wait for {parent_file} on main before filing {rel}")
        else:
            errors.append(f"unknown problem or step id {pid}")
elif mr:
    pid = f"{mr.group(1)}.R{mr.group(2)}"
    ftype = "reduction"
    target = describe_target(mr.group(1))
    if not 1 <= int(mr.group(2)) <= 99:
        errors.append("reduction number must be 1..99")
    if target is None:
        errors.append(f"unknown reduction target {mr.group(1)}")
else:
    print(json.dumps({"ok": False, "file": rel, "errors": ["file must be proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean (letters, digits, _ . ' - only)"]}))
    sys.exit(1)

out.update(type=ftype, problem=pid)
if errors:
    out.update(ok=False, errors=errors)
    print(json.dumps(out, ensure_ascii=False))
    sys.exit(1)
# Past the early exit every branch that leaves `target` unset has already reported an error
# (unknown id, statement missing, reduction whose target is unknown), so it is set below.
assert target is not None

raw = open(path, "rb").read()
# Proofs are capped at 512 KiB. A problem listed in tools/large_proofs.txt ("<id> <max KiB>", for a proof whose
# smallest known form is larger, e.g. a long formal reduction) allows that much for its proof file only; the sandbox,
# the time limit, the axiom audit and the statement guard are the same as for every other proof.
cap_kib = 512
if ftype == "proof":
    try:
        for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "large_proofs.txt"), encoding="utf-8"):
            f = line.split("#", 1)[0].split()
            if len(f) == 2 and f[0] == pid and f[1].isdigit():
                cap_kib = max(cap_kib, min(int(f[1]), 4096))
    except OSError:
        pass
if len(raw) > cap_kib * 1024:
    errors.append(f"file larger than {cap_kib} KiB")
    out.update(ok=False, errors=errors)
    print(json.dumps(out, ensure_ascii=False))
    sys.exit(1)
try:
    src = raw.decode("utf-8")
except UnicodeDecodeError:
    src = ""
    errors.append("file is not UTF-8")
code = strip_comments(src)

# ---- rules shared by every file (shared_rules, above) ---------------------------------------------
shared_rules(code, ftype)

lines = [l for l in code.splitlines() if l.strip()]
imports = [l.strip() for l in lines if re.match(r"\s*import\b", l)]
want_import = f"import {target['import']}"
if ftype == "statement":
    if not imports or not re.fullmatch(r"import Mathlib(\.[A-Za-z0-9_]+)*", imports[0]):
        errors.append("a statement imports Mathlib only (first line: import Mathlib, or Mathlib modules)")
elif not imports or imports[0] != want_import:
    errors.append(f"first line must be: {want_import}")
for l in imports[1:]:
    if not re.fullmatch(r"import Mathlib(\.[A-Za-z0-9_]+)*", l):
        errors.append(f"only Mathlib imports may follow the first import: {l!r}")
body_started = False
for l in lines:
    if re.match(r"\s*import\b", l):
        if body_started:
            errors.append("imports must come first")
            break
    else:
        body_started = True

if target.get("decl"):
    d = re.escape(target["decl"])
    if re.search(r"(?<![\w.])" + d + r"(?![\w.])", re.sub(r"type_of%\s*@" + d, "", code)):
        errors.append(f"the file must not use the upstream declaration {target['decl']} itself")

# ---- per kind ----------------------------------------------------------------------------------
polarity, theorem = "proof", None
# Problems that ask for a value: the statement depends on a placeholder defined as `sorry` upstream
# (data/placeholders.json). They are solved by supplying the value, OMA.answer, and proving the statement once the
# placeholder is replaced by it: `theorem OMA.solution : <placeholder> = OMA.answer → type_of% @<decl> := ...`.
# The axiom audit then skips the placeholder's value only (tools/check.sh); a person checks that the answer is a real
# answer (explicit, not a restatement of the question).
_PH_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "placeholders.json")
PLACEHOLDERS = json.load(open(_PH_FILE, encoding="utf-8")) if os.path.exists(_PH_FILE) else {}
ph = PLACEHOLDERS.get(pid, []) if ftype == "proof" else []
# Problems whose formal statement leaves the asked-for formula free (r_k(N) ~ answer): any restatement of the quantity
# itself (a brute-force count, a partition function, ...) "proves" it, so Lean cannot tell a real answer from the
# question. A specialist pointed this out for Erdős #142 (28 Nov 2026), and one such answer had already been merged and
# then flagged. These are not accepted automatically: a candidate formula goes to a person, as a GitHub issue.
FORMULA_BY_PERSON_ONLY = {"Erdos142.erdos_142", "Erdos142.erdos_142.variants.isTheta", "Erdos142.erdos_142.variants.three"}
if ph and pid in FORMULA_BY_PERSON_ONLY:
    errors.append("this problem asks for an explicit asymptotic formula, which the Lean statement cannot check (any restatement of "
                  "the quantity would pass), so proofs of it are not accepted automatically. Open a GitHub issue titled "
                  f"\"Answer: {pid}\" with the formula and a written proof for a person to review, or work on sharper bounds, "
                  "special cases or reductions instead")
if ph:
    d = re.escape(target["decl"]); a = re.escape(ph[0])
    sol = re.findall(r"\btheorem\s+OMA\.solution\s*:\s*" + a + r"\s*=\s*OMA\.answer\s*→\s*type_of%\s*@" + d + r"\s*:=", code)
    if len(sol) != 1 or len(re.findall(r"\bOMA\.(solution|disproof)\b", code)) != 1:
        errors.append(f"this problem asks for a value: the file must contain exactly one `theorem OMA.solution : {ph[0]} = OMA.answer → type_of% @{target['decl']} := ...` (and no OMA.disproof)")
    defs = re.findall(r"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+OMA\.answer\b(.*?)(?=^\S|\Z)", code, re.M | re.S)
    if len(defs) != 1:
        errors.append("define the value exactly once: `def OMA.answer : <same type as the placeholder> := <explicit value>`")
    else:
        body = defs[0]
        top = target["decl"].split(".")[0]
        if re.search(r"(?<![\w.])" + re.escape(top) + r"\.", body) or re.search(r"^\s*(open|namespace)\s+[^\n]*\b" + re.escape(top) + r"\b", code, re.M):
            errors.append(f"OMA.answer may not use the problem's own definitions ({top}.…): give the value itself, not a restatement of the question")
        if re.search(re.escape(ph[0].split(".")[-2] + "." + ph[0].split(".")[-1]) if "." in ph[0] else re.escape(ph[0]), body):
            errors.append("OMA.answer may not mention the placeholder")
        if re.search(r"\b(Classical\.choose|Exists\.choose|Classical\.epsilon|Classical\.indefiniteDescription|Nat\.find|sInf|sSup|iInf|iSup|Function\.invFun|limUnder|choose)\b|[⨅⨆]", body):
            errors.append("OMA.answer must be an explicit value: no choice, infimum/supremum or limit of the very quantity asked for")
    polarity, theorem = "proof", "OMA.solution"
    out["skipAxiomsOf"] = ph
elif ftype == "proof":
    d = re.escape(target["decl"])
    proof = re.findall(r"\btheorem\s+OMA\.solution\s*:\s*type_of%\s*@" + d + r"\s*:=", code)
    disproof = re.findall(r"\btheorem\s+OMA\.disproof\s*:\s*¬\s*\(\s*type_of%\s*@" + d + r"\s*\)\s*:=", code)
    if len(proof) + len(disproof) != 1 or len(re.findall(r"\bOMA\.(solution|disproof)\b", code)) != 1:
        errors.append(f"must contain exactly one `theorem OMA.solution : type_of% @{target['decl']} := ...` "
                      f"or `theorem OMA.disproof : ¬ (type_of% @{target['decl']}) := ...`, and no other mention of them")
    polarity = "disproof" if disproof else "proof"
    theorem = "OMA." + ("disproof" if disproof else "solution")
elif ftype == "step":
    st = re.escape(target["statement"])
    proof = re.findall(r"\btheorem\s+OMA\.solution\s*:\s*" + st + r"\s*:=", code)
    disproof = re.findall(r"\btheorem\s+OMA\.disproof\s*:\s*¬\s*\(\s*" + st + r"\s*\)\s*:=", code)
    if len(proof) + len(disproof) != 1 or len(re.findall(r"\bOMA\.(solution|disproof)\b", code)) != 1:
        errors.append(f"must contain exactly one `theorem OMA.solution : {target['statement']} := ...` "
                      f"or `theorem OMA.disproof : ¬ ({target['statement']}) := ...`, and no other mention of them")
    if disproof and not Path(__file__).with_name("step-disproofs-enabled").is_file():
        errors.append("step disproof submissions are not enabled yet; file a false-step review report")
    polarity = "disproof" if disproof else "proof"
    theorem = "OMA." + ("disproof" if disproof else "solution")
elif ftype == "statement":
    ns = f"OMA.{ssan(pid)}"
    if not re.search(r"^namespace\s+" + re.escape(ns) + r"\s*$", code, re.M) or not re.search(r"^end\s+" + re.escape(ns) + r"\s*$", code, re.M):
        errors.append(f"the file must open `namespace {ns}` and close it with `end {ns}`")
    mains = re.findall(r"\btheorem\s+main\s*:(.*?):=\s*(by\s+sorry|sorry)\b", code, re.S)
    if len(mains) != 1 or len(re.findall(r"\btheorem\s+main\b", code)) != 1:
        errors.append("must contain exactly one `theorem main : <the statement> := by sorry`")
    elif re.fullmatch(r"\s*(sorry|True|False)\s*", mains[0][0]):
        errors.append("the statement of main is a placeholder: state the actual problem")
    elif trivially_true(mains[0][0]):
        # 29 Nov: statements "∀ n, a n = a n" and "∀ k, P → P" were merged and then "solved" (oeis-a340726, oeis-a387383)
        errors.append("the statement of main is trivially true (P → P, x = x): state the actual problem")
    elif _top_split(" ".join(mains[0][0].split()), "→")[-1].strip() in ("True", "(True)"):
        # 12 Dec: oeis-a201268 (main: ∀ n, 1 ≤ n → True) was merged and proved by `trivial`
        errors.append("the statement of main concludes True: state the actual problem")
    errors.extend(vacuity_issues(code))
    if len(re.findall(r"\bsorry\b", code)) != 1:
        errors.append("exactly one sorry is allowed: the body of main (definitions must be complete)")
    if re.search(r"\b(theorem|lemma)\s+(?!main\b)\S+", code):
        errors.append("only `theorem main` may be declared as a theorem (put no proofs in a statement file)")
    theorem = f"{ns}.main"
    out["module"] = f"OMAStatements.{ssan(pid)}"
else:  # reduction
    _OPEN, _CLOSE = "([{⟨⦃", ")]}⟩⦄"

    def _close_of(t, i):
        """Index of the bracket that closes t[i], or -1."""
        d = 0
        for j in range(i, len(t)):
            if t[j] in _OPEN: d += 1
            elif t[j] in _CLOSE:
                d -= 1
                if d == 0: return j
        return -1

    def _binder_at(t, i):
        if t[i] in "∀∃λΠ": return True
        if i > 0 and (t[i - 1].isalnum() or t[i - 1] in "_.'"): return False
        return any(t.startswith(w, i) and (i + len(w) == len(t) or not (t[i + len(w)].isalnum() or t[i + len(w)] in "_.'"))
                   for w in ("fun", "let", "have", "show"))

    def _split(t, ops):
        """t split at its top-level occurrences of ops: outside brackets and before any binder (whose body runs to the end)."""
        parts, d, last, i = [], 0, 0, 0
        while i < len(t):
            c = t[i]
            if c in _OPEN: d += 1
            elif c in _CLOSE: d -= 1
            elif d == 0:
                if _binder_at(t, i): break
                op = next((o for o in ops if t.startswith(o, i)), None)
                if op and not (op == "=" and (t[i + 1:i + 2] in (">", "=") or t[i - 1:i] in (":", "=", "<", ">", "!"))) \
                        and not (op in ("<", ">") and (t[i + 1:i + 2] == "=" or t[i - 1:i] in ("=", "-", "<"))):
                    parts.append((t[last:i].strip(), op)); last = i + len(op); i = last; continue
            i += 1
        parts.append((t[last:].strip(), None))
        return parts

    def _norm(t):
        t = " ".join(t.split())
        for a, b in (("<->", "↔"), ("->", "→"), ("/\\", "∧"), ("\\/", "∨"), ("!=", "≠")):
            t = t.replace(a, b)
        t = re.sub(r"\(\s*(\d+)\s*:\s*[^()]*\)", r"\1", t)  # (1 : ℕ) -> 1
        while t[:1] == "(" and _close_of(t, 0) == len(t) - 1:
            t = t[1:-1].strip()
        return t

    def _args(t):
        """Top-level space-separated words of an application `f a b`."""
        out, d, cur = [], 0, ""
        for c in t:
            if c in _OPEN: d += 1
            elif c in _CLOSE: d -= 1
            if c == " " and d == 0:
                if cur: out.append(cur)
                cur = ""
            else:
                cur += c
        return out + ([cur] if cur else [])

    def _triv(t, depth=0):
        """'T' plainly true, 'F' plainly false, '?' trivially decidable either way, None: not obviously trivial."""
        if depth > 60: return None
        t = _norm(t)
        rec = lambda s: _triv(s, depth + 1)
        if t in ("True", "⊤"): return "T"
        if t in ("False", "⊥"): return "F"
        # a leading ∀/∃ x, body: as trivial as its body (for a nonempty domain)
        m = re.match(r"^(∀|∃!|∃|Π)", t)
        if m:
            j, d = m.end(), 0
            while j < len(t) and not (t[j] == "," and d == 0):
                d += t[j] in _OPEN; d -= t[j] in _CLOSE; j += 1
            if j >= len(t): return None
            r = rec(t[j + 1:])
            return None if m.group(1) == "∃!" and r != "F" else r
        # (fun x => body) a: as trivial as the body, whatever x is
        if t[:1] == "(":
            j = _close_of(t, 0)
            inner = _norm(t[1:j]) if j > 0 else ""
            fm = re.match(r"^(fun|λ)\s[^=↦]*(=>|↦)\s*(.*)$", inner)
            if fm and t[j + 1:].strip(): return rec(fm.group(3))
        for ops in (("↔",), ("→",), ("∨",), ("∧",)):
            parts = [p for p, _ in _split(t, ops)]
            if len(parts) < 2: continue
            rs = [rec(p) for p in parts]
            if ops[0] == "↔":
                if len(parts) != 2: return None
                if _norm(parts[0]) == _norm(parts[1]): return "T"
                if rs[0] in ("T", "F") and rs[1] in ("T", "F"): return "T" if rs[0] == rs[1] else "F"
                return "?" if None not in rs else None
            if ops[0] == "→":
                *prem, concl = parts
                if rs[-1] == "T" or "F" in rs[:-1] or _norm(concl) in [_norm(p) for p in prem]: return "T"
                if all(r == "T" for r in rs[:-1]): return rs[-1]
                return "?" if None not in rs else None
            if ops[0] == "∨":
                if "T" in rs: return "T"
                if all(r == "F" for r in rs): return "F"
                return "?" if None not in rs else None
            if "F" in rs: return "F"
            if all(r == "T" for r in rs): return "T"
            return "?" if None not in rs else None
        if t[:1] == "¬":
            r = rec(t[1:])
            return {"T": "F", "F": "T"}.get(r, r)
        a = _args(t)
        if len(a) == 2 and a[0] in ("id", "Id", "Not"):
            r = rec(a[1])
            return {"T": "F", "F": "T"}.get(r, r) if a[0] == "Not" else r
        if len(a) == 3 and a[0] in ("Eq", "HEq", "Iff", "And", "Or"):
            if a[0] in ("Eq", "HEq"): return "T" if _norm(a[1]) == _norm(a[2]) else None
            return rec(f"({a[1]}) {dict(Iff='↔', And='∧', Or='∨')[a[0]]} ({a[2]})")
        rel = _split(t, ("==", "≠", "≤", "≥", "<=", ">=", "=", "<", ">"))
        if len(rel) == 2:
            (lhs, op), (rhs, _) = rel
            lhs, rhs = _norm(lhs), _norm(rhs)
            if lhs and lhs == rhs: return "F" if op in ("≠", "<", ">") else "T"
            closed = r"[\d\s+*()]+"
            if lhs and rhs and re.fullmatch(closed, lhs) and re.fullmatch(closed, rhs):
                # `**` (power) can make eval build a number with billions of digits (9**9**9**9) and hang the trusted
                # lint on the merger; a closed numeral comparison says nothing either way, so it is trivial ("?").
                if re.search(r"\*\s*\*", lhs) or re.search(r"\*\s*\*", rhs): return "?"
                try:
                    x, y = eval(lhs, {"__builtins__": {}}), eval(rhs, {"__builtins__": {}})
                except Exception:
                    return "?"
                v = {"==": x == y, "=": x == y, "≠": x != y, "≤": x <= y, "<=": x <= y, "≥": x >= y, ">=": x >= y, "<": x < y, ">": x > y}[op]
                return "T" if v else "F"
            if lhs and rhs and re.fullmatch(r"[\d\s+*()\-/%^]+", lhs) and re.fullmatch(r"[\d\s+*()\-/%^]+", rhs): return "?"
        return None

    def trivial_hypothesis(txt):
        """A hypothesis that is plainly true or false says nothing: its step would earn points for `rfl` (or never close).
        Text-level check of the obvious shapes (True/False combined with ∧ ∨ → ↔ ¬, x = x, Eq x x, closed numerals,
        id/fun wrappers, under ∀/∃); it cannot catch everything (`∀ n, n + 0 = n`), so a person still reviews
        reductions of famous problems."""
        return _triv(txt) is not None
    ns = ns_of(pid)
    if not re.search(r"^namespace\s+" + re.escape(ns) + r"\s*$", code, re.M) or not re.search(r"^end\s+" + re.escape(ns) + r"\s*$", code, re.M):
        errors.append(f"the file must open `namespace {ns}` and close it with `end {ns}`")
    hs = hypotheses(code)
    k = len(hs)
    if not 2 <= k <= 4 or sorted(hs) != list(range(1, k + 1)):
        errors.append("declare 2 to 4 hypotheses `def H1 : Prop := …`, `def H2 : Prop := …` (numbered from 1, no gaps)")
    for i, txt in hs.items():
        if re.search(r"type_of%|\bmain\b|\bH[1-9]\b", txt) or (target.get("decl") and target["decl"] in txt) or target["statement"] in txt:
            errors.append(f"H{i} may not mention the target, another hypothesis or main")
        if len(txt) > 2000:
            errors.append(f"H{i} is longer than 2000 characters")
        elif trivial_hypothesis(txt):
            errors.append(f"H{i} is trivially true or false (True, False, x = x, … → True): a reduction must split the target into real lemmas")
    if len(set(hs.values())) != len(hs):
        errors.append("two hypotheses are identical")
    others = re.findall(r"^\s*(?:noncomputable\s+)?(def|abbrev|structure|inductive|class|instance)\s+(\S+)", code, re.M)
    extra = [name for kind, name in others if not (kind == "def" and re.fullmatch(r"H[1-9]", name))]
    if extra:
        errors.append(f"only the H definitions may be declared (lemmas are fine): {', '.join(extra[:5])}")
    # A hypothesis can still be the target reached through a local Prop alias:
    #     private abbrev Tgt : Prop := <target>        def H1 : Prop := C -> Tgt
    # Proving H1 is proving the target, so the reduction moves nothing -- and the "H or not H"
    # shape (H1 := C -> Tgt, H2 := not C -> Tgt) is exactly what join.txt calls a split worth
    # nothing. Found in reductions/Erdos982.erdos_982.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean (merged
    # 2026-11); the same shape let open pull request #24229 pass while restating its target.
    # The alias can take other shapes (any modifier or @[simp], arguments, parentheses, `id`, a second alias, a
    # structure with the target as a field, several lines, `open … renaming H1 → Tgt`), so follow every local
    # definition: one whose body names the target, or a definition that does, is the target for this purpose.
    head_re = re.compile(r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:set_option\s+\S+\s+\S+\s+in\s+)*"
                         r"(?:(?:private|protected|noncomputable|partial|nonrec|scoped|local)\s+)*"
                         r"(def|abbrev|instance|structure|class|inductive|opaque|theorem|lemma|example|end|namespace|section|open|variable)\b"
                         r"[ \t]*([^\s:({\[⦃]*)", re.M)
    heads = list(head_re.finditer(code))
    local, htext = {}, {}
    for j, hm in enumerate(heads):
        kind, name = hm.group(1), hm.group(2)
        body = code[hm.end():heads[j + 1].start() if j + 1 < len(heads) else len(code)]
        if kind == "def" and re.fullmatch(r"H[1-9]", name):
            htext[int(name[1])] = body
        elif kind in ("def", "abbrev", "instance", "structure", "class", "inductive", "opaque") and name:
            local[name.split(".")[-1]] = body
    tgt_names = set()
    for full in [target["statement"], target.get("decl") or ""]:
        full = full.removeprefix("type_of% @").strip()
        parts = [x for x in full.split(".") if x]
        if parts:
            tgt_names |= {".".join(parts), ".".join(parts[-2:])}
            if parts[-1] != "main" and not re.fullmatch(r"H[1-9]", parts[-1]):
                tgt_names.add(parts[-1])
    for om in re.finditer(r"^[ \t]*open\s+([^\n]*)", code, re.M):
        opened = om.group(1)
        if any(len(parts) > 1 and re.search(r"(?<![\w'])" + re.escape(n.rsplit(".", 1)[0]) + r"(?![\w'])", opened)
               for n in tgt_names for parts in [n.split(".")]):
            tgt_names |= {n.rsplit(".", 1)[1] for n in tgt_names if "." in n}  # `open <its namespace>`: the bare name
        rm = re.match(r"\s*(\S+)\s+renaming\b(.*)", opened)
        if rm:
            for old, new in re.findall(r"([\w.']+)\s*(?:→|->)\s*([\w.']+)", rm.group(2)):
                local[new] = f"{rm.group(1)}.{old}"
    # A name made of [\w'] only is mentioned exactly when it is one of the text's maximal [\w'] runs, so those are a set
    # lookup; other names (dotted) keep the regex. 12 Dec: one regex per name per pass made a chain of 800 aliases
    # (19 KB) run for minutes on the trusted merger.
    plain = re.compile(r"[\w']+")
    def mentions(txt, names, runs=None):
        runs = set(plain.findall(txt)) if runs is None else runs
        return any((n in runs) if plain.fullmatch(n) else
                   re.search(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", txt) is not None for n in names)
    if len(local) > 300:
        errors.append("more than 300 local definitions in a reduction")
        local = {}
    # Which names each body mentions, computed once (bodies x names); the passes below are then set operations only.
    cands = tgt_names | set(local)
    deps = {}
    for name, body in local.items():
        runs = set(plain.findall(body))
        deps[name] = {n for n in cands if mentions(body, {n}, runs)}
    tainted, grew = set(), True
    while grew:
        grew = False
        for name in local:
            if name not in tainted and deps[name] & (tgt_names | tainted):
                tainted.add(name)
                grew = True
    for i in sorted(htext):
        via = sorted(n for n in tainted if mentions(htext[i], {n}))
        if via:
            errors.append(f"H{i} reaches the target through the local alias {', '.join(via[:3])} (a definition built "
                          "from the target): state each hypothesis itself, as a lemma easier than the target")
    chain = r"\s*→\s*".join(f"H{i}" for i in range(1, k + 1))
    tgt = re.escape(target["statement"])
    if k and len(re.findall(r"\btheorem\s+main\s*:\s*" + chain + r"\s*→\s*" + tgt + r"\s*:=", code)) != 1:
        errors.append(f"must contain exactly one `theorem main : {' → '.join(f'H{i}' for i in range(1, k + 1))} → {target['statement']} := ...`")
    theorem = f"{ns}.main"
    out["hypotheses"] = [hs[i] for i in sorted(hs)]
    out["module"] = module_of(pid)

if hasattr(signal, "SIGALRM"):
    signal.alarm(0)   # (the result is printed below: the backstop no longer applies)
ok = not errors
out.update(ok=ok, kind=target["kind"], polarity=polarity, theorem=theorem, imports=target["import"], errors=errors)
# The statement the submitted theorem must have, exactly as written in the file (tools/check.sh re-checks it from the
# root namespace: inside `theorem OMA.solution : ...` names resolve in namespace OMA first).
out["target"] = target.get("statement") or ""
if target.get("decl"):
    out["decl"] = target["decl"]
if target.get("prerequisite"):
    out["prerequisite"] = target["prerequisite"]
if target.get("reduction"):
    out["needsReduction"] = target["reduction"]
print(json.dumps(out, ensure_ascii=False))
sys.exit(0 if ok else 1)
