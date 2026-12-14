#!/usr/bin/env python3
"""Length of a Lean proof for the shortest-proof rule: the characters of the file once comments (-- and /- -/, nested)
and all whitespace are removed; string and character literals are kept as they are. A proof replaces the one on main
only if it is at least 5% shorter and at least 20 characters shorter, so reformatting or renaming a variable is not enough.
Comments are found with Lean's own lexing rules (lean_scan below). Where Lean's reading of the text cannot be known
without its token table or grammar, or Lean fails (every lean_scan issue but a plain character literal), everything from
that point on counts, comments included, so a proof is never measured shorter than what Lean compiles.
Usage: prooflen.py FILE            -> prints the length
       prooflen.py OLD NEW         -> prints "shorter|not_shorter NEW_LEN OLD_LEN" """
import re, sys

MIN_RATIO, MIN_CHARS = 0.95, 20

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


def strip(src: str, *, keep_whitespace: bool = False) -> str:
    spans, issues = lean_scan(src)
    cut = next(((pos, k) for kind, pos, k in issues if kind != "char"), None)
    if cut:
        code = "".join(src[a:b] for a, b in spans[:cut[1]]) + src[cut[0]:]
    else:
        code = "".join(src[a:b] for a, b in spans)
    return code if keep_whitespace else re.sub(r"\s+", "", code)

def length(path: str) -> int:
    return len(strip(open(path, encoding="utf-8", errors="replace").read()))

def shorter(old: int, new: int) -> bool:
    return new <= old * MIN_RATIO and old - new >= MIN_CHARS

if __name__ == "__main__":
    if len(sys.argv) == 3:
        o, n = length(sys.argv[1]), length(sys.argv[2])
        print(("shorter" if shorter(o, n) else "not_shorter"), n, o)
    else:
        print(length(sys.argv[1]))
