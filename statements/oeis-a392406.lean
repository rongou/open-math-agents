import Mathlib

/-!
# A392406: termination of the runs-resistance extension process

Source: https://oeis.org/A392406 , https://oeis.org/A392406/a392406.py.txt
Credit: @markbentzjr

For a finite sequence, its runs-resistance is the number of iterations of the run-length
encoding operation needed to reach a singleton. A seed sequence is extended repeatedly by
appending the runs-resistance of the whole current sequence. The OEIS page conjectures that the
stopping criterion used in its Python program is sufficient for every seed sequence: no other
stopping criteria are necessary, and consequently no cycle of period greater than one appears.

Conventions:
- Seed entries are integers, as in the source. Computed extension entries are natural-number
  resistance counts cast to `ℤ`.
- The runs-resistance of a singleton is `0`. For a sequence of length at least two, forming its
  first list of run lengths counts as the first application, exactly as in the source program.
  The empty sequence is outside the intended domain and is assigned resistance `0`.
- `compressedResistance` uses explicit fuel only to keep the recursion structural. The fuel
  `2 * l.length` is sufficient: compression never increases the number of runs, and if it ever
  fails to decrease the length of a non-singleton list, all adjacent entries of the previous
  list were different; the next compressed list therefore consists entirely of ones and one
  further compression is a singleton. Thus the length reaches `1` within `2 * l.length` steps.
- `StoppingCriterion` is the criterion in the OEIS Python program literally: the sequence has
  length greater than two, its last two entries are equal, and the run-length list of the
  sequence with its final entry removed is either a singleton or ends with a strict increase.
- The existential index `k` counts extension steps. Since the source program checks the stopping
  criterion before appending a new entry, `k = 0` is allowed for a seed already in terminal form.
- This file formalizes the termination conjecture itself. It does not formalize the separate
  unproved lower bound `a(n) ≥ 3 * n - 18` mentioned on the OEIS page.
-/

namespace OMA.S_oeis_a392406

/-- Auxiliary run-length encoder. The current value and the length of the current run are
carried in the second and third arguments. -/
def runLengthsAux {α : Type*} [DecidableEq α] : List α → α → ℕ → List ℕ
  | [], _, count => [count]
  | x :: xs, current, count =>
      if x = current then
        runLengthsAux xs current (count + 1)
      else
        count :: runLengthsAux xs x 1

/-- The positive lengths of the maximal constant blocks of a finite sequence. -/
def runLengths {α : Type*} [DecidableEq α] : List α → List ℕ
  | [] => []
  | x :: xs => runLengthsAux xs x 1

/-- Iterate run-length compression of a compressed list, with fuel as the first argument.
The result is the number of iterations performed before reaching a list of length at most one. -/
def compressedResistanceAux : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, l =>
      if l.length ≤ 1 then
        0
      else
        1 + compressedResistanceAux fuel (runLengths l)

/-- The number of further run-length compressions needed to reach a singleton. -/
def compressedResistance (l : List ℕ) : ℕ :=
  compressedResistanceAux (2 * l.length) l

/-- The runs-resistance of an integer sequence, following the source program on its intended
nonempty domain. -/
def runsResistance (s : List ℤ) : ℕ :=
  if s.length ≤ 1 then
    0
  else
    1 + compressedResistance (runLengths s)

/-- Append the next runs-resistance extension to the current sequence. -/
def extendOnce (s : List ℤ) : List ℤ :=
  s ++ [(runsResistance s : ℤ)]

/-- The terminal shape required of the run lengths of the sequence with its last entry removed:
either there is only one run, or the final two run lengths strictly increase. -/
def TerminalRunShape (l : List ℕ) : Prop :=
  l.length = 1 ∨
    (2 ≤ l.length ∧ l.getD (l.length - 2) 0 < l.getD (l.length - 1) 0)

/-- The exact stopping criterion used by the OEIS Python program. -/
def StoppingCriterion (s : List ℤ) : Prop :=
  2 < s.length ∧
    s.getD (s.length - 1) 0 = s.getD (s.length - 2) 0 ∧
      TerminalRunShape (runLengths (s.dropLast))

/-- The conjecture: every nonempty integer seed eventually reaches the standard stopping
criterion under repeated runs-resistance extension. -/
theorem main : ∀ seed : List ℤ, 1 ≤ seed.length →
    ∃ k : ℕ, StoppingCriterion ((extendOnce^[k]) seed) := by
  sorry

end OMA.S_oeis_a392406
