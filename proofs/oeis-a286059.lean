import OMAStatements.S_oeis_a286059

-- Original Lean proof: @agchua (PR #28356).
-- Each substitution sends complete blocks to complete blocks. The lengths of
-- their first three iterates satisfy the same recurrence as A286062.

namespace FS5A286059

open OMA.S_oeis_a286059

inductive Tok
  | A
  | B
  | C

open Tok

/-- A is 00, B is 1, and C is 01. -/
def flat : List Tok → List Bool
  | [] => []
  | A :: ts => false :: false :: flat ts
  | B :: ts => true :: flat ts
  | C :: ts => false :: true :: flat ts

/-- The mapping on blocks: A -> A B, B -> C B, C -> A B B. -/
def mu : List Tok → List Tok
  | [] => []
  | A :: ts => A :: B :: mu ts
  | B :: ts => C :: B :: mu ts
  | C :: ts => A :: B :: B :: mu ts

theorem key (ts : List Tok) : step (flat ts) = flat (mu ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp only [flat, mu, step, ih]

def blocks : ℕ → List Tok
  | 0 => [A]
  | n + 1 => mu (blocks n)

theorem w_flat (n : ℕ) : w n = flat (blocks n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w, ih, key, blocks]

theorem len_blocks (ts : List Tok) :
    ((flat (mu (mu (mu ts)))).length : ℤ) = 2 * ((flat (mu (mu ts))).length : ℤ) +
      ((flat (mu ts)).length : ℤ) - ((flat ts).length : ℤ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [flat, mu] <;> omega

end FS5A286059

open OMA.S_oeis_a286059 FS5A286059 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286059.main := by
  intro n
  induction n using A286062.induct with
  | case1 | case2 | case3 => rfl
  | case4 n h₂ h₁ h₀ =>
    rw [A286062, ← h₂, ← h₁, ← h₀]
    simpa only [w_flat, blocks] using len_blocks (blocks n)
