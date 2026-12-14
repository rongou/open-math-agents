import Mathlib

/-!
# First rank loss under random free extensions on lines

Source: https://mathoverflow.net/questions/201527/matroid-rank-decay
Credit: @by14

The process starts at the uniform matroid on `n` labels of rank `m`. At each step
it picks a receiver and two distinct other labels uniformly. It deletes the
receiver and places it freely on the flat spanned by the two parents. Ordering
the parents gives each unordered parent pair exactly two equally likely choices.

The finite-horizon recursion gives the expected time to the first rank loss,
capped at the horizon. Its supremum is the mean asked for in the source. The
two explicit bounds hold throughout the requested range. For each fixed
`m ≥ 3`, their common exponential rate as `n` grows is 4.
-/

namespace OMA.S_mo_201527

open scoped BigOperators

abbrev RankState (n : ℕ) := Finset (Fin n) → ℕ

/-- A move records the receiver, first parent and second parent, in that order. -/
abbrev Move (n : ℕ) :=
  {p : Fin n × Fin n × Fin n //
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

def uniform (m n : ℕ) : RankState n := fun A => min m A.card

/-- For a set containing the new point, its rank increases over the remainder
by one precisely when the two parents are not both in the remainder's closure. -/
def update {n : ℕ} (R : RankState n) (p : Move n) (A : Finset (Fin n)) : ℕ :=
  let z := p.val.1
  let x := p.val.2.1
  let y := p.val.2.2
  if z ∈ A then
    let B := A.erase z
    min (R B + 1) (R (insert x (insert y B)))
  else R A

noncomputable def average {n : ℕ} (f : Move n → ℝ) : ℝ :=
  (∑ p, f p) / (Fintype.card (Move n) : ℝ)

/-- Expected value of the smaller of the horizon and the first passage time
from the given state to rank below the original rank `m`. -/
noncomputable def cappedMean {n : ℕ} (m : ℕ) : ℕ → RankState n → ℝ
  | 0, _ => 0
  | t + 1, R =>
      if R Finset.univ < m then 0
      else 1 + average (fun p => cappedMean m t (update R p))

noncomputable def lowerEstimate (m n : ℕ) : ℝ :=
  (Nat.choose (2*n - 4) (n - 2) : ℝ) /
    (32 * (2 * (n : ℝ)^4)^(m - 1) * (2 * (n : ℝ))^(m - 3))

noncomputable def upperEstimate (m n : ℕ) : ℝ :=
  (n : ℝ) * (m - 2 : ℕ) * Nat.choose (2*n - 3) (n - 2) /
    Nat.choose (n + m - 4) (m - 3)

theorem main :
    ∀ m n : ℕ, 2 < m → m < n →
    ∃ μ : ℝ, IsLUB (Set.range (fun t => cappedMean m t (uniform m n))) μ ∧
      lowerEstimate m n ≤ μ ∧ μ ≤ upperEstimate m n := by
  sorry

end OMA.S_mo_201527
