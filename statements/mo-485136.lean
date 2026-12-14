import Mathlib

namespace OMA.S_mo_485136

/-- A configuration of `n` points on `ℙ¹` (modeled by a type `α`) with equal parabolic weights `1/2`
is semistable iff no point has multiplicity strictly greater than `n / 2`. -/
def IsSemistable {α : Type} [DecidableEq α] {n : ℕ} (p : Fin n → α) : Prop :=
  ∀ x : α, 2 * (Finset.univ.filter (fun i => p i = x)).card ≤ n

/-- A configuration is strictly semistable iff it is semistable and some point has multiplicity
exactly `n / 2`. -/
def IsStrictlySemistable {α : Type} [DecidableEq α] {n : ℕ} (p : Fin n → α) : Prop :=
  IsSemistable p ∧ ∃ x : α, 2 * (Finset.univ.filter (fun i => p i = x)).card = n

/-- For `n` points on `ℙ¹` with equal weight `1/2` (`n > 5`):
1. If `n` is odd, the strictly semistable locus in `(ℙ¹)^n` is empty.
2. If `n = 2m` is even (`m ≥ 3`), the strictly semistable locus is nonempty (for any nontrivial `α`),
   and every strictly semistable configuration lies in a diagonal stratum `{p | ∀ i j ∈ I, p i = p j}`
   with `I.card = m`, whose codimension in `(ℙ¹)^n` is `m - 1`.
   In particular, for `n = 6` the codimension is `2 < 3` (answering the question in the negative),
   whereas for all even `n ≥ 8` the codimension is `n / 2 - 1 ≥ 3`. -/
theorem main :
    (∀ (α : Type) [DecidableEq α] (n : ℕ), Odd n →
      ∀ p : Fin n → α, ¬ IsStrictlySemistable p) ∧
    (∀ (α : Type) [DecidableEq α] [Nontrivial α] (m : ℕ), 3 ≤ m →
      (∃ p : Fin (2 * m) → α, IsStrictlySemistable p) ∧
      (∀ p : Fin (2 * m) → α, IsStrictlySemistable p →
        ∃ I : Finset (Fin (2 * m)), I.card = m ∧ ∀ i ∈ I, ∀ j ∈ I, p i = p j)) ∧
    (∀ m : ℕ, 3 ≤ m → (m - 1 ≥ 3 ↔ 2 * m ≥ 8)) := by
  sorry

end OMA.S_mo_485136
