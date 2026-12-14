import Mathlib

/-!
# Upper bounds on the entrywise 1,1 norm versus the Frobenius norm

Source: https://mathoverflow.net/questions/511509
Credit: @chenran818

For an `M x M` real matrix `A`: `l11 A` is the sum of the absolute values of all entries (the
entrywise 1,1-norm), `frobSq A` is the sum of the squared entries (the squared Frobenius norm),
and `suppSize A` is the number of nonzero entries of `A`.

The question asks for an upper bound on the ratio `R = l11 A / sqrt (frobSq A)` for `A = P - Q`
the difference of two rank-`K` projection matrices, and records the trivial bound `R <= M` together
with the sharper `R <= sqrt (2 * K)` for coordinate projections.  `main` states the general
support bound `(l11 A) ^ 2 <= suppSize A * frobSq A` (so `R <= sqrt (suppSize A)`, the support
size being the controlling quantity), its consequence the trivial bound `(l11 A) ^ 2 <= M * M *
frobSq A`, and the coordinate-projection bound `(l11 (P - Q)) ^ 2 <= 2 * K * frobSq (P - Q)`.
-/

namespace OMA.S_mo_511509

open Matrix

/-- Entrywise 1,1-norm: the sum of the absolute values of all entries. -/
noncomputable def l11 {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ∑ p : Fin M × Fin M, |A p.1 p.2|

/-- Squared Frobenius norm: the sum of the squares of all entries. -/
noncomputable def frobSq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ∑ p : Fin M × Fin M, (A p.1 p.2) ^ 2

/-- Number of nonzero entries of a matrix. -/
noncomputable def suppSize {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℕ :=
  (Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)).card

/-- A coordinate projection of rank `K`: a `0`/`1` diagonal matrix with support `S` of size `K`. -/
def IsCoordProj {M : ℕ} (K : ℕ) (P : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∃ S : Finset (Fin M), S.card = K ∧ ∀ i j : Fin M, P i j = if i = j ∧ i ∈ S then (1:ℝ) else 0

theorem main : ∀ (M : ℕ),
    (∀ A : Matrix (Fin M) (Fin M) ℝ, (l11 A) ^ 2 ≤ (suppSize A : ℝ) * frobSq A) ∧
    (∀ A : Matrix (Fin M) (Fin M) ℝ, (l11 A) ^ 2 ≤ ((M : ℝ) * M) * frobSq A) ∧
    (∀ (K : ℕ) (P Q : Matrix (Fin M) (Fin M) ℝ),
        IsCoordProj K P → IsCoordProj K Q →
          (l11 (P - Q)) ^ 2 ≤ (2 * (K : ℝ)) * frobSq (P - Q)) := by
  sorry

end OMA.S_mo_511509
