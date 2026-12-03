import Mathlib

/-!
# Exact finite Mallows partition function normalization

Soumik Pal, *Limiting partition function for the Mallows model: a conjecture
and partial evidence*, Section 1, equation (6), exact finite identities.
https://arxiv.org/abs/2406.18855

The averaged permutation product of the Schrödinger bridge density equals the
averaged Gibbs weight multiplied by a single factor depending on the grid
values of the potential. The grid consists of i/n for i from 1 through n.
-/

namespace OMA.S_arxiv_2406_18855

open scoped BigOperators

noncomputable def grid {n : ℕ} (i : Fin n) : ℝ := ((i.val : ℝ) + 1) / n

noncomputable def partition (n : ℕ) (c : ℝ → ℝ → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), Real.exp (-∑ i : Fin n, c (grid i) (grid (σ i)))) /
    (n.factorial : ℝ)

theorem main : ∀ (n : ℕ) (c : ℝ → ℝ → ℝ) (a : ℝ → ℝ),
    let ρ := fun x y => Real.exp (-c x y - a x - a y)
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ρ (grid i) (grid (σ i))) /
        (n.factorial : ℝ) =
      (∑ σ : Equiv.Perm (Fin n), Real.exp
        (-(∑ i : Fin n, c (grid i) (grid (σ i))) - 2 * ∑ i : Fin n, a (grid i))) /
        (n.factorial : ℝ) ∧
    (∑ σ : Equiv.Perm (Fin n), Real.exp
        (-(∑ i : Fin n, c (grid i) (grid (σ i))) - 2 * ∑ i : Fin n, a (grid i))) /
        (n.factorial : ℝ) =
      partition n c * Real.exp (-2 * ∑ i : Fin n, a (grid i)) := by
  sorry

end OMA.S_arxiv_2406_18855
