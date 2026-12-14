import Mathlib

namespace OMA.S_mo_306020

/--
MathOverflow 306020: Harder-Narasimhan filtration for the endomorphism bundle.

1. (Answer 1) For a Harder-Narasimhan filtration with strictly decreasing slopes
   `μ : Fin n → ℝ`, every nonzero subbundle `F ⊆ End(E)/W_0` has a finite filtration
   whose nonzero successive quotients inject into `W_i / W_{i-1}` (`i ≥ 1`) and hence
   have slope bounded above by `μ l - μ k` for some `k < l`. By additivity of degree
   and rank in short exact sequences, `μ(F) = (∑ d_j) / (∑ r_j) < 0`.
2. (Answer 0) The refinement condition `max_k (μ_{k+i} - μ_k) < min_k (μ_{k+i-1} - μ_k)`
   required for the piecewise HN refinements of `W_i / W_{i-1}` to fit together into a
   decreasing filtration fails in general for strictly decreasing slopes (e.g. `n = 4`).
-/
theorem main :
    (∀ (n m : ℕ) (μ : Fin n → ℝ) (_ : StrictAnti μ)
      (d : Fin m → ℝ) (r : Fin m → ℕ)
      (_ : 0 < ∑ j : Fin m, r j)
      (_ : ∀ j : Fin m, r j = 0 → d j = 0)
      (_ : ∀ j : Fin m, 0 < r j → ∃ k l : Fin n, k < l ∧ d j / (r j : ℝ) ≤ μ l - μ k),
      (∑ j : Fin m, d j) / ((∑ j : Fin m, r j : ℕ) : ℝ) < 0) ∧
    (∃ (n : ℕ) (μ : Fin n → ℝ), StrictAnti μ ∧
      ∃ (k₁ l₁ k₂ l₂ : Fin n),
        l₁.val = k₁.val + 2 ∧ l₂.val = k₂.val + 1 ∧
        μ l₂ - μ k₂ < μ l₁ - μ k₁) := by
  sorry

end OMA.S_mo_306020
