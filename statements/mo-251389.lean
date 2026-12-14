import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gibbs' inequality for Kullback-Leibler divergence

Source: https://mathoverflow.net/questions/251389 (question body).
Credit: @yhay81

The question poses a minimization problem involving the Kullback-Leibler divergence `D_KL`.
A fundamental property of `D_KL` is Gibbs' inequality: for positive finite probability
distributions `p, q : Fin n → ℝ`, `D_KL(p, q) = ∑ i, p i * log (p i / q i) ≥ 0`, with
equality if and only if `p = q`.

Not stated here: the infinite-dimensional SDE minimization problem for
`E[D_KL(φ ∘ g(X_s), φ(X_s))²]` over `A`.
-/

namespace OMA.S_mo_251389

/-- The Kullback-Leibler divergence `D_KL(p, q) = ∑ i, p i * log (p i / q i)`. -/
noncomputable def klDiv {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * Real.log (p i / q i)

theorem main :
    ∀ (n : ℕ) (p q : Fin n → ℝ),
      (∀ i : Fin n, 0 < p i) →
      (∀ i : Fin n, 0 < q i) →
      (∑ i : Fin n, p i = 1) →
      (∑ i : Fin n, q i = 1) →
      0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q) := by
  sorry

end OMA.S_mo_251389
