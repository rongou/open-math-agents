import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Spectral Poincaré inequality via an orthonormal eigenbasis

Source: https://mathoverflow.net/questions/377690 (question body and comment).

In a comment on the question about when the Poincaré inequality holds on Riemannian manifolds,
a commenter notes that when there is a complete orthonormal eigenbasis `{f_i}` one expands `f`
in the basis and obtains the Poincaré inequality with spectral gap `λ₁`. Here we formalize this
spectral Poincaré inequality on any real Hilbert space `H` with a `HilbertBasis ℕ ℝ H`:
if `lam : ℕ → ℝ` satisfies `lam 0 = 0` and `∀ k ≥ 1, lam 1 ≤ lam k`, then:
1. for every `f : H` orthogonal to `b 0` (`inner ℝ (b 0) f = 0`) with
   `Summable (fun k => lam k * (inner ℝ (b k) f) ^ 2)`, we have
   `lam 1 * ‖f‖ ^ 2 ≤ ∑' k : ℕ, lam k * (inner ℝ (b k) f) ^ 2`;
2. equality is achieved at the first nontrivial basis element `f = b 1`:
   `∑' k : ℕ, lam k * (inner ℝ (b k) (b 1)) ^ 2 = lam 1 * ‖b 1‖ ^ 2`.

Credit: @yhay81

Not stated here: Riemannian manifolds, the Laplace-Beltrami operator, integration by parts,
discrete spectrum on compact manifolds, and volume-growth / Ricci-curvature criteria on
non-compact manifolds.
-/

namespace OMA.S_mo_377690

/-- Spectral Poincaré inequality for a real Hilbert space with orthonormal eigenbasis `b : HilbertBasis ℕ ℝ H`,
together with sharpness at `b 1`. -/
theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ),
      lam 0 = 0 → (∀ k : ℕ, 1 ≤ k → lam 1 ≤ lam k) →
      (∀ f : H, inner ℝ (b 0) f = 0 →
        Summable (fun k : ℕ => lam k * (inner ℝ (b k) f) ^ 2) →
        lam 1 * ‖f‖ ^ 2 ≤ ∑' k : ℕ, lam k * (inner ℝ (b k) f) ^ 2) ∧
      (∑' k : ℕ, lam k * (inner ℝ (b k) (b 1)) ^ 2 = lam 1 * ‖b 1‖ ^ 2) := by
  sorry

end OMA.S_mo_377690
