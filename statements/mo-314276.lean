import Mathlib

/-! # Decomposition of a Jacobi field along a lightlike geodesic
Source: https://mathoverflow.net/questions/314276

The literal parallel/normal decomposition fails for null directions. The
intrinsic replacement is the quotient by the parallel line: in a parallel
frame, a Jacobi equation is a linear second-order equation, and the curvature
endomorphism preserves the parallel line because it kills the geodesic
velocity. Hence it induces a unique equation on the quotient. -/
namespace OMA.S_mo_314276
abbrev V (n : ℕ) := ℝ × (Fin n → ℝ)
def metric {n : ℕ} (x y : V n) : ℝ := -x.1 * y.1 + ∑ i, x.2 i * y.2 i
def ZeroAcceleration {n : ℕ} (f : ℝ → V n) : Prop :=
  (∀ t, HasDerivAt f (deriv f t) t) ∧ ∀ t, HasDerivAt (deriv f) 0 t

/-- Failure of the literal split, and the canonical quotient evolution of the
Jacobi equation modulo the parallel direction. -/
theorem main :
  (¬ (∀ (n : ℕ), 1 ≤ n → ∀ γ J : ℝ → V n,
    ZeroAcceleration γ →
    (∀ t, deriv γ t ≠ 0 ∧ metric (deriv γ t) (deriv γ t) = 0) →
    ZeroAcceleration J →
    ∃ P N : ℝ → V n, (∀ t, J t = P t + N t) ∧
      (∀ t, ∃ a : ℝ, P t = a • deriv γ t) ∧
      (∀ t, metric (N t) (deriv γ t) = 0))) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) (A : ℝ → E →L[ℝ] E),
    (∀ t, A t v = 0) →
    let S := Submodule.span ℝ {v}
    let q := S.mkQ
    (∀ x y : E, q x = q y ↔ ∃ a : ℝ, x - y = a • v) ∧
    ∃ B : ℝ → (E ⧸ S) →ₗ[ℝ] (E ⧸ S),
      (∀ t x, B t (q x) = q (A t x)) ∧
      (∀ C : ℝ → (E ⧸ S) →ₗ[ℝ] (E ⧸ S),
        (∀ t x, C t (q x) = q (A t x)) → C = B) ∧
      (∀ J K : ℝ → E,
        (∀ t, HasDerivAt J (K t) t) →
        (∀ t, HasDerivAt K (-A t (J t)) t) →
        (∀ t, q (deriv J t) = q (K t)) ∧
        (∀ t, q (deriv K t) = -(B t (q (J t)))))) := by sorry
end OMA.S_mo_314276
