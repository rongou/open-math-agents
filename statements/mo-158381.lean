import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.S_mo_158381

/-!
# mo-158381: Second Derivative of the Riemannian Exponential Map

Given a real normed space `E` modeling a coordinate chart of a Riemannian manifold with
torsion-free affine connection `Γ : E → E →L[ℝ] E →L[ℝ] E` and exponential map `expX : E → E`
based at `x`, we formalize:
1. The pullback covariant Hessian `∇ d exp_x|_X (Y, Z)`, its symmetry, its geodesic radial
   vanishing characterization, and its zeroth-order vanishing at `X = 0` (`D² exp_x(0) = -Γ(x)`).
2. The exact first-order Taylor expansion of `∇ d exp_x|_{tX}(Y, Z)` at `t = 0` in arbitrary
   coordinates: `(d/dt)|_{t=0} (∇ d exp_x)|_{tX}(Y, Z) = (1/3)(R_x(X, Y)Z + R_x(X, Z)Y)`, together
   with the second covariant derivative `(D²/dt²)|_{t=0} (d exp_x|_{tX} Z) = (1/3) R_x(X, Z)X`.
3. The Jacobi equation for `J_Z(t) = d exp_x|_{tX}(tZ)` and the exact inhomogeneous Jacobi ODE
   satisfied by `K(t) = t² (∇ d exp_x)|_{tX}(Y, Z)` along `γ(t) = exp_x(tX)`.
4. For any `Γ`-compatible Riemannian metric `g`, the Green-function integral representation of
   `g(exp_x(X))(∇ d exp_x|_X(Y, Z), ξ)` over `[0, 1]` in terms of curvature and Jacobi fields.
-/

/-- The Riemann curvature tensor `(R_p(u, v)) w` of an affine connection `Γ` in a chart `E`. -/
noncomputable def riemannR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p u v w : E) : E :=
  fderiv ℝ Γ p u v w - fderiv ℝ Γ p v u w + Γ p u (Γ p v w) - Γ p v (Γ p u w)

/-- The covariant derivative `(∇_A R)_p(U, V) W` of the Riemann curvature tensor `riemannR Γ`. -/
noncomputable def covDerivR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p A U V W : E) : E :=
  fderiv ℝ (fun q => riemannR Γ q U V W) p A +
    Γ p A (riemannR Γ p U V W) -
    riemannR Γ p (Γ p A U) V W -
    riemannR Γ p U (Γ p A V) W -
    riemannR Γ p U V (Γ p A W)

/-- The covariant derivative `(D/dt) W(t) = W'(t) + Γ(γ(t))(γ'(t), W(t))` along a curve `γ`. -/
noncomputable def covDerivAlong {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ W : ℝ → E) (t : ℝ) : E :=
  deriv W t + Γ (γ t) (deriv γ t) (W t)

/-- The pullback covariant Hessian `(∇ d exp_x)|_X(Y, Z)` of `expX : E → E` with respect to `Γ`. -/
noncomputable def covHessExp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E) (X Y Z : E) : E :=
  fderiv ℝ (fun W => fderiv ℝ expX W Z) X Y +
    Γ (expX X) (fderiv ℝ expX X Y) (fderiv ℝ expX X Z)

/-- The Jacobi differential operator `(D²W/dt²) + R(W, γ') γ'` along a curve `γ`. -/
noncomputable def jacobiOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ W : ℝ → E) (t : ℝ) : E :=
  covDerivAlong Γ γ (covDerivAlong Γ γ W) t +
    riemannR Γ (γ t) (W t) (deriv γ t) (deriv γ t)

/-- The curvature-and-Jacobi-field forcing term in the inhomogeneous Jacobi equation for
`K(t) = t² (∇ d exp_x)|_{tX}(Y, Z)`. -/
noncomputable def secondVarForcing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ J_Y J_Z : ℝ → E) (t : ℝ) : E :=
  -(covDerivAlong Γ γ (fun s => riemannR Γ (γ s) (J_Y s) (deriv γ s) (J_Z s)) t +
    riemannR Γ (γ t) (J_Y t) (deriv γ t) (covDerivAlong Γ γ J_Z t) +
    covDerivR Γ (γ t) (J_Y t) (J_Z t) (deriv γ t) (deriv γ t) +
    riemannR Γ (γ t) (J_Z t) (covDerivAlong Γ γ J_Y t) (deriv γ t) +
    riemannR Γ (γ t) (J_Z t) (deriv γ t) (covDerivAlong Γ γ J_Y t))

/-- A map `expX : E → E` satisfies the radial geodesic equation for `Γ` if every ray
`t ↦ expX (t • V)` has zero covariant acceleration. -/
def IsRadialGeodesicMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E) : Prop :=
  ∀ V : E, ∀ t : ℝ,
    covDerivAlong Γ (fun s => expX (s • V)) (deriv (fun s => expX (s • V))) t = 0

/-- A bilinear form field `g : E → E →L[ℝ] E →L[ℝ] ℝ` is compatible with the connection `Γ`
if `∇ g = 0` everywhere. -/
def IsMetricCompatible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ p u v w : E, fderiv ℝ g p u v w = g p (Γ p u v) w + g p v (Γ p u w)

theorem main :
    -- Part 1: Symmetry, geodesic radial vanishing, and zeroth-order Taylor vanishing at 0
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E),
      (∀ p u w : E, Γ p u w = Γ p w u) →
      ContDiff ℝ 2 expX →
      (∀ X Y Z : E, covHessExp Γ expX X Y Z = covHessExp Γ expX X Z Y) ∧
      (∀ (V : E) (t : ℝ),
        covDerivAlong Γ (fun s => expX (s • V)) (deriv (fun s => expX (s • V))) t =
          covHessExp Γ expX (t • V) V V) ∧
      (fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E →
        IsRadialGeodesicMap Γ expX →
        ∀ Y Z : E, covHessExp Γ expX 0 Y Z = 0 ∧
          fderiv ℝ (fun W => fderiv ℝ expX W Z) 0 Y = -Γ (expX 0) Y Z)) ∧
    -- Part 2: Exact first-order Taylor expansion of ∇ d exp_x|_{tX}(Y, Z) at t = 0
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E),
      (∀ p u w : E, Γ p u w = Γ p w u) →
      ContDiff ℝ 1 Γ →
      ContDiff ℝ 3 expX →
      fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E →
      IsRadialGeodesicMap Γ expX →
      ∀ X Y Z : E,
        deriv (fun t : ℝ => covHessExp Γ expX (t • X) Y Z) 0 =
          ((1 : ℝ) / 3) • (riemannR Γ (expX 0) X Y Z + riemannR Γ (expX 0) X Z Y) ∧
        covDerivAlong Γ (fun t => expX (t • X))
          (covDerivAlong Γ (fun t => expX (t • X)) (fun t => fderiv ℝ expX (t • X) Z)) 0 =
          ((1 : ℝ) / 3) • riemannR Γ (expX 0) X Z X) ∧
    -- Part 3: Jacobi equation and inhomogeneous Jacobi ODE for K(t) = t² (∇ d exp_x)|_{tX}(Y, Z)
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E),
      (∀ p u w : E, Γ p u w = Γ p w u) →
      ContDiff ℝ 2 Γ →
      ContDiff ℝ 4 expX →
      fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E →
      IsRadialGeodesicMap Γ expX →
      ∀ X Y Z : E,
        let γ : ℝ → E := fun t => expX (t • X)
        let J_Y : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Y)
        let J_Z : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Z)
        let K : ℝ → E := fun t => (t ^ 2) • covHessExp Γ expX (t • X) Y Z
        J_Z 0 = 0 ∧
        covDerivAlong Γ γ J_Z 0 = Z ∧
        (∀ t : ℝ, jacobiOp Γ γ J_Z t = 0) ∧
        K 0 = 0 ∧
        covDerivAlong Γ γ K 0 = 0 ∧
        K 1 = covHessExp Γ expX X Y Z ∧
        (∀ t : ℝ, jacobiOp Γ γ K t = secondVarForcing Γ γ J_Y J_Z t)) ∧
    -- Part 4: Green-function integral representation of ∇ d exp_x|_X via curvature & Jacobi fields
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (expX : E → E),
      (∀ p u w : E, Γ p u w = Γ p w u) →
      (∀ p u v : E, g p u v = g p v u) →
      IsMetricCompatible Γ g →
      ContDiff ℝ 2 Γ →
      ContDiff ℝ 2 g →
      ContDiff ℝ 4 expX →
      fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E →
      IsRadialGeodesicMap Γ expX →
      ∀ (X Y Z ξ : E) (J_tilde : ℝ → E),
        let γ : ℝ → E := fun t => expX (t • X)
        let J_Y : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Y)
        let J_Z : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Z)
        ContDiff ℝ 2 J_tilde →
        (∀ t : ℝ, jacobiOp Γ γ J_tilde t = 0) →
        J_tilde 1 = 0 →
        covDerivAlong Γ γ J_tilde 1 = -ξ →
        g (expX X) (covHessExp Γ expX X Y Z) ξ =
          ∫ t in (0 : ℝ)..1, g (γ t) (secondVarForcing Γ γ J_Y J_Z t) (J_tilde t)) := by
  sorry

end OMA.S_mo_158381
