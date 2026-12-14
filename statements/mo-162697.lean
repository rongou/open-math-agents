import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Complete Gradient Shrinking Ricci Solitons with Nonnegative Ricci Curvature

We formalize the mathematical structure and negative answer to the question of whether
every complete noncompact gradient shrinking Ricci soliton with nonnegative Ricci curvature
must be a product of a positive Einstein manifold and a Euclidean Gaussian shrinker:
1. Hamilton's conservation law: along any integral curve satisfying the contracted Bianchi
   relation `R' = 2 * Ric(grad f, grad f)` and the soliton equation `Ric + Hess f = lam * g`,
   the quantity `R + |grad f|^2 - 2 * lam * f` is constant.
2. Product soliton theorem: the Riemannian product of any two shrinking solitons with
   nonnegative Ricci curvature is again a shrinking soliton with nonnegative Ricci curvature;
   moreover, if the first factor is non-Einstein (`exists u, Ric_1(u, u) != lam * g_1(u, u)`
   and `Ric_1(u, u) != 0`), then the product cannot have Ricci eigenvalues confined to `{0, lam}`.
3. Explicit Euclidean Gaussian shrinker on `Fin k -> R`: `f(x) = (lam / 2) * |x|^2` has
   `grad f(x) = lam * x`, `Hess f = lam * g_Eucl`, `Ric = 0`, and exact Hamilton conservation
   `0 + |grad f(x)|^2 - 2 * lam * f(x) = 0`.
4. Explicit non-product counterexample construction: taking the product of a non-Einstein
   strictly positive-Ricci shrinking soliton factor (`Ric_0(e_1, e_1) = (lam / 2) * g_0(e_1, e_1)`,
   `Hess f_0(e_1, e_1) = (lam / 2) * g_0(e_1, e_1)`) with the 1D Gaussian shrinker yields a
   noncompact shrinking soliton with `Ric >= 0`, a flat Euclidean direction (`Ric = 0`),
   and a direction with `0 < Ric(u, u) < lam * g(u, u)`, proving it is not a product of a
   positive Einstein manifold and a Gaussian shrinker.
-/

namespace OMA.S_mo_162697

/-- A symmetric bilinear form on a real vector space. -/
def IsSymmBilinear {V : Type} [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ) : Prop :=
  (∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y) ∧
  (∀ (c : ℝ) x y, B (c • x) y = c * B x y) ∧
  (∀ x y, B x y = B y x)

/-- Positive definiteness of a metric tensor `g`. -/
def IsPosDef {V : Type} [Zero V] (g : V → V → ℝ) : Prop :=
  ∀ x : V, x ≠ 0 → 0 < g x x

/-- Nonnegative Ricci curvature: `Ric(x, x) >= 0` for all tangent vectors `x`. -/
def HasNonnegRicci {V : Type} (Ric : V → V → ℝ) : Prop :=
  ∀ x : V, 0 ≤ Ric x x

/-- The gradient shrinking Ricci soliton equation `Ric + Hess_f = lam * g`. -/
def IsShrinkingSoliton {V : Type} (lam : ℝ) (g Ric HessF : V → V → ℝ) : Prop :=
  0 < lam ∧ ∀ x y : V, Ric x y + HessF x y = lam * g x y

/-- An Einstein-product soliton has Ricci eigenvalues confined to `{0, lam}` on every vector:
either `Ric(x, x) = 0` (Euclidean factor) or `Ric(x, x) = lam * g(x, x)` (positive Einstein). -/
def HasEinsteinProductRicci {V : Type} (lam : ℝ) (g Ric : V → V → ℝ) : Prop :=
  ∀ x : V, Ric x x = 0 ∨ Ric x x = lam * g x x

/-- Direct sum of two bilinear forms on `V₁ × V₂`. -/
def prodBilinear {V₁ V₂ : Type} (B₁ : V₁ → V₁ → ℝ) (B₂ : V₂ → V₂ → ℝ) :
    (V₁ × V₂) → (V₁ × V₂) → ℝ :=
  fun u v => B₁ u.1 v.1 + B₂ u.2 v.2

/-- Standard Euclidean inner product on `Fin k → ℝ`. -/
def euclDot (k : ℕ) (u v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, u i * v i

/-- The Gaussian shrinker potential `f(x) = (lam / 2) * |x|^2` on `Fin k → ℝ`. -/
noncomputable def gaussianPotential (k : ℕ) (lam : ℝ) (x : Fin k → ℝ) : ℝ :=
  (lam / 2) * euclDot k x x

/-- Explicit non-Einstein positive-Ricci shrinking soliton tensor data on `ℝ × ℝ`
with eigenvalues `(lam / 2, 3 * lam / 2)` for `Ric` and `(lam / 2, -(lam / 2))` for `Hess`. -/
noncomputable def nonEinsteinRic (lam : ℝ) (u v : ℝ × ℝ) : ℝ :=
  (lam / 2) * (u.1 * v.1) + (3 * lam / 2) * (u.2 * v.2)

/-- Matching Hessian tensor `Hess_f = lam * g - Ric` for the non-Einstein factor. -/
noncomputable def nonEinsteinHess (lam : ℝ) (u v : ℝ × ℝ) : ℝ :=
  (lam / 2) * (u.1 * v.1) - (lam / 2) * (u.2 * v.2)

/-- Standard inner product on the `ℝ × ℝ` factor. -/
def stdR2Dot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

theorem main :
    -- Part 1: Hamilton's soliton conservation law along any curve
    (∀ (lam R₀ f₀ gNormSq : ℝ) (R_val f_val gradSq : ℝ → ℝ),
      (∀ t, ∃ dR df dg,
        (∀ h, R_val (t + h) - R_val t = dR * h) ∧
        (∀ h, f_val (t + h) - f_val t = df * h) ∧
        (∀ h, gradSq (t + h) - gradSq t = dg * h) ∧
        dR + dg = 2 * lam * df) →
      R_val 0 = R₀ → f_val 0 = f₀ → gradSq 0 = gNormSq →
      ∀ t : ℝ, R_val t + gradSq t - 2 * lam * f_val t = R₀ + gNormSq - 2 * lam * f₀) ∧
    -- Part 2: General product soliton theorem and non-Einstein obstruction
    (∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
      (lam : ℝ) (g₁ Ric₁ H₁ : V₁ → V₁ → ℝ) (g₂ Ric₂ H₂ : V₂ → V₂ → ℝ),
      IsSymmBilinear g₁ → IsSymmBilinear Ric₁ → IsSymmBilinear H₁ →
      IsSymmBilinear g₂ → IsSymmBilinear Ric₂ → IsSymmBilinear H₂ →
      IsPosDef g₁ → IsPosDef g₂ →
      HasNonnegRicci Ric₁ → HasNonnegRicci Ric₂ →
      IsShrinkingSoliton lam g₁ Ric₁ H₁ → IsShrinkingSoliton lam g₂ Ric₂ H₂ →
      IsSymmBilinear (prodBilinear g₁ g₂) ∧
      IsPosDef (prodBilinear g₁ g₂) ∧
      HasNonnegRicci (prodBilinear Ric₁ Ric₂) ∧
      IsShrinkingSoliton lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂) (prodBilinear H₁ H₂) ∧
      ((∃ u : V₁, Ric₁ u u ≠ 0 ∧ Ric₁ u u ≠ lam * g₁ u u) →
        ¬ HasEinsteinProductRicci lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂))) ∧
    -- Part 3: Explicit Euclidean Gaussian shrinker on `Fin k → ℝ`
    (∀ (k : ℕ) (lam : ℝ), 0 < lam →
      IsSymmBilinear (euclDot k) ∧
      IsPosDef (euclDot k) ∧
      HasNonnegRicci (fun _ _ : Fin k → ℝ => 0) ∧
      IsShrinkingSoliton lam (euclDot k) (fun _ _ => 0) (fun u v => lam * euclDot k u v) ∧
      (∀ x : Fin k → ℝ,
        0 + euclDot k (lam • x) (lam • x) - 2 * lam * gaussianPotential k lam x = 0)) ∧
    -- Part 4: Explicit non-Einstein `Ric >= 0` product counterexample `(R^2 x R^1)`
    (∀ (lam : ℝ), 0 < lam →
      let gP := prodBilinear stdR2Dot (euclDot 1)
      let ricP := prodBilinear (nonEinsteinRic lam) (fun _ _ : Fin 1 → ℝ => 0)
      let hessP := prodBilinear (nonEinsteinHess lam) (fun u v : Fin 1 → ℝ => lam * euclDot 1 u v)
      IsPosDef gP ∧
      HasNonnegRicci ricP ∧
      IsShrinkingSoliton lam gP ricP hessP ∧
      (∃ v_flat : (ℝ × ℝ) × (Fin 1 → ℝ), v_flat ≠ 0 ∧ ricP v_flat v_flat = 0) ∧
      (∃ v_pos : (ℝ × ℝ) × (Fin 1 → ℝ),
        0 < ricP v_pos v_pos ∧ ricP v_pos v_pos < lam * gP v_pos v_pos) ∧
      ¬ HasEinsteinProductRicci lam gP ricP) := by
  sorry

end OMA.S_mo_162697
