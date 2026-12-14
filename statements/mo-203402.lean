import Mathlib

namespace OMA.S_mo_203402

/-- The warping function `f(x) = 2 + cos(x)` for the Lorentzian metric `dx² - f(x)² dy²` on `ℝ²`. -/
noncomputable def warp (x : ℝ) : ℝ := 2 + Real.cos x

/-- The smooth Lorentzian metric `g_{(x,y)}((a₁, b₁), (a₂, b₂)) = a₁ a₂ - (2 + cos x)² b₁ b₂`
on the simply-connected 2-manifold `ℝ × ℝ`. -/
noncomputable def lorentzMetric (p w₁ w₂ : ℝ × ℝ) : ℝ :=
  w₁.1 * w₂.1 - (warp p.1) ^ 2 * (w₁.2 * w₂.2)

/-- A `C³` isometry of `(ℝ × ℝ, lorentzMetric)`: a `C³` diffeomorphism preserving `lorentzMetric`. -/
structure LorentzIsometry where
  toFun : ℝ × ℝ → ℝ × ℝ
  invFun : ℝ × ℝ → ℝ × ℝ
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  contDiff_toFun : ContDiff ℝ 3 toFun
  contDiff_invFun : ContDiff ℝ 3 invFun
  preserves_metric :
    ∀ p w₁ w₂ : ℝ × ℝ,
      lorentzMetric (toFun p) (fderiv ℝ toFun p w₁) (fderiv ℝ toFun p w₂) =
        lorentzMetric p w₁ w₂

/-- Equip `LorentzIsometry` with the compact-open topology induced from `C(ℝ × ℝ, ℝ × ℝ)`. -/
noncomputable instance : TopologicalSpace LorentzIsometry :=
  TopologicalSpace.induced
    (fun φ : LorentzIsometry =>
      (⟨φ.toFun, φ.contDiff_toFun.continuous⟩ : C(ℝ × ℝ, ℝ × ℝ)))
    inferInstance

/-- The isometry group of the simply-connected Lorentzian manifold `(ℝ², dx² - (2 + cos x)² dy²)`
has infinitely many connected components. -/
theorem main : Infinite (ConnectedComponents LorentzIsometry) := by
  sorry

end OMA.S_mo_203402
