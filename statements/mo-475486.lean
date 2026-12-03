import Mathlib

/-!
# A Casimir mean-value property on SL(2, ℝ)

Source: https://mathoverflow.net/questions/475486
Credit: @romechenko

The special linear group uses its matrix topology. Smoothness is expressed by
local smooth extensions to the ambient matrix space, since determinant one is
a regular level set. The three derivatives use the one-parameter subgroups in
the source, including the indicated sign of the rotation.
-/

open Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace OMA.S_mo_475486

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

local instance : MeasurableSpace SL2 := borel SL2
local instance : BorelSpace SL2 := ⟨rfl⟩

noncomputable def aCurve (t : ℝ) : SL2 :=
  ⟨!![Real.exp t, 0; 0, Real.exp (-t)], by
    simp [Matrix.det_fin_two, ← Real.exp_add]⟩

noncomputable def bCurve (t : ℝ) : SL2 :=
  ⟨!![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t], by
    simpa [Matrix.det_fin_two, pow_two] using Real.cosh_sq_sub_sinh_sq t⟩

noncomputable def kCurve (t : ℝ) : SL2 :=
  ⟨!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t], by
    simpa [Matrix.det_fin_two, pow_two] using Real.cos_sq_add_sin_sq t⟩

def Smooth (ψ : SL2 → ℂ) : Prop :=
  ∀ g : SL2, ∃ f : Matrix (Fin 2) (Fin 2) ℝ → ℂ, ContDiff ℝ ∞ f ∧
    ∀ᶠ h in 𝓝 g, ψ h = f (h : Matrix (Fin 2) (Fin 2) ℝ)

noncomputable def along (γ : ℝ → SL2) (ψ : SL2 → ℂ) (g : SL2) : ℂ :=
  deriv (fun t : ℝ => ψ (g * γ t)) 0

noncomputable def casimir (ψ : SL2 → ℂ) (g : SL2) : ℂ :=
  along aCurve (along aCurve ψ) g + along bCurve (along bCurve ψ) g -
    along kCurve (along kCurve ψ) g

def Eigenfunction (y : ℝ) (ψ : SL2 → ℂ) : Prop :=
  Smooth ψ ∧ ∀ g, casimir ψ g = -(y : ℂ) * ψ g

def Kernel (V : SL2 → ℂ) : Prop :=
  Measurable V ∧ HasCompactSupport V ∧ ∃ C : ℝ, ∀ g, ‖V g‖ ≤ C

noncomputable def convolve (μ : Measure SL2) (V ψ : SL2 → ℂ) (g : SL2) : ℂ :=
  ∫ h, V h * ψ (h⁻¹ * g) ∂μ

def Weak (μ : Measure SL2) : Prop :=
  ∃ (V : SL2 → ℂ) (y : ℝ) (β : ℂ), Kernel V ∧ 1 ≤ y ∧ β ≠ 0 ∧
    ∀ ψ, Eigenfunction y ψ → ∀ g, convolve μ V ψ g = β * ψ g

def Strong (μ : Measure SL2) : Prop :=
  ∃ V : Set.Ioi (0 : ℝ) → SL2 → ℂ, (∀ t, Kernel (V t)) ∧
    ∀ (y : ℝ), 1 ≤ y → ∃ β : Set.Ioi (0 : ℝ) → ℝ, β ≠ 0 ∧
      ∀ ψ, Eigenfunction y ψ → ∀ t g, convolve μ (V t) ψ g = (β t : ℂ) * ψ g

theorem main :
    ∀ (μ : Measure SL2), μ.IsHaarMeasure → Weak μ ∧ Strong μ := by
  sorry

end OMA.S_mo_475486
