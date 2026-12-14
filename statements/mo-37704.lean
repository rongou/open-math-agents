import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs

open MeasureTheory

namespace OMA.S_mo_37704

/-- Standard spherical parametrization `(θ, φ) ↦ (sin θ cos φ, sin θ sin φ, cos θ)`
of the unit sphere in `ℝ³`. -/
noncomputable def sphereParam (θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)

/-- The open spherical chart `(0, π) × (-π, π)`. -/
def sphereChart : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi

/-- Surface area measure `sin θ dθ dφ` on the spherical chart `(0, π) × (-π, π)`. -/
noncomputable def sphereMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict sphereChart).withDensity (fun p => ENNReal.ofReal (Real.sin p.1))

/-- Smooth functions on the unit sphere (restrictions of `C^∞` functions on `ℝ³`),
expressed in spherical coordinates. -/
def SmoothOnSphere (f : ℝ × ℝ → ℂ) : Prop :=
  ∃ F : ℝ × ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2)

/-- Cartesian momentum operator `p_x` on the sphere of radius `r`. -/
noncomputable def pX (ħ r : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -((Complex.I * ħ / r) *
    (((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) * deriv (fun t => f (t, p.2)) p.1 -
     ((Real.sin p.2 / Real.sin p.1 : ℝ) : ℂ) * deriv (fun s => f (p.1, s)) p.2 -
     ((Real.sin p.1 * Real.cos p.2 : ℝ) : ℂ) * f p))

/-- Cartesian momentum operator `p_y` on the sphere of radius `r`. -/
noncomputable def pY (ħ r : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -((Complex.I * ħ / r) *
    (((Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) * deriv (fun t => f (t, p.2)) p.1 +
     ((Real.cos p.2 / Real.sin p.1 : ℝ) : ℂ) * deriv (fun s => f (p.1, s)) p.2 -
     ((Real.sin p.1 * Real.sin p.2 : ℝ) : ℂ) * f p))

/-- Cartesian momentum operator `p_z` on the sphere of radius `r`. -/
noncomputable def pZ (ħ r : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (Complex.I * ħ / r) *
    (((Real.sin p.1 : ℝ) : ℂ) * deriv (fun t => f (t, p.2)) p.1 +
     ((Real.cos p.1 : ℝ) : ℂ) * f p)

/-- Symmetry on `SmoothOnSphere` together with vanishing deficiency subspaces
`ran(P ± iI)⊥ = {0}` in `L²(S², sin θ dθ dφ)`, characterizing essential self-adjointness. -/
def IsEssentiallySelfAdjointOnSphere (P : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)) : Prop :=
  (∀ f g, SmoothOnSphere f → SmoothOnSphere g →
    MemLp (P f) 2 sphereMeasure ∧
    ∫ p, starRingEnd ℂ (f p) * P g p ∂sphereMeasure =
      ∫ p, starRingEnd ℂ (P f p) * g p ∂sphereMeasure) ∧
  (∀ ψ : ℝ × ℝ → ℂ, MemLp ψ 2 sphereMeasure →
    ((∀ f, SmoothOnSphere f →
        ∫ p, starRingEnd ℂ (ψ p) * (P f p + Complex.I * f p) ∂sphereMeasure = 0) →
      ψ =ᵐ[sphereMeasure] 0) ∧
    ((∀ f, SmoothOnSphere f →
        ∫ p, starRingEnd ℂ (ψ p) * (P f p - Complex.I * f p) ∂sphereMeasure = 0) →
      ψ =ᵐ[sphereMeasure] 0))

/-- All three Cartesian momentum operators `p_x`, `p_y`, `p_z` on a sphere of radius `r > 0`
are symmetric and essentially self-adjoint on `C^∞(S²) ⊂ L²(S², sin θ dθ dφ)`. -/
theorem main :
    ∀ ħ r : ℝ, 0 < ħ → 0 < r →
      IsEssentiallySelfAdjointOnSphere (pX ħ r) ∧
      IsEssentiallySelfAdjointOnSphere (pY ħ r) ∧
      IsEssentiallySelfAdjointOnSphere (pZ ħ r) := by
  sorry

end OMA.S_mo_37704
