import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1
-- Credit: @NANASHI123456789

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R2

open Filter Set MeasureTheory Asymptotics
open scoped Topology

-- Cancellation at small positive times for the exponentially smoothed coefficients.
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let f := fun t : ℝ ↦
      ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)
    ∀ b : ℝ, 1 / 2 < b → f =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b))

-- On the initial half-plane the Mellin transform recovers the Dirichlet series.
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let f := fun t : ℝ ↦
      ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)
    LocallyIntegrableOn f (Ioi 0) ∧
      (f =O[atTop] (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t))) ∧
      ∀ z : ℂ, 3 / 2 < z.re → mellin f z * (Complex.Gamma z)⁻¹ = E.LSeries z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H1 := by
  intro hSmall hMellin K _ _ _ E _
  let f := fun t : ℝ ↦
      ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)
  obtain ⟨hLocal, hTop, hMatch⟩ := hMellin K E
  let G := fun z : ℂ ↦ mellin f z * (Complex.Gamma z)⁻¹
  have hDiff : DifferentiableOn ℂ G {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    change 1 / 2 < z.re at hz
    obtain ⟨b, hb, hbz⟩ := exists_between hz
    have hAt : DifferentiableAt ℂ (mellin f) z :=
      mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1)
        hLocal hTop (hSmall K E b hb) hbz
    exact (hAt.mul (Complex.differentiable_one_div_Gamma z)).differentiableWithinAt
  have hAnalytic := hDiff.analyticOnNhd (Complex.isOpen_re_gt (1 / 2))
  refine ⟨G, fun z hz ↦ (hAnalytic z hz).meromorphicAt, ?_, hMatch⟩
  intro z hz
  change 3 / 2 < z.re at hz
  exact hAnalytic z (show 1 / 2 < z.re by linarith)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R2
