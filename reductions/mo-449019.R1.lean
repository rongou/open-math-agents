import OMAStatements.S_mo_449019

-- Credit: @bigdegenenergy

namespace OMA.R_mo_449019_R1

open scoped ContDiff
open MeasureTheory
open OMA.S_mo_449019 (IsProperLorentz)

/-- In two spacetime dimensions, the two null directions give local affine rigidity. -/
def H1 : Prop :=
  ∀ (Ω : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ),
    IsOpen Ω → LocallyLipschitzOn Ω f →
    (∀ᵐ x, x ∈ Ω → IsProperLorentz (d := 1) (fderiv ℝ f x)) →
    ∀ x ∈ Ω, ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ (A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (b : Fin 2 → ℝ),
        Set.EqOn f (fun y => A y + b) U

/-- The dimensions not covered by the two-null-direction argument. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Fin (d + 1) → ℝ)) (f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ),
    d ≠ 1 → IsOpen Ω → LocallyLipschitzOn Ω f →
    (∀ᵐ x, x ∈ Ω → IsProperLorentz (fderiv ℝ f x)) → ContDiffOn ℝ ∞ f Ω

theorem main : H1 → H2 → type_of% @OMA.S_mo_449019.main := by
  intro hplane hrest d Ω f hΩ hLip hLor
  by_cases hd : d = 1
  · subst d
    intro x hx
    obtain ⟨U, hU, hxU, _, A, b, hEq⟩ := hplane Ω f hΩ hLip hLor x hx
    have hs : ContDiff ℝ ∞ (fun y => A y + b) := A.contDiff.add contDiff_const
    exact ((hs.contDiffAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) hEq)).contDiffWithinAt
  · exact hrest d Ω f hd hΩ hLip hLor

end OMA.R_mo_449019_R1
