import OMAStatements.S_mo_37704
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set
open OMA.S_mo_37704 (sphereChart sphereMeasure SmoothOnSphere pX pY pZ
  IsEssentiallySelfAdjointOnSphere)

namespace OMA.R_mo_37704_R1

/-- Axial momentum on the smooth zonal sector: both profiles depend on height alone.
Only the values on the open chart are prescribed. -/
def H1 : Prop :=
  ∀ ħ r : ℝ, 0 < ħ → 0 < r →
    ∀ (f g : ℝ × ℝ → ℂ) (F G : ℝ → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      (∀ p ∈ sphereChart, f p = F (Real.cos p.1)) →
      (∀ p ∈ sphereChart, g p = G (Real.cos p.1)) →
      MemLp (pZ ħ r f) 2 sphereMeasure ∧
      (∫ p, starRingEnd ℂ (f p) * pZ ħ r g p ∂sphereMeasure) =
        ∫ p, starRingEnd ℂ (pZ ħ r f p) * g p ∂sphereMeasure

/-- The remaining axial domain estimate and the axial pairings with a nonzonal input. -/
def H2 : Prop :=
  let Z := fun f : ℝ × ℝ → ℂ => ∃ F : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ p ∈ sphereChart, f p = F (Real.cos p.1)
  ∀ ħ r : ℝ, 0 < ħ → 0 < r →
    (∀ f, SmoothOnSphere f → ¬ Z f → MemLp (pZ ħ r f) 2 sphereMeasure) ∧
    (∀ f g, SmoothOnSphere f → SmoothOnSphere g → (¬ Z f ∨ ¬ Z g) →
      (∫ p, starRingEnd ℂ (f p) * pZ ħ r g p ∂sphereMeasure) =
        ∫ p, starRingEnd ℂ (pZ ħ r f p) * g p ∂sphereMeasure)

/-- Square integrability and symmetry for the two transverse components. -/
def H3 : Prop :=
  ∀ ħ r : ℝ, 0 < ħ → 0 < r → ∀ P, (P = pX ħ r ∨ P = pY ħ r) →
    ∀ f g, SmoothOnSphere f → SmoothOnSphere g →
      MemLp (P f) 2 sphereMeasure ∧
      (∫ p, starRingEnd ℂ (f p) * P g p ∂sphereMeasure) =
        ∫ p, starRingEnd ℂ (P f p) * g p ∂sphereMeasure

/-- Both deficiency tests, separately from the domain and symmetry estimates. -/
def H4 : Prop :=
  ∀ ħ r : ℝ, 0 < ħ → 0 < r → ∀ P,
    (P = pX ħ r ∨ P = pY ħ r ∨ P = pZ ħ r) →
    ∀ ψ : ℝ × ℝ → ℂ, MemLp ψ 2 sphereMeasure →
      ((∀ f, SmoothOnSphere f →
          ∫ p, starRingEnd ℂ (ψ p) * (P f p + Complex.I * f p) ∂sphereMeasure = 0) →
        ψ =ᵐ[sphereMeasure] 0) ∧
      ((∀ f, SmoothOnSphere f →
          ∫ p, starRingEnd ℂ (ψ p) * (P f p - Complex.I * f p) ∂sphereMeasure = 0) →
        ψ =ᵐ[sphereMeasure] 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_37704.main := by
  classical
  intro h1 h2 h3 h4 ħ r hħ hr
  have hz := h2 ħ r hħ hr
  refine ⟨⟨h3 ħ r hħ hr _ (Or.inl rfl), h4 ħ r hħ hr _ (Or.inl rfl)⟩,
    ⟨h3 ħ r hħ hr _ (Or.inr rfl), h4 ħ r hħ hr _ (Or.inr (Or.inl rfl))⟩,
    ⟨?_, h4 ħ r hħ hr _ (Or.inr (Or.inr rfl))⟩⟩
  intro f g hf hg
  by_cases hfz : ∃ F : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ p ∈ sphereChart, f p = F (Real.cos p.1)
  · obtain ⟨F, hF, hfe⟩ := hfz
    by_cases hgz : ∃ G : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧
        ∀ p ∈ sphereChart, g p = G (Real.cos p.1)
    · obtain ⟨G, hG, hge⟩ := hgz
      exact h1 ħ r hħ hr f g F G hF hG hfe hge
    · exact ⟨(h1 ħ r hħ hr f f F F hF hF hfe hfe).1,
        hz.2 f g hf hg (Or.inr hgz)⟩
  · exact ⟨hz.1 f hf hfz, hz.2 f g hf hg (Or.inl hfz)⟩

end OMA.R_mo_37704_R1
