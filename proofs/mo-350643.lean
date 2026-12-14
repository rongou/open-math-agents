import OMAStatements.S_mo_350643
import Mathlib

-- Proof: on an infinite-dimensional Banach space a compact operator is never invertible (else the
-- identity would be compact, forcing finite dimension), so 0 lies in the spectrum, L >= 0, and the
-- hypothesis L < 0 cannot hold. The statement is therefore true, vacuously.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_350643

/-- A compact operator on an infinite-dimensional complex Banach space is not invertible. -/
lemma zero_mem_spectrum {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hX : ¬ FiniteDimensional ℂ X) (A : X →L[ℂ] X) (hA : IsCompactOperator A) :
    (0 : ℂ) ∈ spectrum ℂ A := by
  rw [spectrum.zero_mem_iff]
  rintro ⟨u, hu⟩
  apply hX
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  have hcomp : IsCompactOperator ((A : X → X) ∘ ((↑(u⁻¹) : X →L[ℂ] X) : X → X)) :=
    hA.comp_clm _
  convert hcomp using 1
  funext x
  rw [← hu]
  change x = ((u : X →L[ℂ] X) * (↑(u⁻¹) : X →L[ℂ] X)) x
  rw [Units.mul_inv]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_350643.main := by
  intro X _ _ _ hX A hA hL
  exfalso
  have h0 := zero_mem_spectrum hX A hA
  have hbdd : BddAbove ((fun z : ℂ => z.re) '' spectrum ℂ A) :=
    ((spectrum.isCompact A).image Complex.continuous_re).bddAbove
  have h1 := le_csSup hbdd ⟨0, h0, rfl⟩
  simp only [Complex.zero_re] at h1
  linarith

