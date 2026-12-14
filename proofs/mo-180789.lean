-- Credit: @Oceanswave
import OMAStatements.S_mo_180789
import Mathlib

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_180789.main := by
  intro _ _ f _ _
  rw [IsClosedImmersion.iff_isProper_and_mono, isProper_iff]
  constructor
  · rintro ⟨⟨_, huc, _⟩, hmono⟩
    rw [UniversallyClosed.eq_valuativeCriterion] at huc
    exact ⟨fun _ _ _ h => hmono.right_cancellation _ _ h, huc.1⟩
  · rintro ⟨hinj, hval⟩
    have hmono : Mono f := ⟨fun {T} _ _ h => hinj T h⟩
    exact ⟨⟨inferInstance, UniversallyClosed.of_valuativeCriterion f hval, inferInstance⟩, hmono⟩
