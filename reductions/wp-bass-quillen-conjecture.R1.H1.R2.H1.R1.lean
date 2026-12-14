import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.RegularLocalRing.Defs

-- Reduction wp-bass-quillen-conjecture.R1.H1.R2.H1.R1 of step wp-bass-quillen-conjecture.R1.H1.R2.H1
-- Credit: @Ho2ru

namespace OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H1_R1

private theorem factoriality_dim_zero (R : Type) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 0) : IsDomain R ∧ UniqueFactorizationMonoid R := by
  have hreg := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hdim] at hreg
  have hspan : (IsLocalRing.maximalIdeal R).spanFinrank = 0 := by
    exact_mod_cast hreg
  have hfin : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
  have hbot : IsLocalRing.maximalIdeal R = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot hfin).mp hspan
  let _ := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
  exact ⟨inferInstance, inferInstance⟩

/-- The domain property for regular local rings of positive Krull dimension.
The dimension-zero case is a field and is proved above. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R ≠ 0 → IsDomain R

/-- It suffices to establish principality for height-one prime ideals once
the domain property is available. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [IsDomain R],
    ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → p.IsPrincipal

theorem main : H1 → H2 → OMA.R_wp_bass_quillen_conjecture_R1_H1_R2.H1 := by
  intro hDomain hPrincipal R _ _
  by_cases hdim : ringKrullDim R = 0
  · exact factoriality_dim_zero R hdim
  · let _ : IsDomain R := hDomain R hdim
    exact ⟨inferInstance,
      UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one (hPrincipal R)⟩

end OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H1_R1
