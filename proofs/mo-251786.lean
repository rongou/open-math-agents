-- Upstream: statements/mo-251786.lean (declaration OMA.S_mo_251786.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_251786
import Mathlib

open InnerProductSpace ContinuousLinearMap

lemma SB251786.rk_cpt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    IsCompactOperator (rankOne ℂ x y) := by
  rw [rankOne_def', coe_comp']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp _

theorem OMA.solution : type_of% @OMA.S_mo_251786.main := by
  intro E Q _ _ _ _ q hq S _ e H hH x hx
  refine ⟨?_, fun u w hu => ⟨?_, fun hw => ?_⟩⟩
  · rw [hx, ← StarSubalgebra.spectrum_eq, ← AlgEquiv.spectrum_eq e, ContinuousMap.spectrum_eq_range]
  · rintro ⟨B, -, hB, rfl⟩
    have h1 := hB.isSymmetric u u
    simp only [coe_coe] at h1
    rw [← starRingEnd_apply, inner_conj_symm, h1]
  · have huu : inner ℂ u u = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have hHs := hH.isSymmetric u u
    simp only [coe_coe] at hHs
    set v := w - H u with hv
    set r : ℂ := inner ℂ u v with hr
    have hrr : star r = r := by
      rw [hr, hv, inner_sub_right, star_sub, hw]
      congr 1
      rw [← starRingEnd_apply, inner_conj_symm, hHs]
    let K : E →L[ℂ] E := rankOne ℂ v u + rankOne ℂ u v - r • rankOne ℂ u u
    have hKc : IsCompactOperator K :=
      ((SB251786.rk_cpt v u).add (SB251786.rk_cpt u v)).sub ((SB251786.rk_cpt u u).smul r)
    have hKs : IsSelfAdjoint K := by
      show star K = K
      simp only [K, star_sub, star_add, star_smul, hrr, ContinuousLinearMap.star_eq_adjoint,
        adjoint_rankOne]
      abel
    refine ⟨H + K, ?_, hH.add hKs, ?_⟩
    · rw [map_add, (hq K).2 hKc, add_zero]
    · have hvu : inner ℂ v u = r := by rw [hr, ← inner_conj_symm]; exact hrr
      simp only [K, add_apply, sub_apply, smul_apply, rankOne_apply, huu, hvu, one_smul]
      rw [hv]
      module
