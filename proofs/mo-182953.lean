import OMAStatements.S_mo_182953

open OMA.S_mo_182953
open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace OMA.P_mo_182953

lemma irred (W : Submodule ℂ (Fin 1 → ℂ)) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hv0' : v 0 ≠ 0 := fun h0 => hv0 (funext fun i => by fin_cases i; simpa using h0)
    rw [eq_top_iff]
    intro w _
    have hw : w = (w 0 / v 0) • v := by
      funext i
      fin_cases i
      simp [hv0']
    rw [hw]
    exact W.smul_mem _ hv

end OMA.P_mo_182953

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182953.main) := by
  intro h
  letI : MulAction Unit SphereTwo :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  haveI : ContinuousSMul Unit SphereTwo := ⟨continuous_snd⟩
  obtain ⟨x, hx⟩ := h Unit (Measure.haar) inferInstance 1 1 one_pos continuous_const
    (fun _ => one_mem _) (fun W _ => OMA.P_mo_182953.irred W)
    (ContinuousMap.const _ 1)
  apply hx
  simp only [MonoidHom.one_apply, ContinuousMap.const_apply, one_mul, integral_const]
  have hr : (Measure.haar : Measure Unit).real Set.univ ≠ 0 := measureReal_univ_ne_zero
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [Matrix.det_fin_one, hr]
