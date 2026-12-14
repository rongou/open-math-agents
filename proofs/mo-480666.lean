import OMAStatements.S_mo_480666

open OMA.S_mo_480666

namespace OMA.P_mo_480666

theorem key {V : Type*} [AddCommGroup V] [Module ℝ V] (x : V) :
    (∀ F : V →ₗ[ℝ] ℝ, F x = 0) ↔ x = 0 :=
  Module.forall_dual_apply_eq_zero_iff ℝ x

end OMA.P_mo_480666

theorem OMA.solution : type_of% @OMA.S_mo_480666.main := by
  refine ⟨fun {E V} _ _ v e => ⟨?_, ?_⟩, fun {ι} _ tail head => ?_⟩
  · rw [OMA.P_mo_480666.key]
    constructor
    · rintro ⟨c, hc, h⟩
      exact (smul_eq_zero.mp h).resolve_left hc.ne'
    · intro h
      exact ⟨1, one_pos, by simp [h]⟩
  · rw [OMA.P_mo_480666.key]
    constructor
    · rintro ⟨c, hc, h⟩
      exact (smul_eq_zero.mp h).resolve_left hc.ne
    · intro h
      exact ⟨-1, by norm_num, by simp [h]⟩
  · constructor
    · intro h
      by_contra hne
      have := congrFun h head
      simp [incidence, Ne.symm hne] at this
    · rintro rfl
      simp [incidence]
