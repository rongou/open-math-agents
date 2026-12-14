import OMAStatements.S_mo_389165
import Mathlib

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q φ hq hφ htr
  obtain ⟨_hcontr, hlift, hker⟩ := hq
  constructor
  · rintro ⟨ψ, -, hψ⟩ a x y
    rw [← hψ]
    simp only [map_mul, map_sub, mul_comm (q x) (q y), sub_self, mul_zero, map_zero]
  · intro hc
    let I : Submodule ℂ A :=
      { carrier := {z | φ z = 0 ∧ ∀ u, φ (u * z) = 0}
        zero_mem' := by simp
        add_mem' := by
          rintro z w ⟨hz1, hz2⟩ ⟨hw1, hw2⟩
          refine ⟨by rw [map_add, hz1, hw1, add_zero], fun u => ?_⟩
          rw [mul_add, map_add, hz2, hw2, add_zero]
        smul_mem' := by
          rintro c z ⟨hz1, hz2⟩
          refine ⟨by rw [map_smul, hz1, smul_zero], fun u => ?_⟩
          rw [mul_smul_comm, map_smul, hz2, smul_zero] }
    have hIcl : IsClosed (I : Set A) := by
      have : (I : Set A) = {z | φ z = 0} ∩ ⋂ u : A, {z | φ (u * z) = 0} := by
        ext z; simp [I]
      rw [this]
      refine IsClosed.inter (isClosed_eq φ.continuous continuous_const) ?_
      exact isClosed_iInter fun u =>
        isClosed_eq (φ.continuous.comp (continuous_const.mul continuous_id)) continuous_const
    have hker' : ∀ a, q a = 0 → φ a = 0 := by
      intro a ha
      refine ((hker a).1 ha I hIcl ?_ ?_ ?_).1
      · rintro x y ⟨hy1, hy2⟩
        exact ⟨hy2 x, fun u => by rw [← mul_assoc]; exact hy2 _⟩
      · rintro x y ⟨hy1, hy2⟩
        refine ⟨by rw [htr, hy2], fun u => ?_⟩
        rw [← mul_assoc, htr, ← mul_assoc]
        exact hy2 _
      · intro x y
        refine ⟨by rw [map_sub, htr, sub_self], fun u => hc u x y⟩
    have hwd : ∀ a a', q a = q a' → φ a = φ a' := by
      intro a a' h
      have := hker' (a - a') (by rw [map_sub, h, sub_self])
      rw [map_sub] at this
      exact sub_eq_zero.1 this
    have hs : ∀ b, ∃ a, q a = b := fun b =>
      let ⟨a, ha, _⟩ := hlift b 1 one_pos; ⟨a, ha⟩
    choose s hs using hs
    let ψ0 : B →ₗ[ℂ] ℂ :=
      { toFun := fun b => φ (s b)
        map_add' := by
          intro b c
          rw [← map_add]
          exact hwd _ _ (by rw [map_add, hs, hs, hs])
        map_smul' := by
          intro c b
          rw [RingHom.id_apply, ← map_smul]
          exact hwd _ _ (by rw [map_smul, hs, hs]) }
    have hψ0q : ∀ a, ψ0 (q a) = φ a := fun a => hwd _ _ (hs _)
    have hbound : ∀ b, ‖ψ0 b‖ ≤ 1 * ‖b‖ := by
      intro b
      rw [one_mul]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨a, rfl, hna⟩ := hlift b ε hε
      rw [hψ0q]
      calc ‖φ a‖ ≤ ‖φ‖ * ‖a‖ := φ.le_opNorm a
        _ = ‖a‖ := by rw [hφ.1, one_mul]
        _ ≤ ‖q a‖ + ε := hna
    let ψ : B →L[ℂ] ℂ := ψ0.mkContinuous 1 hbound
    have hψq : ∀ a, ψ (q a) = φ a := fun a => by
      simp only [ψ, LinearMap.mkContinuous_apply]; exact hψ0q a
    refine ⟨ψ, ⟨le_antisymm (ψ0.mkContinuous_norm_le zero_le_one hbound) ?_, ?_⟩, hψq⟩
    · rw [← hφ.1]
      refine φ.opNorm_le_bound (norm_nonneg ψ) fun a => ?_
      rw [← hψq]
      exact (ψ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (_hcontr a) (norm_nonneg ψ))
    · intro b
      rw [← hs b, ← map_star, ← map_mul, hψq]
      exact hφ.2 _
