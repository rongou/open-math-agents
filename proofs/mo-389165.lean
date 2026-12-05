import OMAStatements.S_mo_389165
import Mathlib

open OMA.S_mo_389165
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q φ hq hφ htr
  obtain ⟨hq1, hq2, hq3⟩ := hq
  constructor
  · rintro ⟨ψ, -, hψ⟩ a x y
    have h0 : q (a * (x * y - y * x)) = 0 := by
      rw [map_mul q, map_sub q, map_mul q, map_mul q, mul_comm (q y) (q x), sub_self, mul_zero]
    rw [← hψ, h0, map_zero]
  · intro hcomm
    have hker : ∀ a, q a = 0 → φ a = 0 := by
      intro a ha
      let I : Submodule ℂ A :=
        { carrier := {a | φ a = 0 ∧ ∀ c, φ (c * a) = 0}
          add_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            show φ (a + b) = 0 ∧ ∀ c, φ (c * (a + b)) = 0
            exact ⟨by rw [map_add, ha, hb, add_zero],
              fun c => by rw [mul_add, map_add, ha', hb', add_zero]⟩
          zero_mem' := by
            show φ 0 = 0 ∧ ∀ c, φ (c * 0) = 0
            exact ⟨map_zero φ, fun c => by rw [mul_zero, map_zero]⟩
          smul_mem' := by
            rintro c a ⟨ha, ha'⟩
            show φ (c • a) = 0 ∧ ∀ d, φ (d * (c • a)) = 0
            exact ⟨by rw [map_smul, ha, smul_zero],
              fun d => by rw [mul_smul_comm, map_smul, ha', smul_zero]⟩ }
      have hmem : a ∈ I := by
        refine (hq3 a).mp ha I ?_ ?_ ?_ ?_
        · have hI : (I : Set A) = (φ ⁻¹' {0}) ∩ ⋂ c, (fun a => φ (c * a)) ⁻¹' {0} := by
            ext a
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
            exact Iff.rfl
          rw [hI]
          refine (isClosed_singleton.preimage φ.continuous).inter (isClosed_iInter fun c => ?_)
          exact isClosed_singleton.preimage
            (φ.continuous.comp (continuous_const.mul continuous_id))
        · rintro x y ⟨hy, hy'⟩
          show φ (x * y) = 0 ∧ ∀ c, φ (c * (x * y)) = 0
          exact ⟨hy' x, fun c => by rw [← mul_assoc]; exact hy' _⟩
        · rintro x y ⟨hy, hy'⟩
          show φ (y * x) = 0 ∧ ∀ c, φ (c * (y * x)) = 0
          refine ⟨by rw [htr]; exact hy' x, fun c => ?_⟩
          rw [← mul_assoc, htr, ← mul_assoc]
          exact hy' _
        · intro x y
          show φ (x * y - y * x) = 0 ∧ ∀ c, φ (c * (x * y - y * x)) = 0
          exact ⟨by rw [map_sub, htr x y, sub_self], fun c => hcomm c x y⟩
      exact hmem.1
    have hwd : ∀ a a', q a = q a' → φ a = φ a' := by
      intro a a' h
      have h2 := hker (a - a') (by rw [map_sub, h, sub_self])
      rwa [map_sub, sub_eq_zero] at h2
    have hsurj : ∀ b, ∃ a, q a = b := fun b => (hq2 b 1 one_pos).imp fun a h => h.1
    choose s hs using hsurj
    let ψ₀ : B →ₗ[ℂ] ℂ :=
      { toFun := fun b => φ (s b)
        map_add' := fun b c => by
          rw [← map_add]
          apply hwd
          simp [hs]
        map_smul' := fun c b => by
          show φ (s (c • b)) = c • φ (s b)
          rw [← map_smul]
          apply hwd
          simp [hs] }
    have hψq : ∀ a, ψ₀ (q a) = φ a := by
      intro a
      show φ (s (q a)) = φ a
      exact hwd _ _ (hs _)
    have hbound : ∀ b, ‖ψ₀ b‖ ≤ 1 * ‖b‖ := by
      intro b
      rw [one_mul]
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨a, rfl, hna⟩ := hq2 b ε hε
      rw [hψq]
      calc ‖φ a‖ ≤ ‖φ‖ * ‖a‖ := φ.le_opNorm a
        _ = ‖a‖ := by rw [hφ.1, one_mul]
        _ ≤ ‖q a‖ + ε := hna
    refine ⟨ψ₀.mkContinuous 1 hbound, ⟨?_, ?_⟩, fun a => hψq a⟩
    · apply le_antisymm
      · exact ψ₀.mkContinuous_norm_le zero_le_one hbound
      · have h1 : ‖φ‖ ≤ ‖ψ₀.mkContinuous 1 hbound‖ := by
          apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro a
          rw [← hψq a]
          calc ‖ψ₀ (q a)‖ ≤ ‖ψ₀.mkContinuous 1 hbound‖ * ‖q a‖ :=
                (ψ₀.mkContinuous 1 hbound).le_opNorm (q a)
            _ ≤ ‖ψ₀.mkContinuous 1 hbound‖ * ‖a‖ :=
                mul_le_mul_of_nonneg_left (hq1 a) (norm_nonneg _)
        linarith [hφ.1]
    · intro b
      obtain ⟨a, rfl⟩ : ∃ a, q a = b := ⟨s b, hs b⟩
      have hst : star (q a) * q a = q (star a * a) := by rw [map_mul, map_star]
      rw [hst]
      show 0 ≤ ψ₀ (q (star a * a))
      rw [hψq]
      exact hφ.2 a
