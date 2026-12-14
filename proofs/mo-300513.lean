import OMAStatements.S_mo_300513
import Mathlib.Tactic

open OMA.S_mo_300513

namespace OMA.P_mo_300513

lemma linearSub {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] {f : U → V} (hf : IsLinearMap f)
    (x y : U) : f (x - y) = f x - f y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← hf.1, sub_add_cancel]

end OMA.P_mo_300513

open OMA.P_mo_300513

theorem OMA.solution : type_of% @OMA.S_mo_300513.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A0 A1 A2 B0 B1 B2 C0 C1 C2
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    intro dA0 dA1 dB0 dB1 dC0 dC1 i0 i1 i2 r0 r1
    intro _ _ ldB0 ldB1 _ _ _ _ _ _ lr1 _ chainB _
    intro _ commA commB kerI surjR exactR
    have criterion (b : B1) (hb : dB1 b = 0) :
        IsCoboundary dC0 (r1 b) ↔
          ∃ a : A1, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a) := by
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨x, hx⟩ := surjR c
        have hclosed : r1 (b - dB0 x) = 0 := by
          rw [linearSub lr1, commB, hx, hc, sub_self]
        obtain ⟨a, ha⟩ := exactR.2 _ hclosed
        refine ⟨a, kerI _ ?_, x, ?_⟩
        · rw [commA, ha, linearSub ldB1, hb, chainB, sub_self]
        · rw [ha, sub_sub_cancel]
      · rintro ⟨a, _, x, hx⟩
        refine ⟨r0 x, ?_⟩
        rw [← commB, ← hx, linearSub lr1, exactR.1, sub_zero]
    refine ⟨criterion, ?_⟩
    intro hz b hb hc
    obtain ⟨a, ha, x, hx⟩ := (criterion b hb).mp hc
    obtain ⟨y, hy⟩ := hz a ha
    exact ⟨x + y, by rw [ldB0.1, hy, ← hx, sub_add_cancel]⟩
  · intro HA HB HC _ _ _ _ _ _ iStar rho li _ hex
    have criterion : HasTrivialKernel rho ↔ ∀ a : HA, iStar a = 0 := by
      constructor
      · intro hk a
        exact hk _ (hex.1 a)
      · intro hz x hx
        obtain ⟨a, rfl⟩ := hex.2 x hx
        exact hz a
    refine ⟨criterion, ?_, ?_⟩
    · intro hz
      apply criterion.mpr
      intro a
      rw [hz a, ← zero_smul ℝ (0 : HA), li.2, zero_smul]
    · intro a ha
      exact ⟨iStar a, ha, hex.1 a⟩
  · intro n p q
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, hp⟩
      by_cases h : p = 0
      · subst p
        simp [cpGysinPush, cpRestrict, IsExactAt, HasTrivialKernel]
      · have hpos : 1 ≤ p := by omega
        have hpush : p = p ∧ 1 ≤ p ∧ p ≤ n := ⟨rfl, hpos, hp⟩
        have hrestrict : ¬ (p = 0 ∧ p = 0) := fun hp0 => h hp0.1
        have hpush' : cpGysinPush n p p = id := funext fun _ => if_pos hpush
        have hrestrict' : cpRestrict p p = fun _ => 0 := funext fun _ => if_neg hrestrict
        rw [hpush', hrestrict']
        refine ⟨⟨fun _ => rfl, fun v _ => ⟨v, rfl⟩⟩, ?_⟩
        exact ⟨fun hk => (one_ne_zero (hk 1 rfl)).elim, fun hp0 => (h hp0).elim⟩
    · intro x h
      have hp : p ≠ 0 := by have := h.2.1; omega
      have hrestrict : ¬ (p = 0 ∧ q = 0) := fun hpq => hp hpq.1
      exact ⟨if_pos h, if_neg hrestrict⟩
    · rintro rfl x
      have h : ¬ (p = 0 ∧ 1 ≤ p ∧ p ≤ n) := by omega
      simp [cpGysinPush, h]
  · intro a b hab
    have hzero (c : ℝ) : quadricRestrict a b (quadricGysinPush a b c) = 0 := by
      unfold quadricRestrict quadricGysinPush
      ring
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hzero, ?_⟩, ?_, ?_⟩
    · intro x y
      apply Prod.ext <;> simp [quadricGysinPush] <;> ring
    · intro c x
      apply Prod.ext <;> simp [quadricGysinPush, smul_eq_mul] <;> ring
    · intro x y
      simp [quadricRestrict]
      ring
    · intro c x
      simp [quadricRestrict, smul_eq_mul]
      ring
    · rintro ⟨x, y⟩ h
      have hxy : b * x = a * y := sub_eq_zero.mp h
      rcases hab with ha | hb
      · refine ⟨x / a, Prod.ext ?_ ?_⟩
        · exact div_mul_cancel₀ x ha
        · change x / a * b = y
          rw [div_mul_eq_mul_div₀]
          apply (div_eq_iff ha).mpr
          simpa only [mul_comm] using hxy
      · refine ⟨y / b, Prod.ext ?_ ?_⟩
        · change y / b * a = x
          rw [div_mul_eq_mul_div₀]
          apply (div_eq_iff hb).mpr
          simpa only [mul_comm] using hxy.symm
        · exact div_mul_cancel₀ y hb
    · intro hk
      have h := hk _ (hzero 1)
      have hz : (a, b) = (0, 0) := by simpa [quadricGysinPush] using h
      exact hab.elim (fun ha => ha (congrArg Prod.fst hz))
        (fun hb => hb (congrArg Prod.snd hz))
    · intro ha hb
      have h : quadricRestrict a b (a, -b) = 2 * a * b := by
        unfold quadricRestrict
        ring
      exact ⟨h, h ▸ mul_ne_zero (mul_ne_zero (by norm_num) ha) hb⟩
