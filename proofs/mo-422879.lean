import OMAStatements.S_mo_422879
import Mathlib
-- Credit: @pankajarm

theorem x189w3_z2 (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

set_option maxHeartbeats 1000000 in
theorem x189w3_p5 : type_of% @OMA.S_mo_422879.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ φ θX θY h h0 x hx
    rw [h, hx, h0]
  · intro R _ h2 Sq1 x y hadd hmul hx hy
    have hsq : ∀ z : R, Sq1 z = z ^ 2 → Sq1 (z ^ 3) = z ^ 4 := by
      intro z hz
      have e2 : Sq1 (z ^ 2) = 0 := by
        rw [pow_two, hmul, hz]
        have := h2 (z ^ 2 * z)
        calc z ^ 2 * z + z * z ^ 2 = z ^ 2 * z + z ^ 2 * z := by ring
          _ = 0 := this
      rw [show z ^ 3 = z ^ 2 * z by ring, hmul, e2, hz]
      ring
    rw [hadd, hsq x hx, hsq y hy]
  · decide
  · intro C D _ _ dC εC dD εD φ hC1 hC2 hC3 hC4 hD1 hD2 hD3 hD4 hφd hφε a b c s t ha hb hc hs ht
    refine ⟨?_, ?_⟩
    · rw [map_sub, hC4, hC4, hC3, ha, hC2, hs, ht, hc]
      simp [mul_assoc]
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      have hB : dD (φ b) = 0 := by rw [← hφd, hb, map_zero]
      refine ⟨εD (φ s) * v + εD u * φ t - εD u * (εD (φ b) * v), ?_⟩
      have e1 : dD (εD (φ s) * v) = -εD (φ a) * εD (φ b) * v + φ s * φ c := by
        rw [hD4, hD3, hD2, ← hφd, hs, map_mul, map_mul, ← hv]; noncomm_ring
      have e2 : dD (εD u * φ t) = -εD (φ a) * φ t + u * (φ b * φ c) := by
        rw [hD4, hD3, hD2, ← hφd, ht, map_mul, ← hu]
      have e3 : dD (εD u * (εD (φ b) * v)) = -εD (φ a) * (εD (φ b) * v) + u * (φ b * φ c) := by
        rw [hD4, hD3, hD2, hD4, hD3, hB, hD2, ← hu, ← hv]; simp
      rw [map_sub φ, map_sub dD, map_add dD, e1, e2, e3, map_mul, map_mul, hφε]
      noncomm_ring
  · intro mulB dB oneB aB bB cB sB tB mB I
    have hdB0 : ∀ x, dB x = 0 → x 4 = 0 ∧ x 5 = 0 := by
      intro x hx
      exact ⟨congrFun hx 6, congrFun hx 7⟩
    have hdBz : ∀ x, x 4 = 0 → x 5 = 0 → dB x = 0 := by
      intro x h4 h5
      funext i
      fin_cases i <;> simp [dB, h4, h5]
    have hsc : mulB sB cB = mB := by decide
    have hat : mulB aB tB = 0 := by decide
    have hab : mulB aB bB = dB sB := by decide
    have hbc : mulB bB cB = dB tB := by decide
    have hbB : dB bB = 0 := by decide
    have hmB : dB mB = 0 := by decide
    have hIa : I aB := by decide
    have hIc : I cB := by decide
    have hIm : ¬ I mB := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hIa, hIc, hmB, hIm, ?_⟩
    · intro x y z
      funext i
      fin_cases i <;> simp [mulB] <;> ring
    · intro x
      constructor <;> funext i <;> fin_cases i <;> simp [mulB, oneB]
    · intro x
      funext i
      fin_cases i <;> simp [dB]
    · intro x y
      funext i
      fin_cases i <;> simp [dB, mulB] <;> ring
    · intro x y hx hy
      obtain ⟨hxd, hx0, hx2, hx8⟩ := hx
      obtain ⟨hx4, hx5⟩ := hdB0 x hxd
      obtain ⟨hy4, hy5⟩ := hdB0 y hy
      refine ⟨⟨hdBz _ ?_ ?_, ?_, ?_, ?_⟩, ⟨hdBz _ ?_ ?_, ?_, ?_, ?_⟩⟩ <;>
        simp [mulB, hx0, hx2, hx8, hx4, hx5, hy4, hy5]
    · intro x hx hx0
      obtain ⟨hx4, hx5⟩ := hdB0 x hx
      refine ⟨fun i => if i = 4 then x 1 * x 2 else if i = 5 then x 2 * x 3 else 0, ?_⟩
      funext i
      fin_cases i <;> simp only [dB, mulB, hx0, hx4] <;> simp
    · decide
    · decide
    · decide
    · exact hab.symm
    · exact hbc.symm
    · rw [hat, sub_zero, hsc]
    · intro D _ dD εD φ hD1 hD2 hD3 hD4 hadd hmul hφd hφε H
      have hφ0 : φ 0 = 0 := by
        have := hadd 0 0
        rw [add_zero] at this
        exact left_eq_add.mp this
      obtain ⟨u, hu⟩ := (H aB (by decide)).mpr hIa
      obtain ⟨v, hv⟩ := (H cB (by decide)).mpr hIc
      have hB : dD (φ bB) = 0 := by rw [← hφd, hbB, hφ0]
      have hεB : εD (φ bB) = φ bB := (hφε bB).symm
      have hAT : φ aB * φ tB = 0 := by rw [← hmul, hat, hφ0]
      have hBC : φ bB * φ cB = dD (φ tB) := by rw [← hmul, hbc, hφd]
      have hAB : εD (φ aB * φ bB) = φ aB * φ bB := by rw [← hmul]; exact (hφε _).symm
      have hS : dD (φ sB) = φ aB * φ bB := by rw [← hφd, ← hab, hmul]
      apply hIm
      refine (H mB hmB).mp ⟨εD (φ sB) * v + u * (φ bB * v) - u * φ tB, ?_⟩
      have e1 : dD (εD (φ sB) * v) = -(φ aB * φ bB) * v + φ sB * φ cB := by
        rw [hD4, hD3, hD2, hS, hAB, ← hv]
      have e2 : dD (u * (φ bB * v)) = φ aB * (φ bB * v) + εD u * (φ bB * φ cB) := by
        rw [hD4, hD4, hB, hεB, ← hu, ← hv]; simp
      have e3 : dD (u * φ tB) = φ aB * φ tB + εD u * dD (φ tB) := by
        rw [hD4, ← hu]
      rw [map_sub dD, map_add dD, e1, e2, e3, hAT, hBC, ← hsc, hmul]
      noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_422879.main := x189w3_p5
