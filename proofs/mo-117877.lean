import OMAStatements.S_mo_117877

open OMA.S_mo_117877

namespace OMA.P_mo_117877

lemma apFreeNat_of_apFreeMod {n : ℕ} (hn : 1 ≤ n) {S : Finset (ZMod n)}
    (hS : APFreeMod n S) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 n ∧ APFreeNat T ∧ T.card = S.card := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨S.image (fun x : ZMod n => x.val + 1), ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by have := x.val_lt; omega⟩
  · intro a' ha' b' hb' c' hc' hab hac hbc heq
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    have hab' : a ≠ b := fun h => hab (by rw [h])
    have hac' : a ≠ c := fun h => hac (by rw [h])
    have hbc' : b ≠ c := fun h => hbc (by rw [h])
    have hval : a.val + b.val = 2 * c.val := by omega
    have hcast : ((a.val + b.val : ℕ) : ZMod n) = ((2 * c.val : ℕ) : ZMod n) := by
      rw [hval]
    push_cast at hcast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    exact hS a ha b hb c hc hab' hac' hbc' hcast
  · apply Finset.card_image_of_injective
    intro x y hxy
    dsimp only at hxy
    have hval : x.val = y.val := by omega
    exact ZMod.val_injective n hval

lemma apFreeMod_two_mul_of_apFreeNat {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (hS : APFreeNat S) :
    ∃ T : Finset (ZMod (2 * n)), APFreeMod (2 * n) T ∧ T.card = S.card := by
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨S.image (fun x : ℕ => (x : ZMod (2 * n))), ?_, ?_⟩
  · intro a' ha' b' hb' c' hc' hab hac hbc heq
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    have ha_icc := Finset.mem_Icc.mp (hsub ha)
    have hb_icc := Finset.mem_Icc.mp (hsub hb)
    have hc_icc := Finset.mem_Icc.mp (hsub hc)
    have hab' : a ≠ b := fun h => hab (by rw [h])
    have hac' : a ≠ c := fun h => hac (by rw [h])
    have hbc' : b ≠ c := fun h => hbc (by rw [h])
    have hcast : (((a + b : ℕ) : ℤ) : ZMod (2 * n)) = (((2 * c : ℕ) : ℤ) : ZMod (2 * n)) := by
      simpa using heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast
    rcases hcast with ⟨k, hk⟩
    push_cast at hk
    have hnat : a + b = 2 * c := by
      have hk0 : k = 0 := by nlinarith
      rw [hk0] at hk
      omega
    exact hS a ha b hb c hc hab' hac' hbc' hnat
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx_icc := Finset.mem_Icc.mp (hsub hx)
    have hy_icc := Finset.mem_Icc.mp (hsub hy)
    have hval := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval

end OMA.P_mo_117877

theorem OMA.solution : type_of% @OMA.S_mo_117877.main := by
  intro n hn
  have : NeZero (2 * n) := ⟨by omega⟩
  constructor
  · apply csSup_le_csSup
    · refine ⟨n, ?_⟩
      rintro k ⟨S, hsub, -, rfl⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    · refine ⟨0, ∅, ?_, rfl⟩
      intro a ha
      simp at ha
    · rintro k ⟨S, hS, rfl⟩
      rcases OMA.P_mo_117877.apFreeNat_of_apFreeMod hn hS with ⟨T, hsub, hT, hcard⟩
      exact ⟨T, hsub, hT, hcard⟩
  · apply csSup_le_csSup
    · refine ⟨2 * n, ?_⟩
      rintro k ⟨S, -, rfl⟩
      simpa [ZMod.card] using Finset.card_le_univ S
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      intro a ha
      simp at ha
    · rintro k ⟨S, hsub, hS, rfl⟩
      rcases OMA.P_mo_117877.apFreeMod_two_mul_of_apFreeNat hn hsub hS with ⟨T, hT, hcard⟩
      exact ⟨T, hT, hcard⟩
