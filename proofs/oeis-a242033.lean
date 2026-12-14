import OMAStatements.S_oeis_a242033

open OMA.S_oeis_a242033 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a242033.main := by
  intro p hp hp2
  classical
  have h := hp.two_le
  have H := @Nat.dvd_add_right
  have hF : ∀ r, r.Prime → r < p → r ∣ (p - 1)! ^ 3 := fun r hr h =>
    dvd_pow (dvd_factorial hr.pos (by omega)) (by simp)
  have hw : p ∣ (p - 1)! ^ 3 + 1 := by norm_num [← ZMod.natCast_eq_zero_iff, @ZMod.wilsons_lemma _ ⟨hp⟩]
  have h2 : 8 ∣ (p - 1)! ^ 3 := pow_dvd_pow_of_dvd (dvd_factorial two_pos (by omega)) 3
  generalize (p - 1)! ^ 3 = Y at *
  rcases Y with _ | X
  · simp [hp.ne_one] at hw
  have hm : minFac (X + 2) = p := le_antisymm (minFac_le_of_dvd h hw) ((le_minFac.2 fun r hr hd =>
    not_lt.1 fun hl => hr.not_dvd_one ((H (hF _ hr hl)).1 hd)).resolve_left (by omega))
  have hT : IsTerm (X + 3) := by
    refine ⟨⟨X / 2 + 2, by omega⟩, by omega, hm.trans_lt ((le_minFac.2 fun r hr hd => ?_).resolve_left (by omega))⟩
    obtain hl | rfl | hl := lt_trichotomy r p
    · cases hr.not_dvd_one ((H hd).1 (hF _ hr hl))
    · have := Nat.le_of_dvd two_pos ((H hd).1 hw)
      omega
    · omega
  exact ⟨count IsTerm (X + 3) + 1, by omega, by simp [a, seq, nth_count hT, hm]⟩
