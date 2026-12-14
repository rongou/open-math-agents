import OMAReductions.R_oeis_a126241_R1

open OMA.S_oeis_a126241 in
theorem OMA.solution : OMA.R_oeis_a126241_R1.H1 := by
  have t (n d : ℕ) : 3 ^ oddSteps n d * n ≤ 2 ^ d * T^[d] n := by
    induction d with
    | zero => simp [oddSteps]
    | succ d ih =>
      simp only [oddSteps, Finset.card_filter, Finset.sum_range_succ, Function.iterate_succ_apply', T, pow_succ] at ih ⊢
      generalize T^[d] n = m at *
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · simp [show 2 * k / 2 = k by omega] at ih ⊢
        nlinarith
      · simp [show (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 by omega, Nat.add_mod, pow_succ] at ih ⊢
        nlinarith [Nat.one_le_two_pow (n := d)]
  intro n _ d
  refine ⟨fun ⟨_, hlt, _⟩ => Nat.lt_of_mul_lt_mul_right ((t n d).trans_lt (Nat.mul_lt_mul_of_pos_left hlt (by positivity))), fun ⟨hlt, hle⟩ => ⟨Nat.pos_of_ne_zero fun h => by simp [h, oddSteps] at hlt, fun e _ hed => Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right n (hle e hed)).trans (t n e)) (by positivity)⟩⟩
