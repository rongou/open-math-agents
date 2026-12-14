import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1

open ArithmeticFunction ArithmeticFunction.sigma

private lemma sum_five_blocks (k t : ℕ) :
    ∑ i ∈ Finset.range (5 * (t + 1)), (10 * k + 1) ^ i =
      5 * ((2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
        ∑ j ∈ Finset.range (t + 1), (10 * k + 1) ^ (5 * j)) := by
  induction t with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ t ih =>
    rw [show 5 * (t + 1 + 1) = 5 * (t + 1) + 5 by omega, Finset.sum_range_add, ih,
      Finset.sum_range_succ (n := t + 1)]
    have hblock : ∑ x ∈ Finset.range 5, (10 * k + 1) ^ (5 * (t + 1) + x) =
        (10 * k + 1) ^ (5 * (t + 1)) * (5 * (2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_add]
      ring
    rw [hblock]
    ring

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1.H1 := by
  intro h p e u hp hcop hu hp5 he5
  have hp_mod5 : p % 5 = 1 := by
    have hval := congrArg ZMod.val hp5
    rw [ZMod.val_natCast] at hval
    exact hval.trans (by decide : (1 : ZMod 5).val = 1)
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp_ne2
    · exact hodd
  have hp_ge11 : 11 ≤ p := by
    have h2 := hp.two_le
    omega
  set k := p / 10
  have hk1 : 1 ≤ k := by omega
  have hp_eq : p = 10 * k + 1 := by omega
  obtain ⟨m, hm⟩ := he5
  have hm1 : 1 ≤ m := by omega
  set t := m - 1
  have he_eq : e = 5 * t + 4 := by omega
  have hsig : σ 1 (p ^ e) / 5 =
      (2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
        ∑ j ∈ Finset.range (t + 1), (10 * k + 1) ^ (5 * j) := by
    rw [sigma_one_apply_prime_pow hp, hp_eq, he_eq, show 5 * t + 4 + 1 = 5 * (t + 1) by omega,
      sum_five_blocks k t, Nat.mul_div_right _ (by decide : 0 < 5)]
  rw [hsig, hp_eq, he_eq]
  rw [hp_eq] at hp hcop
  exact h k t u hk1 hp hcop hu
