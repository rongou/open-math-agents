import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1

/-! Prime divisors of the quotient have multiplicative order sixteen times the exponent prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1.H1 := by
  intro r B hr oddr hr257 seed q hq hB
  have nq : q ≠ 257 := by
    rintro rfl
    obtain ⟨k, rfl⟩ := hB
    have expansion (n : ℕ) : (-256 : ZMod 66049)^n = 1-257*n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, Nat.cast_succ]
        have hz : (66049 : ZMod 66049) = 0 := by decide
        linear_combination (n : ZMod 66049) * hz
    have eqn := congrArg (fun t : ℕ => (t : ZMod 66049)) seed
    push_cast at eqn
    rw [pow_mul] at eqn
    have hpow : (2 : ZMod 66049)^8 = 256 := by decide
    rw [hpow] at eqn
    have exp := expansion r
    rw [oddr.neg_pow] at exp
    have hz : (257 : ZMod 66049)*257 = 0 := by decide
    have z : ((257*r : ℕ) : ZMod 66049) = 0 := by
      push_cast
      linear_combination eqn + exp + (k : ZMod 66049)*hz
    have d := (ZMod.natCast_eq_zero_iff _ _).mp z
    change 257*257 ∣ 257*r at d
    exact hr257 ((Nat.prime_dvd_prime_iff_eq (by norm_num1 : Nat.Prime 257) hr).mp
      ((Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 257)) d)).symm
  have : Fact q.Prime := ⟨hq⟩
  have div : q ∣ 2^(8*r)+1 := seed ▸ dvd_mul_of_dvd_right hB _
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at h
  have neg : (2 : ZMod q)^(8*r) = -1 := by linear_combination h
  have two : (2 : ZMod q) ≠ 0 := by
    intro z
    rw [z, zero_pow (by have := hr.pos; positivity : 8*r ≠ 0)] at neg
    exact one_ne_zero (by linear_combination neg : (1 : ZMod q) = 0)
  have diff : (-1 : ZMod q) ≠ 1 := by
    intro eqn
    apply two
    linear_combination -eqn
  have ord : orderOf (2 : ZMod q) = 16*r := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by have := hr.pos; positivity)
    · rw [show 16*r = (8*r)*2 by omega, pow_mul, neg]
      norm_num
    intro p hp dp
    rcases hp.dvd_mul.mp dp with a | a
    · have d : p ∣ 2^4 := a
      have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)
      subst p
      rwa [show 16*r/2 = 8*r by omega, neg]
    · have ep := (Nat.prime_dvd_prime_iff_eq hp hr).mp a
      subst p
      rw [Nat.mul_div_cancel _ hr.pos]
      intro eqn
      rw [show 16 = 8*2 by decide, pow_mul] at eqn
      rcases sq_eq_one_iff.mp eqn with pos | minus
      · rw [pow_mul, pos, one_pow] at neg
        exact diff neg.symm
      · have z : ((257 : ℕ) : ZMod q) = 0 := by
          norm_num at minus ⊢
          linear_combination minus
        exact nq ((Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 257)).mp
          ((ZMod.natCast_eq_zero_iff _ _).mp z))
  rw [← ord]
  exact ZMod.orderOf_dvd_card_sub_one two
