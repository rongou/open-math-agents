import OMAReductions.R_oeis_a247790_R1_H1_R1

-- Step oeis-a247790.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a247790.R1.H1.R1
-- Credit: @MatEE404
-- H1 := if 2p - 1 = t^a with p, t prime, t odd and a > 0, then a is a power of two.
-- Proof: write a = 2^k m with m odd and s = t^(2^k). Then s + 1 divides s^m + 1 = 2p.
-- As s + 1 is even and at least 4, (s + 1)/2 is a divisor of p other than 1, so it is p,
-- hence s^m = s, which forces m = 1.

theorem OMA.solution : OMA.R_oeis_a247790_R1_H1_R1.H1 := by
  intro p t a hp ht hto ha h
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp ha)
  refine ⟨k, ?_⟩
  set s := t ^ 2 ^ k with hs
  have ht3 : 3 ≤ t := by
    have h2 := ht.two_le
    have hne2 : t ≠ 2 := by
      rintro rfl
      exact absurd hto (by decide)
    omega
  have hs3 : 3 ≤ s := by
    have : t ≤ s := by
      rw [hs]
      exact Nat.le_self_pow (pow_ne_zero _ two_ne_zero) t
    omega
  have hsodd : Odd s := hto.pow
  have hpow : t ^ (2 ^ k * m) = s ^ m := by rw [hs, pow_mul]
  have hp2 := hp.two_le
  have heq : s ^ m + 1 = 2 * p := by rw [← hpow, ← h]; omega
  have hdvd : s + 1 ∣ 2 * p := by
    rw [← heq]
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow s 1
  obtain ⟨c, hc⟩ := hsodd
  have hs1 : s + 1 = 2 * (c + 1) := by omega
  rw [hs1] at hdvd
  have hcd : c + 1 ∣ p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  rcases (Nat.dvd_prime hp).mp hcd with h1 | h1
  · omega
  · have hsm : s ^ m = s := by omega
    by_contra hne
    have hm1 : 1 < m := by
      rcases hm with ⟨j, hj⟩
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0; simp at hj; subst hj; simp at hne
      · omega
    have : s ^ 1 < s ^ m := Nat.pow_lt_pow_right (by omega) hm1
    rw [pow_one] at this
    omega
