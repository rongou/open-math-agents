import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# The cofactor of x + 1 in x^m + 1 forces B = x + 1 and m prime

Since m is odd, x + 1 ∣ x^m + 1; writing x + 1 = B·c and x^m + 1 = (x + 1)·A gives r = c·A, and
A ≠ 1 because x^m > x, so c = 1. If m = a·b with 2 ≤ a < m, then a, b are odd, so
x^a + 1 ∣ x^m + 1 and x + 1 ∣ x^a + 1; primality of r = E·D forces x^a = x or x^m = x^a, absurd.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x B r m hx hm hmo hB hBr hr
  have hlt : ∀ i j : ℕ, i < j → x ^ i < x ^ j := fun i j h => Nat.pow_lt_pow_right (by omega) h
  obtain ⟨A, hA⟩ : x + 1 ∣ x ^ m + 1 := by simpa using hmo.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c, hc⟩ := hB
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, zero_mul] at hBr; omega
    · exact h
  have hrc : r = c * A := by
    have : B * r = B * (c * A) := by rw [hBr, hA, hc, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hB0 this
  have hx1m : x ^ 1 < x ^ m := hlt 1 m (by omega)
  have hA1 : A ≠ 1 := by
    rintro rfl
    rw [mul_one] at hA
    rw [pow_one] at hx1m
    omega
  have hc1 : c = 1 := by
    rw [hrc] at hr
    rcases Nat.prime_mul_iff.mp hr with ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd h hA1
    · exact h
  refine ⟨by rw [hc, hc1, mul_one], ?_⟩
  by_contra hmp
  obtain ⟨a, ham, ha2, hamlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hmp
  obtain ⟨b, hb⟩ := ham
  have hmo' : Odd (a * b) := hb ▸ hmo
  have hao : Odd a := Nat.Odd.of_mul_left hmo'
  have hbo : Odd b := Nat.Odd.of_mul_right hmo'
  obtain ⟨D, hD⟩ : x ^ a + 1 ∣ x ^ m + 1 := by
    have := hbo.nat_add_dvd_pow_add_pow (x ^ a) 1
    rw [one_pow, ← pow_mul, ← hb] at this
    exact this
  obtain ⟨E, hE⟩ : x + 1 ∣ x ^ a + 1 := by simpa using hao.nat_add_dvd_pow_add_pow x 1
  have hrED : r = E * D := by
    have h1 : (x + 1) * r = (x + 1) * (E * D) := by
      rw [← mul_assoc, ← hE, ← hD, ← hBr, hc, hc1, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have ha3 : 3 ≤ a := by obtain ⟨t, ht⟩ := hao; omega
  rw [hrED] at hr
  rcases Nat.prime_mul_iff.mp hr with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, mul_one] at hD
    have := hlt a m hamlt
    omega
  · rw [h, mul_one] at hE
    have := hlt 1 a (by omega)
    rw [pow_one] at this
    omega
