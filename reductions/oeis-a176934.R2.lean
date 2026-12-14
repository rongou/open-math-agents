import OMAStatements.S_oeis_a176934

namespace OMA.R_oeis_a176934_R2

/-- A positive exponent giving a prime value of `7 ^ m + 10 ^ m` must be a power of two. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → (7 ^ m + 10 ^ m).Prime → ∃ j : ℕ, m = 2 ^ j

/-- No generalized Fermat-type number `7 ^ (2 ^ j) + 10 ^ (2 ^ j)` of index at least three is prime. -/
def H2 : Prop := ∀ j : ℕ, 3 ≤ j → ¬ (7 ^ 2 ^ j + 10 ^ 2 ^ j).Prime

lemma h1_true : H1 := by
  intro m hm hp
  obtain ⟨k, d, hd, hmd⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
  set x := 7 ^ 2 ^ k with hx
  set y := 10 ^ 2 ^ k with hy
  have hxy : 7 ^ m + 10 ^ m = x ^ d + y ^ d := by
    rw [hmd, pow_mul, pow_mul]
  have hdiv : x + y ∣ x ^ d + y ^ d := Odd.nat_add_dvd_pow_add_pow x y hd
  rw [← hxy] at hdiv
  have hx7 : 7 ≤ x := by
    calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
  have hy7 : 10 ≤ y := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
  rcases (Nat.dvd_prime hp).1 hdiv with h | h
  · omega
  · by_cases hd1 : d = 1
    · exact ⟨k, by rw [hmd, hd1, mul_one]⟩
    · exfalso
      have hd3 : 3 ≤ d := by
        obtain ⟨t, ht⟩ := hd
        omega
      have h1 : x < x ^ d := by
        calc x = x ^ 1 := by simp
          _ < x ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : y ≤ y ^ d := by
        calc y = y ^ 1 := by simp
          _ ≤ y ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176934.main := by
  intro h1 h2
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, m, rfl⟩
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · obtain ⟨j, rfl⟩ := h1 m (by omega) hq
      by_cases hj : j < 3
      · interval_cases j <;> norm_num
      · exact absurd hq (h2 j (by omega))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, 0, by norm_num⟩
    · exact ⟨by norm_num, 1, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num⟩

end OMA.R_oeis_a176934_R2
