import OMAStatements.S_oeis_a134799

namespace A134799

open OMA.S_oeis_a134799

lemma key (n : ℕ) : ∃ p : ℤ, ¬ 3 ∣ p ∧ iterate n = p / 3 ^ ((3 ^ n - 1) / 2 + 1) := by
  induction n with
  | zero => exact ⟨1, by decide, by norm_num [iterate]⟩
  | succ n ih =>
    obtain ⟨p, hp3, hp⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k, (3 ^ n - 1) / 2 = k := ⟨_, rfl⟩
    have he : (3 ^ (n + 1) - 1) / 2 + 1 = 3 * k + 2 := by
      have : 3 ^ n % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide)); rw [pow_succ]; omega
    obtain ⟨p', hp'⟩ : 2 ∣ p * (3 ^ (2 * k + 2) - p ^ 2) := by
      rcases Int.even_or_odd p with h | h
      · exact (h.mul_right _).two_dvd
      · exact (((Odd.pow (by decide)).sub_odd h.pow).mul_left _).two_dvd
    refine ⟨p', fun h => ?_, ?_⟩
    · rcases Int.prime_three.dvd_mul.1 (hp' ▸ h.mul_left 2) with h | h
      · exact hp3 h
      · exact hp3 (Int.prime_three.dvd_of_dvd_pow ((dvd_sub_right (dvd_pow_self 3 (by omega))).1 h))
    · have h2 : (p : ℚ) * (3 ^ (2 * k + 2) - p ^ 2) = 2 * p' := by exact_mod_cast hp'
      rw [he, iterate, hp, hk, show (p' : ℚ) = p * (3 ^ (2 * k + 2) - p ^ 2) / 2 by linear_combination -h2 / 2]
      field_simp
      ring

end A134799

theorem OMA.solution : type_of% @OMA.S_oeis_a134799.main := by
  intro n
  obtain ⟨p, hp3, hp⟩ := A134799.key n
  have := Rat.den_div_eq_of_coprime (a := p) (b := 3 ^ ((3 ^ n - 1) / 2 + 1)) (by positivity) (by
    rw [Int.natAbs_pow]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2
      fun h => hp3 (Int.natCast_dvd.2 h)).symm)
  rw [hp, OMA.S_oeis_a134799.term, ← pow_succ']
  exact_mod_cast this
