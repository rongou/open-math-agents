import OMAReductions.R_oeis_a319036_R1

/-! A congruence sieve for the exponents p = 12n+7 in @DevinWatson's
reduction. The divisors 11, 17, 23, 31, 43 and 127 leave two possible
classes modulo 120, with three further exclusions. -/

namespace OMA.R_oeis_a319036_R1_H2_R1

/-- In each listed class at least one of the two neighbors has a proper divisor. -/
def H1 : Prop := ∀ n : ℕ,
    (n % 2 = 1 ∨ n % 5 = 0 ∨ n % 5 = 1 ∨ n % 7 = 6 ∨ n % 11 = 9 ∨ n % 21 = 4) →
    ¬ ((2 * 3^(12*n+6)-1).Prime ∧ (2 * 3^(12*n+6)+1).Prime)

/-- Only these prime exponents survive the congruence sieve. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (p % 120 = 31 ∨ p % 120 = 103) →
    p % 84 ≠ 79 → p % 132 ≠ 115 → p % 252 ≠ 55 →
    (2 * 3^(p-1)-1).Prime → ¬ (2 * 3^(p-1)+1).Prime

private theorem exponent_residue (n d : ℕ) (hd : 0 < d) :
    (12*n+7) % (12*d) = 12*(n%d)+7 := by
  have h := Nat.mod_add_div n d
  have decomp : 12*n+7 = (12*(n%d)+7) + (12*d)*(n/d) := by
    conv_lhs => rw [← h]
    ring
  have hr := Nat.mod_lt n hd
  rw [decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a319036_R1.H2 := by
  intro sieve residual p hp hmod hminus hplus
  let n := p / 12
  have hform : p = 12*n+7 := by dsimp [n]; omega
  by_cases h : n % 2 = 1 ∨ n % 5 = 0 ∨ n % 5 = 1 ∨ n % 7 = 6 ∨ n % 11 = 9 ∨ n % 21 = 4
  · have hexp : p-1 = 12*n+6 := by omega
    rw [hexp] at hminus hplus
    exact sieve n h ⟨hminus, hplus⟩
  · have h5 : n % 5 ≠ 4 := by
      intro hn
      have hrem := Nat.mod_add_div n 5
      have hd : 5 ∣ p := ⟨12*(n/5)+11, by omega⟩
      have := hp.eq_one_or_self_of_dvd 5 hd
      omega
    have ht : n % 10 = 2 ∨ n % 10 = 8 := by
      have h2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 10)
      have h5' := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 10)
      have cases10 (t : ℕ) (hb : t < 10) (heven : t%2 ≠ 1)
          (h0 : t%5 ≠ 0) (h1 : t%5 ≠ 1) (h4 : t%5 ≠ 4) : t = 2 ∨ t = 8 := by
        interval_cases t <;> norm_num at *
      apply cases10 _ (Nat.mod_lt n (by decide))
      · rw [h2]
        exact fun hn => h (Or.inl hn)
      · rw [h5']
        exact fun hn => h (Or.inr (Or.inl hn))
      · rw [h5']
        exact fun hn => h (Or.inr (Or.inr (Or.inl hn)))
      · rwa [h5']
    apply residual p hp ?_ ?_ ?_ ?_ hminus hplus
    · rw [hform, exponent_residue n 10 (by decide)]
      omega
    · rw [hform, exponent_residue n 7 (by decide)]
      omega
    · rw [hform, exponent_residue n 11 (by decide)]
      omega
    · rw [hform, exponent_residue n 21 (by decide)]
      omega

end OMA.R_oeis_a319036_R1_H2_R1
