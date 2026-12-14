import OMAReductions.R_oeis_a162657_R1_H2_R2
import Mathlib

-- Step oeis-a162657.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a162657.R1.H2.R2
-- Credit: @MatEE404
-- H1: the 15 leftover classes of (a mod 60, b mod 60) for the denominator 2^a 3^b.
-- Route: in every listed class a mod 60 lies in 51..58. Put u = 59 - (a mod 60), so 60 divides a+u+1 and
-- 2^60-1 divides 2^(a+u+1)-1. Write 2^(a+u+1)-1 = 3^t X with 3 not dividing X and take
-- m = 2^(a+u) 3^(b+t+c) r, where r is a product of primes dividing 2^60-1 with sigma(r) = 2^u 3^c s,
-- gcd(s,6)=1; the parity of c is chosen so that b+t+c is even. Then sigma(m)/m = (X/r) Y s/(2^a 3^b)
-- with Y = 1+3+...+3^(b+t+c) odd and prime to 3, and the fraction is in lowest terms.

namespace OMA.G11_a162657_R1_H2_R2_H1

open OMA.R_oeis_a162657_R1

theorem sig_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
  simp [Finset.sum_range_succ] at this
  rw [this]; ring

theorem sig_two (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : Nat.Coprime p q) :
    ArithmeticFunction.sigma 1 (p * q) = (p + 1) * (q + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hpq, sig_prime p hp, sig_prime q hq]

theorem sig_three (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : Nat.Coprime (p * q) r)
    (hpq' : Nat.Coprime p q) :
    ArithmeticFunction.sigma 1 (p * q * r) = (p + 1) * (q + 1) * (r + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hpq, sig_two p q hp hq hpq', sig_prime r hr]

theorem sum3_mod2 (k : ℕ) : (∑ i ∈ Finset.range k, 3 ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod]
    norm_num

theorem sum2_eq (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  rw [Nat.geomSum_eq (le_refl 2)]
  simp

theorem pow_odd (n : ℕ) : ¬ 2 ∣ 2 ^ (n + 1) - 1 := by
  have h1 : 2 ∣ 2 ^ (n + 1) := dvd_pow_self 2 (Nat.succ_ne_zero _)
  have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  generalize 2 ^ (n + 1) = N at h1 h2 ⊢
  omega

theorem pow_ne (n : ℕ) : 2 ^ (n + 1) - 1 ≠ 0 := by
  have h2 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  generalize 2 ^ (n + 1) = N at h2 ⊢
  omega

theorem Y_odd (B : ℕ) (h : B % 2 = 0) : ¬ 2 ∣ ∑ i ∈ Finset.range (B + 1), 3 ^ i := by
  have := sum3_mod2 (B + 1)
  generalize ∑ i ∈ Finset.range (B + 1), 3 ^ i = Y at this ⊢
  omega

theorem par0 (x c : ℕ) (h : x % 2 = 0) (hc : c % 2 = 0) : (x + c) % 2 = 0 := by omega

theorem par1 (x c : ℕ) (h : x % 2 = 1) (hc : c % 2 = 1) : (x + c) % 2 = 0 := by omega

theorem family (a b u r c s t X : ℕ) (hr6 : Nat.Coprime r 6) (hr : r ∣ 2 ^ 60 - 1)
    (hsig : ArithmeticFunction.sigma 1 r = 2 ^ u * 3 ^ c * s) (hs : Nat.Coprime s 6)
    (h60 : 60 ∣ a + u + 1) (hX : ¬ 3 ∣ X) (hx : 2 ^ (a + u + 1) - 1 = 3 ^ t * X)
    (hpar : (b + t + c) % 2 = 0) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 2 ^ a * 3 ^ b := by
  have r2 : Nat.Coprime 2 r := Nat.Coprime.coprime_dvd_left (by norm_num) hr6.symm
  have r3 : Nat.Coprime 3 r := Nat.Coprime.coprime_dvd_left (by norm_num) hr6.symm
  have r0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; norm_num at hr6
    · exact h
  -- r divides X
  obtain ⟨k, hk⟩ := h60
  have hdiv : 2 ^ 60 - 1 ∣ 2 ^ (a + u + 1) - 1 := by
    rw [hk]; exact Nat.pow_sub_one_dvd_pow_sub_one 2 (Dvd.intro k rfl)
  have hrX : r ∣ X := by
    have h1 : r ∣ 3 ^ t * X := hx ▸ dvd_trans hr hdiv
    exact (Nat.Coprime.pow_left t r3).symm.dvd_of_dvd_mul_left h1
  obtain ⟨w, hw⟩ := hrX
  -- oddness of 2^n - 1
  have hodd : ¬ 2 ∣ 2 ^ (a + u + 1) - 1 := pow_odd (a + u)
  have w2 : ¬ 2 ∣ w := by
    intro h; apply hodd; rw [hx, hw]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _
  have w3 : ¬ 3 ∣ w := by
    intro h; apply hX; rw [hw]; exact Dvd.dvd.mul_left h _
  have Y2 : ¬ 2 ∣ ∑ i ∈ Finset.range (b + t + c + 1), 3 ^ i := Y_odd (b + t + c) hpar
  have Y3 : ¬ 3 ∣ ∑ i ∈ Finset.range (b + t + c + 1), 3 ^ i := not_dvd_S 3 (b + t + c) Nat.prime_three
  have s2 : ¬ 2 ∣ s := by
    intro h; have := Nat.Coprime.coprime_dvd_right (show 2 ∣ 6 by norm_num) hs
    rw [Nat.coprime_two_right] at this
    exact (Nat.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr h)
  have s3 : ¬ 3 ∣ s := by
    intro h; have := Nat.Coprime.coprime_dvd_right (show 3 ∣ 6 by norm_num) hs
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp this.symm h
  -- the witness
  have c23 : Nat.Coprime (2 ^ (a + u)) (3 ^ (b + t + c)) := Nat.Coprime.pow _ _ (by norm_num)
  have cr : Nat.Coprime (2 ^ (a + u) * 3 ^ (b + t + c)) r :=
    Nat.Coprime.mul (Nat.Coprime.pow_left _ r2) (Nat.Coprime.pow_left _ r3)
  have hsm : (∑ d ∈ (2 ^ (a + u) * 3 ^ (b + t + c) * r).divisors, d) = (3 ^ t * (r * w)) * (∑ i ∈ Finset.range (b + t + c + 1), 3 ^ i) * (2 ^ u * 3 ^ c * s) := by
    rw [sigma_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cr,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c23,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three, sum2_eq, hx, hw, hsig]
  have mpos : 0 < 2 ^ (a + u) * 3 ^ (b + t + c) * r :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) r0
  refine ⟨2 ^ (a + u) * 3 ^ (b + t + c) * r, mpos, den_of _ _ (w * (∑ i ∈ Finset.range (b + t + c + 1), 3 ^ i) * s) mpos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) ?_ ?_⟩
  · rw [hsm]; ring
  · have cp2 : Nat.Coprime (w * (∑ i ∈ Finset.range (b + t + c + 1), 3 ^ i) * s) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
      · rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
        · exact w2 h
        · exact Y2 h
      · exact s2 h
    have cp3 : Nat.Coprime (w * (∑ i ∈ Finset.range (b + t + c + 1), 3 ^ i) * s) 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
        · exact w3 h
        · exact Y3 h
      · exact s3 h
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ cp2) (Nat.Coprime.pow_right _ cp3)

theorem pick (a b u r0 c0 s0 r1 c1 s1 : ℕ) (h60 : 60 ∣ a + u + 1)
    (k0 : Nat.Coprime r0 6 ∧ r0 ∣ 2 ^ 60 - 1 ∧ ArithmeticFunction.sigma 1 r0 = 2 ^ u * 3 ^ c0 * s0 ∧
      Nat.Coprime s0 6 ∧ c0 % 2 = 0)
    (k1 : Nat.Coprime r1 6 ∧ r1 ∣ 2 ^ 60 - 1 ∧ ArithmeticFunction.sigma 1 r1 = 2 ^ u * 3 ^ c1 * s1 ∧
      Nat.Coprime s1 6 ∧ c1 % 2 = 1) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 2 ^ a * 3 ^ b := by
  have hne : 2 ^ (a + u + 1) - 1 ≠ 0 := pow_ne (a + u)
  obtain ⟨t, X, hX, hx⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne 3 (by norm_num)
  rcases Nat.mod_two_eq_zero_or_one (b + t) with h | h
  · exact family a b u r0 c0 s0 t X k0.1 k0.2.1 k0.2.2.1 k0.2.2.2.1 h60 hX hx (par0 (b + t) c0 h k0.2.2.2.2)
  · exact family a b u r1 c1 s1 t X k1.1 k1.2.1 k1.2.2.1 k1.2.2.2.1 h60 hX hx (par1 (b + t) c1 h k1.2.2.2.2)

end OMA.G11_a162657_R1_H2_R2_H1

open OMA.G11_a162657_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a162657_R1_H2_R2.H1 := by
  intro a b _ _ _ hmem
  have hk : (60 * (a % 60) + b % 60) / 60 = a % 60 := by omega
  have hL : ∀ k ∈ ([3060,3070,3090,3096,3118,3237,3239,3299,3310,3358,3419,3420,3456,3478,3539] : List ℕ),
      k / 60 = 51 ∨ k / 60 = 53 ∨ k / 60 = 54 ∨ k / 60 = 55 ∨ k / 60 = 56 ∨ k / 60 = 57 ∨ k / 60 = 58 := by
    decide
  have hcase := hL _ hmem
  rw [hk] at hcase
  rcases hcase with h | h | h | h | h | h | h
  · exact pick a b 8 (7 * 31) 0 1 (11 * 13 * 31) 1 7 (by omega)
      ⟨by norm_num, by norm_num, by rw [sig_two 7 31 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by rw [sig_three 11 13 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
  · exact pick a b 6 (7 * 151) 0 19 (7 * 11 * 13) 1 7 (by omega)
      ⟨by norm_num, by norm_num, by rw [sig_two 7 151 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by rw [sig_three 7 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
  · exact pick a b 5 31 0 1 (7 * 11) 1 1 (by omega)
      ⟨by norm_num, by norm_num, by rw [sig_prime 31 (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by rw [sig_two 7 11 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
  · exact pick a b 4 (7 * 13) 0 7 (5 * 7) 1 1 (by omega)
      ⟨by norm_num, by norm_num, by rw [sig_two 7 13 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by rw [sig_two 5 7 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
  · exact pick a b 3 7 0 1 (11 * 13) 1 7 (by omega)
      ⟨by norm_num, by norm_num, by rw [sig_prime 7 (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by rw [sig_two 11 13 (by norm_num) (by norm_num) (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
  · exact pick a b 2 331 0 83 11 1 1 (by omega)
      ⟨by norm_num, by norm_num, by rw [sig_prime 331 (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by rw [sig_prime 11 (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
  · exact pick a b 1 13 0 7 5 1 1 (by omega)
      ⟨by norm_num, by norm_num, by rw [sig_prime 13 (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by rw [sig_prime 5 (by norm_num)] <;> norm_num, by norm_num, by norm_num⟩
