import OMAReductions.R_oeis_a228947_R1

-- Reduction oeis-a228947.R1.H3.R2 of step oeis-a228947.R1.H3
-- Credit: @raineyjanella22-jpg

namespace OMA.R_oeis_a228947_R1_H3_R2

open ArithmeticFunction

/-- Four odd prime factors including at least one small prime in `{3, 5, 7}`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 → (3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Five or more distinct odd prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

lemma geom_sum_mul {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range m, p ^ i) + 1 = p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ m + p ^ m = p * p ^ m := by
      calc (p - 1) * p ^ m + p ^ m = (p - 1 + 1) * p ^ m := by ring
        _ = p * p ^ m := by rw [Nat.sub_add_cancel hp]
    omega

lemma sigma_mul_totient_le_sq (n : ℕ) :
    sigma 1 n * Nat.totient n ≤ n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    have hgeom := geom_sum_mul (by linarith [hp.two_le] : 1 ≤ p) (k + 1)
    have hsig : (p - 1) * sigma 1 (p ^ k) ≤ p ^ (k + 1) := by
      rw [sigma_one_apply_prime_pow hp]
      omega
    have hphi : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
    have hexp : p ^ (k - 1) * p ^ (k + 1) = (p ^ k) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rw [hphi]
    calc sigma 1 (p ^ k) * (p ^ (k - 1) * (p - 1))
        = p ^ (k - 1) * ((p - 1) * sigma 1 (p ^ k)) := by ring
      _ ≤ p ^ (k - 1) * p ^ (k + 1) := Nat.mul_le_mul_left _ hsig
      _ = (p ^ k) ^ 2 := hexp
  | coprime a b _ _ hcop ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]
    calc (sigma 1 a * sigma 1 b) * (Nat.totient a * Nat.totient b)
        = (sigma 1 a * Nat.totient a) * (sigma 1 b * Nat.totient b) := by ring
      _ ≤ a ^ 2 * b ^ 2 := Nat.mul_le_mul ha hb
      _ = (a * b) ^ 2 := by ring

lemma prime_ge_eleven {m p : ℕ} (hodd : Odd m)
    (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (h7 : ¬ 7 ∣ m) (hp : p ∈ m.primeFactors) :
    11 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  have hne3 : p ≠ 3 := fun h => h3 (h ▸ hdvd)
  have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
  have hne7 : p ≠ 7 := fun h => h7 (h ▸ hdvd)
  by_contra hlt
  push Not at hlt
  have := hpr.two_le
  interval_cases p <;> norm_num at hpr <;> contradiction

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1.H3 := by
  intro h1 h2 m hodd hcard
  rcases Nat.lt_or_ge m.primeFactors.card 5 with hlt | hge
  · have h4 : m.primeFactors.card = 4 := by omega
    by_cases hsmall : 3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m
    · exact h1 m hodd h4 hsmall
    · push Not at hsmall
      rcases hsmall with ⟨h3, h5, h7⟩
      intro heq
      have hm_pos : 0 < m := by
        rcases hodd with ⟨k, rfl⟩
        omega
      have hprod_ge : ((10 : ℚ) / 11) ^ 4 ≤
          ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := by
        rw [Nat.primeFactors_pow m two_ne_zero]
        have hconst : ((10 : ℚ) / 11) ^ 4 = ∏ _p ∈ m.primeFactors, ((10 : ℚ) / 11) := by
          rw [Finset.prod_const, h4]
        rw [hconst]
        refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
        have hp11 : (11 : ℚ) ≤ (p : ℚ) := by
          exact_mod_cast prime_ge_eleven hodd h3 h5 h7 hp
        have hp_pos : (0 : ℚ) < p := by linarith
        rw [le_sub_iff_add_le, inv_eq_one_div]
        have : (1 : ℚ) / p ≤ 1 / 11 := one_div_le_one_div_of_le (by norm_num) hp11
        linarith
      have hphi_q : (10000 : ℚ) * (m ^ 2 : ℕ) ≤ 14641 * (Nat.totient (m ^ 2) : ℕ) := by
        have htot : (Nat.totient (m ^ 2) : ℚ) =
            (m ^ 2 : ℕ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
          Nat.totient_eq_mul_prod_factors (m ^ 2)
        have hA_nn : (0 : ℚ) ≤ (m ^ 2 : ℕ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hprod_ge hA_nn
        rw [← htot] at hmul
        norm_num at hmul
        push_cast
        linarith
      have hphi_nat : 10000 * m ^ 2 ≤ 14641 * Nat.totient (m ^ 2) := by
        exact_mod_cast hphi_q
      have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
        rw [← heq]
        exact sigma_mul_totient_le_sq (m ^ 2)
      have h1_le : 10000 * (m ^ 2) ^ 2 ≤ 14641 * (m ^ 2 * Nat.totient (m ^ 2)) := by
        have := Nat.mul_le_mul_left (m ^ 2) hphi_nat
        linarith
      have h2_le : 10000 ^ 2 * (m ^ 2) ^ 2 ≤ 14641 ^ 2 * (Nat.totient (m ^ 2)) ^ 2 := by
        have := Nat.mul_le_mul hphi_nat hphi_nat
        linarith
      have hA_sq_pos : 0 < (m ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_pos hm_pos)
      linarith
  · exact h2 m hodd hge

end OMA.R_oeis_a228947_R1_H3_R2
