import OMAStatements.S_oeis_a354072

-- Reduction oeis-a354072.R1 of A354072: Perfect numbers that are the sum of the divisors of some number.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a354072_R1

/-- Every even perfect number other than `8128` (i.e., `2^(p-1) * (2^p - 1)` for a Mersenne prime
`2^p - 1` with `p ≠ 7`, or equivalently every even perfect `n ≠ 8128`) is a value of `sigma 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Perfect → Even n → n ≠ 8128 →
    ∃ m : ℕ, 1 ≤ m ∧ ArithmeticFunction.sigma 1 m = n

/-- Every odd perfect number (if any exists) is a value of `sigma 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Perfect → Odd n →
    ∃ m : ℕ, 1 ≤ m ∧ ArithmeticFunction.sigma 1 m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354072.main := by
  intro h1 h2
  have hperf8128 : Nat.Perfect 8128 := by
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)]
    have hsig8128 : ∑ d ∈ (8128 : ℕ).divisors, d = ArithmeticFunction.sigma 1 8128 := by
      simp [ArithmeticFunction.sigma_apply]
    rw [hsig8128]
    have hcop : Nat.Coprime 64 127 := by decide
    have hmul : ArithmeticFunction.sigma 1 (64 * 127) =
        ArithmeticFunction.sigma 1 64 * ArithmeticFunction.sigma 1 127 :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    have h64 : ArithmeticFunction.sigma 1 64 = 127 := by
      simp [ArithmeticFunction.sigma_apply]; decide
    have h127 : ArithmeticFunction.sigma 1 127 = 128 := by
      simp [ArithmeticFunction.sigma_apply]; decide
    simpa [h64, h127] using hmul
  have hno8128 : ¬ ∃ m : ℕ, 1 ≤ m ∧ ArithmeticFunction.sigma 1 m = 8128 := by
    rintro ⟨m, hm1, hsig⟩
    have hm0 : m ≠ 0 := by omega
    -- Classification of prime powers p^e (p prime, e ≥ 1) whose sigma divides 8128 = 2^6 * 127.
    have hpp_dvd : ∀ p e : ℕ, p.Prime → 1 ≤ e →
        ArithmeticFunction.sigma 1 (p ^ e) ∣ 8128 →
        (p = 2 ∧ e = 6) ∨ (p = 3 ∧ e = 1) ∨ (p = 7 ∧ e = 1) ∨ (p = 31 ∧ e = 1) := by
      intro p e hp he hdvd
      have hsig_pe : ArithmeticFunction.sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i :=
        ArithmeticFunction.sigma_one_apply_prime_pow hp
      -- Lower bound: sigma(p^e) ≥ 1 + p, and if e ≥ 2 then sigma(p^e) ≥ 1 + p + p^2.
      have hge1 : 1 + p ≤ ArithmeticFunction.sigma 1 (p ^ e) := by
        rw [hsig_pe]
        have hsub : {0, 1} ⊆ Finset.range (e + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_range]
          omega
        have hsum := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
        simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hsum
        exact hsum
      have hle8128 : ArithmeticFunction.sigma 1 (p ^ e) ≤ 8128 :=
        Nat.le_of_dvd (by omega) hdvd
      by_cases he1 : e = 1
      · subst he1
        have hsp : ArithmeticFunction.sigma 1 (p ^ 1) = p + 1 := by
          rw [hsig_pe, Finset.sum_range_succ, Finset.sum_range_one]
          ring
        rw [hsp] at hdvd
        -- p + 1 divides 8128 = 2^6 * 127, so p + 1 ∈ {2,4,8,16,32,64,127,254,508,1016,2032,4064,8128}.
        -- All values except p = 3, 7, 31 make p composite (or p = 1, not prime).
        have hmem : p + 1 ∈ ({1, 2, 4, 8, 16, 32, 64, 127, 254, 508, 1016, 2032, 4064, 8128} : Finset ℕ) := by
          have hd_split : ∃ a b : ℕ, a ∣ 64 ∧ b ∣ 127 ∧ a * b = p + 1 := by
            have h8128 : (8128 : ℕ) = 64 * 127 := by norm_num
            rw [h8128] at hdvd
            exact Nat.dvd_mul.mp hdvd
          rcases hd_split with ⟨a, b, ha, hb, hab⟩
          have ha_mem : a ∈ ({1, 2, 4, 8, 16, 32, 64} : Finset ℕ) := by
            have : a ∈ Nat.divisors 64 := Nat.mem_divisors.mpr ⟨ha, by omega⟩
            have hd1 : Nat.divisors 64 = {1, 2, 4, 8, 16, 32, 64} := by decide
            rwa [hd1] at this
          have hb_mem : b ∈ ({1, 127} : Finset ℕ) := by
            have : b ∈ Nat.divisors 127 := Nat.mem_divisors.mpr ⟨hb, by omega⟩
            have hd2 : Nat.divisors 127 = {1, 127} := by decide
            rwa [hd2] at this
          have hprod_mem : ∀ x ∈ ({1, 2, 4, 8, 16, 32, 64} : Finset ℕ),
              ∀ y ∈ ({1, 127} : Finset ℕ),
              x * y ∈ ({1, 2, 4, 8, 16, 32, 64, 127, 254, 508, 1016, 2032, 4064, 8128} : Finset ℕ) := by
            decide
          rw [← hab]
          exact hprod_mem a ha_mem b hb_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · exfalso; have := hp.two_le; omega
        · exfalso; have := hp.two_le; omega
        · right; left; exact ⟨by omega, rfl⟩
        · right; right; left; exact ⟨by omega, rfl⟩
        · exfalso; have : 3 ∣ p := ⟨5, by omega⟩; rcases hp.eq_one_or_self_of_dvd 3 this with h1 | h1 <;> omega
        · right; right; right; exact ⟨by omega, rfl⟩
        · exfalso; have : 3 ∣ p := ⟨21, by omega⟩; rcases hp.eq_one_or_self_of_dvd 3 this with h1 | h1 <;> omega
        · exfalso; have : 2 ∣ p := ⟨63, by omega⟩; rcases hp.eq_one_or_self_of_dvd 2 this with h1 | h1 <;> omega
        · exfalso; have : 11 ∣ p := ⟨23, by omega⟩; rcases hp.eq_one_or_self_of_dvd 11 this with h1 | h1 <;> omega
        · exfalso; have : 3 ∣ p := ⟨169, by omega⟩; rcases hp.eq_one_or_self_of_dvd 3 this with h1 | h1 <;> omega
        · exfalso; have : 5 ∣ p := ⟨203, by omega⟩; rcases hp.eq_one_or_self_of_dvd 5 this with h1 | h1 <;> omega
        · exfalso; have : 3 ∣ p := ⟨677, by omega⟩; rcases hp.eq_one_or_self_of_dvd 3 this with h1 | h1 <;> omega
        · exfalso; have : 17 ∣ p := ⟨239, by omega⟩; rcases hp.eq_one_or_self_of_dvd 17 this with h1 | h1 <;> omega
        · exfalso; have : 3 ∣ p := ⟨2709, by omega⟩; rcases hp.eq_one_or_self_of_dvd 3 this with h1 | h1 <;> omega
      · -- Case e ≥ 2: p^2 < sigma(p^e) ≤ 8128, so p ≤ 90 and e ≤ 12.
        have he2 : 2 ≤ e := by omega
        have hge2 : 1 + p + p ^ 2 ≤ ArithmeticFunction.sigma 1 (p ^ e) := by
          rw [hsig_pe]
          have hsub : {0, 1, 2} ⊆ Finset.range (e + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_range]
            omega
          have hsum := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
          have hcalc : ∑ x ∈ ({0, 1, 2} : Finset ℕ), p ^ x = 1 + p + p ^ 2 := by
            simp [Finset.sum_insert, pow_zero, pow_one, add_assoc]
          omega
        have hp90 : p ≤ 90 := by nlinarith
        have h2e : 2 ^ e ≤ ArithmeticFunction.sigma 1 (p ^ e) := by
          rw [hsig_pe]
          have hmem : e ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
          have h1 : p ^ e ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
          omega
        have he12 : e ≤ 12 := by
          by_contra hgt
          have h13 : 13 ≤ e := by omega
          have : 2 ^ 13 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) h13
          omega
        rw [hsig_pe] at hdvd
        have hpe_le : p ^ e ≤ 8128 := by
          have hmem : e ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
          have h1 : p ^ e ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          omega
        have hcheck : ∀ q ∈ Finset.Icc 2 90, ∀ f ∈ Finset.Icc 2 12,
            q ^ f ≤ 8128 → (∑ i ∈ Finset.range (f + 1), q ^ i) ∣ 8128 → q = 2 ∧ f = 6 := by
          intro q hq f hf hle hdv
          -- If f ≥ 3 then q ≤ 20; if f ≥ 4 then q ≤ 9; etc., so decide on (Finset.Icc 2 90) with q^f ≤ 8128!
          have hdec : ∀ q ∈ Finset.Icc 2 90, ∀ f ∈ Finset.Icc 2 12,
              (if q ^ f ≤ 8128 then (∑ i ∈ Finset.range (f + 1), q ^ i) ∣ 8128 else False) →
              q = 2 ∧ f = 6 := by
            decide +kernel
          exact hdec q hq f hf (by simp [hle, hdv])
        left
        exact hcheck p (Finset.mem_Icc.mpr ⟨hp.two_le, hp90⟩) e (Finset.mem_Icc.mpr ⟨he2, he12⟩) hpe_le hdvd
    have hprod_eq : ArithmeticFunction.sigma 1 m =
        ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
      have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hm0).symm
      conv_lhs => rw [hfac]
      exact ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ m.factorization p) m.primeFactors
        (fun p hp q hq hne =>
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _)
    have hsub : m.primeFactors ⊆ {2, 3, 7, 31} := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have he : 1 ≤ m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp_mem))
      have hdvd_sig : ArithmeticFunction.sigma 1 (p ^ m.factorization p) ∣ 8128 := by
        rw [← hsig, hprod_eq]
        exact Finset.dvd_prod_of_mem _ hp_mem
      rcases hpp_dvd p (m.factorization p) hp he hdvd_sig with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp
    have hval : ∀ p ∈ m.primeFactors,
        ArithmeticFunction.sigma 1 (p ^ m.factorization p) =
        if p = 2 then 127 else if p = 3 then 4 else if p = 7 then 8 else 32 := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have he : 1 ≤ m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp_mem))
      have hdvd_sig : ArithmeticFunction.sigma 1 (p ^ m.factorization p) ∣ 8128 := by
        rw [← hsig, hprod_eq]
        exact Finset.dvd_prod_of_mem _ hp_mem
      rcases hpp_dvd p (m.factorization p) hp he hdvd_sig with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, h1]; rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide)]; decide
      · rw [h2, h1]; rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide)]; decide
      · rw [h2, h1]; rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide)]; decide
      · rw [h2, h1]; rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide)]; decide
    have hprod_val : ∏ p ∈ m.primeFactors,
        (if p = 2 then (127 : ℕ) else if p = 3 then 4 else if p = 7 then 8 else 32) = 8128 := by
      rw [← Finset.prod_congr rfl hval, ← hprod_eq, hsig]
    have hnone : ∀ S ∈ ({2, 3, 7, 31} : Finset ℕ).powerset,
        (∏ p ∈ S, (if p = 2 then (127 : ℕ) else if p = 3 then 4 else if p = 7 then 8 else 32)) ≠ 8128 := by
      decide
    exact hnone m.primeFactors (Finset.mem_powerset.mpr hsub) hprod_val
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hperf, hno⟩
    by_contra hne
    rcases Nat.even_or_odd n with heven | hodd
    · exact hno (h1 n hperf heven hne)
    · exact hno (h2 n hperf hodd)
  · rintro rfl
    exact ⟨hperf8128, hno8128⟩
end OMA.R_oeis_a354072_R1
