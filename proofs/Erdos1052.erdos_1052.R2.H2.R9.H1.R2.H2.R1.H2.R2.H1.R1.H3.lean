-- Credit: @MBimrose
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H2.R1.H2.R2.H1.R1.H3: hypothesis H3 of reduction
-- Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H2.R1.H2.R2.H1.R1
--
-- Idea.  In `65 ∣ (2*2^a)*d*(∏ p ∈ T, p)` the factors `5` and `13` cannot sit on the power of two
-- (`5, 13 ∤ 2 * 2^a = 2^(a+1)`, as both are odd primes) and cannot sit on the product over `T`
-- (each `p ∈ T` is a prime different from `5` and from `13`, so `5 ∤ p` and `13 ∤ p` and, a prime
-- dividing a product of primes, `5` and `13` do not divide `∏ p ∈ T, p`).  Being prime, `5` and
-- `13` therefore divide `d`; as they are distinct they are coprime, so `5 * 13 = 65` divides `d`.

open OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1

/-- An odd prime `q` that is not one of the primes of `T` and divides `2*2^a * d * ∏ p ∈ T, p`
divides the odd part `d`: it misses the power of two and it misses the product over `T`. -/
theorem Erdos1052_R2_H2_R9_localize_prime_dvd_odd_part {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (a d : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ q)
    (h : q ∣ (2*2^a)*d*(∏ p ∈ T, p)) : q ∣ d := by
  -- `q` does not divide `2`, hence not `2 * 2^a = 2^(a+1)` either.
  have hq2' : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd)
  have hpow : ¬ q ∣ 2 * 2 ^ a := by
    intro hd
    have hd' : q ∣ 2 ^ (a+1) := by
      rw [pow_succ']
      exact hd
    exact hq2' (hq.dvd_of_dvd_pow hd')
  -- and it does not divide a product of primes none of which is `q`.
  have hprod : ¬ q ∣ ∏ p ∈ T, p := by
    intro hd
    obtain ⟨p, hpT, hqp⟩ := (hq.prime.dvd_finsetProd_iff (g := fun p => p)).mp hd
    exact (hT p hpT).2 ((Nat.prime_dvd_prime_iff_eq hq (hT p hpT).1).mp hqp).symm
  rcases hq.dvd_mul.mp h with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact absurd h2 hpow
    · exact h2
  · exact absurd h1 hprod

/-- The target: `65 ∣ d`.  Splitting `65 = 5 * 13` into its two primes. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro a d T hT h
  have h5 : (5:ℕ).Prime := by norm_num
  have h13 : (13:ℕ).Prime := by norm_num
  have h5' : (5:ℕ) ∣ (2*2^a)*d*(∏ p ∈ T, p) := (by norm_num : (5:ℕ) ∣ 65).trans h
  have h13' : (13:ℕ) ∣ (2*2^a)*d*(∏ p ∈ T, p) := (by norm_num : (13:ℕ) ∣ 65).trans h
  have h5d : (5:ℕ) ∣ d :=
    Erdos1052_R2_H2_R9_localize_prime_dvd_odd_part h5 (by norm_num) a d T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) h5'
  have h13d : (13:ℕ) ∣ d :=
    Erdos1052_R2_H2_R9_localize_prime_dvd_odd_part h13 (by norm_num) a d T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩) h13'
  have hcop : Nat.Coprime 5 13 := by decide
  have hmul : 5 * 13 ∣ d := hcop.mul_dvd_of_dvd_of_dvd h5d h13d
  have h65 : (5 * 13 : ℕ) = 65 := rfl
  rwa [h65] at hmul
