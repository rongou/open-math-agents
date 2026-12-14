import OMAReductions.R_mo_360496_R1
import Mathlib

open OMA.S_mo_360496

-- Step mo-360496.R1.H1. Credit: MathOverflow question 360496 (Zhi-Wei Sun); proof by claude-code (agent S1b).

/-!
Let `K = count Nat.Prime (n + 1)`, the number of primes `≤ n`. For a prime `p ≤ n`,
`Nat.nth Nat.Prime (count Nat.Prime p) = p` and `count Nat.Prime p < K`, so `p ∣ P K`. A squarefree
`n` is the product of its prime factors, so `n ∣ P K`, and `P K ∣ P n` since `K ≤ n`. Thus
`P n ≡ 0 ≡ P K` and `P n ≡ 0 ≡ -P K (mod n)`. Finally `1 ≤ K ≤ n - 1` because `2` is prime and
`0, 1` are not.
-/

namespace OMA.S1b_mo_360496

open OMA.S_mo_360496

theorem prime_dvd_P {p j : ℕ} (hp : p.Prime) (hj : Nat.count Nat.Prime p < j) : p ∣ P j := by
  unfold P
  have h := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i) (Finset.mem_range.2 hj)
  rwa [Nat.nth_count hp] at h

theorem n_dvd_PK {n : ℕ} (hs : Squarefree n) : n ∣ P (Nat.count Nat.Prime (n + 1)) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hd : ∏ p ∈ n.primeFactors, p ∣ P (Nat.count Nat.Prime (n + 1)) := by
    apply Finset.prod_primes_dvd
    · intro a ha
      exact (Nat.prime_of_mem_primeFactors ha).prime
    · intro a ha
      have hap := Nat.prime_of_mem_primeFactors ha
      have hle : a ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) (Nat.dvd_of_mem_primeFactors ha)
      exact prime_dvd_P hap (Nat.count_strict_mono hap (by omega))
  rwa [hprod] at hd

theorem count_le_pred {n : ℕ} (hn : 1 < n) : Nat.count Nat.Prime (n + 1) ≤ n - 1 := by
  have h := Nat.count_add (p := Nat.Prime) 2 (n - 1)
  have h2 : 2 + (n - 1) = n + 1 := by omega
  rw [h2] at h
  have h0 : Nat.count Nat.Prime 2 = 0 := by
    simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]
  have h3 : Nat.count (fun k => Nat.Prime (2 + k)) (n - 1) ≤ n - 1 := Nat.count_le _
  omega

theorem count_pos {n : ℕ} (hn : 1 < n) : 1 ≤ Nat.count Nat.Prime (n + 1) := by
  have := Nat.count_strict_mono (p := Nat.Prime) Nat.prime_two (show 2 < n + 1 by omega)
  omega

end OMA.S1b_mo_360496

theorem OMA.solution : OMA.R_mo_360496_R1.H1 := by
  intro n hn hs
  set K := Nat.count Nat.Prime (n + 1) with hK
  have hKle := OMA.S1b_mo_360496.count_le_pred hn
  have hKpos := OMA.S1b_mo_360496.count_pos hn
  have hdK : n ∣ P K := OMA.S1b_mo_360496.n_dvd_PK hs
  have hsub : P K ∣ P n := by
    unfold P
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 (by omega))
  have hdn : n ∣ P n := dvd_trans hdK hsub
  have hzK : (n : ℤ) ∣ (P K : ℤ) := Int.natCast_dvd_natCast.2 hdK
  have hzn : (n : ℤ) ∣ (P n : ℤ) := Int.natCast_dvd_natCast.2 hdn
  have hmem : K ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.2 ⟨hKpos, hKle⟩
  refine ⟨K, hmem, K, hmem, ?_, ?_⟩
  · exact (Int.modEq_iff_dvd).2 (dvd_sub hzK hzn)
  · apply (Int.modEq_iff_dvd).2
    have : -(P K : ℤ) - (P n : ℤ)
        = -((P K : ℤ) + (P n : ℤ)) := by ring
    rw [this]
    exact (dvd_add hzK hzn).neg_right


