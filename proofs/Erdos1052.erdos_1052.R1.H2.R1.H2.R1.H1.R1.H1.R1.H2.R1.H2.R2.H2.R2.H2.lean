import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

/-!
Each forbidden divisor of the binary exponent forces a small simple prime
that is 2 modulo 3 and distinct from 5. Both that prime and 5 supply a
factor of 3 to the unitary divisor sum. The repeated-prime lower bound
excludes 3 from the repeated primes.

The three-case obstruction was previously given by thematthewdunlop-cpu in
project desk note #348638, before this independent formalization. The parent
reduction is https://github.com/lefttosolve2/open-math-agents/pull/81269.
The three modular witnesses appear in FeralDrak’s merged high_certificates
table (https://github.com/lefttosolve2/open-math-agents/pull/78120).
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.Erdos1052H2H2R2
  (component_dvd lift_odd_dvd mod_mul_two_pow)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro n S hn hS hfloor h2 h5 ha d hd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hsmall : p < 25000) : ¬ p^2 ∣ n :=
    fun hp2n => (not_le_of_gt hsmall) (hfloor p ((hS p).mpr ⟨hp, hp2, hp2n⟩))
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hsmall : p < 25000) (hpn : p ∣ n) :
      n.factorization p = 1 := by
    have hlo : 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn0).mp (by simpa only [pow_one] using hpn)
    have hhi : ¬ 2 ≤ n.factorization p :=
      fun h => hs hp hp2 hsmall ((hp.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  have h5prime : Nat.Prime 5 := by norm_num
  have h5simple := simple h5prime (by decide) (by decide) h5
  have h5mem := Nat.mem_primeFactors.mpr ⟨h5prime, h5, hn0⟩
  have hval : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hmod : n.factorization 2 % (2 * 64) = 64 := by rw [hval]; exact ha
  have exclude {k q : ℕ} (hk : k % 2 = 1) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
      (hqlt : q < 25000) (hq3 : 3 ∣ q+1) (hseed : q ∣ 2^(64*k)+1) :
      ¬ k ∣ padicValNat 2 n := by
    intro hkdiv
    have hkd : k ∣ n.factorization 2 := by rwa [hval]
    have hr := mod_mul_two_pow (k := 64) ⟨6, rfl⟩ hmod hk hkd
    have hqn : q ∣ n := component_dvd hn Nat.prime_two h2 hq hq2 (lift_odd_dvd hr hseed)
    have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
    have hqsimple := simple hq hq2 hqlt hqn
    have hsub : ({5, q} : Finset ℕ) ⊆ n.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h5mem, hqmem⟩
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) hsub
    rw [Finset.prod_pair hq5.symm, h5simple, hqsimple, pow_one, pow_one, prod_eq_two_mul hn] at hprod
    have h9 : 3^2 ∣ 2*n := by
      rw [pow_two]
      exact (mul_dvd_mul (by decide : 3 ∣ 1+5) (by simpa only [add_comm] using hq3)).trans hprod
    exact hs Nat.prime_three (by decide) (by decide)
      ((by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left h9)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact exclude (q := 11777) (by decide) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · exact exclude (q := 7937) (by decide) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · exact exclude (q := 14081) (by decide) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
