import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R2
import Mathlib

namespace OMA.SplitTwo

lemma split_two (d a : ℕ) (hd : Odd d) (ha : 0 < a) :
    (∏ q ∈ (2^a * d).primeFactors, (1 + q ^ (2^a * d).factorization q)) =
      (1 + 2^a) * ∏ q ∈ d.primeFactors, (1 + q ^ d.factorization q) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact absurd hd (by decide)
  have h2d : ¬ 2 ∣ d := fun h => (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr h)
  have hcop : Nat.Coprime (2 ^ a) d :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2d)
  have hpf : (2 ^ a * d).primeFactors = {2} ∪ d.primeFactors := by
    rw [Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
  have hdisj : Disjoint ({2} : Finset ℕ) d.primeFactors := by
    rw [Finset.disjoint_singleton_left]
    exact fun h => h2d (Nat.dvd_of_mem_primeFactors h)
  rw [hpf, Finset.prod_union hdisj, Finset.prod_singleton]
  have hfac : (2 ^ a * d).factorization = (2 ^ a).factorization + d.factorization :=
    Nat.factorization_mul (pow_ne_zero a two_ne_zero) hd0
  have h2 : (2 ^ a * d).factorization 2 = a := by
    rw [hfac, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd h2d]
    simp
  rw [h2]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : q ≠ 2 := fun h => h2d (h ▸ Nat.dvd_of_mem_primeFactors hq)
  have : (2 ^ a * d).factorization q = d.factorization q := by
    rw [hfac, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two]
    simp [hq2.symm]
  rw [this]

end OMA.SplitTwo

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R2.H2 :=
  fun d a hd ha => OMA.SplitTwo.split_two d a hd ha
