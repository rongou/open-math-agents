import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1_H1_R3
import Mathlib
-- adapted from proofs/Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R2.H3.lean by @quenzburn
open Finset
namespace T3
lemma prod_pf_pow (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this
lemma pf_prod (t : Finset ℕ) (e : ℕ → ℕ) (ht : ∀ p ∈ t, p.Prime ∧ e p ≠ 0) :
    (∏ p ∈ t, p ^ e p).primeFactors = t := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime ∧ e p ≠ 0 := fun p hp => ht p (mem_insert_of_mem hp)
    have hA := ht a (mem_insert_self a s)
    rw [prod_insert ha, Nat.primeFactors_mul, Nat.primeFactors_prime_pow hA.2 hA.1, ih hs]
    · rfl
    · exact pow_ne_zero _ hA.1.ne_zero
    · exact prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs p hp).1.ne_zero
lemma cop_prod (s t : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hd : Disjoint s t) : Nat.Coprime (∏ p ∈ s, p ^ e p) (∏ q ∈ t, q ^ e q) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact Nat.coprime_pow_primes _ _ (hs p hp) (ht q hq) (fun h => disjoint_left.1 hd hp (h ▸ hq))
lemma sum_unitary (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  set P := n.primeFactors with hP
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ P, n.factorization p ≠ 0 := fun p hp =>
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))).ne'
  have hsplit : ∀ t ⊆ P, (∏ p ∈ P \ t, p ^ n.factorization p) * (∏ p ∈ t, p ^ n.factorization p) = n :=
    fun t ht => by rw [prod_sdiff ht, prod_pf_pow n hn]
  rw [show (∏ p ∈ P, (1 + p ^ n.factorization p)) = ∏ p ∈ P, (p ^ n.factorization p + 1) by
    simp [add_comm], prod_add]
  simp only [prod_const_one, mul_one]
  symm
  apply sum_nbij' (fun t => ∏ p ∈ t, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro t ht
    rw [mem_powerset] at ht
    have h := hsplit t ht
    have hpos : 0 < ∏ p ∈ t, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hPp p (ht hp)).pos _
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Dvd.intro_left _ h, hn⟩, ?_⟩
    rw [show n / ∏ p ∈ t, p ^ n.factorization p = ∏ p ∈ P \ t, p ^ n.factorization p by
      exact Nat.div_eq_of_eq_mul_left hpos h.symm]
    exact cop_prod t (P \ t) _ (fun p hp => hPp p (ht hp)) (fun p hp => hPp p (mem_sdiff.1 hp).1)
      disjoint_sdiff
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    rw [mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn
  · intro t ht
    rw [mem_powerset] at ht
    exact pf_prod t _ fun p hp => ⟨hPp p (ht hp), hPe p (ht hp)⟩
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h => hn (by rw [h] at hdn; exact Nat.eq_zero_of_zero_dvd hdn)
    conv_rhs => rw [← prod_pf_pow d hd0]
    apply prod_congr rfl
    intro p hp
    congr 1
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hdn
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk
    have hkd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    rw [hkd] at hcop
    have hpk : ¬ p ∣ k := fun h => hpp.not_dvd_one
      (by rw [← Nat.Coprime.gcd_eq_one hcop]; exact Nat.dvd_gcd hpd h)
    rw [hk, Nat.factorization_mul hd0 hk0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpk, add_zero]
  · intro t ht; rfl
lemma proper_eq (n : ℕ) (hn : n ≠ 0) : Erdos1052.properUnitaryDivisors n =
    (n.divisors.filter (fun d => d.Coprime (n / d))).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, ⟨h3, hn⟩, h4⟩
  · rintro ⟨hne, ⟨h3, -⟩, h4⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (Nat.pos_of_ne_zero hn),
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3) hne⟩, h3, h4⟩
lemma sum_proper (n : ℕ) (hn : n ≠ 0) :
    n + ∑ i ∈ Erdos1052.properUnitaryDivisors n, i =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [proper_eq n hn, add_sum_erase _ (fun i : ℕ => i) ?_, sum_unitary n hn]
  rw [mem_filter, Nat.mem_divisors, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨⟨dvd_rfl, hn⟩, Nat.coprime_one_right n⟩
lemma iup_iff (n : ℕ) : Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨hn, ?_⟩
    rw [← sum_proper n hn.ne', h]; ring
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    have := sum_proper n hn.ne'
    omega
open Finset
end T3
namespace T4
open Finset
lemma key (n : ℕ) (hn : n ≠ 0)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∣ n ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  set P := n.primeFactors with hP
  have hdiv : 2 ^ (P.erase 2).card ∣ ∏ p ∈ P, (1 + p ^ n.factorization p) := by
    have h1 : ∏ p ∈ P.erase 2, (1 + p ^ n.factorization p) ∣ ∏ p ∈ P, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
    refine dvd_trans ?_ h1
    have : ∏ p ∈ P.erase 2, 2 ∣ ∏ p ∈ P.erase 2, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpP := Finset.mem_erase.1 hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpP.2
      have hodd : Odd p := hpp.odd_of_ne_two hpP.1
      have he : n.factorization p ≠ 0 := by
        have := Nat.support_factorization n
        exact Finsupp.mem_support_iff.1 (by rw [Nat.support_factorization]; exact hpP.2)
      have : Odd (p ^ n.factorization p) := hodd.pow
      obtain ⟨k, hk⟩ := this
      exact ⟨k + 1, by omega⟩
    simpa using this
  rw [h] at hdiv
  have hcard : (P.erase 2).card ≤ (2 * n).factorization 2 := by
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 hdiv
  have hf : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn]
    simp [Nat.Prime.factorization_self Nat.prime_two]
    omega
  refine ⟨?_, by omega⟩
  by_contra hodd
  have h2 : 2 ∉ P := fun hm => hodd (Nat.dvd_of_mem_primeFactors hm)
  have hE : P.erase 2 = P := Finset.erase_eq_of_notMem h2
  have hv : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd
  rw [hE] at hcard
  have hle : P.card ≤ 1 := by omega
  rcases Nat.lt_or_ge P.card 1 with h0 | h1
  · have hPe : P = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hPe] at h
    simp at h
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (by omega : P.card = 1)
    have hpow : ∏ q ∈ P, q ^ n.factorization q = n := by
      have := Nat.prod_factorization_pow_eq_self hn
      rwa [Finsupp.prod, Nat.support_factorization] at this
    rw [hp] at h hpow
    simp at h hpow
    have hp1 : p ^ n.factorization p = n := hpow
    rw [hp1] at h
    have hn1 : n = 1 := by omega
    have hpm : p ∈ P := by rw [hp]; simp
    rw [hP, hn1] at hpm
    simp at hpm
end T4
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro n h
  have hp := (T3.iup_iff n).1 h
  have k := T4.key n hp.1.ne' hp.2
  exact ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_two, k.1, hp.1.ne'⟩, k.2⟩
