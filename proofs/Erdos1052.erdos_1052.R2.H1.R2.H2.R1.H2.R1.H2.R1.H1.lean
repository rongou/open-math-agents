import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Erdos1052erdos1052R3H2R1H2R2H2R1H1

private lemma sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

private lemma prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

private lemma sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

private lemma pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    have hne : n.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1).ne'
    refine ⟨hpP.1, ?_, prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p hne) (Finset.dvd_prod_of_mem _ hp)

private lemma right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

private lemma formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    · intro T hT; exact sub_mem n h.2 T (Finset.mem_powerset.mp hT)
    · intro d hd; simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 h.2.ne')
    · intro T hT; exact pf_prod n T (Finset.mem_powerset.mp hT)
    · intro d hd; exact right_inv n h.2 d hd
    · intro T _; rfl
  rw [← hsum, sum_all n h.2, h.1]; ring

end Erdos1052erdos1052R3H2R1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hform := Erdos1052erdos1052R3H2R1H2R2H2R1H1.formula n hn
  refine ⟨hpos, ?_, hform⟩
  by_contra hodd
  have hnot2 : 2 ∉ n.primeFactors := fun h => hodd (Nat.mem_primeFactors.mp h).2.1
  have h2pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hform, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hpne : p ≠ 2 := fun h => hnot2 (h ▸ hp)
    have hpodd : Odd p := hpp.odd_of_ne_two hpne
    exact even_iff_two_dvd.mp (by rw [add_comm]; exact hpodd.pow.add_one)
  have hcard_lt2 : n.primeFactors.card < 2 := by
    by_contra hge
    have h4 : 4 ∣ 2 * n := dvd_trans (show 2 ^ 2 ∣ 2 ^ n.primeFactors.card from
      Nat.pow_dvd_pow 2 (by omega)) h2pow
    obtain ⟨k, hk⟩ := h4
    exact hodd ⟨k, by omega⟩
  interval_cases hc : n.primeFactors.card
  · have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc
    rw [he, Finset.prod_empty] at hform
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hne : n ≠ 0 := hpos.ne'
    have hprod_n : p ^ n.factorization p = n := by
      have := Nat.prod_primeFactors_pow_factorization hne
      rw [hp, Finset.prod_singleton] at this
      exact this.symm
    rw [hp, Finset.prod_singleton, hprod_n] at hform
    have hpmem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    have hpp := (Nat.mem_primeFactors.mp hpmem).1
    have hndvd : p ∣ n := (Nat.mem_primeFactors.mp hpmem).2.1
    have hge2 : 2 ≤ n := le_trans hpp.two_le (Nat.le_of_dvd hpos hndvd)
    omega
