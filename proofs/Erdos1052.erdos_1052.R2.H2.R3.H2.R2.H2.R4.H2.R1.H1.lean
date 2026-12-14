import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R1

/-! The binary valuation of the balance and the prime residues along two successive jumps. -/

namespace OMA.BinaryJump

open Finset

lemma coreValuation {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 =
      (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hmem : 2 ∉ c.primeFactors := fun h => hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    simp [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow,
      Finsupp.single_apply, eq_comm]
  have heven : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self _ ha.ne'
  have hshift : (1 + 2 ^ a).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have expand (T : Finset ℕ) (f : ℕ → ℕ) :
      (∏ p ∈ T, (1 + p ^ f p)).factorization 2 = ∑ p ∈ T, (1 + p ^ f p).factorization 2 :=
    Nat.factorization_prod_apply (fun p _ => by dsimp; omega)
  simp only [expand, Nat.primeFactors_mul hpow hc.pos.ne',
    Nat.primeFactors_prime_pow ha.ne' Nat.prime_two, singleton_union, sum_insert hmem]
  rw [hfac 2, if_pos rfl, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat,
    add_zero, hshift, zero_add]
  apply sum_congr rfl
  intro p hp
  rw [hfac, if_neg (show 2 ≠ p by rintro rfl; exact hmem hp), zero_add]

lemma balanceValuation {a c u : ℕ} {S : Finset ℕ} (hc : Odd c) (hu : u ≠ 0)
    (oddSupport : ∀ p ∈ S, Odd p)
    (bal : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
  have oddRest : ¬2 ∣ c * (∏ p ∈ S, p) := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact hc.not_two_dvd_nat h
    · obtain ⟨p, hp, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h
      exact (oddSupport p hp).not_two_dvd_nat hd
  have hn : c * (∏ p ∈ S, p) ≠ 0 := fun h => oddRest (h ▸ dvd_zero _)
  have hplus (p : ℕ) (_ : p ∈ S) : 1 + p ≠ 0 := by omega
  have hprod := Finset.prod_ne_zero_iff.mpr hplus
  rw [show 2 * (2 ^ a * c) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
    rw [pow_succ]; ac_rfl] at bal
  have h := congrArg (fun n : ℕ => n.factorization 2) bal
  simpa only [Nat.factorization_mul hu hprod,
    Nat.factorization_mul (by positivity : (2 : ℕ) ^ (a + 1) ≠ 0) hn,
    Finsupp.add_apply, Nat.factorization_prod_apply hplus,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd oddRest,
    add_zero] using h

lemma modThree {p : ℕ} (hp : p.Prime) (hlarge : p ≠ 3)
    (hr : (ordCompl[2] (1 + p)).Prime) (hrlarge : ordCompl[2] (1 + p) ≠ 3) :
    p % 3 = 1 := by
  have hn : ¬3 ∣ p := fun h => hlarge ((hp.dvd_iff_eq (by decide)).mp h)
  have hs : ¬3 ∣ 1 + p := fun h => hrlarge ((hr.dvd_iff_eq (by decide)).mp
    (Nat.dvd_ordCompl_of_dvd_not_dvd h (by decide : ¬2 ∣ 3)))
  omega

lemma stepBound {p k m : ℕ} (hk : k ≤ (1 + p).factorization 2)
    (hm : m ≤ ordCompl[2] (1 + p)) : 2 ^ k * m ≤ 1 + p := by
  calc
    2 ^ k * m ≤ 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hk) hm
    _ = _ := Nat.ordProj_mul_ordCompl_eq_self _ _

end OMA.BinaryJump

open Finset OMA.BinaryJump

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R1.H1 := by
  intro c a S hc ha b u d E J hsub hS hbal
  have valid (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p :=
    ⟨(hS p hp).1, (mem_Icc.mp (hsub hp)).1⟩
  have oddSupport (p : ℕ) (hp : p ∈ S) : Odd p :=
    (valid p hp).1.eq_two_or_odd'.resolve_left (by have := (valid p hp).2; omega)
  have high (q : ℕ) (hq : q ∈ E) : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).mp
      (Finset.mem_filter.mp hq).2.2
  have exceptional (q : ℕ) (hq : q ∈ J) : 6 ≤ (1 + q).factorization 2 := by
    obtain ⟨he, _, hn⟩ := Finset.mem_filter.mp hq
    have := high q he
    omega
  refine ⟨coreValuation (by omega) hc, ?_, ?_⟩
  · have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by dsimp; omega)
    have budget := balanceValuation hc hu oddSupport hbal
    have Es : E ⊆ S := Finset.filter_subset ..
    have Je : J ⊆ E := Finset.filter_subset ..
    have Js := Je.trans Es
    have weight (q : ℕ) (hq : q ∈ S) :
        (if q ∈ J then 1 else 0) + (if q ∈ E then 4 else 0) + 1 ≤ (1 + q).factorization 2 := by
      by_cases hj : q ∈ J
      · simpa [hj, Je hj] using exceptional q hj
      by_cases he : q ∈ E
      · simpa [hj, he] using high q he
      have ho := (oddSupport q hq).not_two_dvd_nat
      simpa [hj, he] using (Nat.prime_two.dvd_iff_one_le_factorization
        (by omega : 1 + q ≠ 0)).mp (by omega)
    have total := Finset.sum_le_sum weight
    simp only [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr Js, inter_eq_right.mpr Es,
      sum_const, Nat.nsmul_eq_mul, mul_one] at total
    omega
  · intro q hq
    obtain ⟨he, hde, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqs, hds, _⟩ := Finset.mem_filter.mp he
    have hes := (Finset.mem_filter.mp hde).2.1
    have h6 := exceptional q hq
    have hdBound : 2 ^ 5 * 3 ≤ 1 + d q := stepBound (high (d q) hde) (valid _ hes).2
    have hd95 : 95 ≤ d q := by omega
    have hqBound : 2 ^ 6 * 95 ≤ 1 + q := stepBound h6 hd95
    have hq6079 : 6079 ≤ q := by omega
    have hmod : q % 3 = 1 := modThree (valid q hqs).1 (by omega) (valid _ hds).1
      (show d q ≠ 3 by omega)
    have nonzero {p : ℕ} (hp : p ∈ S) (hd : d p ∈ S) : p % 31 ≠ 0 :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.high_nonzero_mod valid hp hd
    refine ⟨hmod, nonzero hqs hds, nonzero hds hes, hq6079, h6, ?_⟩
    intro he3
    have hdmod := modThree (valid _ hds).1 (show d q ≠ 3 by omega) (valid _ hes).1 he3
    by_contra! hsmall
    have hs : (1 + q).factorization 2 = 6 := by omega
    have hshift : 2 ^ (1 + q).factorization 2 * d q = 1 + q :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    rw [hs] at hshift
    omega
