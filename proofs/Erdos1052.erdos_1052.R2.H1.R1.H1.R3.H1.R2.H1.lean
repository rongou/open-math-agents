import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H1

A unitary perfect `n` is even (an odd `n` would have at most one prime factor by the `2`-adic count of `∏ (1 + p ^ e_p) = 2 n`, which is impossible). Then `∑_{p odd} v₂(1 + p ^ e_p) = a + 1` with every term at least `1`, so the number of odd prime factors, and hence `|S| ≥ 4`, is at most `a + 1`: `a ≥ 3`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R2
-- Credit: @SulkBash

namespace Erdos1052R2Lin

open Finset

/-- `∏ (1 + p ^ e_p) = 2 n` for unitary perfect `n` (`sum_udiv_eq_prod`, `sum_udiv_of_isUnitaryPerfect`
of reduction Erdos1052.erdos_1052.R2). -/
lemma prod2n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2

lemma split (n : ℕ) : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma S_sub (n : ℕ) : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ n.primeFactors.erase 2 := by
  rw [split n]
  exact subset_union_left

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩

lemma odd_two_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 1 + 2 ^ a := by
  have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  generalize 2 ^ a = w at h2d ⊢
  omega

lemma one_le_v2 {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hpf⟩ := mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
  have hev : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd).two_dvd
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hev

lemma v2_all {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = 1 + n.factorization 2 := by
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply', Nat.factorization_mul (by norm_num) hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self] at hfac
  exact hfac

/-- A unitary perfect number is even. -/
lemma even_n {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 ≤ n.factorization 2 := by
  by_contra ha
  push_neg at ha
  have ha0 : n.factorization 2 = 0 := by omega
  have h2 : 2 ∉ n.primeFactors := by
    intro h
    have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h)
    omega
  have hfac := v2_all hn0 hprod
  rw [ha0] at hfac
  have hge : n.primeFactors.card ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [card_eq_sum_ones]
    refine sum_le_sum (fun p hp => ?_)
    exact one_le_v2 (mem_erase.mpr ⟨fun h => h2 (h ▸ hp), hp⟩)
  have hcard : n.primeFactors.card ≤ 1 := by omega
  have hpp := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  rcases n.primeFactors.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, prod_empty] at hprod
    omega
  · have hs : n.primeFactors = {p} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => Finset.card_le_one.mp hcard q hq p hp⟩
    rw [hs, prod_singleton] at hprod hpp
    have h1 : n = 1 := by omega
    rw [h1, Nat.primeFactors_one] at hs
    exact absurd hs (Finset.singleton_ne_empty p).symm

/-- `∑_{p odd} v₂(1 + p ^ e_p) = a + 1`. -/
lemma v2_erase {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  have hfac := v2_all hn0 hprod
  rw [← Finset.add_sum_erase _ _ (two_mem hn0 ha),
    Nat.factorization_eq_zero_of_not_dvd (odd_two_pow_add_one ha)] at hfac
  omega

lemma card_erase_le {n : ℕ} (hn0 : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  rw [← v2_erase hn0 hprod ha, card_eq_sum_ones]
  exact sum_le_sum (fun p hp => one_le_v2 hp)

end Erdos1052R2Lin

open Finset Erdos1052R2Lin in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2.H1 := by
  intro n hn hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod2n hn
  have ha := even_n hn0 hprod
  have hc := card_erase_le hn0 hprod ha
  have hsub := card_le_card (S_sub n)
  exact ⟨by omega, (v2_erase hn0 hprod ha).symm, fun p hp => one_le_v2 hp⟩
