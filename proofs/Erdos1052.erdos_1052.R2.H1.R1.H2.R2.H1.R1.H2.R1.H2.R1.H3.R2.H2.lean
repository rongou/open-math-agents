import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2
import Mathlib

/-!
# Parity and prime counts for unitary perfect numbers

The unitary divisor product formula bounds the count of odd prime factors.
A prime congruent to three modulo four that occurs to exponent one contributes
an additional factor of two.
-/

open Finset
open scoped BigOperators

/-- An odd base to an even exponent is congruent to one modulo four.
The congruence argument appears in Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R1.H2.R2.H2. -/
private lemma factorization_two_of_even_exponent {p e : ℕ} (hp : Odd p) (he : Even e) :
    (1 + p ^ e).factorization 2 = 1 := by
  obtain ⟨k, hk⟩ := he
  have he' : e = 2 * k := by omega
  have hsquare : p ^ 2 % 4 = 1 := by
    obtain ⟨j, rfl⟩ := hp
    ring_nf
    omega
  have hmod : p ^ e % 4 = 1 := by
    rw [he', pow_mul, Nat.pow_mod, hsquare, one_pow]
    rfl
  have hne : 1 + p ^ e ≠ 0 := by omega
  have htwo : 2 ∣ 1 + p ^ e := by omega
  have hfour : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    norm_num
    omega
  have hlo := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp htwo
  have hhi := mt (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr hfour
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2.H2 := by
  classical
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := S.filter (fun p => p % 4 = 3)
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization 2
  change (∀ q ∈ Q, Even (n.factorization q) → v q = 1) ∧
    T.card + S.card + Q.card ≤ n.factorization 2 + 1
  refine ⟨?_, ?_⟩
  · intro q hq he
    obtain ⟨hqmem, hq2, -⟩ := mem_filter.mp hq
    exact factorization_two_of_even_exponent
      ((Nat.prime_of_mem_primeFactors hqmem).odd_of_ne_two hq2) he
  have hone (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) : 1 ≤ v p := by
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
    obtain ⟨k, hk⟩ := hodd
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
      (show 2 ∣ 1 + p ^ n.factorization p by omega)
  have hS : T.card + S.card ≤ ∑ p ∈ S, v p := by
    calc
      T.card + S.card = ∑ p ∈ S, ((if p % 4 = 3 then 1 else 0) + 1) := by
        rw [sum_add_distrib, ← sum_filter]
        simp [T]
      _ ≤ ∑ p ∈ S, v p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpmem, hp2, hpexp⟩ := mem_filter.mp hp
        split_ifs with hpmod
        · change 2 ≤ (1 + p ^ n.factorization p).factorization 2
          rw [hpexp, pow_one]
          apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
          norm_num
          omega
        · exact hone p hpmem hp2
  have hQ : Q.card ≤ ∑ p ∈ Q, v p := by
    calc
      Q.card = ∑ _p ∈ Q, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ Q, v p := sum_le_sum fun p hp =>
        hone p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1
  have hdisjoint : Disjoint S Q := by
    rw [disjoint_left]
    exact fun _ hp hq => (mem_filter.mp hq).2.2 (mem_filter.mp hp).2.2
  have hsubset : S ∪ Q ⊆ n.primeFactors :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  -- The unitary divisor product formula is from Erdos1052.erdos_1052.R2.
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have htotal : ∑ p ∈ n.primeFactors, v p = n.factorization 2 + 1 := by
    dsimp only [v]
    rw [← Nat.factorization_prod_apply (fun p _ => by omega), hprod,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.add_comm]
  calc
    T.card + S.card + Q.card ≤ (∑ p ∈ S, v p) + ∑ p ∈ Q, v p := Nat.add_le_add hS hQ
    _ = ∑ p ∈ S ∪ Q, v p := (sum_union hdisjoint).symm
    _ ≤ ∑ p ∈ n.primeFactors, v p := sum_le_sum_of_subset hsubset
    _ = n.factorization 2 + 1 := htotal
