import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3.R4.H3`

Derives the mod-3 cardinality bound `(S.filter (· % 3 = 2)).card ≤ c.factorization 3 + 1`
from the 3-adic valuation of the unitary balance equation, together with the standard
2-part decomposition `2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q`.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H3 := by
  intro c a S hc_odd _ha
  dsimp only
  intro hS hbal
  refine ⟨?_, fun q _ => Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2⟩
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    exact Nat.not_odd_zero hc_odd
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero a (by norm_num)) hc0
  have hu0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have h1p0 : ∀ p ∈ S, 1 + p ≠ 0 := fun _ _ => by omega
  have hp0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hprod1p0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1p0
  have hprodp0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp0
  have hval := congrArg (fun x => x.factorization 3) hbal
  rw [Nat.factorization_mul hu0 hprod1p0,
      Nat.factorization_mul (mul_ne_zero (by norm_num) hb0) hprodp0,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod h1p0, Nat.factorization_prod hp0,
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hval
  have h2b : (2 * (2 ^ a * c)).factorization 3 = c.factorization 3 := by
    have h2pow : (2 * 2 ^ a).factorization 3 = 0 := by
      rw [← pow_succ', Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h23 : (2 : ℕ).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)
      simp [h23]
    rw [← mul_assoc,
        Nat.factorization_mul (mul_ne_zero (by norm_num) (pow_ne_zero a (by norm_num))) hc0,
        Finsupp.add_apply, h2pow, zero_add]
  rw [h2b] at hval
  have hS3 : (∑ p ∈ S, p.factorization 3) ≤ 1 := by
    calc ∑ p ∈ S, p.factorization 3
        = ∑ p ∈ S, (if p = 3 then 1 else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          by_cases hp3 : p = 3
          · subst hp3
            simp [Nat.Prime.factorization_self (by norm_num : Nat.Prime 3)]
          · simp only [hp3, ↓reduceIte]
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hdvd
            exact hp3 (((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hS p hp).1).mp hdvd).symm)
      _ = if 3 ∈ S then 1 else 0 := by simp
      _ ≤ 1 := by split_ifs <;> omega
  have hcard : (S.filter (fun p => p % 3 = 2)).card ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
    calc (S.filter (fun p => p % 3 = 2)).card
        = ∑ _p ∈ S.filter (fun p => p % 3 = 2), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => p % 3 = 2), (1 + p).factorization 3 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : p % 3 = 2 := (Finset.mem_filter.mp hp).2
          have h3dvd : 3 ∣ 1 + p := by omega
          exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num : Nat.Prime 3) (by omega)).mp h3dvd
      _ ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  omega
