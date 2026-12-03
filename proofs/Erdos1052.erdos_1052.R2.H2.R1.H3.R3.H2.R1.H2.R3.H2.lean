-- retrigger check-proof
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R3
import Mathlib.Data.Nat.Factorization.Basic

open Finset

private theorem pow_mod_three {p k : ℕ} (h : p % 3 = 2) : p ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hk : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    have hsq : p ^ 2 % 3 = 1 := by
      rw [pow_two, Nat.mul_mod, h]
    rw [hk, pow_add, Nat.mul_mod, ih, hsq]

private theorem one_le_factorization_three {p e : ℕ} (hmod : p % 3 = 2) (hodd : Odd e) :
    1 ≤ (1 + p ^ e).factorization 3 := by
  obtain ⟨k, rfl⟩ := hodd
  have hpow : p ^ (2 * k + 1) % 3 = 2 := pow_mod_three hmod
  have hdvd : 3 ∣ 1 + p ^ (2 * k + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mp hdvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R3.H2 := by
  intro P e
  classical
  let pred : ℕ → Prop := fun p => p % 3 = 2 ∧ Odd (e p)
  have hcard :
      (P.filter pred).card ≤ ∑ p ∈ P.filter pred, (1 + p ^ e p).factorization 3 := by
    rw [card_eq_sum_ones]
    refine sum_le_sum ?_
    intro p hp
    rcases mem_filter.mp hp with ⟨_, hpred⟩
    simpa using one_le_factorization_three hpred.1 hpred.2
  have hsum :
      ∑ p ∈ P.filter pred, (1 + p ^ e p).factorization 3 ≤
        ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hprod :
      (∑ p ∈ P, (1 + p ^ e p).factorization 3) =
        (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
    have hfac :=
      Nat.factorization_prod (fun p (_ : p ∈ P) => by positivity : ∀ p ∈ P, 1 + p ^ e p ≠ 0)
    simpa [Finsupp.finsetSum_apply] using (congrArg (fun f : ℕ →₀ ℕ => f 3) hfac).symm
  calc
    (P.filter pred).card ≤ ∑ p ∈ P.filter pred, (1 + p ^ e p).factorization 3 := hcard
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 := hsum
    _ = (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := hprod

-- retrigger check
