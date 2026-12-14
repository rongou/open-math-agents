import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Bound the odd part separately in the simple 3 and 5 regime and its complement. -/
-- Source: reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.lean
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private def Regime (test : ℕ → Prop) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 11 ≤ n.primeFactors.card →
    2 ^ ((n.primeFactors.erase 2).card) ∣ 2 * n →
    test n → n / 2 ^ padicValNat 2 n ≤ B

def H1 : Prop := Regime (fun n =>
  n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧ n.primeFactors.card % 2 = 1)

def H2 : Prop := Regime (fun n => n.factorization 3 ≠ 1 ∨ n.factorization 5 ≠ 1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨max a b, ?_⟩
  intro n hn card
  have htwo : 2 ^ ((n.primeFactors.erase 2).card) ∣ 2 * n := by
    rw [← OddUnitaryComponents.upy_formula n hn]
    have sub : n.primeFactors.erase 2 ⊆ n.primeFactors := erase_subset _ _
    have step : (∏ _p ∈ n.primeFactors.erase 2, (2 : ℕ)) ∣
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨ne,mem⟩ := mem_erase.mp hp
      have odd := (Nat.prime_of_mem_primeFactors mem).odd_of_ne_two ne
      obtain ⟨t,ht⟩ := odd.pow (n := n.factorization p)
      exact ⟨t+1, by omega⟩
    rw [prod_const] at step
    rw [← Finset.prod_sdiff sub]
    exact step.trans (dvd_mul_left _ _)
  by_cases simple : n.factorization 3 = 1 ∧ n.factorization 5 = 1
  · have parity := UnitaryTenParity.odd_card_of_simple_three_five hn simple.1 simple.2
    exact (ha n hn card htwo ⟨simple.1, simple.2, parity⟩).trans (Nat.le_max_left _ _)
  · push Not at simple
    by_cases three : n.factorization 3 = 1
    · exact (hb n hn card htwo (Or.inr (simple three))).trans (Nat.le_max_right _ _)
    · exact (hb n hn card htwo (Or.inl three)).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
