import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1
import Mathlib

/-! Separate the sizes of the repeated and simple supports before bounding the integer. -/
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R1.H3.R1.lean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1_H3_R1

open Finset
open scoped BigOperators

/-- Bound the repeated support in the branch with no repeated Fermat divisor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    S.card ≤ K

/-- Control the simple support at fixed repeated support size, using cross-divisibility. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card ≤ K → (2 ^ padicValNat 2 n + 1).primeFactors ⊆ P →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    P.card ≤ L

/-- Finiteness at a fixed bound on the total number of distinct odd factors. -/
def H3 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ m →
    n ≤ N

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1.H3 := by
  classical
  rintro ⟨K, repeatBound⟩ simpleBound finiteBound
  obtain ⟨L, hl⟩ := simpleBound K
  obtain ⟨N, hn⟩ := finiteBound (K + L)
  refine ⟨(range (N + 1)).sup (padicValNat 2), ?_⟩
  intro n perf ns S spec bad avoid sq fact P _ _ _ _ _ incl _ _ cross
  have hs := repeatBound n perf ns S spec bad avoid sq fact
  have hp := hl n perf ns S spec bad avoid sq fact hs incl cross
  have hle := hn n perf ns S spec (Nat.add_le_add hs hp)
  exact Finset.le_sup (f := padicValNat 2) (mem_range.mpr (Nat.lt_succ_of_le hle))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1_H3_R1
