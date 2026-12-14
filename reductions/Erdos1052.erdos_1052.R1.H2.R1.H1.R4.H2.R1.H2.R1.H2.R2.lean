import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    n.factorization 2 = padicValNat 2 n ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.Nonempty ∧ 2 ≤ (n.primeFactors.erase 2).card ∧
    n / 2 ^ padicValNat 2 n = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) ∧
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3)

def H4 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n < n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 →
    S.Nonempty → 2 ≤ (n.primeFactors.erase 2).card →
    n / 2 ^ padicValNat 2 n = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨M, hM⟩ := h4
  refine ⟨M, ?_⟩
  intro n hn hlt hnsq S hS hbad ha h2d
  obtain ⟨hpad, _, hcard4⟩ := h1 n hn ha
  have ha1 : 1 ≤ n.factorization 2 := by omega
  obtain ⟨hSne, h2c, hodd_eq⟩ := h2 n hn ha hnsq S hS
  obtain ⟨hferm, hmod3⟩ := h3 n hn ha1
  exact hM n hn hlt hnsq S hS hbad ha h2d hcard4 hSne h2c hodd_eq hferm hmod3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2
