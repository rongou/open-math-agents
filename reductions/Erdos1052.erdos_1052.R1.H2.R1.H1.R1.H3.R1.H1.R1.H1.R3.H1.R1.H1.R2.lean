import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1
import Mathlib

/-!
# Euler-Product, Parity, and Subbarao 2-Adic Decomposition (R2) for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1.H1`

We reformulate `Erdos1052.IsUnitaryPerfect n` via three load-bearing number-theoretic theorems:
1. `H1`: Multiplicative Euler-product identity `∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n`.
2. `H2`: Wall parity and non-prime-power theorem (`2 ∣ n` and `n` has an odd prime factor).
3. `H3`: Subbarao's 2-adic prime-count inequality `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`.
4. `H4`: The target bound restated directly in terms of the multiplicative equation and 2-adic bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∣ n ∧ ∃ p ∈ n.primeFactors, p ≠ 2

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

def H4 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, 0 < n → 2 ∣ n → (∃ p ∈ n.primeFactors, p ≠ 2) → ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n → (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ p ∣ n.factorization r))).card ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1.H1 := by
  intro h1 h2 h3 h4 q
  obtain ⟨B, hB⟩ := h4 q
  refine ⟨B, fun n hup => ?_⟩
  have h1' := h1 n hup
  have h2' := h2 n hup
  exact hB n h1'.1 h2'.1 h2'.2 h1'.2 (h3 n hup)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2
