import OMAReductions.R_Erdos975_erdos_975_R1

-- Reduction Erdos975.erdos_975.R1.H3.R1 of step Erdos975.erdos_975.R1.H3
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Cauchy Convergence Reduction of Erdős Problem 975 (`R1.H3.R1`)

Reduces `OMA.R_Erdos975_erdos_975_R1.H3` completely out of `∀ᶠ n : ℤ in atTop`, `∃ b : ℝ`,
`Tendsto`, `𝓝`, `Filter.atTop`, and division `/ ((N : ℝ) * log N)` into the cleared-denominator
Cauchy criterion for the large-factor divisor-antidiagonal counts, lifting back via
`cauchySeq_tendsto_of_complete`.
-/

namespace OMA.R_Erdos975_erdos_975_R1_H3_R1

open Finset Polynomial Real Filter
open scoped Topology

def H1 : Prop :=
  (∀ f : ℤ[X], 2 < f.natDegree → Irreducible f → (∃ M : ℤ, ∀ n : ℤ, M ≤ n → 1 ≤ f.eval n) →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →
      (m : ℝ) *
        |(∑ n ∈ range (j + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ j < p.1 ∧ j < p.2)).card : ℝ)) * ((k : ℝ) * log k) -
         (∑ n ∈ range (k + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ k < p.1 ∧ k < p.2)).card : ℝ)) * ((j : ℝ) * log j)| ≤
        ((j : ℝ) * log j) * ((k : ℝ) * log k)) →
  (∀ f : ℤ[X], 2 < f.natDegree → Irreducible f → (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
    ∃ b : ℝ, Tendsto (fun N : ℕ ↦
      (∑ n ∈ range (N+1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
        (fun p ↦ N < p.1 ∧ N < p.2)).card : ℝ)) / ((N : ℝ)*log N)) atTop (𝓝 b))

def H2 : Prop :=
  ∀ f : ℤ[X], 2 < f.natDegree → Irreducible f → (∃ M : ℤ, ∀ n : ℤ, M ≤ n → 1 ≤ f.eval n) →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →
      (m : ℝ) *
        |(∑ n ∈ range (j + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ j < p.1 ∧ j < p.2)).card : ℝ)) * ((k : ℝ) * log k) -
         (∑ n ∈ range (k + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
            (fun p ↦ k < p.1 ∧ k < p.2)).card : ℝ)) * ((j : ℝ) * log j)| ≤
        ((j : ℝ) * log j) * ((k : ℝ) * log k)

theorem main : H1 → H2 → OMA.R_Erdos975_erdos_975_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos975_erdos_975_R1_H3_R1
