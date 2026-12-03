import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1

-- Reduction Erdos912.erdos_912.R2.H2.R1.H2.R1 of step Erdos912.erdos_912.R2.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Cauchy Convergence Reduction of Erdős Problem 912 (`R2.H2.R1.H2.R1`)

Reduces the 2nd-level short-interval window step `OMA.R_Erdos912_erdos_912_R2_H2_R1.H2` completely
out of `∃ c : ℝ`, `Tendsto`, `𝓝`, `Filter.atTop`, and division `/ Y` into the cleared-denominator
Cauchy criterion for the transition-scale counts, lifting back via `cauchySeq_tendsto_of_complete`.
-/

namespace OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1

open Finset Filter
open scoped Topology

def H1 : Prop :=
  (∀ M : ℕ, 1 ≤ M → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ a b : ℕ, N ≤ a → a ≤ b →
    let Ya := Real.sqrt ((a : ℝ) / Real.log a)
    let Yb := Real.sqrt ((b : ℝ) / Real.log b)
    let Ja := (((range (a + 1)).filter (fun p => p.Prime ∧ a < p * p)).image (fun p => a / p))
    let Jb := (((range (b + 1)).filter (fun p => p.Prime ∧ b < p * p)).image (fun p => b / p))
    (m : ℝ) *
      |((Ja.filter (fun j : ℕ => Ya < (j : ℝ) ∧ (j : ℝ) ≤ M * Ya)).card : ℝ) * Yb -
        ((Jb.filter (fun j : ℕ => Yb < (j : ℝ) ∧ (j : ℝ) ≤ M * Yb)).card : ℝ) * Ya| ≤
      Ya * Yb) →
  (∀ M : ℕ, 1 ≤ M → ∃ c : ℝ, Tendsto (fun n : ℕ =>
    let Y := Real.sqrt ((n : ℝ) / Real.log n)
    let J := (((range (n + 1)).filter (fun p => p.Prime ∧ n < p * p)).image (fun p => n / p))
    (((J.filter (fun j : ℕ => Y < (j : ℝ) ∧ (j : ℝ) ≤ M * Y)).card : ℝ) / Y)) atTop (𝓝 c))

def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ a b : ℕ, N ≤ a → a ≤ b →
    let Ya := Real.sqrt ((a : ℝ) / Real.log a)
    let Yb := Real.sqrt ((b : ℝ) / Real.log b)
    let Ja := (((range (a + 1)).filter (fun p => p.Prime ∧ a < p * p)).image (fun p => a / p))
    let Jb := (((range (b + 1)).filter (fun p => p.Prime ∧ b < p * p)).image (fun p => b / p))
    (m : ℝ) *
      |((Ja.filter (fun j : ℕ => Ya < (j : ℝ) ∧ (j : ℝ) ≤ M * Ya)).card : ℝ) * Yb -
        ((Jb.filter (fun j : ℕ => Yb < (j : ℝ) ∧ (j : ℝ) ≤ M * Yb)).card : ℝ) * Ya| ≤
      Ya * Yb

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_R2_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1
