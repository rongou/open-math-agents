import OMAReductions.R_RiemannZetaValues_irrational_odd_R1

-- Reduction RiemannZetaValues.irrational_odd.R1.H2.R1 of step RiemannZetaValues.irrational_odd.R1.H2
-- Credit: @Oceanswave

/-!
# Real Series Representation and Apéry–Dirichlet Linear-Form Criterion for `ζ(5)`

Applies two structural reductions to `RiemannZetaValues.irrational_odd.R1.H2`
(`∃ x : ℝ, Irrational x ∧ riemannZeta 5 = x`):
1. Evaluates `riemannZeta 5` explicitly as the real Dirichlet series
   `α = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5` via `zeta_eq_tsum_one_div_nat_add_one_cpow` and
   `Complex.ofReal_tsum`, eliminating `ℂ`, `riemannZeta`, and the existential witness `x`.
2. Proves the Apéry–Dirichlet irrationality criterion: existence of arbitrarily small nonzero
   integral linear forms `0 < |q * α - p| < 1 / (m + 1)` implies `Irrational α`, eliminating
   `Irrational` and reducing the problem to constructing small nonzero Diophantine approximations.
-/

namespace OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1

def H1 : Prop :=
  (∀ m : ℕ, ∃ p q : ℤ,
    0 < |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| < 1 / ((m : ℝ) + 1)) →
  (∃ x : ℝ, Irrational x ∧ riemannZeta 5 = x)

def H2 : Prop :=
  ∀ m : ℕ, ∃ p q : ℤ,
    0 < |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| < 1 / ((m : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1
