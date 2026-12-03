import Mathlib

/-!
# Uniform comparison of the incomplete beta and gamma functions

Source: https://mathoverflow.net/questions/143589
Posed by Luis Mendo. Lean formalization by @masmt555 (Codex, gpt-6.2-astra).

The question asks for the widest parameter ranges of the two strict inequalities. It
does not give conjectured constants. The right sides below give tests for those ranges.
The first test uses the critical points of an explicit elementary function. For the
alternative question with a ceiling, each possible integer trial count gives one interval
of probabilities; the left endpoint belongs to the interval and the right endpoint does not.

The beta and gamma integrals use Mathlib's normalized probability densities. This follows
the source's term “regularized”, its claimed limit and its MATLAB examples. The beta
integral requires positive shapes, so the probability belongs to (0,min(1,a/b)).
In the alternative question the source specifies a comparison at integer indices r≤n.
Its fixed real shift d is independent of p. Rounding generally changes the mean np.
-/

namespace OMA.S_mo_143589

open Set Polynomial ProbabilityTheory

/-- Polynomial factor in the complementary beta probability when the first shape is integral. -/
noncomputable def tailPoly (r : ℕ) (a b : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range r, C (1 / (j.factorial : ℝ)) *
    ∏ i ∈ Finset.range j, (C a + C ((i : ℝ) - b) * X)

/-- Interior stationary points of the complementary beta probability. -/
noncomputable def criticalPoints (Q : ℝ[X]) (a b : ℝ) : Set ℝ :=
  {p ∈ Ioo 0 (min 1 (a / b)) |
    p ^ 2 * Q.derivative.eval p / Q.eval p - a * Real.log (1 - p) +
      (b * p ^ 2 - a * p) / (1 - p) = 0}

/-- Difference of the two regularized functions in the source. -/
noncomputable def integralDifference (r : ℕ) (a b p : ℝ) : ℝ :=
  (∫ x in 0..p, betaPDFReal r (a / p - b) x) - (∫ x in 0..a, gammaPDFReal r 1 x)

noncomputable def binomialCDF (n r : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

noncomputable def poissonCDF (a : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-a) * ∑ j ∈ Finset.range (r + 1), a ^ j / (j.factorial : ℝ)

theorem main :
    (∀ (r : ℕ) (a b : ℝ), 0 < r → 0 < a → 0 < b →
      let Q := tailPoly r a b
      let C := criticalPoints Q a b
      let D := Ioo 0 (min 1 (a / b))
      let E := fun p : ℝ => (1 - p) ^ (a / p - b) * Q.eval p
      let L := Real.exp (-a) * Q.eval 0
      C.Finite ∧
        ((∀ p ∈ D, 0 < integralDifference r a b p) ↔ b < a ∧ ∀ p ∈ C, E p < L) ∧
        ((∀ p ∈ D, integralDifference r a b p < 0) ↔ a ≤ b ∧ ∀ p ∈ C, L < E p)) ∧
    (∀ (r : ℕ) (a d : ℝ), 0 < a →
      let B := fun n p => binomialCDF n r p
      let F := poissonCDF a r
      let left := fun n : ℕ => a / ((n : ℝ) + d)
      let right := fun n : ℕ =>
        if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)
      ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → B n p < F) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → B n (left n) < F) ∧
      ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → F < B n p) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → F ≤ B n (right n))) := by
  sorry

end OMA.S_mo_143589
