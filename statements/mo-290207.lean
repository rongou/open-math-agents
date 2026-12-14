import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compactness and hypograph volume identity for bounded semialgebraic sets

Source: https://mathoverflow.net/questions/290207 (question body).
The question defines a basic closed semialgebraic set
`D = {x ∈ ℝ^d | f_1(x) = ... = f_m(x) = 0 ∧ g_1(x) ≤ 0 ∧ ... ∧ g_n(x) ≤ 0}`, notes that if `D`
is bounded then it is compact, and observes that integrating a nonnegative function `φ` over `D`
reduces to integrating `1` (computing a volume) by adding an extra dimension. We formalize both
properties for any `d, m, n : ℕ`, polynomial families `f : Fin m → MvPolynomial (Fin d) ℝ` and
`g : Fin n → MvPolynomial (Fin d) ℝ`, and `D := semialgebraicSet f g`:
(1) `D` is closed (`IsClosed D`), and if `Bornology.IsBounded D` then `IsCompact D`;
(2) for any measurable function `φ : (Fin d → ℝ) → ℝ`, the product Lebesgue measure of the closed
hypograph `{p : (Fin d → ℝ) × ℝ | p.1 ∈ D ∧ 0 ≤ p.2 ∧ p.2 ≤ φ p.1}` equals
`∫⁻ x in D, ENNReal.ofReal (φ x)`.
Credit: @yhay81

Not stated here: the open question on whether a probabilistic or deterministic algorithm exists
to numerically approximate naive period integrals over `D` with respect to the `dim(D)`-dimensional
volume form.
-/

namespace OMA.S_mo_290207

open MeasureTheory

def semialgebraicSet {d m n : ℕ}
    (f : Fin m → MvPolynomial (Fin d) ℝ)
    (g : Fin n → MvPolynomial (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ j, MvPolynomial.eval x (f j) = 0) ∧ (∀ k, MvPolynomial.eval x (g k) ≤ 0)}

theorem main :
    ∀ (d m n : ℕ)
      (f : Fin m → MvPolynomial (Fin d) ℝ)
      (g : Fin n → MvPolynomial (Fin d) ℝ),
      IsClosed (semialgebraicSet f g) ∧
      (Bornology.IsBounded (semialgebraicSet f g) → IsCompact (semialgebraicSet f g)) ∧
      (∀ φ : (Fin d → ℝ) → ℝ, Measurable φ →
        (volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)
          {p : (Fin d → ℝ) × ℝ | p.1 ∈ semialgebraicSet f g ∧ 0 ≤ p.2 ∧ p.2 ≤ φ p.1} =
        ∫⁻ x in semialgebraicSet f g, ENNReal.ofReal (φ x)) := by
  sorry

end OMA.S_mo_290207
