import Mathlib

/-!
# Wave Strichartz estimates for orthonormal initial data

Source: https://arxiv.org/html/2306.14547, Conjecture 1.2.

The estimate is written for finite families with smooth Fourier transforms
compactly supported away from zero. This class is dense in the weighted
Fourier L² space, and finite orthonormal families can be approximated in
that class by orthonormalizing the approximants.
-/

namespace OMA.S_arxiv_2306_14547

open MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def wave {d : ℕ} (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℂ :=
  (∫ ξ, Complex.exp (((⟪x, ξ⟫ + t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * f ξ) /
    ((2 * (Real.pi : ℂ)) ^ d)

def IsOrthonormalData {d N : ℕ} (s : ℝ) (f : Fin N → Space d → ℂ) : Prop :=
  (∀ j, ContDiff ℝ ⊤ (f j) ∧ HasCompactSupport (f j) ∧ 0 ∉ tsupport (f j)) ∧
    ∀ i j, (∫ ξ, ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * (starRingEnd ℂ) (f i ξ) * f j ξ) =
      if i = j then (2 * (Real.pi : ℂ)) ^ d else 0

noncomputable def mixedNorm {d N : ℕ} (q r : ℝ)
    (f : Fin N → Space d → ℂ) (c : Fin N → ℂ) : ℝ≥0∞ :=
  (∫⁻ t : ℝ, (∫⁻ x : Space d,
    ENNReal.ofReal (‖∑ j, c j * ((‖wave (f j) t x‖ ^ 2 : ℝ) : ℂ)‖ ^ (r / 2))) ^
      (q / r)) ^ (2 / q)

theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ q r β : ℝ, 2 < q → 2 ≤ r → 1 ≤ β →
      1 / q ≤ ((d : ℝ) - 1) / 2 * (1 / 2 - 1 / r) →
      (((d : ℝ) / r > ((d : ℝ) - 1) / q ∧
          β ≤ ((d : ℝ) / 2) / (1 / q + (d : ℝ) / r)) ∨
        ((d : ℝ) / r ≤ ((d : ℝ) - 1) / q ∧ β < q / 2)) →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : Fin N → Space d → ℂ),
        IsOrthonormalData ((d : ℝ) / 2 - (d : ℝ) / r - 1 / q) f →
        ∀ c : Fin N → ℂ, mixedNorm q r f c ≤
          ENNReal.ofReal (C * (∑ j, ‖c j‖ ^ β) ^ (1 / β)) := by
  sorry

end OMA.S_arxiv_2306_14547
