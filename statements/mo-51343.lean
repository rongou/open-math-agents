import Mathlib

/-! # generalization of (Rogers) dilogarithm
Source: https://mathoverflow.net/questions/51343

As printed, the proposed function has an infinite negative part on every
strip of positive width, as well as on the full plane (`y = ∞`). In
particular the displayed integral does not define a finite-valued function
or have the proposed finite Rogers dilogarithm specialization. -/
namespace OMA.S_mo_51343
open MeasureTheory Set
noncomputable section

def kernel (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((Real.cosh x * Real.sinh p.1 * Real.cosh p.2 - Real.cosh p.1 * Real.sinh p.2) *
   (Real.cosh x * Real.cosh p.1 * Real.sinh p.2 - Real.sinh p.1 * Real.cosh p.2)) /
  ((Real.cosh x * Real.cosh p.1 * Real.cosh p.2 - Real.sinh p.1 * Real.sinh p.2)^2 - 1)

def strip (y : ℝ) : Set (ℝ × ℝ) := {p | -y ≤ p.2 + p.1 ∧ p.2 + p.1 ≤ y}

theorem main : ∀ x : ℝ,
    (∀ y : ℝ, 0 < y → (∫⁻ p in strip y, ENNReal.ofReal (-kernel x p)) = ⊤) ∧
    (∫⁻ p, ENNReal.ofReal (-kernel x p)) = ⊤ := by sorry
end
end OMA.S_mo_51343
