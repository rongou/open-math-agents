import Mathlib

/-!
# Zak transform and vanishing mean oscillation

Source: https://mathoverflow.net/questions/286015
-/

namespace OMA.S_mo_286015

open Set MeasureTheory
open scoped FourierTransform

/-- A closed interval centered at `x` with radius `r`. -/
def segment (x r : ℝ) : Set ℝ := Icc (x - r) (x + r)

/-- An axis-aligned square centered at `p` with side length `2 * r`. -/
def square (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  segment p.1 r ×ˢ segment p.2 r

/-- Mean oscillation tested against a constant. On a set of positive finite volume,
the infimum over constants and the oscillation around the mean differ by at most a
factor of two, by the triangle inequality and the integral norm bound. -/
def SmallOscillation {X : Type*} [MeasureSpace X]
    (f : X → ℂ) (s : Set X) (ε : ℝ) : Prop :=
  ∃ c : ℂ, (∫ x in s, ‖f x - c‖) < ε * (volume s).toReal

/-- The small-scale mean oscillations vanish uniformly over intervals. -/
def VMO (f : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x r, 0 < r → r < δ → SmallOscillation f (segment x r) ε

/-- Small-scale mean oscillations vanish uniformly for square centers in any bounded set. -/
def LocalVMO (g : ℝ × ℝ → ℂ) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∃ δ > 0, ∀ p : ℝ × ℝ, |p.1| ≤ R → |p.2| ≤ R →
    ∀ r, 0 < r → r < δ → SmallOscillation g (square p r) ε

/-- The Zak series evaluated on the plane. -/
noncomputable def zak (f : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ, f (p.1 + k) * Complex.exp (- (2 * ↑Real.pi * ↑k * ↑p.2) * Complex.I)

/-- The bounded converse fails even for an integrable, square-integrable input. -/
theorem main :
    ∃ f : ℝ → ℂ, Integrable f ∧ MemLp f 2 volume ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (∀ ξ, ‖𝓕 f ξ‖ ≤ 1) ∧ (∀ p, ‖zak f p‖ ≤ 1) ∧
      VMO f ∧ VMO (𝓕 f) ∧ ¬ LocalVMO (zak f) := by
  sorry

end OMA.S_mo_286015
