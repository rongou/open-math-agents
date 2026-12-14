import Mathlib

namespace OMA.S_mo_426142

/-- A metric space is NICE (almost two-point homogeneous) if any two points can be exchanged
by a surjective isometry. -/
def IsNice (X : Type) [MetricSpace X] : Prop :=
  ∀ p q : X, ∃ f : X ≃ᵢ X, f p = q ∧ f q = p

/-- A metric space is two-point homogeneous if any two pairs of points at the same distance
are mapped to each other by a surjective isometry. -/
def IsTwoPointHomogeneous (X : Type) [MetricSpace X] : Prop :=
  ∀ p₁ q₁ p₂ q₂ : X, dist p₁ q₁ = dist p₂ q₂ → ∃ f : X ≃ᵢ X, f p₁ = p₂ ∧ f q₁ = q₂

/-- Every two-point homogeneous metric space is NICE, the Cartesian product of NICE metric
spaces is NICE, and `ℝ × ℝ` (with the product metric) is NICE but not two-point homogeneous. -/
theorem main :
    (∀ (X : Type) [MetricSpace X], IsTwoPointHomogeneous X → IsNice X) ∧
    (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y], IsNice X → IsNice Y → IsNice (X × Y)) ∧
    (IsNice (ℝ × ℝ) ∧ ¬ IsTwoPointHomogeneous (ℝ × ℝ)) := by
  sorry

end OMA.S_mo_426142
