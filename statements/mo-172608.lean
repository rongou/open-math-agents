import Mathlib

/-! MathOverflow 172608, https://mathoverflow.net/questions/172608.
The index m starts at one. We express the constant L^N norm through its
Nth power. Smoothness is required in the interior, with continuous
Dirichlet data on the closed unit ball. -/
open MeasureTheory Metric Set
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_172608

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

def divField {N : ℕ} (a : Space N → Space N) (x : Space N) : ℝ :=
  ∑ i : Fin N, fderiv ℝ (fun y => a y i) x (EuclideanSpace.single i 1)

def lap {N : ℕ} (u : Space N → ℝ) (x : Space N) : ℝ :=
  ∑ i : Fin N, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1))
    x (EuclideanSpace.single i 1)

def Data {N : ℕ} (m : ℕ) (A F : ℝ) (u : Space N → ℝ)
    (a : Space N → Space N) (f : Space N → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u (ball 0 1) ∧ ContinuousOn u (closedBall 0 1) ∧
  (∀ x ∈ sphere (0 : Space N) 1, u x = 0) ∧
  ContDiffOn ℝ ∞ a (ball 0 1) ∧
  (∀ x ∈ ball (0 : Space N) 1, divField a x = 0) ∧
  tsupport a ⊆ ball 0 (1 / (m : ℝ)) ∧
  (∫ x in ball (0 : Space N) 1, ‖a x‖ ^ N) = A ∧
  (∀ x ∈ ball (0 : Space N) 1, -lap u x + fderiv ℝ u x (a x) = f x) ∧
  (∀ᵐ x ∂volume.restrict (ball (0 : Space N) 1), |f x| ≤ F)

def Estimate : Prop :=
  ∀ N : ℕ, 0 < N → ∀ A F : ℝ, 0 ≤ A → 0 ≤ F →
  ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ C ∧
  ∀ m : ℕ, 1 ≤ m → ∀ u a f, Data (N := N) m A F u a f →
  (∀ x ∈ closedBall (0 : Space N) 1, |u x| ≤ C) ∧
  ∀ x ∈ closedBall (0 : Space N) 1, ∀ y ∈ closedBall (0 : Space N) 1,
    |u x - u y| ≤ C * dist x y ^ α

/-- Uniform bounds, with a single exponent and constant for all indices
and all smooth solutions with the given norm bounds. -/
theorem main : Estimate := by sorry

end OMA.S_mo_172608
