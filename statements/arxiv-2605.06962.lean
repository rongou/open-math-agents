import Mathlib

/-!
# Maximizing measures and flowers for the doubling map

Margaret Brown, *Expanding Maps on Flowers, Interval Exchange Transformations,
and Ergodic Optimization*, Conjecture 5.2 and Definitions 2.1–2.2.
https://arxiv.org/abs/2605.06962

The odd frequencies are the odd positive integers at most `n`. The printed
conjecture quantifies over the family of observables displayed there, with real
coefficients. The petals are counted by the jumps of the selector.
-/

namespace OMA.S_arxiv_2605_06962

open Filter MeasureTheory Set
open scoped Topology

def doubling (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) := (2 : ℤ) • x

/-- Left and right limits in the positively oriented local coordinate at `x`. -/
def JumpAt (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (x : AddCircle (1 : ℝ)) : Prop :=
  ∃ left right : AddCircle (1 : ℝ), left ≠ right ∧
    Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[<] (0 : ℝ)) (𝓝 left) ∧
    Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 right) ∧
    (η x = left ∨ η x = right)

/-- The closure of the image of a preimage selector with at most `n` jumps. -/
def Flower (n : ℕ) (F : Set (AddCircle (1 : ℝ))) : Prop :=
  ∃ (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (jumps : Finset (AddCircle (1 : ℝ))), jumps.card ≤ n ∧
    (∀ x, doubling (η x) = x) ∧
    (∀ x ∈ jumps, JumpAt η x) ∧
    (∀ x ∉ jumps, ContinuousAt η x) ∧ F = closure (range η)

noncomputable def observable (n : ℕ) (a b : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter Odd,
    let z : ℂ := AddCircle.toCircle (k • x)
    a k * z.re + b k * z.im

noncomputable local instance : MeasurableSpace (AddCircle (1 : ℝ)) :=
  (AddCircle.measureSpace (1 : ℝ)).toMeasurableSpace

def InvariantProbability (μ : Measure (AddCircle (1 : ℝ))) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving doubling μ μ

def Maximizes (f : AddCircle (1 : ℝ) → ℝ) (μ : Measure (AddCircle (1 : ℝ))) : Prop :=
  ∀ ν : Measure (AddCircle (1 : ℝ)), InvariantProbability ν → (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ

theorem main : ∀ (n : ℕ), 0 < n → Odd n →
    ∀ (a b : ℕ → ℝ) (μ : Measure (AddCircle (1 : ℝ))),
    InvariantProbability μ → Maximizes (observable n a b) μ →
    ∃ F : Set (AddCircle (1 : ℝ)), Flower n F ∧ μ.support ⊆ F := by
  sorry

end OMA.S_arxiv_2605_06962
