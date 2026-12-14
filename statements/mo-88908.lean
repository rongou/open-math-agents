import Mathlib

open MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA.S_mo_88908

/-- Every measurable set of positive measure has a measurable subset of
strictly intermediate measure. -/
def Atomless {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → 0 < μ A →
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A

def PascalPeriods {X : Type*} [MeasurableSpace X] (P : ℕ → X ≃ᵐ X) : Prop :=
  ∀ n x, ∃ k : ℕ, k ≤ n + 1 ∧ Function.minimalPeriod (P n) x = Nat.choose (n + 1) k

def StrongConvergence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (P : ℕ → X ≃ᵐ X) (T : X ≃ᵐ X) : Prop :=
  ∀ s : Set X, MeasurableSet s →
    Tendsto (fun n => μ {x | ¬ (P n x ∈ s ↔ T x ∈ s)}) atTop (𝓝 0)

local instance : MeasurableSpace Bool := ⊤

noncomputable def twoMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

def flip : Bool ≃ᵐ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  measurable_toFun := fun _ _ => trivial
  measurable_invFun := fun _ _ => trivial

/-- On an atomless probability space, an ergodic automorphism admits Pascal
periodic approximations with vanishing disagreement measure. The index `n`
starts with row `n + 1`. Atomlessness matters: the ergodic swap of two
equal-mass atoms has no such approximation even in the strong topology
of convergence on indicators. -/
theorem main :
    (∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ], Atomless μ → ∀ (T : X ≃ᵐ X), Ergodic T μ →
      ∃ P : ℕ → X ≃ᵐ X, (∀ n, MeasurePreserving (P n) μ μ) ∧ PascalPeriods P ∧
        Tendsto (fun n => μ {x | P n x ≠ T x}) atTop (𝓝 0) ∧ StrongConvergence μ P T) ∧
    (IsProbabilityMeasure twoMeasure ∧ Ergodic flip twoMeasure ∧
      ¬ ∃ P : ℕ → Bool ≃ᵐ Bool,
        (∀ n, MeasurePreserving (P n) twoMeasure twoMeasure) ∧
          PascalPeriods P ∧ StrongConvergence twoMeasure P flip) := by
  sorry

end OMA.S_mo_88908
