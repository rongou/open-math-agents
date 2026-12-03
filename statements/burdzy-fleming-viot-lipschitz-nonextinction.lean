import Mathlib

/-!
# Non-extinction of Fleming–Viot particles in Lipschitz domains

Source: https://lefttosolve.com/p/burdzy-fleming-viot-lipschitz-nonextinction
(Burdzy's Lipschitz-domain question).

Each stage starts fresh independent Brownian increments at the current
positions. At the first exit, an independent uniform rank chooses one of
the surviving particles. Non-extinction means that the sum of the stage
durations diverges.
-/

namespace OMA.S_burdzy_fleming_viot_lipschitz_nonextinction

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasLipschitzBoundary {d : ℕ} (D : Set (Space (d + 1))) : Prop :=
  ∀ x ∈ frontier D, ∃ (Q : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))
    (r : ℝ) (a : ℝ≥0) (g : Space d → ℝ),
    0 < r ∧ LipschitzWith a g ∧ g 0 = 0 ∧
      ∀ y ∈ Metric.ball x r,
        y ∈ D ↔ g (WithLp.toLp 2 fun i => Q (y - x) i.castSucc) <
          Q (y - x) (Fin.last d)

def IsStage {d k : ℕ} (D : Set (Space d))
    (x y : Fin (k + 2) → Space d) (B : Fin (k + 2) → ℝ≥0 → Space d)
    (r : Fin (k + 1)) (t : ℝ≥0) : Prop :=
  (∀ i, x i ∈ D) ∧
  (∀ s < t, ∀ i, x i + B i s ∈ D) ∧
  ∃ dead : Fin (k + 2),
    x dead + B dead t ∉ D ∧
    (∀ i ≠ dead, x i + B i t ∈ D) ∧
    y dead = x (dead.succAbove r) + B (dead.succAbove r) t ∧
    ∀ i ≠ dead, y i = x i + B i t

theorem main :
    ∀ (d k : ℕ) (D : Set (Space (d + 1))), IsOpen D → IsConnected D →
      Bornology.IsBounded D → HasLipschitzBoundary D →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
        ∀ (x : Fin (k + 2) → Space (d + 1))
          (B : ℕ → Fin (k + 2) → ℝ≥0 → Ω → Space (d + 1))
          (R : ℕ → Ω → Fin (k + 1))
          (X : ℕ → Ω → Fin (k + 2) → Space (d + 1))
          (T : ℕ → Ω → ℝ≥0),
          (∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ) →
          iIndepFun (fun (j : ℕ × Fin (k + 2) × Fin (d + 1)) ω t =>
            B j.1 j.2.1 t ω j.2.2) μ →
          (∀ j, Measurable (R j)) → iIndepFun R μ →
          (∀ j i, μ {ω | R j ω = i} = 1 / ((k : ℝ≥0∞) + 1)) →
          IndepFun (fun ω j i t => B j i t ω) (fun ω j => R j ω) μ →
          (∀ j, Measurable (T j)) →
          (∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ j,
            IsStage D (X j ω) (X (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω)) →
          ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j ω) atTop atTop := by
  sorry

end OMA.S_burdzy_fleming_viot_lipschitz_nonextinction
