import Mathlib

/-!
# A local bound for the Talagrand functional on the simplex

Source: https://mathoverflow.net/questions/508792
Credit: @KKKkr-coder

The cells at each level are the nonempty fibers of its labeling map.
Refinement is expressed by the inclusion of each finer fiber in a coarser
one. Extended nonnegative reals allow the cost of a partition to be infinite.
-/

open scoped BigOperators ENNReal

namespace OMA.S_mo_508792

def maxCells : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ (2 ^ (n + 1))

abbrev Labels (X : Type*) := (n : ℕ) → X → Fin (maxCells n)

def Refines {X : Type*} (labels : Labels X) : Prop :=
  ∀ n x y, labels (n + 1) x = labels (n + 1) y → labels n x = labels n y

def cell {X : Type*} (labels : Labels X) (n : ℕ) (x : X) : Set X :=
  {y | labels n y = labels n x}

noncomputable def cost {X : Type*} [MetricSpace X] (labels : Labels X) : ℝ≥0∞ :=
  ⨆ x : X, ∑' n : ℕ,
    ENNReal.ofReal ((Real.sqrt 2) ^ n) * Metric.ediam (cell labels n x)

noncomputable def gammaTwo (X : Type*) [MetricSpace X] : ℝ≥0∞ :=
  ⨅ labels : {p : Labels X // Refines p}, cost labels.val

abbrev Simplex (m : ℕ) :=
  {x : EuclideanSpace ℝ (Fin m) // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    ∃ labels : Labels (Simplex m), Refines labels ∧
      cost labels ≤ 2 * gammaTwo (Simplex m) ∧
      ∀ n (x : Simplex m),
        gammaTwo (cell labels n x) ≤
          ENNReal.ofReal (C * Real.sqrt (Real.log (m : ℝ) + 1)) *
            Metric.ediam (cell labels n x) := by
  sorry

end OMA.S_mo_508792
