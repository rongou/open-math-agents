import Mathlib

/-!
# Gaussian widths in the Talagrand functional of a simplex

Source: https://mathoverflow.net/questions/508855
Credit: @KKKkr-coder

Use the standard Gaussian on the Euclidean coordinate space. Its coordinates
in the standard orthonormal basis are independent standard normals. A cell
is a nonempty fiber of the level's labeling map, so refinements and the
specified bounds on the number of cells are explicit.
-/

open scoped BigOperators ENNReal

namespace OMA.S_mo_508855

def maxCells : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ (2 ^ (n + 1))

abbrev Labels (X : Type*) := (n : ℕ) → X → Fin (maxCells n)

def Refines {X : Type*} (labels : Labels X) : Prop :=
  ∀ n x y, labels (n + 1) x = labels (n + 1) y → labels n x = labels n y

def cell {X : Type*} (labels : Labels X) (n : ℕ) (x : X) : Set X :=
  {y | labels n y = labels n x}

noncomputable def partitionCost {X : Type*} (size : Set X → ℝ≥0∞)
    (labels : Labels X) : ℝ≥0∞ :=
  ⨆ x : X, ∑' n : ℕ, ENNReal.ofReal ((Real.sqrt 2) ^ n) * size (cell labels n x)

noncomputable def partitionInfimum {X : Type*} (size : Set X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ labels : {p : Labels X // Refines p}, partitionCost size labels.val

abbrev Simplex (m : ℕ) :=
  {x : EuclideanSpace ℝ (Fin m) // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}

noncomputable def width {m : ℕ} (A : Set (Simplex m)) : ℝ :=
  ∫ g : EuclideanSpace ℝ (Fin m),
    (⨆ a : A, inner ℝ (a.val.val : EuclideanSpace ℝ (Fin m)) g)
    ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m)))

/-- The proposed polylogarithmic upper bound for the infimum of the width costs, relative to the infimum of the diameter costs. -/
theorem main : ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ m : ℕ, 0 < m →
    partitionInfimum (fun A : Set (Simplex m) => ENNReal.ofReal (width A)) ≤
      ENNReal.ofReal (C * Real.log (m : ℝ) ^ p) *
        partitionInfimum (Metric.ediam : Set (Simplex m) → ℝ≥0∞) := by
  sorry

end OMA.S_mo_508855
