import Mathlib

/-!
# Sharp ε dependence in Dvoretsky theorem

Source: https://mathoverflow.net/questions/489057
Credit: @bufoproover

For a centrally symmetric convex body K in ℝⁿ, let M(K) be the mean of
its norm on the Euclidean unit sphere with respect to uniform probability.
For a linear subspace E, write B_E for the intersection of E with the
closed Euclidean unit ball. The success condition is that (1 − ε) B_E
is contained in M(K) (K ∩ E), which in turn is contained in (1 + ε) B_E.
These are non-strict inclusions, and each dilation is about the origin.

The question asks whether the quadratic lower bound for k(B₁ⁿ, ε) can
be reversed up to a universal constant. Here B₁ⁿ is the closed unit ball
of the norm given by the sum of the absolute coordinate values, with
coordinates indexed by Fin n. The sphere mean uses spherical measure
normalized to total mass one. A uniform k-dimensional subspace is
sampled by taking the span of columns with indices 0 through k − 1 of
an orthogonal matrix drawn from normalized Haar measure on O(n) with its
Borel sets. The success probability is evaluated on the preimage of the
successful subspaces under this sampling map.

Is there a universal C > 0 such that for every positive integer n, every
real 0 < ε < 1, and every integer 1 ≤ k ≤ n, if the above inclusions
hold for K = B₁ⁿ with probability at least 1/2, then k ≤ C ε² n?
This states the upper bound for every qualifying dimension, equivalently
for the largest qualifying dimension when one exists, and imposes no
condition when none qualifies.
-/

namespace OMA.S_mo_489057

open MeasureTheory
open scoped BigOperators Pointwise

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Orthogonal (n : ℕ) := ↥(Matrix.orthogonalGroup (Fin n) ℝ)

noncomputable def l1Norm {n : ℕ} (x : Ambient n) : ℝ :=
  ∑ i : Fin n, |x.ofLp i|

def l1Ball (n : ℕ) : Set (Ambient n) :=
  {x | l1Norm x ≤ 1}

noncomputable def sphereMean (n : ℕ) : ℝ :=
  let μ := (volume : Measure (Ambient n)).toSphere
  ∫ x : Metric.sphere (0 : Ambient n) 1, l1Norm x.1 ∂((μ Set.univ)⁻¹ • μ)

def approximatelyEuclidean {n : ℕ} (ε : ℝ) (E : Submodule ℝ (Ambient n)) : Prop :=
  let B : Set (Ambient n) := Metric.closedBall 0 1 ∩ (E : Set (Ambient n))
  let S : Set (Ambient n) := sphereMean n • (l1Ball n ∩ (E : Set (Ambient n)))
  ((1 - ε) • B) ⊆ S ∧ S ⊆ ((1 + ε) • B)

noncomputable def columnSpan {n : ℕ} (k : ℕ) (U : Orthogonal n) :
    Submodule ℝ (Ambient n) :=
  Submodule.span ℝ
    (Set.range fun j : {j : Fin n // j.val < k} =>
      WithLp.toLp 2 (fun i : Fin n => (U : Matrix (Fin n) (Fin n) ℝ) i j.val))

def hasHalfProbability (n k : ℕ) (ε : ℝ) : Prop :=
  letI : MeasurableSpace (Orthogonal n) := borel (Orthogonal n)
  ∃ μ : Measure (Orthogonal n),
    μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
      (1 / 2 : ENNReal) ≤ μ {U | approximatelyEuclidean ε (columnSpan k U)}

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (ε : ℝ), 0 < ε → ε < 1 →
          ∀ (k : ℕ), 1 ≤ k → k ≤ n → hasHalfProbability n k ε →
            (k : ℝ) ≤ C * ε ^ 2 * (n : ℝ) := by
  sorry

end OMA.S_mo_489057
