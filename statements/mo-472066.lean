import Mathlib

/-!
# Smooth compactness for negatively curved conformal metrics on the disk

AMHG, MathOverflow question 472066 (2024):
https://mathoverflow.net/questions/472066

In disk coordinates a conformal metric is a positive scalar coefficient times
the Euclidean metric. For the Poincaré metric this coefficient is
`4 / (1 - ‖x‖²)²`. Every smooth positive coefficient is the Poincaré
coefficient times the exponential of a smooth function on the disk.
Completeness below is completeness of the induced length distance.
The final question is the yes-or-no compactness assertion in the post.
-/

namespace OMA.S_mo_472066

open Set Filter
open scoped ContDiff Interval

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def disk : Set Plane := Metric.ball 0 1

/-- Gaussian curvature of the conformal metric with Euclidean coefficient q. -/
noncomputable def curvature (q : Plane → ℝ) (x : Plane) : ℝ :=
  -InnerProductSpace.laplacianWithin (fun y => Real.log (q y)) disk x / (2 * q x)

/-- Length distance on the disk, using continuously differentiable paths. -/
noncomputable def lengthDistance (q : Plane → ℝ) (x y : Plane) : ℝ :=
  sInf {l : ℝ | ∃ γ : ℝ → Plane,
    ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) disk ∧ γ 0 = x ∧ γ 1 = y ∧
    l = ∫ t in (0 : ℝ)..1, Real.sqrt (q (γ t)) * ‖derivWithin γ (Icc 0 1) t‖}

/-- Every Cauchy sequence for the length distance converges inside the disk. -/
def completeOnDisk (q : Plane → ℝ) : Prop :=
  ∀ u : ℕ → Plane, (∀ i, u i ∈ disk) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, lengthDistance q (u i) (u j) < ε) →
    ∃ x ∈ disk, Tendsto (fun i => lengthDistance q (u i) x) atTop (nhds 0)

def smoothMetric (q : Plane → ℝ) : Prop :=
  ContDiffOn ℝ ∞ q disk ∧ (∀ x ∈ disk, 0 < q x) ∧ completeOnDisk q

/-- All derivatives of the metric coefficients converge uniformly on compact subsets. -/
def smoothLocalLimit (q : ℕ → Plane → ℝ) (q₀ : Plane → ℝ) : Prop :=
  ∀ k : ℕ, ∀ K : Set Plane, IsCompact K → K ⊆ disk →
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (q n) disk)
      (iteratedFDerivWithin ℝ k q₀ disk) atTop K

theorem main : ∀ (m M : ℝ), 0 < m → m ≤ M →
    ∀ q : ℕ → Plane → ℝ,
      (∀ n, smoothMetric (q n)) →
      (∀ n, ∀ x ∈ disk, -M ≤ curvature (q n) x ∧ curvature (q n) x ≤ -m) →
      ∃ (φ : ℕ → ℕ) (q₀ : Plane → ℝ), StrictMono φ ∧ smoothMetric q₀ ∧
        smoothLocalLimit (fun n => q (φ n)) q₀ := by
  sorry

end OMA.S_mo_472066
