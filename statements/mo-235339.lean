import Mathlib

/-!
# Defining smooth manifolds without homeomorphisms

Source: https://mathoverflow.net/questions/235339
Credit: @marcusbuffett
-/

namespace OMA.S_mo_235339

open scoped BigOperators

open Set
open scoped Manifold ContDiff

/-- An atlas of partial bijections with smooth changes of coordinates induces a
smooth manifold atlas without a prior topology. Hausdorffness is precisely
separation by disjoint inverse images of open coordinate neighborhoods. -/
theorem main :
    ∀ {M : Type*} {n : ℕ} (c : ChartedSpaceCore (EuclideanSpace ℝ (Fin n)) M)
    (smooth : ∀ e f : PartialEquiv M (EuclideanSpace ℝ (Fin n)), e ∈ c.atlas →
      f ∈ c.atlas → ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source),
    letI := c.toTopologicalSpace
    letI := c.toChartedSpace
    IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ M ∧
      (T2Space M ↔ ∀ x y : M, x ≠ y →
        ∃ U V : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ IsOpen V ∧
          c.chartAt x x ∈ U ∧ c.chartAt y y ∈ V ∧
          Disjoint ((c.chartAt x) ⁻¹' U ∩ (c.chartAt x).source)
            ((c.chartAt y) ⁻¹' V ∩ (c.chartAt y).source)) := by sorry

end OMA.S_mo_235339
