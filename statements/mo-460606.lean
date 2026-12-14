import Mathlib

/-!
# Volume of all Voronoi cells in n-dimensional bounded space

Source: https://mathoverflow.net/questions/460606
Credit: @marcusbuffett

Sample uniformly in the clipping region and count the fraction of samples
in each cell. Multiplying by the region's volume gives an unbiased estimator
with a finite-sample error bound, including for unbounded cells.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_460606

def cell {d k : ℕ} (sites : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, dist x (sites i) ≤ dist x (sites j)}

theorem main : ∀ {d k N : ℕ}, ∀ (hN : 0 < N) (sites : Fin k → EuclideanSpace ℝ (Fin d))
    (W : Set (EuclideanSpace ℝ (Fin d))) (hW : MeasurableSet W)
    (h0 : volume W ≠ 0) (hfin : volume W ≠ ∞) (i : Fin k),
    let ν := (volume W)⁻¹ • volume.restrict W
    let μ := Measure.pi (fun _ : Fin N ↦ ν)
    let estimate (x : Fin N → EuclideanSpace ℝ (Fin d)) :=
      volume.real W * (∑ j, (cell sites i).indicator (fun _ ↦ (1 : ℝ)) (x j)) / N
    (∫ x, estimate x ∂μ) = volume.real (W ∩ cell sites i) ∧
    ∀ ε : ℝ, 0 < ε →
      μ.real {x | ε ≤ |estimate x - volume.real (W ∩ cell sites i)|} ≤
        (volume.real W) ^ 2 / (4 * N * ε ^ 2) := by
  sorry

end OMA.S_mo_460606
