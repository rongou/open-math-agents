import Mathlib

/-! # When are local quasigeodesics global in CAT(0)?
https://mathoverflow.net/questions/208248

A sufficient condition, valid even in arbitrary metric spaces, is bounded
triangle excess at ordered triples of points on the path.
-/
namespace OMA.S_mo_208248

theorem main : ∀ (X : Type*) [MetricSpace X] (I : Set ℝ) (hI : I.OrdConnected)
    (f : ℝ → X) (L C B R : ℝ), 1 ≤ L → 0 ≤ C → 0 ≤ B → 0 < R → L * (C+B) < R →
    (∀ s ∈ I, ∀ t ∈ I, s ≤ t → t-s ≤ R →
      (t-s)/L-C ≤ dist (f s) (f t) ∧ dist (f s) (f t) ≤ L*(t-s)+C) →
    (∀ s ∈ I, ∀ t ∈ I, ∀ u ∈ I, s ≤ t → t ≤ u →
      dist (f s) (f t) + dist (f t) (f u) ≤ dist (f s) (f u) + B) →
    ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      (1/L-(C+B)/R)*(t-s)-(C+B) ≤ dist (f s) (f t) ∧
      dist (f s) (f t) ≤ (L+C/R)*(t-s)+C := by sorry

end OMA.S_mo_208248
