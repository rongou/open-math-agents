import Mathlib

/-!
A necessary condition for MO 406914: a disk-algebra function whose image is contained in the real line is constant. Consequently, a nondegenerate real interval cannot be the image of such a function, although it is a compact connected locally path-connected planar set. This is not a full characterization of disk-algebra images.
Source: https://mathoverflow.net/questions/406914
-/
namespace OMA.S_mo_406914
open Set Metric

theorem main : ∀ (f : ℂ → ℂ),
    ContinuousOn f (closedBall 0 1) → DifferentiableOn ℂ f (ball 0 1) →
    (∀ z ∈ closedBall 0 1, (f z).im = 0) →
    ∃ c : ℂ, ∀ z ∈ closedBall 0 1, f z = c := by
  sorry
end OMA.S_mo_406914