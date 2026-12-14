import Mathlib

/-! # Mass Transportation Through Wonderful Roller
https://mathoverflow.net/questions/201128

If no partial load has a greater mass-distance throughput than the full load,
loading all the sand at once minimizes the time. The load is counted on the
open travel interval, so its initial and final values are zero.
-/
namespace OMA.S_mo_201128

noncomputable def fullLoad (M T t : ℝ) : ℝ :=
  (Set.Ioo 0 T).indicator (fun _ => M) t

def Transport (f : ℝ → ℝ) (M L T : ℝ) (w : ℝ → ℝ) : Prop :=
  0 < T ∧ w 0 = 0 ∧ w T = 0 ∧
  (∀ t ∈ Set.Icc 0 T, w t ∈ Set.Icc 0 M) ∧
  IntervalIntegrable (fun t => w t * f (w t)) MeasureTheory.volume 0 T ∧
  (∫ t in (0:ℝ)..T, w t * f (w t)) = M * L

theorem main : ∀ (f : ℝ → ℝ) (M L : ℝ), 0 < M → 0 < L → 0 < f M →
    (∀ x ∈ Set.Icc 0 M, x * f x ≤ M * f M) →
    Transport f M L (L / f M) (fullLoad M (L / f M)) ∧
    ∀ T w, Transport f M L T w → L / f M ≤ T := by sorry

end OMA.S_mo_201128
