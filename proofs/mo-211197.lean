import OMAStatements.S_mo_211197
import Mathlib
open OMA.S_mo_211197
open scoped ContDiff Interval

theorem OMA.solution : type_of% @OMA.S_mo_211197.main := by
  intro f hf c
  let g := fun x => f x - c
  have hg : ContDiff ℝ ∞ g := hf.1.sub contDiff_const
  have hi (a b : ℝ) := hg.continuous.intervalIntegrable (a := a) (b := b) (μ := MeasureTheory.volume)
  have hmean : (∫ x in (0:ℝ)..1, g x) = (∫ x in (0:ℝ)..1, f x) - c := by
    simp [g, intervalIntegral.integral_sub, hf.1.continuous.intervalIntegrable]
  constructor
  · rintro ⟨u, hu, hd⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u) (fun x _ => (hu.1.differentiable (by simp) x).hasDerivAt.congr_deriv (hd x)) (hi 0 1)
    have hp := hu.2 0
    simp at hp
    linarith
  · intro hc
    let u := fun y : ℝ => ∫ x in (0:ℝ)..y, g x
    have hd (y : ℝ) : HasDerivAt u (g y) y := intervalIntegral.integral_hasDerivAt_right (hi 0 y) (hg.continuous.stronglyMeasurableAtFilter ..) hg.continuous.continuousAt
    have hs : ContDiff ℝ ∞ u := by
      rw [← ENat.coe_top_add_one, contDiff_succ_iff_deriv]
      exact ⟨fun x => (hd x).differentiableAt, by simp, (show deriv u = g by funext x; exact (hd x).deriv) ▸ hg⟩
    refine ⟨u, ⟨hs, fun x => ?_⟩, fun x => (hd x).deriv⟩
    have h := (show Function.Periodic g 1 from fun y => by simp [g, hf.2 y]).intervalIntegral_add_eq x 0
    rw [zero_add, hmean, ← hc, sub_self] at h
    dsimp only [u]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x+1)), h, add_zero]
