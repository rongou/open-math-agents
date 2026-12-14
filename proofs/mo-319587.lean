import OMAStatements.S_mo_319587
import Mathlib

/-!
Basic facts: each edist on a ball is bounded by the ball oscillation, the ball oscillation is
monotone in the ball, and the local oscillation is below every ball oscillation.
Upper semicontinuity: if the oscillation on ball x r is below c, then for x' in ball x (r/2)
the oscillation on ball x' (r/2) is below c. Zero iff equicontinuous: use the metric
characterisation of equicontinuity at a point and the triangle inequality.
-/

open OMA.S_mo_319587 in
theorem OMA.solution : type_of% @OMA.S_mo_319587.main := by
  intro f
  have B1 : ∀ x r : ℝ, ∀ n : ℕ, ∀ y z : ℝ, dist y x < r → dist z x < r →
      edist (f n y) (f n z) ≤ ballOscillation f x r := by
    intro x r n y z hy hz
    unfold OMA.S_mo_319587.ballOscillation
    exact le_iSup_of_le n (le_iSup_of_le (⟨y, hy⟩ : Metric.ball x r)
      (le_iSup_of_le (⟨z, hz⟩ : Metric.ball x r) le_rfl))
  have B2 : ∀ x r x' r' : ℝ, (∀ y, dist y x' < r' → dist y x < r) →
      ballOscillation f x' r' ≤ ballOscillation f x r := by
    intro x r x' r' h
    unfold OMA.S_mo_319587.ballOscillation
    refine iSup_le fun n => iSup_le fun y => iSup_le fun z => ?_
    exact B1 x r n y z (h y y.2) (h z z.2)
  have B3 : ∀ x r : ℝ, 0 < r → localOscillation f x ≤ ballOscillation f x r := by
    intro x r hr
    unfold OMA.S_mo_319587.localOscillation
    exact iInf_le _ (⟨r, hr⟩ : {r : ℝ // 0 < r})
  refine ⟨?_, fun x => ?_⟩
  · rw [upperSemicontinuous_iff]
    intro x
    rw [upperSemicontinuousAt_iff]
    intro c hc
    unfold OMA.S_mo_319587.localOscillation at hc
    obtain ⟨⟨r, hr⟩, hrc⟩ := iInf_lt_iff.mp hc
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with x' hx'
    rw [Metric.mem_ball] at hx'
    calc localOscillation f x' ≤ ballOscillation f x' (r / 2) := B3 x' (r / 2) (half_pos hr)
      _ ≤ ballOscillation f x r := B2 x r x' (r / 2) (fun y hy => by
          linarith [dist_triangle y x' x])
      _ < c := hrc
  · rw [Metric.equicontinuousAt_iff]
    constructor
    · intro h ε hε
      have hlt : localOscillation f x < ENNReal.ofReal ε := by
        rw [h]
        exact ENNReal.ofReal_pos.mpr hε
      unfold OMA.S_mo_319587.localOscillation at hlt
      obtain ⟨⟨r, hr⟩, hrc⟩ := iInf_lt_iff.mp hlt
      refine ⟨r, hr, fun y hy n => ?_⟩
      have h1 := lt_of_le_of_lt (B1 x r n x y (by rw [dist_self]; exact hr) hy) hrc
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at h1
      exact h1
    · intro h
      have key : ∀ ε > 0, localOscillation f x ≤ ENNReal.ofReal ε := by
        intro ε hε
        obtain ⟨δ, hδ, hδε⟩ := h (ε / 2) (half_pos hε)
        refine le_trans (B3 x δ hδ) ?_
        unfold OMA.S_mo_319587.ballOscillation
        refine iSup_le fun n => iSup_le fun y => iSup_le fun z => ?_
        have hy : dist (f n x) (f n (y : ℝ)) < ε / 2 := hδε y y.2 n
        have hz : dist (f n x) (f n (z : ℝ)) < ε / 2 := hδε z z.2 n
        calc edist (f n (y : ℝ)) (f n (z : ℝ))
            ≤ edist (f n (y : ℝ)) (f n x) + edist (f n x) (f n (z : ℝ)) := edist_triangle _ _ _
          _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            rw [edist_comm (f n (y : ℝ)), edist_dist, edist_dist]
            exact add_le_add (ENNReal.ofReal_le_ofReal hy.le) (ENNReal.ofReal_le_ofReal hz.le)
          _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
      by_contra hne
      obtain ⟨r, _, hlt, hrL⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hne)
      exact absurd (key r (ENNReal.ofReal_pos.mp hlt)) (not_le.mpr hrL)
