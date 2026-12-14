import OMAStatements.S_mo_479292
import Mathlib
open MeasureTheory Filter Topology Set OMA.S_mo_479292

private lemma porous {α : ℝ} (ha : 0 < α) : DirPorous α ({0} : Set UnitAddCircle) := by
  have ht : Tendsto (fun e : ℝ => e ^ α) (𝓝 0) (𝓝 0) := by exact Tendsto.rpow_const_nhds_zero (fun ⦃U⦄ a ↦ a) ha
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))
  refine ⟨min d (1/4), lt_min hd (by norm_num), ?_⟩
  intro θ hθ e he he'
  obtain rfl := mem_singleton_iff.mp hθ
  obtain ⟨hed, heq⟩ := lt_min_iff.mp he'
  have hp : e ^ α < 1/4 := h (by simpa [Real.dist_eq, abs_of_pos he] using hed)
  refine ⟨e, 1/2, by linarith, by linarith, by linarith, Set.disjoint_singleton_right.mpr ?_, ?_⟩
  · rintro ⟨x, hx, eq⟩
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le he hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
    exact hx'.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hx'.1.le, hx'.2⟩).mp eq)
  · calc
      _ ≤ dist (0 : UnitAddCircle) (e : UnitAddCircle) := Metric.infDist_le_dist_of_mem (s := arc e (1/2)) ⟨e, ⟨le_rfl, by linarith⟩, rfl⟩
      _ ≤ dist (0 : ℝ) e := by simp only [dist_zero_left]; exact QuotientAddGroup.norm_mk_le_norm
      _ = e := by simp [Real.dist_eq, abs_of_pos he]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, ha, _, φ, _, ht, h⟩
  obtain ⟨C, hc⟩ := h (Measure.dirac 0) inferInstance {0} isClosed_singleton (porous ha) (by simp)
  have hl : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by simpa using ht.const_mul C
  obtain ⟨n, hn, hn'⟩ := (hc.and (hl.eventually (gt_mem_nhds zero_lt_one))).exists
  simpa [fourier] using (not_le_of_gt hn') (by simpa [fourier] using hn)
