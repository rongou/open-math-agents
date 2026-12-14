import OMAStatements.S_arxiv_2502_02989
import Mathlib
open Filter Topology Asymptotics in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ hd hz _ hT
  set V := OMA.S_arxiv_2502_02989.sausageVolume Ω with hV
  set e : ℝ := (n : ℝ) - d with he
  have hmap : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun r : ℝ => z * r) (𝓝 0) (𝓝 (z * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have h1 : Tendsto (fun r : ℝ => V (z * r) / (z * r) ^ e) (𝓝[>] 0) (𝓝 M) := hT.comp hmap
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  rw [isLittleO_iff_tendsto']
  · have key : Tendsto (fun r : ℝ => z ^ e * (V (z * r) / (z * r) ^ e) - z ^ e * (V r / r ^ e))
        (𝓝[>] 0) (𝓝 (z ^ e * M - z ^ e * M)) :=
      (h1.const_mul _).sub (hT.const_mul _)
    rw [sub_self] at key
    apply key.congr'
    filter_upwards [hpos] with r hr
    have hzr : (z * r) ^ e = z ^ e * r ^ e := Real.mul_rpow hz.le hr.le
    have hre : r ^ e ≠ 0 := (Real.rpow_pos_of_pos hr e).ne'
    have hze : z ^ e ≠ 0 := (Real.rpow_pos_of_pos hz e).ne'
    rw [hzr]
    field_simp
  · filter_upwards [hpos] with r hr h0
    exact absurd h0 (Real.rpow_pos_of_pos hr _).ne'
