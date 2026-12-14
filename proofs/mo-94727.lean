import OMAStatements.S_mo_94727
import Mathlib

-- Problem: mo-94727
-- Upstream: https://mathoverflow.net/questions/94727
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_94727

open OMA.S_mo_94727 MeasureTheory Set Filter
open scoped BigOperators Topology

lemma edge_norm (S : Square) (i : Fin 4) : ‖S.edgeTangent i‖ = 1 := by
  fin_cases i <;> simp [Square.edgeTangent, S.norm_u, S.norm_v]

lemma no_corner_atom (S : Square) : S.lengthMeasure {S.corner} = 0 := by
  rw [Square.lengthMeasure, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hc : Continuous (S.edgePoint i) := by
    unfold Square.edgePoint
    fun_prop
  rw [Measure.map_apply hc.measurable (measurableSet_singleton _)]
  have hne : S.edgeTangent i ≠ 0 := by
    intro h
    have hn := edge_norm S i
    rw [h, norm_zero] at hn
    norm_num at hn
  have hinj : Function.Injective (S.edgePoint i) := by
    intro a b hab
    apply smul_left_injective ℝ hne
    exact add_left_cancel hab
  exact ((Set.subsingleton_singleton.preimage hinj) :
    (S.edgePoint i ⁻¹' {S.corner}).Subsingleton).measure_zero _

lemma edge_ftc (S : Square) (g : Plane → Plane) (hg : ContDiff ℝ 1 g)
    (i : Fin 4) :
    (∫ t in Icc 0 S.side,
      inner ℝ (S.edgeTangent i) (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))) =
      inner ℝ (S.edgeTangent i) (g (S.edgePoint i S.side)) -
      inner ℝ (S.edgeTangent i) (g (S.edgePoint i 0)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le S.side_pos.le]
  have hp : ∀ t, HasDerivAt (S.edgePoint i) (S.edgeTangent i) t := by
    intro t
    change HasDerivAt (fun t => S.edgeStart i + t • S.edgeTangent i) (S.edgeTangent i) t
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (S.edgeTangent i)).const_add (S.edgeStart i))
  have hd : ∀ t, HasDerivAt (fun s => inner ℝ (S.edgeTangent i) (g (S.edgePoint i s)))
      (inner ℝ (S.edgeTangent i) (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))) t := by
    intro t
    have h := ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hp t)
    simpa [Function.comp_def] using (hasDerivAt_const t (S.edgeTangent i)).inner ℝ h
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
  have hc : Continuous (S.edgePoint i) := by
    unfold Square.edgePoint
    fun_prop
  exact (continuous_const.inner (((hg.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const)).intervalIntegrable _ _

noncomputable def bump (S : Square) (n : ℕ) : ContDiffBump S.corner where
  rIn := S.side / ((n : ℝ) + 1) / 2
  rOut := S.side / ((n : ℝ) + 1)
  rIn_pos := by
    have := S.side_pos
    positivity
  rIn_lt_rOut := by
    have h : 0 < S.side / ((n : ℝ) + 1) := by
      have := S.side_pos
      positivity
    linarith

noncomputable def field (S : Square) (n : ℕ) (x : Plane) : Plane :=
  bump S n x • S.u

lemma field_smooth (S : Square) (n : ℕ) : ContDiff ℝ 1 (field S n) :=
  (bump S n).contDiff.smul contDiff_const

lemma field_compact (S : Square) (n : ℕ) : HasCompactSupport (field S n) :=
  (bump S n).hasCompactSupport.smul_right

lemma field_corner (S : Square) (n : ℕ) : field S n S.corner = S.u := by
  unfold field
  rw [(bump S n).one_of_mem_closedBall (Metric.mem_closedBall_self (bump S n).rIn_pos.le), one_smul]

lemma field_zero (S : Square) (n : ℕ) {x : Plane} (hx : S.side ≤ dist x S.corner) :
    field S n x = 0 := by
  unfold field
  rw [(bump S n).zero_of_le_dist ?_, zero_smul]
  change S.side / ((n : ℝ) + 1) ≤ dist x S.corner
  apply le_trans _ hx
  apply div_le_self S.side_pos.le
  have h : (0 : ℝ) ≤ n := by positivity
  linarith

lemma field_variation (S : Square) (n : ℕ) : S.firstVariation (field S n) = -1 := by
  have hu : field S n (S.corner + S.side • S.u) = 0 := by
    apply field_zero
    simp [dist_eq_norm, S.norm_u, abs_of_pos S.side_pos, norm_smul]
  have hv : field S n (S.corner + S.side • S.v) = 0 := by
    apply field_zero
    simp [dist_eq_norm, S.norm_v, abs_of_pos S.side_pos, norm_smul]
  have huv : field S n (S.corner + S.side • S.v + S.side • S.u) = 0 := by
    apply field_zero
    rw [add_assoc, dist_eq_norm, add_sub_cancel_left]
    have ho : inner ℝ (S.side • S.v) (S.side • S.u) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm S.u S.v, S.orthogonal]
      ring
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos S.side_pos, S.norm_v, S.norm_u] at h
    nlinarith [norm_nonneg (S.side • S.v + S.side • S.u), S.side_pos]
  have hp : ∀ x, inner ℝ S.v (field S n x) = 0 := by
    intro x
    simp [field, real_inner_smul_right, real_inner_comm S.u S.v, S.orthogonal]
  unfold Square.firstVariation
  simp_rw [edge_ftc S _ (field_smooth S n)]
  rw [Fin.sum_univ_four]
  simp [Square.edgeTangent, Square.edgePoint, Square.edgeStart, hu, hv, huv, hp,
    field_corner, S.norm_u, real_inner_comm S.u S.v, S.orthogonal]

lemma field_integral_limit (S : Square) (H : Plane → Plane)
    (hH : Integrable H S.lengthMeasure) :
    Tendsto (fun n => ∫ x, inner ℝ (field S n x) (H x) ∂S.lengthMeasure)
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (bump S n).rOut) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S.side
    simpa [bump, div_eq_mul_inv] using h
  have ht : Tendsto (fun n => ∫ x, inner ℝ (field S n x) (H x) ∂S.lengthMeasure)
      atTop (𝓝 (∫ x, (0 : ℝ) ∂S.lengthMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
    · intro n
      exact (field_smooth S n).continuous.aestronglyMeasurable.inner hH.aestronglyMeasurable
    · exact hH.norm
    · intro n
      apply Eventually.of_forall
      intro x
      have hn : ‖field S n x‖ ≤ 1 := by
        rw [field, norm_smul, Real.norm_eq_abs, abs_of_nonneg (bump S n).nonneg, S.norm_u, mul_one]
        exact (bump S n).le_one
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (H x)])
    · have hne : ∀ᵐ x ∂S.lengthMeasure, x ≠ S.corner := by
        rw [ae_iff]
        simpa using no_corner_atom S
      filter_upwards [hne] with x hx
      have he := hr.eventually_lt_const (dist_pos.mpr hx)
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [he] with n hn
      simp [field, (bump S n).zero_of_le_dist hn.le]
  simpa using ht

end OMA.Aux_mo_94727

theorem OMA.solution : type_of% @OMA.S_mo_94727.main := by
  open OMA.S_mo_94727 OMA.Aux_mo_94727 in
  open MeasureTheory Filter in
  intro S h
  obtain ⟨H, hH, heq⟩ := h
  have hf : ∀ n, (∫ x, inner ℝ (field S n x) (H x) ∂S.lengthMeasure) = 1 := by
    intro n
    have h := heq (field S n) (field_smooth S n) (field_compact S n)
    rw [field_variation] at h
    linarith
  have ht := field_integral_limit S H hH
  simp_rw [hf] at ht
  have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at he
