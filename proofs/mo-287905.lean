import OMAStatements.S_mo_287905

open OMA.S_mo_287905

open Set MeasureTheory MeasureTheory.Measure Filter Topology

namespace OMA.P_mo_287905

lemma inner_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/2) :
    innerBoundary ε = {ε, 1 - ε} := by
  ext x
  simp only [innerBoundary, boundaryDistance, mem_setOf_eq, mem_Ioo, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, h⟩
    rcases le_total x (1 - x) with hle | hle
    · left; rw [min_eq_left hle] at h; exact h
    · right; rw [min_eq_right hle] at h; linarith
  · rintro (rfl | rfl)
    · exact ⟨⟨h0, by linarith⟩, min_eq_left (by linarith)⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [min_eq_right (by linarith)]; ring

lemma H0_pair {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/2) :
    hausdorffMeasure 0 ({ε, 1 - ε} : Set ℝ) = 2 := by
  rw [insert_eq, measure_union (by rw [Set.disjoint_singleton]; intro h; linarith)
    (measurableSet_singleton _), hausdorffMeasure_zero_singleton,
    hausdorffMeasure_zero_singleton]
  exact one_add_one_eq_two

lemma bd_cont : Continuous boundaryDistance := by
  unfold boundaryDistance; fun_prop

end OMA.P_mo_287905

theorem OMA.solution : type_of% @OMA.S_mo_287905.main := by
  intro M
  set c : ℝ := |M| + 1 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨fun _ => c, 2 * |c| ^ 2, InnerProductSpace.harmonicOnNhd_const c, ?_, ?_, ?_⟩
  · rw [abs_of_pos hcpos]; nlinarith [abs_nonneg M, le_abs_self M]
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with ε hε
    rw [OMA.P_mo_287905.inner_eq hε.1 hε.2]
    simp [Measure.real, OMA.P_mo_287905.H0_pair hε.1 hε.2]
  · intro r hr0 hr1
    have hrne : r ≠ 0 := hr0.ne'
    refine ⟨fun x => if boundaryDistance x < 1/4 then boundaryDistance x
      else if x = 1/2 then 1 else |x - 1/2| ^ (1/r), 1/4, ?_, by norm_num, ?_, ?_, ?_⟩
    · refine Measurable.ite (measurableSet_lt OMA.P_mo_287905.bd_cont.measurable
        measurable_const) OMA.P_mo_287905.bd_cont.measurable
        (Measurable.ite (measurableSet_singleton (1/2 : ℝ)) measurable_const ?_)
      fun_prop
    · intro x hx
      dsimp only
      split_ifs with h1 h2
      · unfold boundaryDistance; exact lt_min hx.1 (by linarith [hx.2])
      · exact one_pos
      · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr h2)) _
    · intro x hx hd
      dsimp only
      rw [if_pos hd]
      have : 0 < boundaryDistance x := by
        unfold boundaryDistance; exact lt_min hx.1 (by linarith [hx.2])
      exact ⟨le_rfl, by linarith⟩
    · rw [integral_undef ?_]
      · simp
      intro hI
      have h2 := IntegrableOn.mono_set (t := Ioo 0 1) hI
        (Ioo_subset_Ioo (show (0:ℝ) ≤ 1/2 by norm_num) (show (3/4:ℝ) ≤ 1 by norm_num))
      have h3 : IntegrableOn (fun x : ℝ => |c| ^ 2 * (x - 1/2) ^ (-1:ℝ)) (Ioo (1/2) (3/4)) := by
        refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioo
        have hx1 : ¬ boundaryDistance x < 1/4 := by
          unfold boundaryDistance; rw [not_lt]
          exact le_min (by linarith [hx.1]) (by linarith [hx.2])
        have hx2 : x ≠ 1/2 := hx.1.ne'
        dsimp only
        rw [if_neg hx1, if_neg hx2, abs_of_pos (by linarith [hx.1] : (0:ℝ) < x - 1/2),
          ← Real.rpow_mul (by linarith [hx.1]), show 1/r * -r = -1 by field_simp]
      have hne : |c| ^ 2 ≠ 0 := by positivity
      have h4 : IntegrableOn (fun x : ℝ => (x - 1/2) ^ (-1:ℝ)) (Ioo (1/2) (3/4)) :=
        (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne)
          (fun x : ℝ => (x - 1/2) ^ (-1:ℝ))).mp h3
      have h5 : IntervalIntegrable (fun x : ℝ => (x - 1/2) ^ (-1:ℝ)) volume (1/2) (3/4) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr h4
      have h6 := h5.comp_add_right (1/2)
      have e1 : (1/2:ℝ) - 1/2 = 0 := by norm_num
      have e2 : (3/4:ℝ) - 1/2 = 1/4 := by norm_num
      rw [e1, e2] at h6
      have h6' : IntervalIntegrable (fun x : ℝ => x ^ (-1:ℝ)) volume 0 (1/4) := by
        refine h6.congr (fun x _ => ?_)
        simp
      have h7 : IntegrableOn (fun x : ℝ => x ^ (-1:ℝ)) (Ioo 0 (1/4)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h6'
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at h7
      norm_num at h7
