import OMAStatements.S_mo_395107
import Mathlib

open OMA.S_mo_395107 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395107.main) := by
  intro h
  let T : Dist := (SchwartzMap.integralCLM ℝ volume).comp (SchwartzMap.smulLeftCLM ℝ (id : ℝ → ℝ))
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let p : Test := b.hasCompactSupport.toSchwartzMap b.contDiff
  let q (x : ℝ) : Test :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)).toSchwartzMap (b.contDiff.comp (contDiff_id.sub contDiff_const))
  have hev (x : ℝ) : T (q x) = (∫ y : ℝ, y * b y) + x * (∫ y : ℝ, b y) := by
    rw [show T (q x) = ∫ y : ℝ, y * b (y - x) from by
      simp [T, SchwartzMap.smulLeftCLM_apply Function.HasTemperateGrowth.id]; rfl]
    rw [show (∫ y : ℝ, y * b (y - x)) = ∫ y : ℝ, ((fun z : ℝ => z * b z + x * b z) (y - x)) by congr 1; ext y; dsimp; ring,
      integral_sub_right_eq_self (μ := volume) (fun z : ℝ => z * b z + x * b z) x]
    rw [integral_add, integral_const_mul]
    · exact (continuous_id.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
    · exact (continuous_const.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  have hunb (L : ℝ) : ∃ x, L < T (q x) :=
    ⟨(L + 1 - ∫ y : ℝ, y * b y) / ∫ y : ℝ, b y, by rw [hev, div_mul_cancel₀ _ b.integral_pos.ne']; linarith⟩
  let i := (ContinuousLinearMap.id ℝ ℝ).smulRight T
  have hT0 : T ≠ 0 := fun e => let ⟨x, hx⟩ := hunb 0; by simp [e] at hx
  obtain ⟨a, -, ha⟩ := h ℝ i (smul_left_injective ℝ hT0)
    ⟨i '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image i.continuous,
      Filter.mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one) (Set.subset_preimage_image _ _)⟩
  obtain ⟨r, -, C, -, hH⟩ : NegHolder a T := by simpa [i] using ha 1
  let M := ∑ k ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ 0 k p
  obtain ⟨x, hx⟩ := hunb (C * M)
  have hs : Function.support p ⊆ Set.Icc (-1) 1 := by
    change Function.support (⇑b) ⊆ _; rw [b.support_eq]
    intro y hy; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy; exact ⟨hy.1.le, hy.2.le⟩
  have hd (k : ℕ) (hk : k ≤ r) (y : ℝ) : ‖iteratedDeriv k p y‖ ≤ M := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ p k y).trans
      (Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 j p) (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))
  have H := hH p (q x) x 1 M zero_lt_one le_rfl hs hd fun _ => by simp; rfl
  simp only [Real.one_rpow, mul_one] at H
  linarith [le_abs_self (T (q x))]
