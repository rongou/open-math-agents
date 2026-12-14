-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_132585
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

namespace Mo132585Disproof

open Set Filter Topology MeasureTheory intervalIntegral OMA.S_mo_132585
/-! ### Part 1: Counterexample data u₀ and f -/

noncomputable def u₀Counter (x : ℝ) : ℝ :=
  2 * x ^ 2 / (1 + x ^ 2) - 1

lemma u₀Counter_continuous : Continuous u₀Counter := by
  unfold u₀Counter
  refine Continuous.sub ?_ continuous_const
  refine Continuous.div (continuous_const.mul (continuous_pow 2))
    (continuous_const.add (continuous_pow 2)) ?_
  intro x
  positivity

lemma u₀Counter_bounded : ∃ B : ℝ, ∀ x : ℝ, |u₀Counter x| ≤ B := by
  refine ⟨1, fun x => ?_⟩
  unfold u₀Counter
  have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h0 : 0 ≤ 2 * x ^ 2 / (1 + x ^ 2) := by positivity
  have h2 : 2 * x ^ 2 / (1 + x ^ 2) ≤ 2 := by
    rw [div_le_iff₀ hden]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

lemma u₀Counter_zero : u₀Counter 0 = -1 := by
  norm_num [u₀Counter]

lemma u₀Counter_two : u₀Counter 2 = 3 / 5 := by
  norm_num [u₀Counter]

lemma u₀Counter_neg_two : u₀Counter (-2) = 3 / 5 := by
  norm_num [u₀Counter]

lemma u₀Counter_ge_zero_val (x : ℝ) : u₀Counter 0 ≤ u₀Counter x := by
  rw [u₀Counter_zero]
  unfold u₀Counter
  have h0 : 0 ≤ 2 * x ^ 2 / (1 + x ^ 2) := by positivity
  linarith

lemma u₀Counter_lower_Icc {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    2 / 5 * x ^ 2 ≤ u₀Counter x - u₀Counter 0 := by
  rw [u₀Counter_zero]
  unfold u₀Counter
  have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h5 : 1 + x ^ 2 ≤ 5 := by nlinarith [hx.1, hx.2]
  have hsub : 2 * x ^ 2 / (1 + x ^ 2) - 1 - -1 = 2 * x ^ 2 / (1 + x ^ 2) := by ring
  rw [hsub, le_div_iff₀ hden]
  nlinarith [sq_nonneg x]

noncomputable def psi (h : ℝ) : ℝ :=
  if h ≤ 0 then 0 else if h ≤ Real.exp (-2) then 1 / (-Real.log h) else 1 / 2

lemma psi_of_nonpos {h : ℝ} (hh : h ≤ 0) : psi h = 0 := by
  simp [psi, hh]

lemma psi_of_Ioc {h : ℝ} (h0 : 0 < h) (h1 : h ≤ Real.exp (-2)) :
    psi h = 1 / (-Real.log h) := by
  simp [psi, not_le.mpr h0, h1]

lemma psi_of_gt {h : ℝ} (h1 : Real.exp (-2) < h) : psi h = 1 / 2 := by
  have h0 : ¬ h ≤ 0 := not_le.mpr (lt_trans (Real.exp_pos _) h1)
  simp [psi, h0, not_le.mpr h1]

lemma psi_nonneg (h : ℝ) : 0 ≤ psi h := by
  by_cases h0 : h ≤ 0
  · simp [psi, h0]
  · push Not at h0
    by_cases h1 : h ≤ Real.exp (-2)
    · rw [psi_of_Ioc h0 h1]
      have hlog : Real.log h ≤ -2 := by
        calc Real.log h ≤ Real.log (Real.exp (-2)) := Real.log_le_log h0 h1
          _ = -2 := Real.log_exp (-2)
      have hpos : (0 : ℝ) < -Real.log h := by linarith
      positivity
    · push Not at h1
      rw [psi_of_gt h1]
      norm_num

lemma psi_le_half (h : ℝ) : psi h ≤ 1 / 2 := by
  by_cases h0 : h ≤ 0
  · rw [psi_of_nonpos h0]; norm_num
  · push Not at h0
    by_cases h1 : h ≤ Real.exp (-2)
    · rw [psi_of_Ioc h0 h1]
      have hlog : Real.log h ≤ -2 := by
        calc Real.log h ≤ Real.log (Real.exp (-2)) := Real.log_le_log h0 h1
          _ = -2 := Real.log_exp (-2)
      have h2 : (2 : ℝ) ≤ -Real.log h := by linarith
      exact one_div_le_one_div_of_le (by norm_num) h2
    · push Not at h1
      rw [psi_of_gt h1]

lemma psi_monotone : Monotone psi := by
  intro x y hxy
  by_cases hx0 : x ≤ 0
  · rw [psi_of_nonpos hx0]
    exact psi_nonneg y
  · push Not at hx0
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    by_cases hy1 : y ≤ Real.exp (-2)
    · have hx1 : x ≤ Real.exp (-2) := le_trans hxy hy1
      rw [psi_of_Ioc hx0 hx1, psi_of_Ioc hy0 hy1]
      have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
      have hylog : Real.log y ≤ -2 := by
        calc Real.log y ≤ Real.log (Real.exp (-2)) := Real.log_le_log hy0 hy1
          _ = -2 := Real.log_exp (-2)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · push Not at hy1
      rw [psi_of_gt hy1]
      exact psi_le_half x

lemma psi_continuous : Continuous psi := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [gt_mem_nhds hx0] with y hy
    exact (psi_of_nonpos hy.le).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (Real.exp (-2)) (Real.exp (-(1 / ε + 1))), ?_, ?_⟩
    · exact lt_min (Real.exp_pos _) (Real.exp_pos _)
    · intro y hy
      rw [psi_of_nonpos le_rfl, Real.dist_eq, sub_zero, abs_of_nonneg (psi_nonneg y)]
      rw [Real.dist_eq, sub_zero] at hy
      by_cases hy0 : y ≤ 0
      · rw [psi_of_nonpos hy0]; exact hε
      · push Not at hy0
        have hy_lt : y < min (Real.exp (-2)) (Real.exp (-(1 / ε + 1))) := by
          rwa [abs_of_pos hy0] at hy
        have hy1 : y ≤ Real.exp (-2) := le_of_lt (lt_of_lt_of_le hy_lt (min_le_left _ _))
        have hy2 : y < Real.exp (-(1 / ε + 1)) := lt_of_lt_of_le hy_lt (min_le_right _ _)
        rw [psi_of_Ioc hy0 hy1]
        have hlog : Real.log y < -(1 / ε + 1) := by
          calc Real.log y < Real.log (Real.exp (-(1 / ε + 1))) := Real.log_lt_log hy0 hy2
            _ = -(1 / ε + 1) := Real.log_exp _
        have hgt : 1 / ε < -Real.log y := by linarith
        have hpos : 0 < 1 / ε := by positivity
        calc 1 / (-Real.log y) < 1 / (1 / ε) := one_div_lt_one_div_of_lt hpos hgt
          _ = ε := one_div_one_div ε
  · rcases lt_trichotomy x (Real.exp (-2)) with hx1 | rfl | hx1
    · have hcont : ContinuousAt (fun y : ℝ => 1 / (-Real.log y)) x := by
        refine ContinuousAt.div continuousAt_const (Real.continuousAt_log hx0.ne').neg ?_
        have hlog : Real.log x < -2 := by
          calc Real.log x < Real.log (Real.exp (-2)) := Real.log_lt_log hx0 hx1
            _ = -2 := Real.log_exp (-2)
        linarith
      refine hcont.congr ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
      exact (psi_of_Ioc hy.1 hy.2.le).symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont : ContinuousAt (fun y : ℝ => 1 / (-Real.log y)) (Real.exp (-2)) := by
        refine ContinuousAt.div continuousAt_const
          (Real.continuousAt_log (Real.exp_pos (-2)).ne').neg ?_
        rw [Real.log_exp]
        norm_num
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont ε hε
      refine ⟨min δ (Real.exp (-2)), lt_min hδ (Real.exp_pos _), ?_⟩
      intro y hy
      have hy_pos : 0 < y := by
        have h1 : |y - Real.exp (-2)| < Real.exp (-2) := by
          rw [← Real.dist_eq]
          exact lt_of_lt_of_le hy (min_le_right _ _)
        linarith [(abs_lt.mp h1).1]
      have hy_δ : dist y (Real.exp (-2)) < δ := lt_of_lt_of_le hy (min_le_left _ _)
      rw [psi_of_Ioc (Real.exp_pos _) le_rfl]
      by_cases hy1 : y ≤ Real.exp (-2)
      · rw [psi_of_Ioc hy_pos hy1]
        exact hδ_spec hy_δ
      · push Not at hy1
        rw [psi_of_gt hy1, Real.log_exp]
        norm_num
        exact hε
    · refine ContinuousAt.congr (f := fun _ => (1 / 2 : ℝ)) continuousAt_const ?_
      filter_upwards [lt_mem_nhds hx1] with y hy
      exact (psi_of_gt hy).symm

noncomputable def qSeq : ℕ → ℝ :=
  (TopologicalSpace.exists_dense_seq ℝ).choose

lemma qSeq_dense : DenseRange qSeq :=
  (TopologicalSpace.exists_dense_seq ℝ).choose_spec

noncomputable def fCounter (y : ℝ) : ℝ :=
  1 + ∑' n : ℕ, (1 / 2 : ℝ) ^ n * psi (y - qSeq n)

lemma summable_half_pow_half : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) := by
  exact (summable_geometric_two).mul_right (1 / 2 : ℝ)

lemma fCounter_summable (y : ℝ) :
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * psi (y - qSeq n)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (psi_nonneg _))
    (fun n => mul_le_mul_of_nonneg_left (psi_le_half _) (by positivity))
    summable_half_pow_half

lemma fCounter_continuous : Continuous fCounter := by
  unfold fCounter
  refine continuous_const.add ?_
  refine continuous_tsum (u := fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) ?_
    summable_half_pow_half ?_
  · intro n
    exact continuous_const.mul (psi_continuous.comp (continuous_id.sub continuous_const))
  · intro n y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (psi_nonneg _))]
    exact mul_le_mul_of_nonneg_left (psi_le_half _) (by positivity)

lemma fCounter_ge_one (y : ℝ) : 1 ≤ fCounter y := by
  unfold fCounter
  have h0 : 0 ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * psi (y - qSeq n) :=
    tsum_nonneg fun n => mul_nonneg (by positivity) (psi_nonneg _)
  linarith

lemma fCounter_le_two (y : ℝ) : fCounter y ≤ 2 := by
  unfold fCounter
  have hsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * psi (y - qSeq n)) ≤
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) :=
    (fCounter_summable y).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (psi_le_half _) (by positivity))
      summable_half_pow_half
  have hval : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) = 1 := by
    rw [tsum_mul_right, tsum_geometric_two]
    norm_num
  linarith

lemma fCounter_bounded : ∃ B : ℝ, ∀ y : ℝ, |fCounter y| ≤ B := by
  refine ⟨2, fun y => ?_⟩
  rw [abs_le]
  constructor <;> linarith [fCounter_ge_one y, fCounter_le_two y]

lemma fCounter_monotone : Monotone fCounter := by
  intro x y hxy
  unfold fCounter
  have hle : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * psi (x - qSeq n)) ≤
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n * psi (y - qSeq n) :=
    (fCounter_summable x).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (psi_monotone (by linarith)) (by positivity))
      (fCounter_summable y)
  linarith

lemma fCounter_sub_term_eq (k : ℕ) (y : ℝ) :
    fCounter y - (1 / 2 : ℝ) ^ k * psi (y - qSeq k) =
      1 + ∑' n : ℕ, if n = k then 0 else (1 / 2 : ℝ) ^ n * psi (y - qSeq n) := by
  unfold fCounter
  have hsplit := (fCounter_summable y).tsum_eq_add_tsum_ite k
  linarith

lemma fCounter_sub_term_monotone (k : ℕ) :
    Monotone (fun y => fCounter y - (1 / 2 : ℝ) ^ k * psi (y - qSeq k)) := by
  intro x y hxy
  dsimp only
  rw [fCounter_sub_term_eq k x, fCounter_sub_term_eq k y]
  have hsx : Summable (fun n : ℕ => if n = k then (0 : ℝ) else (1 / 2 : ℝ) ^ n * psi (x - qSeq n)) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (psi_nonneg _)])
      (fun n => by
        split_ifs
        · positivity
        · exact mul_le_mul_of_nonneg_left (psi_le_half _) (by positivity))
      summable_half_pow_half
  have hsy : Summable (fun n : ℕ => if n = k then (0 : ℝ) else (1 / 2 : ℝ) ^ n * psi (y - qSeq n)) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (psi_nonneg _)])
      (fun n => by
        split_ifs
        · positivity
        · exact mul_le_mul_of_nonneg_left (psi_le_half _) (by positivity))
      summable_half_pow_half
  have hle := hsx.tsum_le_tsum (fun n => by
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (psi_monotone (by linarith)) (by positivity)) hsy
  linarith

lemma fCounter_not_locallyHolder : ∀ α : ℝ, 0 < α → ¬ LocallyHolder fCounter α := by
  intro α hα hH
  obtain ⟨r, C, hr, hC, hbound⟩ := hH (qSeq 0)
  set M : ℝ := max 2 (max (1 / r) (2 * (C + 1) / α ^ 2 + 1))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMr : 1 / r ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMC : 2 * (C + 1) / α ^ 2 + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMpos : 0 < M := by linarith
  set h₀ : ℝ := Real.exp (-M)
  have hh₀_pos : 0 < h₀ := Real.exp_pos (-M)
  have hh₀_le : h₀ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have hh₀_lt_r : h₀ < r := by
    have heM : M < Real.exp M := by linarith [Real.add_one_le_exp M]
    have h1 : 1 / r < Real.exp M := lt_of_le_of_lt hMr heM
    have hinv : h₀ = (Real.exp M)⁻¹ := by dsimp [h₀]; exact Real.exp_neg M
    rw [hinv, inv_lt_comm₀ (Real.exp_pos M) hr]
    simpa [one_div] using h1
  have hx_mem : qSeq 0 + h₀ ∈ Metric.ball (qSeq 0) r := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [abs_of_pos hh₀_pos] using hh₀_lt_r
  have hy_mem : qSeq 0 ∈ Metric.ball (qSeq 0) r := Metric.mem_ball_self hr
  have hsub := hbound (qSeq 0 + h₀) hx_mem (qSeq 0) hy_mem
  have hmono : fCounter (qSeq 0) - psi 0 ≤ fCounter (qSeq 0 + h₀) - psi h₀ := by
    have := fCounter_sub_term_monotone 0 (show qSeq 0 ≤ qSeq 0 + h₀ by linarith)
    simpa using this
  have hpsi0 : psi 0 = 0 := psi_of_nonpos le_rfl
  have hpsih : psi h₀ = 1 / M := by
    rw [psi_of_Ioc hh₀_pos hh₀_le]
    simp [h₀]
  have hdiff_ge : 1 / M ≤ fCounter (qSeq 0 + h₀) - fCounter (qSeq 0) := by
    linarith
  have habs_ge : 1 / M ≤ |fCounter (qSeq 0 + h₀) - fCounter (qSeq 0)| :=
    le_trans hdiff_ge (le_abs_self _)
  have hdist : |qSeq 0 + h₀ - qSeq 0| = h₀ := by
    simpa using abs_of_pos hh₀_pos
  rw [hdist] at hsub
  have hrpow : h₀ ^ α = Real.exp (-(α * M)) := by
    dsimp [h₀]
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hrpow] at hsub
  have hineq : 1 / M ≤ C * Real.exp (-(α * M)) := le_trans habs_ge hsub
  have hexp_le : Real.exp (α * M) ≤ C * M := by
    have hmul := mul_le_mul_of_nonneg_right hineq (mul_nonneg hMpos.le (Real.exp_pos (α * M)).le)
    have hlhs : 1 / M * (M * Real.exp (α * M)) = Real.exp (α * M) := by
      field_simp [hMpos.ne']
    have hrhs : C * Real.exp (-(α * M)) * (M * Real.exp (α * M)) = C * M := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos (α * M)).ne']
    linarith
  have hpow : (α * M) ^ 2 / 2 ≤ Real.exp (α * M) := by
    have := Real.pow_div_factorial_le_exp (α * M) (mul_nonneg hα.le hMpos.le) 2
    simpa [Nat.factorial] using this
  have hα2 : 0 < α ^ 2 := by positivity
  have hgt : C * M < (α * M) ^ 2 / 2 := by
    have h1 : 2 * (C + 1) < α ^ 2 * M := by
      have := (div_lt_iff₀ hα2).mp (show 2 * (C + 1) / α ^ 2 < M by linarith)
      linarith
    have h2 : 2 * (C + 1) * M < α ^ 2 * M * M := mul_lt_mul_of_pos_right h1 hMpos
    nlinarith
  linarith

/-! ### Part 2: Elementary calculus helpers and barrier maximum principle -/

lemma deriv2_nonneg_of_isMinOn {g g' : ℝ → ℝ} {g'' a b x : ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg'' : HasDerivAt g' g'' x)
    (hmin : ∀ y ∈ Icc a b, g x ≤ g y)
    (hx : x ∈ Ioo a b) :
    g' x = 0 ∧ 0 ≤ g'' := by
  have hloc : IsLocalMin g x := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact hmin y hy
  have hgx0 : g' x = 0 := hloc.hasDerivAt_eq_zero (hg x)
  refine ⟨hgx0, ?_⟩
  by_contra hlt
  push Not at hlt
  have htend := hg''.tendsto_slope_zero_right
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (-g'' / 2) (by linarith)
  set d : ℝ := min (δ / 2) ((b - x) / 2)
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith [hx.2])
  have hxd_lt : x + d < b := by linarith [min_le_right (δ / 2) ((b - x) / 2), hx.2]
  have hxd_mem : x + d ∈ Icc a b := ⟨by linarith [hx.1], hxd_lt.le⟩
  have hcont : ContinuousOn g (Icc x (x + d)) :=
    fun z _ => (hg z).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo x (x + d), HasDerivAt g (g' z) z := fun z _ => hg z
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith) hcont hdiff
  have hcx_pos : 0 < c - x := by linarith [hc.1]
  have hcx_lt : c - x < δ := by linarith [hc.2, min_le_left (δ / 2) ((b - x) / 2)]
  have hdist : dist (c - x) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hcx_pos]
    exact hcx_lt
  have hclose := hδ_spec hcx_pos hdist
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hgx0, sub_zero] at hclose
  have hgc_neg : (c - x)⁻¹ * g' c < 0 := by linarith [(abs_lt.mp hclose).2]
  have hgc : g' c < 0 := by
    have := mul_lt_mul_of_pos_left hgc_neg hcx_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hcx_pos.ne', one_mul] at this
  have hle : g x ≤ g (x + d) := hmin (x + d) hxd_mem
  have hnonneg : 0 ≤ (g (x + d) - g x) / (x + d - x) :=
    div_nonneg (by linarith) (by linarith)
  linarith

lemma hasDerivWithinAt_nonpos_of_isMinOn_Icc {g : ℝ → ℝ} {g' t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T)
    (hmin : ∀ s ∈ Icc 0 T, g t ≤ g s)
    (hderiv : HasDerivWithinAt g g' (Icc 0 T) t) :
    g' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (g' / 2) (by linarith)
  set s : ℝ := t - min (δ / 2) (t / 2)
  have hst : s < t := by linarith [lt_min (show 0 < δ / 2 by linarith) (show 0 < t / 2 by linarith)]
  have hs0 : 0 ≤ s := by linarith [min_le_right (δ / 2) (t / 2)]
  have hsT : s ≤ T := by linarith
  have hs_dist : dist s t < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [min_le_left (δ / 2) (t / 2)]
  have hs_mem : s ∈ Icc 0 T \ {t} := ⟨⟨hs0, hsT⟩, hst.ne⟩
  have hclose := hδ_spec hs_mem hs_dist
  rw [Real.dist_eq, slope_def_field, div_eq_inv_mul] at hclose
  have hslope_pos : 0 < (s - t)⁻¹ * (g s - g t) := by linarith [(abs_lt.mp hclose).1]
  have hneg : (s - t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  have hgs_ge : 0 ≤ g s - g t := by linarith [hmin s ⟨hs0, hsT⟩]
  have hle : (s - t)⁻¹ * (g s - g t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hgs_ge
  linarith

noncomputable def minOnIcc (h : ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  sInf ((fun x => h x t) '' Icc a b)

lemma exists_minOnIcc {h : ℝ → ℝ → ℝ} {a b c d t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc c d)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => h z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ∃ x ∈ Icc a b, h x t = minOnIcc h a b t ∧ ∀ y ∈ Icc a b, minOnIcc h a b t ≤ h y t := by
  have hcont_x : ContinuousOn (fun x => h x t) (Icc a b) := by
    refine hcont.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro x hx
    exact ⟨hx, ht⟩
  obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont_x
  have hleast : IsLeast ((fun y => h y t) '' Icc a b) (h x t) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hxmin hy
  have hinf : minOnIcc h a b t = h x t := hleast.csInf_eq
  refine ⟨x, hx, hinf.symm, fun y hy => ?_⟩
  rw [hinf]
  exact hxmin hy

lemma minOnIcc_continuousOn {h : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => h z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (minOnIcc h a b) (Icc c d) := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  obtain ⟨xt, hxt, hxt_eq, hxt_min⟩ := exists_minOnIcc hab ht hcont
  obtain ⟨xs, hxs, hxs_eq, hxs_min⟩ := exists_minOnIcc hab hs hcont
  have h1 : |h xt s - h xt t| < ε / 2 := by
    have hdist : dist (xt, s) (xt, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hst
    simpa [Real.dist_eq] using hδ_spec (xt, s) ⟨hxt, hs⟩ (xt, t) ⟨hxt, ht⟩ hdist
  have h2 : |h xs s - h xs t| < ε / 2 := by
    have hdist : dist (xs, s) (xs, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hst
    simpa [Real.dist_eq] using hδ_spec (xs, s) ⟨hxs, hs⟩ (xs, t) ⟨hxs, ht⟩ hdist
  have hms_le : minOnIcc h a b s ≤ minOnIcc h a b t + ε / 2 := by
    have := hxs_min xt hxt
    linarith [(abs_lt.mp h1).2]
  have hmt_le : minOnIcc h a b t ≤ minOnIcc h a b s + ε / 2 := by
    have := hxt_min xs hxs
    linarith [(abs_lt.mp h2).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma minOnIcc_hasDerivWithinAt {h hₜ : ℝ → ℝ → ℝ} {a b t₁ : ℝ} {F : ℝ → ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => h z.1 z.2) (Icc a b ×ˢ Icc 0 t₁))
    (hₜ_cont : ContinuousOn (fun z : ℝ × ℝ => hₜ z.1 z.2) (Icc a b ×ˢ Ioc 0 t₁))
    (hderiv : ∀ x ∈ Icc a b, ∀ s ∈ Ioc 0 t₁, HasDerivWithinAt (h x) (hₜ x s) (Icc 0 t₁) s)
    (hmin_val : ∀ s ∈ Ioc 0 t₁, ∀ x ∈ Icc a b, h x s = minOnIcc h a b s → hₜ x s = F s) :
    ∀ t ∈ Ioc 0 t₁, HasDerivWithinAt (minOnIcc h a b) (F t) (Icc 0 t₁) t := by
  intro t ht
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨xt, hxt, hxt_eq, hxt_min⟩ := exists_minOnIcc hab (Ioc_subset_Icc_self ht) hcont
  have hxt_deriv : HasDerivWithinAt (h xt) (F t) (Icc 0 t₁) t := by
    rw [← hmin_val t ht xt hxt hxt_eq]
    exact hderiv xt hxt t ht
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp hxt_deriv) (ε / 2) (by linarith)
  have ht2_pos : 0 < t / 2 := by linarith [ht.1]
  have hsub_rect : Icc a b ×ˢ Icc (t / 2) t₁ ⊆ Icc a b ×ˢ Ioc 0 t₁ :=
    Set.prod_mono Subset.rfl (fun s hs => ⟨by linarith [hs.1], hs.2⟩)
  have hₜ_cont_sub : ContinuousOn (fun z : ℝ × ℝ => hₜ z.1 z.2) (Icc a b ×ˢ Icc (t / 2) t₁) :=
    hₜ_cont.mono hsub_rect
  have hₜ_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hₜ_cont_sub
  rw [Metric.uniformContinuousOn_iff] at hₜ_unif
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hₜ_unif (ε / 4) (by linarith)
  have hcont_t : ContinuousOn (fun x => hₜ x t) (Icc a b) := by
    refine hₜ_cont_sub.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro x hx
    exact ⟨hx, by linarith [ht.1], ht.2⟩
  set C : Set ℝ := {x ∈ Icc a b | ε / 4 ≤ |hₜ x t - F t|}
  have hC_compact : IsCompact C := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun x hx => hx.1)
    have hc : ContinuousOn (fun x => |hₜ x t - F t|) (Icc a b) :=
      (hcont_t.sub continuousOn_const).abs
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hex_δ₃ : ∃ δ₃ : ℝ, 0 < δ₃ ∧ ∀ s ∈ Icc 0 t₁, |s - t| < δ₃ →
      ∀ x ∈ Icc a b, h x s = minOnIcc h a b s → |hₜ x t - F t| < ε / 4 := by
    by_cases hC_ne : C.Nonempty
    · have hcont_x : ContinuousOn (fun x => h x t) C := by
        refine hcont.comp (continuous_id.prodMk continuous_const).continuousOn ?_
        intro x hx
        exact ⟨hx.1, Ioc_subset_Icc_self ht⟩
      obtain ⟨xc, hxc, hxc_min⟩ := hC_compact.exists_isMinOn hC_ne hcont_x
      have hμ_pos : 0 < h xc t - minOnIcc h a b t := by
        have hle := hxt_min xc hxc.1
        rcases lt_or_eq_of_le hle with hlt | heq
        · linarith
        · exfalso
          have hFt := hmin_val t ht xc hxc.1 heq.symm
          have hge := hxc.2
          rw [hFt, sub_self, abs_zero] at hge
          linarith
      set μ : ℝ := h xc t - minOnIcc h a b t
      have hunif_h := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
      rw [Metric.uniformContinuousOn_iff] at hunif_h
      obtain ⟨δ_h, hδ_h, hδ_h_spec⟩ := hunif_h (μ / 3) (by linarith)
      have hm_cont := minOnIcc_continuousOn hab hcont
      obtain ⟨δ_m, hδ_m, hδ_m_spec⟩ := Metric.continuousOn_iff.mp hm_cont t (Ioc_subset_Icc_self ht) (μ / 3) (by linarith)
      refine ⟨min δ_h δ_m, lt_min hδ_h hδ_m, fun s hs hst x hx hxs => ?_⟩
      by_contra hge
      push Not at hge
      have hxC : x ∈ C := ⟨hx, hge⟩
      have h1 : h xc t ≤ h x t := hxc_min hxC
      have h2 : |h x s - h x t| < μ / 3 := by
        have hd : dist (x, s) (x, t) < δ_h := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact lt_of_lt_of_le hst (min_le_left _ _)
        simpa [Real.dist_eq] using hδ_h_spec (x, s) ⟨hx, hs⟩ (x, t) ⟨hx, Ioc_subset_Icc_self ht⟩ hd
      have h3 : |minOnIcc h a b s - minOnIcc h a b t| < μ / 3 := by
        have hd : dist s t < δ_m := by
          rw [Real.dist_eq]
          exact lt_of_lt_of_le hst (min_le_right _ _)
        simpa [Real.dist_eq] using hδ_m_spec s hs hd
      linarith [(abs_lt.mp h2).1, (abs_lt.mp h3).2]
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      refine ⟨1, one_pos, fun s _ _ x hx _ => ?_⟩
      by_contra hge
      push Not at hge
      have hxC : x ∈ C := ⟨hx, hge⟩
      rw [hC_ne] at hxC
      exact hxC
  obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := hex_δ₃
  set δ : ℝ := min (min δ₁ δ₂) (min δ₃ (t / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ ht2_pos)
  refine ⟨δ, hδ_pos, fun s hs hst => ?_⟩
  have hs_Icc : s ∈ Icc 0 t₁ := hs.1
  have hs_ne : s ≠ t := hs.2
  have hst_abs : |s - t| < δ := by rwa [Real.dist_eq] at hst
  have hst_δ₁ : dist s t < δ₁ := lt_of_lt_of_le hst (le_trans (min_le_left _ _) (min_le_left _ _))
  have hst_δ₂ : |s - t| < δ₂ := lt_of_lt_of_le hst_abs (le_trans (min_le_left _ _) (min_le_right _ _))
  have hst_δ₃ : |s - t| < δ₃ := lt_of_lt_of_le hst_abs (le_trans (min_le_right _ _) (min_le_left _ _))
  have hst_t2 : |s - t| < t / 2 := lt_of_lt_of_le hst_abs (le_trans (min_le_right _ _) (min_le_right _ _))
  have hs_ge_t2 : t / 2 ≤ s := by linarith [(abs_lt.mp hst_t2).1]
  have hbound1 : |slope (h xt) t s - F t| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁_spec hs hst_δ₁
  obtain ⟨xs, hxs, hxs_eq, hxs_min⟩ := exists_minOnIcc hab hs_Icc hcont
  have hxs_t_close : |hₜ xs t - F t| < ε / 4 := hδ₃_spec s hs_Icc hst_δ₃ xs hxs hxs_eq
  have hbound2 : |slope (h xs) t s - F t| < ε / 2 := by
    have hMVT : ∃ c ∈ Ioo (min s t) (max s t),
        (h xs s - h xs t) / (s - t) = hₜ xs c := by
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · have hcont_s : ContinuousOn (h xs) (Icc s t) := by
          refine hcont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
          intro τ hτ
          exact ⟨hxs, le_trans hs_Icc.1 hτ.1, le_trans hτ.2 ht.2⟩
        have hdiff_s : ∀ τ ∈ Ioo s t, HasDerivAt (h xs) (hₜ xs τ) τ := by
          intro τ hτ
          have hτ_Ioc : τ ∈ Ioc 0 t₁ := ⟨lt_of_lt_of_le (by linarith) hτ.1.le, le_trans hτ.2.le ht.2⟩
          exact (hderiv xs hxs τ hτ_Ioc).hasDerivAt (Icc_mem_nhds hτ_Ioc.1 (lt_of_lt_of_le hτ.2 ht.2))
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (h xs) (hₜ xs) hlt hcont_s hdiff_s
        refine ⟨c, by rwa [min_eq_left hlt.le, max_eq_right hlt.le], ?_⟩
        have : (h xs s - h xs t) / (s - t) = (h xs t - h xs s) / (t - s) := by
          have hne : t - s ≠ 0 := by linarith
          have hne' : s - t ≠ 0 := by linarith
          field_simp [hne, hne']
          ring
        rw [this, hsl]
      · have hcont_s : ContinuousOn (h xs) (Icc t s) := by
          refine hcont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
          intro τ hτ
          exact ⟨hxs, le_trans ht.1.le hτ.1, le_trans hτ.2 hs_Icc.2⟩
        have hdiff_s : ∀ τ ∈ Ioo t s, HasDerivAt (h xs) (hₜ xs τ) τ := by
          intro τ hτ
          have hτ_Ioc : τ ∈ Ioc 0 t₁ := ⟨lt_trans ht.1 hτ.1, le_trans hτ.2.le hs_Icc.2⟩
          exact (hderiv xs hxs τ hτ_Ioc).hasDerivAt (Icc_mem_nhds hτ_Ioc.1 (lt_of_lt_of_le hτ.2 hs_Icc.2))
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (h xs) (hₜ xs) hgt hcont_s hdiff_s
        refine ⟨c, by rwa [min_eq_right hgt.le, max_eq_left hgt.le], hsl.symm⟩
    obtain ⟨c, hc, hslope_eq⟩ := hMVT
    have hc_Icc : c ∈ Icc (t / 2) t₁ := by
      constructor
      · linarith [hc.1, le_min hs_ge_t2 (show t / 2 ≤ t by linarith [ht.1])]
      · linarith [hc.2, max_le hs_Icc.2 ht.2]
    have hct : |c - t| < δ₂ := by
      have h1 : |c - t| ≤ |s - t| := by
        rcases lt_or_gt_of_ne hs_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hc
          rw [abs_of_neg (by linarith [hc.2]), abs_of_neg (by linarith)]
          linarith [hc.1]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hc
          rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith)]
          linarith [hc.2]
      exact lt_of_le_of_lt h1 hst_δ₂
    have hdiff_ct : |hₜ xs c - hₜ xs t| < ε / 4 := by
      have hd : dist (xs, c) (xs, t) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact hct
      simpa [Real.dist_eq] using hδ₂_spec (xs, c) ⟨hxs, hc_Icc⟩ (xs, t) ⟨hxs, by linarith [ht.1], ht.2⟩ hd
    rw [slope_def_field, hslope_eq]
    have htri : |hₜ xs c - F t| ≤ |hₜ xs c - hₜ xs t| + |hₜ xs t - F t| := by
      simpa [sub_add_sub_cancel] using abs_add_le (hₜ xs c - hₜ xs t) (hₜ xs t - F t)
    linarith
  rw [Real.dist_eq, slope_def_field]
  rw [slope_def_field] at hbound1 hbound2
  have hms_le_xt : minOnIcc h a b s ≤ h xt s := hxs_min xt hxt
  have hmt_le_xs : minOnIcc h a b t ≤ h xs t := hxt_min xs hxs
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · have hneg : (s - t)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
    have hupper : (minOnIcc h a b s - minOnIcc h a b t) / (s - t) ≤ (h xs s - h xs t) / (s - t) := by
      rw [hxs_eq, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by linarith) hneg
    have hlower : (h xt s - h xt t) / (s - t) ≤ (minOnIcc h a b s - minOnIcc h a b t) / (s - t) := by
      rw [hxt_eq, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by linarith) hneg
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hbound1).1, (abs_lt.mp hbound2).2]
  · have hpos : 0 < s - t := by linarith
    have hupper : (minOnIcc h a b s - minOnIcc h a b t) / (s - t) ≤ (h xt s - h xt t) / (s - t) := by
      rw [hxt_eq]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    have hlower : (h xs s - h xs t) / (s - t) ≤ (minOnIcc h a b s - minOnIcc h a b t) / (s - t) := by
      rw [hxs_eq]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hbound1).2, (abs_lt.mp hbound2).1]

/-! ### Barrier function for strict convexity of a minimum -/

noncomputable def barrier (x t : ℝ) : ℝ :=
  (1 / 10 : ℝ) * (Real.exp (-(Real.pi ^ 2 / 16) * t) * Real.cos (Real.pi / 4 * x) -
                  Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * Real.cos (3 * Real.pi / 4 * x))

noncomputable def barrier_x (x t : ℝ) : ℝ :=
  (1 / 10 : ℝ) * (Real.exp (-(Real.pi ^ 2 / 16) * t) * (-(Real.pi / 4) * Real.sin (Real.pi / 4 * x)) -
                  Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * (-(3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4 * x)))

noncomputable def barrier_t (x t : ℝ) : ℝ :=
  (1 / 10 : ℝ) * (-(Real.pi ^ 2 / 16) * Real.exp (-(Real.pi ^ 2 / 16) * t) * Real.cos (Real.pi / 4 * x) -
                  (-(9 * Real.pi ^ 2 / 16)) * Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * Real.cos (3 * Real.pi / 4 * x))

lemma barrier_continuous : Continuous (fun z : ℝ × ℝ => barrier z.1 z.2) := by
  unfold barrier
  fun_prop

lemma barrier_hasDerivAt_t (x t : ℝ) : HasDerivAt (barrier x) (barrier_t x t) t := by
  unfold barrier barrier_t
  have h1 : HasDerivAt (fun s => Real.exp (-(Real.pi ^ 2 / 16) * s))
      (-(Real.pi ^ 2 / 16) * Real.exp (-(Real.pi ^ 2 / 16) * t)) t := by
    refine ((Real.hasDerivAt_exp (-(Real.pi ^ 2 / 16) * t)).comp t
      ((hasDerivAt_id t).const_mul (-(Real.pi ^ 2 / 16)))).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s => Real.exp (-(9 * Real.pi ^ 2 / 16) * s))
      (-(9 * Real.pi ^ 2 / 16) * Real.exp (-(9 * Real.pi ^ 2 / 16) * t)) t := by
    refine ((Real.hasDerivAt_exp (-(9 * Real.pi ^ 2 / 16) * t)).comp t
      ((hasDerivAt_id t).const_mul (-(9 * Real.pi ^ 2 / 16)))).congr_deriv ?_
    ring
  exact ((h1.mul_const (Real.cos (Real.pi / 4 * x))).sub
    (h2.mul_const (Real.cos (3 * Real.pi / 4 * x)))).const_mul (1 / 10 : ℝ)

lemma barrier_hasDerivAt_x (x t : ℝ) : HasDerivAt (fun y => barrier y t) (barrier_x x t) x := by
  unfold barrier barrier_x
  have h1 : HasDerivAt (fun y => Real.cos (Real.pi / 4 * y))
      (-(Real.pi / 4) * Real.sin (Real.pi / 4 * x)) x := by
    refine ((Real.hasDerivAt_cos (Real.pi / 4 * x)).comp x
      ((hasDerivAt_id x).const_mul (Real.pi / 4))).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun y => Real.cos (3 * Real.pi / 4 * y))
      (-(3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4 * x)) x := by
    refine ((Real.hasDerivAt_cos (3 * Real.pi / 4 * x)).comp x
      ((hasDerivAt_id x).const_mul (3 * Real.pi / 4))).congr_deriv ?_
    ring
  exact ((h1.const_mul _).sub (h2.const_mul _)).const_mul (1 / 10 : ℝ)

lemma barrier_hasDerivAt_xx (x t : ℝ) : HasDerivAt (fun y => barrier_x y t) (barrier_t x t) x := by
  unfold barrier_x barrier_t
  have h1 : HasDerivAt (fun y => -(Real.pi / 4) * Real.sin (Real.pi / 4 * y))
      (-(Real.pi ^ 2 / 16) * Real.cos (Real.pi / 4 * x)) x := by
    refine (((Real.hasDerivAt_sin (Real.pi / 4 * x)).comp x
      ((hasDerivAt_id x).const_mul (Real.pi / 4))).const_mul (-(Real.pi / 4))).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun y => -(3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4 * y))
      (-(9 * Real.pi ^ 2 / 16) * Real.cos (3 * Real.pi / 4 * x)) x := by
    refine (((Real.hasDerivAt_sin (3 * Real.pi / 4 * x)).comp x
      ((hasDerivAt_id x).const_mul (3 * Real.pi / 4))).const_mul (-(3 * Real.pi / 4))).congr_deriv ?_
    ring
  refine (((h1.const_mul (Real.exp (-(Real.pi ^ 2 / 16) * t))).sub
    (h2.const_mul (Real.exp (-(9 * Real.pi ^ 2 / 16) * t)))).const_mul (1 / 10 : ℝ)).congr_deriv ?_
  ring

lemma barrier_bdry (t : ℝ) : barrier (-2) t = 0 ∧ barrier 2 t = 0 := by
  unfold barrier
  have h1 : Real.cos (Real.pi / 4 * 2) = 0 := by
    have : Real.pi / 4 * 2 = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
  have h2 : Real.cos (3 * Real.pi / 4 * 2) = 0 := by
    have : 3 * Real.pi / 4 * 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have h3 : Real.cos (Real.pi / 4 * (-2)) = 0 := by
    have : Real.pi / 4 * (-2) = -(Real.pi / 4 * 2) := by ring
    rw [this, Real.cos_neg, h1]
  have h4 : Real.cos (3 * Real.pi / 4 * (-2)) = 0 := by
    have : 3 * Real.pi / 4 * (-2) = -(3 * Real.pi / 4 * 2) := by ring
    rw [this, Real.cos_neg, h2]
  constructor
  · rw [h3, h4]; ring
  · rw [h1, h2]; ring

lemma barrier_zero_le {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    barrier x 0 ≤ u₀Counter x - u₀Counter 0 := by
  have htrig : Real.cos (Real.pi / 4 * x) - Real.cos (3 * Real.pi / 4 * x) =
      2 * Real.sin (Real.pi / 2 * x) * Real.sin (Real.pi / 4 * x) := by
    have ha : Real.pi / 4 * x = Real.pi / 2 * x - Real.pi / 4 * x := by ring
    have hb : 3 * Real.pi / 4 * x = Real.pi / 2 * x + Real.pi / 4 * x := by ring
    conv_lhs => rw [ha, hb]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hbar : barrier x 0 = (1 / 5 : ℝ) * Real.sin (Real.pi / 2 * x) * Real.sin (Real.pi / 4 * x) := by
    unfold barrier
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [htrig]
    ring
  have hsin1 : |Real.sin (Real.pi / 2 * x)| ≤ Real.pi / 2 * |x| := by
    calc |Real.sin (Real.pi / 2 * x)| ≤ |Real.pi / 2 * x| := Real.abs_sin_le_abs
      _ = Real.pi / 2 * |x| := by rw [abs_mul, abs_of_pos (by positivity)]
  have hsin2 : |Real.sin (Real.pi / 4 * x)| ≤ Real.pi / 4 * |x| := by
    calc |Real.sin (Real.pi / 4 * x)| ≤ |Real.pi / 4 * x| := Real.abs_sin_le_abs
      _ = Real.pi / 4 * |x| := by rw [abs_mul, abs_of_pos (by positivity)]
  have hprod : |Real.sin (Real.pi / 2 * x)| * |Real.sin (Real.pi / 4 * x)| ≤
      (Real.pi / 2 * |x|) * (Real.pi / 4 * |x|) :=
    mul_le_mul hsin1 hsin2 (abs_nonneg _) (by positivity)
  have habs : barrier x 0 ≤ Real.pi ^ 2 / 40 * x ^ 2 := by
    calc barrier x 0 ≤ |barrier x 0| := le_abs_self _
      _ = (1 / 5 : ℝ) * (|Real.sin (Real.pi / 2 * x)| * |Real.sin (Real.pi / 4 * x)|) := by
          rw [hbar, abs_mul, abs_mul, abs_of_pos (by norm_num), mul_assoc]
      _ ≤ (1 / 5 : ℝ) * ((Real.pi / 2 * |x|) * (Real.pi / 4 * |x|)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = Real.pi ^ 2 / 40 * x ^ 2 := by
          have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
          calc (1 / 5 : ℝ) * ((Real.pi / 2 * |x|) * (Real.pi / 4 * |x|))
              = Real.pi ^ 2 / 40 * (|x| * |x|) := by ring
            _ = Real.pi ^ 2 / 40 * x ^ 2 := by rw [hsq]
  have hpi : Real.pi ^ 2 / 40 ≤ 2 / 5 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  calc barrier x 0 ≤ Real.pi ^ 2 / 40 * x ^ 2 := habs
    _ ≤ 2 / 5 * x ^ 2 := mul_le_mul_of_nonneg_right hpi (sq_nonneg x)
    _ ≤ u₀Counter x - u₀Counter 0 := u₀Counter_lower_Icc hx

lemma barrier_pos {x t : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) (ht : 0 < t) :
    0 < barrier x t := by
  unfold barrier
  set θ : ℝ := Real.pi / 4 * x
  have hθ_mem : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [θ]
    constructor <;> nlinarith [hx.1, hx.2, Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h3θ : 3 * Real.pi / 4 * x = 3 * θ := by dsimp [θ]; ring
  rw [h3θ, Real.cos_three_mul]
  have hfac : Real.exp (-(Real.pi ^ 2 / 16) * t) * Real.cos θ -
      Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) =
      Real.cos θ * (Real.exp (-(Real.pi ^ 2 / 16) * t) -
        Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * (4 * Real.cos θ ^ 2 - 3)) := by ring
  rw [hfac]
  have h4c : 4 * Real.cos θ ^ 2 - 3 ≤ 1 := by nlinarith [hcos_pos, hcos_le]
  have hexp_lt : Real.exp (-(9 * Real.pi ^ 2 / 16) * t) < Real.exp (-(Real.pi ^ 2 / 16) * t) := by
    apply Real.exp_lt_exp.mpr
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  have hdiff_pos : 0 < Real.exp (-(Real.pi ^ 2 / 16) * t) -
      Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * (4 * Real.cos θ ^ 2 - 3) := by
    have : Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * (4 * Real.cos θ ^ 2 - 3) ≤
        Real.exp (-(9 * Real.pi ^ 2 / 16) * t) * 1 :=
      mul_le_mul_of_nonneg_left h4c (Real.exp_pos _).le
    linarith
  positivity

/-! ### Part 3: Existence of a strictly convex spatial critical point -/

lemma exists_strict_convex_min {T : ℝ} {u uₜ uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hT : 0 < T)
    (hu_cont : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Icc 0 T))
    (hu_init : ∀ x : ℝ, u x 0 = u₀Counter x)
    (huₜ_cont : ContinuousOn (fun z : ℝ × ℝ => uₜ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (hsol : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = fCounter (u x t)) :
    ∃ x₁ ∈ Ioo (-2 : ℝ) 2, ∃ t₁ ∈ Ioc 0 T, uₓ x₁ t₁ = 0 ∧ 0 < uₓₓ x₁ t₁ := by
  have hcont_at : ∀ c : ℝ, ContinuousOn (u c) (Icc 0 T) := fun c =>
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨Set.mem_univ c, ht⟩)
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ :=
    Metric.continuousOn_iff.mp (hcont_at 0) 0 ⟨le_rfl, hT.le⟩ (1 / 4) (by norm_num)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.continuousOn_iff.mp (hcont_at (-2)) 0 ⟨le_rfl, hT.le⟩ (1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
    Metric.continuousOn_iff.mp (hcont_at 2) 0 ⟨le_rfl, hT.le⟩ (1 / 4) (by norm_num)
  set t₁ : ℝ := min T (min (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2)))
  have ht₁_pos : 0 < t₁ := lt_min hT (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have ht₁_le_T : t₁ ≤ T := min_le_left _ _
  have hu0_neg : ∀ t ∈ Icc 0 t₁, u 0 t < -1 / 2 := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, le_trans ht.2 ht₁_le_T⟩
    have hd : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2)), min_le_right T (min (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2)))]
    have hclose := hδ₀_spec t htT hd
    rw [Real.dist_eq, hu_init 0, u₀Counter_zero] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hu_neg2_pos : ∀ t ∈ Icc 0 t₁, 0 < u (-2) t := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, le_trans ht.2 ht₁_le_T⟩
    have hd : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have hle : t₁ ≤ δ₁ / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith [ht.2]
    have hclose := hδ₁_spec t htT hd
    rw [Real.dist_eq, hu_init (-2), u₀Counter_neg_two] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hu_pos2_pos : ∀ t ∈ Icc 0 t₁, 0 < u 2 t := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, le_trans ht.2 ht₁_le_T⟩
    have hd : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have hle : t₁ ≤ δ₂ / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith [ht.2]
    have hclose := hδ₂_spec t htT hd
    rw [Real.dist_eq, hu_init 2, u₀Counter_two] at hclose
    linarith [(abs_lt.mp hclose).1]
  by_contra hno
  push Not at hno
  have hno' : ∀ x ∈ Ioo (-2 : ℝ) 2, ∀ t ∈ Ioc 0 t₁, uₓ x t = 0 → uₓₓ x t ≤ 0 :=
    fun x hx t ht => hno x hx t ⟨ht.1, le_trans ht.2 ht₁_le_T⟩
  have hu_rect : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (Icc (-2 : ℝ) 2 ×ˢ Icc 0 t₁) :=
    hu_cont.mono (Set.prod_mono (subset_univ _) (Icc_subset_Icc_right ht₁_le_T))
  have huₜ_rect : ContinuousOn (fun z : ℝ × ℝ => uₜ z.1 z.2) (Icc (-2 : ℝ) 2 ×ˢ Ioc 0 t₁) :=
    huₜ_cont.mono (Set.prod_mono (subset_univ _) (Ioc_subset_Ioc_right ht₁_le_T))
  set m : ℝ → ℝ := minOnIcc u (-2) 2
  have hm_min_int : ∀ t ∈ Icc 0 t₁, ∀ x ∈ Icc (-2 : ℝ) 2, u x t = m t → x ∈ Ioo (-2 : ℝ) 2 := by
    intro t ht x hx hxeq
    obtain ⟨_, _, _, hmin_all⟩ := exists_minOnIcc (by norm_num : (-2 : ℝ) ≤ 2) ht hu_rect
    have hm_lt : m t < -1 / 2 := lt_of_le_of_lt (hmin_all 0 (by norm_num)) (hu0_neg t ht)
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · linarith [hu_neg2_pos t ht]
      · exact hlt
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · linarith [hu_pos2_pos t ht]
      · exact hlt
  have hm_deriv_val : ∀ s ∈ Ioc 0 t₁, ∀ x ∈ Icc (-2 : ℝ) 2, u x s = m s → uₜ x s = fCounter (m s) := by
    intro s hs x hx hxeq
    have hx_int : x ∈ Ioo (-2 : ℝ) 2 := hm_min_int s (Ioc_subset_Icc_self hs) x hx hxeq
    obtain ⟨_, _, _, hmin_all⟩ := exists_minOnIcc (by norm_num : (-2 : ℝ) ≤ 2) (Ioc_subset_Icc_self hs) hu_rect
    have hmin_x : ∀ y ∈ Icc (-2 : ℝ) 2, u x s ≤ u y s := fun y hy => by rw [hxeq]; exact hmin_all y hy
    have hsT : s ∈ Ioc 0 T := ⟨hs.1, le_trans hs.2 ht₁_le_T⟩
    obtain ⟨hux_eq0, huxx_ge0⟩ :=
      deriv2_nonneg_of_isMinOn (fun z => (hsol z s hsT).2.1) (hsol x s hsT).2.2.1 hmin_x hx_int
    have huxx_le0 : uₓₓ x s ≤ 0 := hno' x hx_int s hs hux_eq0
    have huxx_eq0 : uₓₓ x s = 0 := le_antisymm huxx_le0 huxx_ge0
    have hpde := (hsol x s hsT).2.2.2
    rw [hxeq, huxx_eq0, sub_zero] at hpde
    exact hpde
  have hm_deriv : ∀ t ∈ Ioc 0 t₁, HasDerivWithinAt m (fCounter (m t)) (Icc 0 t₁) t :=
    minOnIcc_hasDerivWithinAt (by norm_num) hu_rect huₜ_rect
      (fun x _ s hs => (hsol x s ⟨hs.1, le_trans hs.2 ht₁_le_T⟩).1.mono (Icc_subset_Icc_right ht₁_le_T))
      hm_deriv_val
  have hm_cont : ContinuousOn m (Icc 0 t₁) := minOnIcc_continuousOn (by norm_num) hu_rect
  have hm_zero : m 0 = u₀Counter 0 := by
    obtain ⟨x₀, hx₀, hx₀_eq, hx₀_min⟩ :=
      exists_minOnIcc (by norm_num : (-2 : ℝ) ≤ 2) ⟨le_rfl, ht₁_pos.le⟩ hu_rect
    have h1 : m 0 ≤ u₀Counter 0 := by
      have := hx₀_min 0 (by norm_num)
      rwa [hu_init 0] at this
    have h2 : u₀Counter 0 ≤ m 0 := by
      dsimp only [m]
      rw [← hx₀_eq, hu_init x₀]
      exact u₀Counter_ge_zero_val x₀
    linarith
  obtain ⟨x_star, hx_star, hx_star_eq, _⟩ :=
    exists_minOnIcc (by norm_num : (-2 : ℝ) ≤ 2) ⟨ht₁_pos.le, le_rfl⟩ hu_rect
  have hx_star_int : x_star ∈ Ioo (-2 : ℝ) 2 :=
    hm_min_int t₁ ⟨ht₁_pos.le, le_rfl⟩ x_star hx_star hx_star_eq
  have hbar_pos : 0 < barrier x_star t₁ := barrier_pos hx_star_int ht₁_pos
  set δ : ℝ := barrier x_star t₁ / (2 * t₁)
  have hδ_pos : 0 < δ := by positivity
  set D : ℝ × ℝ → ℝ := fun z => u z.1 z.2 - m z.2 - barrier z.1 z.2 + δ * z.2
  have hD_cont : ContinuousOn D (Icc (-2 : ℝ) 2 ×ˢ Icc 0 t₁) := by
    refine (((hu_rect.sub (hm_cont.comp continuousOn_snd (fun z hz => hz.2))).sub
      barrier_continuous.continuousOn).add (continuousOn_const.mul continuousOn_snd))
  have hrect_ne : (Icc (-2 : ℝ) 2 ×ˢ Icc 0 t₁).Nonempty :=
    ⟨(0, 0), ⟨by norm_num, le_rfl, ht₁_pos.le⟩⟩
  obtain ⟨⟨xp, tp⟩, ⟨hxp, htp⟩, hmin_D⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hrect_ne hD_cont
  have hD_nonneg : 0 ≤ D (xp, tp) := by
    by_cases htp0 : tp = 0
    · subst htp0
      dsimp [D]
      rw [hu_init xp, hm_zero, mul_zero, add_zero]
      linarith [barrier_zero_le hxp]
    · have htp_pos : 0 < tp := lt_of_le_of_ne htp.1 (Ne.symm htp0)
      by_cases hxp_bdry : xp = -2 ∨ xp = 2
      · obtain ⟨_, _, _, hmin_tp⟩ := exists_minOnIcc (by norm_num : (-2 : ℝ) ≤ 2) htp hu_rect
        have hmtp_neg : m tp < -1 / 2 := lt_of_le_of_lt (hmin_tp 0 (by norm_num)) (hu0_neg tp htp)
        dsimp [D]
        rcases hxp_bdry with rfl | rfl
        · rw [(barrier_bdry tp).1]
          linarith [hu_neg2_pos tp htp, mul_nonneg hδ_pos.le htp.1]
        · rw [(barrier_bdry tp).2]
          linarith [hu_pos2_pos tp htp, mul_nonneg hδ_pos.le htp.1]
      · push Not at hxp_bdry
        have hxp_int : xp ∈ Ioo (-2 : ℝ) 2 :=
          ⟨lt_of_le_of_ne hxp.1 (Ne.symm hxp_bdry.1), lt_of_le_of_ne hxp.2 hxp_bdry.2⟩
        have htp_Ioc : tp ∈ Ioc 0 t₁ := ⟨htp_pos, htp.2⟩
        have htp_T : tp ∈ Ioc 0 T := ⟨htp_pos, le_trans htp.2 ht₁_le_T⟩
        have hmin_x : ∀ y ∈ Icc (-2 : ℝ) 2, D (xp, tp) ≤ D (y, tp) :=
          fun y hy => hmin_D ⟨hy, htp⟩
        have hDx_deriv : ∀ y, HasDerivAt (fun z => D (z, tp)) (uₓ y tp - barrier_x y tp) y := by
          intro y
          dsimp [D]
          have h1 := (hsol y tp htp_T).2.1.sub_const (m tp)
          have h2 := (h1.sub (barrier_hasDerivAt_x y tp)).add_const (δ * tp)
          exact h2
        have hDxx_deriv : HasDerivAt (fun y => uₓ y tp - barrier_x y tp)
            (uₓₓ xp tp - barrier_t xp tp) xp :=
          (hsol xp tp htp_T).2.2.1.sub (barrier_hasDerivAt_xx xp tp)
        have hDxx_nonneg : 0 ≤ uₓₓ xp tp - barrier_t xp tp :=
          (deriv2_nonneg_of_isMinOn hDx_deriv hDxx_deriv hmin_x hxp_int).2
        have hmin_t : ∀ s ∈ Icc 0 t₁, D (xp, tp) ≤ D (xp, s) :=
          fun s hs => hmin_D ⟨hxp, hs⟩
        have hDt_deriv : HasDerivWithinAt (fun s => D (xp, s))
            (uₜ xp tp - fCounter (m tp) - barrier_t xp tp + δ) (Icc 0 t₁) tp := by
          dsimp [D]
          have h1 := (hsol xp tp htp_T).1.mono (Icc_subset_Icc_right ht₁_le_T)
          have h2 := h1.sub (hm_deriv tp htp_Ioc)
          have h3 := h2.sub (barrier_hasDerivAt_t xp tp).hasDerivWithinAt
          have h4 := h3.add (((hasDerivWithinAt_id tp (Icc 0 t₁)).const_mul δ))
          exact h4.congr_deriv (by ring)
        have hDt_nonpos : uₜ xp tp - fCounter (m tp) - barrier_t xp tp + δ ≤ 0 :=
          hasDerivWithinAt_nonpos_of_isMinOn_Icc htp_pos htp.2 hmin_t hDt_deriv
        obtain ⟨_, _, _, hmin_tp⟩ := exists_minOnIcc (by norm_num : (-2 : ℝ) ≤ 2) htp hu_rect
        have hf_mono : fCounter (m tp) ≤ fCounter (u xp tp) := fCounter_monotone (hmin_tp xp hxp)
        have hpde := (hsol xp tp htp_T).2.2.2
        linarith
  have hD_star : D (xp, tp) ≤ D (x_star, t₁) := hmin_D ⟨hx_star, ht₁_pos.le, le_rfl⟩
  have hD_star_val : D (x_star, t₁) = -(barrier x_star t₁ / 2) := by
    dsimp [D]
    rw [hx_star_eq, sub_self, zero_sub]
    dsimp [δ]
    field_simp [ht₁_pos.ne']
    ring
  linarith

/-! ### Part 4: Dense singular point and parabolic Taylor estimates -/

lemma exists_dense_singular_point {T : ℝ} {u uₜ uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hT : 0 < T)
    (hu_cont : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Icc 0 T))
    (hu_init : ∀ x : ℝ, u x 0 = u₀Counter x)
    (huₜ_cont : ContinuousOn (fun z : ℝ × ℝ => uₜ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (huₓ_cont : ContinuousOn (fun z : ℝ × ℝ => uₓ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (huₓₓ_cont : ContinuousOn (fun z : ℝ × ℝ => uₓₓ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (hsol : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = fCounter (u x t)) :
    ∃ x₀ t₀ δ R c₁ : ℝ, ∃ k : ℕ,
      0 < δ ∧ 0 < R ∧ R < t₀ ∧ t₀ < T ∧ 0 < c₁ ∧
      u x₀ t₀ = qSeq k ∧ uₓ x₀ t₀ = 0 ∧
      (∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc (t₀ - R) t₀, c₁ ≤ uₓₓ x t) := by
  obtain ⟨x₁, _, t₁, ht₁, hux1, huxx1⟩ :=
    exists_strict_convex_min hT hu_cont hu_init huₜ_cont hsol
  have hut1 : 1 < uₜ x₁ t₁ := by
    linarith [(hsol x₁ t₁ ht₁).2.2.2, fCounter_ge_one (u x₁ t₁)]
  set c₁ : ℝ := uₓₓ x₁ t₁ / 2
  have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨r₁, hr₁, hr₁_spec⟩ :=
    Metric.continuousOn_iff.mp huₓₓ_cont (x₁, t₁) ⟨Set.mem_univ _, ht₁⟩ c₁ hc₁_pos
  obtain ⟨r₂, hr₂, hr₂_spec⟩ :=
    Metric.continuousOn_iff.mp huₜ_cont (x₁, t₁) ⟨Set.mem_univ _, ht₁⟩ (1 / 2) (by norm_num)
  set ρ : ℝ := min r₁ r₂ / 2
  have hρ_pos : 0 < ρ := by positivity
  set η₁ : ℝ := min (min r₁ r₂ / 2) (t₁ / 2)
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by linarith [ht₁.1])
  have hbox_uxx : ∀ x ∈ Icc (x₁ - ρ) (x₁ + ρ), ∀ t ∈ Icc (t₁ - η₁) t₁, c₁ ≤ uₓₓ x t := by
    intro x hx t ht
    have ht_Ioc : t ∈ Ioc 0 T := ⟨by linarith [ht.1, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1],
      le_trans ht.2 ht₁.2⟩
    have hd : dist (x, t) (x₁, t₁) < r₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt ?_ ?_
      · rw [abs_lt]
        have : ρ < r₁ := by dsimp only [ρ]; linarith [min_le_left r₁ r₂]
        constructor <;> linarith [hx.1, hx.2]
      · rw [abs_lt]
        have : η₁ < r₁ := by dsimp only [η₁]; linarith [min_le_left (min r₁ r₂ / 2) (t₁ / 2), min_le_left r₁ r₂]
        constructor <;> linarith [ht.1, ht.2]
    have hclose := hr₁_spec (x, t) ⟨Set.mem_univ _, ht_Ioc⟩ hd
    rw [Real.dist_eq] at hclose
    dsimp only [c₁] at hclose ⊢
    linarith [(abs_lt.mp hclose).1]
  have hbox_ut : ∀ x ∈ Icc (x₁ - ρ) (x₁ + ρ), ∀ t ∈ Icc (t₁ - η₁) t₁, (1 / 2 : ℝ) ≤ uₜ x t := by
    intro x hx t ht
    have ht_Ioc : t ∈ Ioc 0 T := ⟨by linarith [ht.1, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1],
      le_trans ht.2 ht₁.2⟩
    have hd : dist (x, t) (x₁, t₁) < r₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt ?_ ?_
      · rw [abs_lt]
        have : ρ < r₂ := by dsimp only [ρ]; linarith [min_le_right r₁ r₂]
        constructor <;> linarith [hx.1, hx.2]
      · rw [abs_lt]
        have : η₁ < r₂ := by dsimp only [η₁]; linarith [min_le_left (min r₁ r₂ / 2) (t₁ / 2), min_le_right r₁ r₂]
        constructor <;> linarith [ht.1, ht.2]
    have hclose := hr₂_spec (x, t) ⟨Set.mem_univ _, ht_Ioc⟩ hd
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hux_left_t1 : uₓ (x₁ - ρ) t₁ < 0 := by
    have hcont : ContinuousOn (fun y => uₓ y t₁) (Icc (x₁ - ρ) x₁) :=
      fun y _ => (hsol y t₁ ht₁).2.2.1.continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => uₓ y t₁) (fun y => uₓₓ y t₁)
      (by linarith) hcont (fun y _ => (hsol y t₁ ht₁).2.2.1)
    have hc_mem : c ∈ Icc (x₁ - ρ) (x₁ + ρ) := ⟨hc.1.le, by linarith [hc.2]⟩
    have hge : c₁ ≤ uₓₓ c t₁ := hbox_uxx c hc_mem t₁ ⟨by linarith, le_rfl⟩
    rw [hux1, show x₁ - (x₁ - ρ) = ρ by ring, zero_sub] at hslope
    have : c₁ * ρ ≤ -uₓ (x₁ - ρ) t₁ := by
      have := mul_le_mul_of_nonneg_right (show c₁ ≤ -uₓ (x₁ - ρ) t₁ / ρ by linarith) hρ_pos.le
      rwa [div_mul_cancel₀ _ hρ_pos.ne'] at this
    nlinarith
  have hux_right_t1 : 0 < uₓ (x₁ + ρ) t₁ := by
    have hcont : ContinuousOn (fun y => uₓ y t₁) (Icc x₁ (x₁ + ρ)) :=
      fun y _ => (hsol y t₁ ht₁).2.2.1.continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => uₓ y t₁) (fun y => uₓₓ y t₁)
      (by linarith) hcont (fun y _ => (hsol y t₁ ht₁).2.2.1)
    have hc_mem : c ∈ Icc (x₁ - ρ) (x₁ + ρ) := ⟨by linarith [hc.1], hc.2.le⟩
    have hge : c₁ ≤ uₓₓ c t₁ := hbox_uxx c hc_mem t₁ ⟨by linarith, le_rfl⟩
    rw [hux1, show x₁ + ρ - x₁ = ρ by ring, sub_zero] at hslope
    have : c₁ * ρ ≤ uₓ (x₁ + ρ) t₁ := by
      have := mul_le_mul_of_nonneg_right (show c₁ ≤ uₓ (x₁ + ρ) t₁ / ρ by linarith) hρ_pos.le
      rwa [div_mul_cancel₀ _ hρ_pos.ne'] at this
    nlinarith
  obtain ⟨s₁, hs₁, hs₁_spec⟩ := Metric.continuousOn_iff.mp huₓ_cont
    (x₁ - ρ, t₁) ⟨Set.mem_univ _, ht₁⟩ (-uₓ (x₁ - ρ) t₁ / 2) (by linarith)
  obtain ⟨s₂, hs₂, hs₂_spec⟩ := Metric.continuousOn_iff.mp huₓ_cont
    (x₁ + ρ, t₁) ⟨Set.mem_univ _, ht₁⟩ (uₓ (x₁ + ρ) t₁ / 2) (by linarith)
  set η : ℝ := min η₁ (min (s₁ / 2) (s₂ / 2))
  have hη_pos : 0 < η := lt_min hη₁_pos (lt_min (by linarith) (by linarith))
  have hη_le_η₁ : η ≤ η₁ := min_le_left _ _
  have hux_left : ∀ t ∈ Icc (t₁ - η) t₁, uₓ (x₁ - ρ) t < 0 := by
    intro t ht
    have ht_Ioc : t ∈ Ioc 0 T :=
      ⟨by linarith [ht.1, hη_le_η₁, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1], le_trans ht.2 ht₁.2⟩
    have hd : dist (x₁ - ρ, t) (x₁ - ρ, t₁) < s₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
      have : η ≤ s₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      constructor <;> linarith [ht.1, ht.2]
    have hclose := hs₁_spec (x₁ - ρ, t) ⟨Set.mem_univ _, ht_Ioc⟩ hd
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hux_right : ∀ t ∈ Icc (t₁ - η) t₁, 0 < uₓ (x₁ + ρ) t := by
    intro t ht
    have ht_Ioc : t ∈ Ioc 0 T :=
      ⟨by linarith [ht.1, hη_le_η₁, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1], le_trans ht.2 ht₁.2⟩
    have hd : dist (x₁ + ρ, t) (x₁ + ρ, t₁) < s₂ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
      have : η ≤ s₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      constructor <;> linarith [ht.1, ht.2]
    have hclose := hs₂_spec (x₁ + ρ, t) ⟨Set.mem_univ _, ht_Ioc⟩ hd
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hu_box_cont : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2)
      (Icc (x₁ - ρ) (x₁ + ρ) ×ˢ Icc (t₁ - η) t₁) := by
    refine hu_cont.mono (Set.prod_mono (subset_univ _) ?_)
    intro t ht
    exact ⟨by linarith [ht.1, hη_le_η₁, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1], le_trans ht.2 ht₁.2⟩
  set g : ℝ → ℝ := minOnIcc u (x₁ - ρ) (x₁ + ρ)
  have hg_cont : ContinuousOn g (Icc (t₁ - η) t₁) := minOnIcc_continuousOn (by linarith) hu_box_cont
  have hg_lt : g (t₁ - η) < g t₁ := by
    obtain ⟨xm, hxm, hxm_eq, _⟩ := exists_minOnIcc (by linarith) ⟨by linarith, le_rfl⟩ hu_box_cont
    obtain ⟨_, _, _, hmin_low⟩ := exists_minOnIcc (by linarith) ⟨le_rfl, by linarith⟩ hu_box_cont
    have hcont_t : ContinuousOn (u xm) (Icc (t₁ - η) t₁) :=
      hu_box_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hxm, ht⟩)
    have hdiff_t : ∀ t ∈ Ioo (t₁ - η) t₁, HasDerivAt (u xm) (uₜ xm t) t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1, hη_le_η₁, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1]
      have ht_lt_T : t < T := lt_of_lt_of_le ht.2 ht₁.2
      exact (hsol xm t ⟨ht_pos, ht_lt_T.le⟩).1.hasDerivAt (Icc_mem_nhds ht_pos ht_lt_T)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (u xm) (uₜ xm) (by linarith) hcont_t hdiff_t
    have hc_mem : c ∈ Icc (t₁ - η₁) t₁ := ⟨by linarith [hc.1, hη_le_η₁], hc.2.le⟩
    have hut_ge : (1 / 2 : ℝ) ≤ uₜ xm c := hbox_ut xm hxm c hc_mem
    rw [show t₁ - (t₁ - η) = η by ring] at hslope
    have hdiff_ge : (1 / 2 : ℝ) * η ≤ u xm t₁ - u xm (t₁ - η) := by
      have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ (u xm t₁ - u xm (t₁ - η)) / η by linarith) hη_pos.le
      rwa [div_mul_cancel₀ _ hη_pos.ne'] at this
    have hlow : g (t₁ - η) ≤ u xm (t₁ - η) := hmin_low xm hxm
    linarith
  obtain ⟨k, hy_mem⟩ := qSeq_dense.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hg_lt)
  have hmem_img : qSeq k ∈ g '' Icc (t₁ - η) t₁ :=
    intermediate_value_Icc (by linarith) hg_cont ⟨hy_mem.1.le, hy_mem.2.le⟩
  obtain ⟨t₀, ht₀, hgt₀⟩ := hmem_img
  have ht₀_Ioo : t₀ ∈ Ioo (t₁ - η) t₁ := by
    refine ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩
    · intro heq; rw [← heq] at hgt₀; linarith [hy_mem.1]
    · intro heq; rw [heq] at hgt₀; linarith [hy_mem.2]
  obtain ⟨x₀, hx₀, hx₀_eq, hx₀_min⟩ := exists_minOnIcc (by linarith) ht₀ hu_box_cont
  have ht₀_pos : 0 < t₀ := by linarith [ht₀_Ioo.1, hη_le_η₁, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1]
  have ht₀_lt_T : t₀ < T := lt_of_lt_of_le ht₀_Ioo.2 ht₁.2
  have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_lt_T.le⟩
  have hx₀_Ioo : x₀ ∈ Ioo (x₁ - ρ) (x₁ + ρ) := by
    refine ⟨lt_of_le_of_ne hx₀.1 ?_, lt_of_le_of_ne hx₀.2 ?_⟩
    · intro heq
      have hneg := hux_left t₀ ht₀
      rw [heq] at hneg
      have htend := (hsol x₀ t₀ ht₀_Ioc).2.1.tendsto_slope_zero_right
      obtain ⟨d, hd, hd_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (-uₓ x₀ t₀ / 2) (by linarith)
      set h := min (d / 2) ρ
      have hh_pos : 0 < h := lt_min (by linarith) hρ_pos
      have hh_dist : dist h 0 < d := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; linarith [min_le_left (d / 2) ρ]
      have hclose := hd_spec hh_pos hh_dist
      rw [Real.dist_eq, smul_eq_mul] at hclose
      have hslope_neg : h⁻¹ * (u (x₀ + h) t₀ - u x₀ t₀) < 0 := by linarith [(abs_lt.mp hclose).2]
      have hmem_h : x₀ + h ∈ Icc (x₁ - ρ) (x₁ + ρ) := by
        constructor <;> linarith [min_le_right (d / 2) ρ, heq]
      have hge : 0 ≤ u (x₀ + h) t₀ - u x₀ t₀ := by linarith [hx₀_min (x₀ + h) hmem_h]
      have hnonneg : 0 ≤ h⁻¹ * (u (x₀ + h) t₀ - u x₀ t₀) := mul_nonneg (inv_nonneg.mpr hh_pos.le) hge
      linarith
    · intro heq
      have hpos := hux_right t₀ ht₀
      rw [← heq] at hpos
      have htend := hasDerivAt_iff_tendsto_slope.mp (hsol x₀ t₀ ht₀_Ioc).2.1
      obtain ⟨d, hd, hd_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (uₓ x₀ t₀ / 2) (by linarith)
      set h := min (d / 2) ρ
      have hh_pos : 0 < h := lt_min (by linarith) hρ_pos
      have hh_dist : dist (x₀ - h) x₀ < d := by
        rw [Real.dist_eq, show x₀ - h - x₀ = -h by ring, abs_neg, abs_of_pos hh_pos]
        linarith [min_le_left (d / 2) ρ]
      have hclose := hd_spec (show x₀ - h ≠ x₀ by linarith) hh_dist
      rw [Real.dist_eq, slope_def_field, show x₀ - h - x₀ = -h by ring] at hclose
      have hslope_pos : 0 < (u (x₀ - h) t₀ - u x₀ t₀) / (-h) := by linarith [(abs_lt.mp hclose).1]
      have hmem_h : x₀ - h ∈ Icc (x₁ - ρ) (x₁ + ρ) := by
        constructor <;> linarith [min_le_right (d / 2) ρ, heq]
      have hge : 0 ≤ u (x₀ - h) t₀ - u x₀ t₀ := by linarith [hx₀_min (x₀ - h) hmem_h]
      have hnonpos : (u (x₀ - h) t₀ - u x₀ t₀) / (-h) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (by linarith)
      linarith
  have hux₀_zero : uₓ x₀ t₀ = 0 :=
    (deriv2_nonneg_of_isMinOn (fun z => (hsol z t₀ ht₀_Ioc).2.1) (hsol x₀ t₀ ht₀_Ioc).2.2.1
      (fun y hy => by rw [hx₀_eq]; exact hx₀_min y hy) hx₀_Ioo).1
  set δ : ℝ := min (x₀ - (x₁ - ρ)) ((x₁ + ρ) - x₀) / 2
  set R : ℝ := (t₀ - (t₁ - η)) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : 0 < min (x₀ - (x₁ - ρ)) ((x₁ + ρ) - x₀) := lt_min (by linarith [hx₀_Ioo.1]) (by linarith [hx₀_Ioo.2])
    linarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith [ht₀_Ioo.1]
  have hR_lt_t₀ : R < t₀ := by
    dsimp only [R]
    linarith [ht₀_Ioo.1, hη_le_η₁, min_le_right (min r₁ r₂ / 2) (t₁ / 2), ht₁.1]
  refine ⟨x₀, t₀, δ, R, c₁, k, hδ_pos, hR_pos, hR_lt_t₀, ht₀_lt_T, hc₁_pos, ?_, hux₀_zero, ?_⟩
  · dsimp only [g] at hgt₀
    rw [hx₀_eq, hgt₀]
  · intro x hx t ht
    refine hbox_uxx x ?_ t ?_
    · dsimp only [δ] at hx
      constructor
      · linarith [hx.1, hx₀_Ioo.1, min_le_left (x₀ - (x₁ - ρ)) (x₁ + ρ - x₀)]
      · linarith [hx.2, hx₀_Ioo.2, min_le_right (x₀ - (x₁ - ρ)) (x₁ + ρ - x₀)]
    · dsimp only [R] at ht
      constructor
      · linarith [ht.1, ht₀_Ioo.1, hη_le_η₁]
      · linarith [ht.2, ht₀_Ioo.2]

/-! ### Parabolic Taylor bounds near (x₀, t₀) -/

lemma hasDerivAt_const_add_comp {g : ℝ → ℝ} {g' x₀ y : ℝ}
    (hg : HasDerivAt g g' (x₀ + y)) :
    HasDerivAt (fun z => g (x₀ + z)) g' y :=
  (hg.comp y ((hasDerivAt_id y).const_add x₀)).congr_deriv (mul_one g')

lemma hasDerivAt_const_sub_comp {g : ℝ → ℝ} {g' x₀ y : ℝ}
    (hg : HasDerivAt g g' (x₀ - y)) :
    HasDerivAt (fun z => g (x₀ - z)) (-g') y :=
  (hg.comp y ((hasDerivAt_id y).const_sub x₀)).congr_deriv (by ring)

lemma parabolic_sym_diff {x₀ α ε r h : ℝ} {g g' g'' : ℝ → ℝ}
    (hh0 : 0 < h) (hhr : h ≤ r)
    (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hclose : ∀ y : ℝ, |y| ≤ r → |g'' (x₀ + y) - α| < ε) :
    |g (x₀ + h) - g (x₀ - h) - 2 * h * g' x₀| ≤ 2 * ε * h ^ 2 := by
  set F : ℝ → ℝ := fun y => g (x₀ + y) - g (x₀ - y) - 2 * y * g' x₀
  set F' : ℝ → ℝ := fun y => g' (x₀ + y) + g' (x₀ - y) - 2 * g' x₀
  have hF_deriv : ∀ y, HasDerivAt F (F' y) y := by
    intro y
    dsimp [F, F']
    have h1 : HasDerivAt (fun z => g (x₀ + z)) (g' (x₀ + y)) y :=
      hasDerivAt_const_add_comp (hg (x₀ + y))
    have h2 : HasDerivAt (fun z => g (x₀ - z)) (-g' (x₀ - y)) y :=
      hasDerivAt_const_sub_comp (hg (x₀ - y))
    have h3 : HasDerivAt (fun z => 2 * z * g' x₀) (2 * g' x₀) y :=
      (((hasDerivAt_id y).const_mul 2).mul_const (g' x₀)).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hcontF : ContinuousOn F (Icc 0 h) := fun y _ => (hF_deriv y).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslopeF⟩ := exists_hasDerivAt_eq_slope F F' hh0 hcontF (fun y _ => hF_deriv y)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, sub_zero] at hslopeF
  have hc_pos : 0 < c := hc.1
  have hc_le_r : c ≤ r := le_trans hc.2.le hhr
  have h1_mvt : |g' (x₀ + c) - g' x₀ - α * c| ≤ ε * c := by
    have hcont1 : ContinuousOn (fun y => g' (x₀ + y)) (Icc 0 c) :=
      fun y _ => (hasDerivAt_const_add_comp (hg' (x₀ + y))).continuousAt.continuousWithinAt
    obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope (fun y => g' (x₀ + y))
      (fun y => g'' (x₀ + y)) hc_pos hcont1 (fun y _ => hasDerivAt_const_add_comp (hg' (x₀ + y)))
    rw [add_zero, sub_zero] at hsd
    have hd_close := hclose d (by rw [abs_of_pos hd.1]; linarith [hd.2])
    have heq : g' (x₀ + c) - g' x₀ = c * g'' (x₀ + d) := by
      have := (div_eq_iff hc_pos.ne').mp hsd.symm; linarith
    rw [heq, show c * g'' (x₀ + d) - α * c = c * (g'' (x₀ + d) - α) by ring,
        abs_mul, abs_of_pos hc_pos, mul_comm ε c]
    exact mul_le_mul_of_nonneg_left hd_close.le hc_pos.le
  have h2_mvt : |g' (x₀ - c) - g' x₀ + α * c| ≤ ε * c := by
    have hcont2 : ContinuousOn (fun y => g' (x₀ + y)) (Icc (-c) 0) :=
      fun y _ => (hasDerivAt_const_add_comp (hg' (x₀ + y))).continuousAt.continuousWithinAt
    obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope (fun y => g' (x₀ + y))
      (fun y => g'' (x₀ + y)) (by linarith) hcont2 (fun y _ => hasDerivAt_const_add_comp (hg' (x₀ + y)))
    rw [add_zero, sub_neg_eq_add, zero_add] at hsd
    have hd_close := hclose d (by rw [abs_of_neg hd.2]; linarith [hd.1])
    have heq : g' x₀ - g' (x₀ - c) = c * g'' (x₀ + d) := by
      rw [show x₀ + -c = x₀ - c by ring] at hsd
      have := (div_eq_iff hc_pos.ne').mp hsd.symm; linarith
    have hrew : g' (x₀ - c) - g' x₀ + α * c = -c * (g'' (x₀ + d) - α) := by linarith
    rw [hrew, abs_mul, abs_neg, abs_of_pos hc_pos, mul_comm ε c]
    exact mul_le_mul_of_nonneg_left hd_close.le hc_pos.le
  have hF'c : |F' c| ≤ 2 * ε * c := by
    have hrew : F' c = (g' (x₀ + c) - g' x₀ - α * c) + (g' (x₀ - c) - g' x₀ + α * c) := by
      dsimp [F']; ring
    rw [hrew]
    linarith [abs_add_le (g' (x₀ + c) - g' x₀ - α * c) (g' (x₀ - c) - g' x₀ + α * c)]
  have hFh : F h = h * F' c := by
    have := (div_eq_iff hh0.ne').mp hslopeF.symm; linarith
  have hε_nn : 0 ≤ ε := by
    have := hclose 0 (by rw [abs_zero]; linarith)
    linarith [abs_nonneg (g'' (x₀ + 0) - α)]
  rw [show g (x₀ + h) - g (x₀ - h) - 2 * h * g' x₀ = F h from rfl, hFh, abs_mul, abs_of_pos hh0]
  calc h * |F' c| ≤ h * (2 * ε * c) := mul_le_mul_of_nonneg_left hF'c hh0.le
    _ ≤ h * (2 * ε * h) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.2.le (by linarith)) hh0.le
    _ = 2 * ε * h ^ 2 := by ring

lemma parabolic_taylor_y_bound {x₀ α ε r y : ℝ} {g g' g'' : ℝ → ℝ}
    (hy : |y| ≤ r)
    (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hclose : ∀ z : ℝ, |z| ≤ r → |g'' (x₀ + z) - α| < ε) :
    |g (x₀ + y) - g x₀ - y * g' x₀ - α / 2 * y ^ 2| ≤ ε * y ^ 2 := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · set G : ℝ → ℝ := fun z => g (x₀ + z) - g x₀ - z * g' x₀ - α / 2 * z ^ 2
    set G' : ℝ → ℝ := fun z => g' (x₀ + z) - g' x₀ - α * z
    have hG_deriv : ∀ z, HasDerivAt G (G' z) z := by
      intro z
      dsimp [G, G']
      have h1 : HasDerivAt (fun w => g (x₀ + w)) (g' (x₀ + z)) z :=
        hasDerivAt_const_add_comp (hg (x₀ + z))
      have h2 : HasDerivAt (fun w => w * g' x₀) (g' x₀) z :=
        ((hasDerivAt_id z).mul_const (g' x₀)).congr_deriv (one_mul _)
      have h3 : HasDerivAt (fun w => α / 2 * w ^ 2) (α * z) z :=
        ((hasDerivAt_pow 2 z).const_mul (α / 2)).congr_deriv (by ring)
      exact ((h1.sub_const _).sub h2).sub h3
    have hG'_bound : ∀ z : ℝ, |z| ≤ |y| → |G' z| ≤ ε * |z| := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [G']
      · have hz_le_r : |z| ≤ r := le_trans hz hy
        rcases lt_or_gt_of_ne hz0 with hzneg | hzpos
        · have hcont : ContinuousOn (fun w => g' (x₀ + w)) (Icc z 0) :=
            fun w _ => (hasDerivAt_const_add_comp (hg' (x₀ + w))).continuousAt.continuousWithinAt
          obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope (fun w => g' (x₀ + w))
            (fun w => g'' (x₀ + w)) hzneg hcont (fun w _ => hasDerivAt_const_add_comp (hg' (x₀ + w)))
          rw [add_zero, zero_sub] at hsd
          have hd_close := hclose d (by rw [abs_of_neg hd.2]; linarith [hd.1, abs_of_neg hzneg])
          have heq : g' (x₀ + z) - g' x₀ = z * g'' (x₀ + d) := by
            have hne : -z ≠ 0 := by linarith
            have := (div_eq_iff hne).mp hsd.symm; linarith
          dsimp [G']
          rw [heq, show z * g'' (x₀ + d) - α * z = z * (g'' (x₀ + d) - α) by ring, abs_mul, mul_comm ε |z|]
          exact mul_le_mul_of_nonneg_left hd_close.le (abs_nonneg z)
        · have hcont : ContinuousOn (fun w => g' (x₀ + w)) (Icc 0 z) :=
            fun w _ => (hasDerivAt_const_add_comp (hg' (x₀ + w))).continuousAt.continuousWithinAt
          obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope (fun w => g' (x₀ + w))
            (fun w => g'' (x₀ + w)) hzpos hcont (fun w _ => hasDerivAt_const_add_comp (hg' (x₀ + w)))
          rw [add_zero, sub_zero] at hsd
          have hd_close := hclose d (by rw [abs_of_pos hd.1]; linarith [hd.2, abs_of_pos hzpos])
          have heq : g' (x₀ + z) - g' x₀ = z * g'' (x₀ + d) := by
            have := (div_eq_iff hzpos.ne').mp hsd.symm; linarith
          dsimp [G']
          rw [heq, show z * g'' (x₀ + d) - α * z = z * (g'' (x₀ + d) - α) by ring, abs_mul, mul_comm ε |z|]
          exact mul_le_mul_of_nonneg_left hd_close.le (abs_nonneg z)
    have hG0 : G 0 = 0 := by simp [G]
    have hε_nn : 0 ≤ ε := by
      have := hclose 0 (by rw [abs_zero]; exact le_trans (abs_nonneg y) hy)
      linarith [abs_nonneg (g'' (x₀ + 0) - α)]
    rcases lt_or_gt_of_ne hy0 with hyneg | hypos
    · have hcont : ContinuousOn G (Icc y 0) := fun z _ => (hG_deriv z).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope G G' hyneg hcont (fun z _ => hG_deriv z)
      rw [hG0, zero_sub, zero_sub] at hsc
      have hGy : G y = y * G' c := by
        have hne : -y ≠ 0 := by linarith
        have := (div_eq_iff hne).mp hsc.symm; linarith
      have hc_le : |c| ≤ |y| := by rw [abs_of_neg hc.2, abs_of_neg hyneg]; linarith [hc.1]
      have hGc := hG'_bound c hc_le
      change |G y| ≤ ε * y ^ 2
      rw [hGy, abs_mul]
      have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
      calc |y| * |G' c| ≤ |y| * (ε * |c|) := mul_le_mul_of_nonneg_left hGc (abs_nonneg y)
        _ ≤ |y| * (ε * |y|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_le hε_nn) (abs_nonneg y)
        _ = ε * (|y| * |y|) := by ring
        _ = ε * y ^ 2 := by rw [hsq]
    · have hcont : ContinuousOn G (Icc 0 y) := fun z _ => (hG_deriv z).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope G G' hypos hcont (fun z _ => hG_deriv z)
      rw [hG0, sub_zero, sub_zero] at hsc
      have hGy : G y = y * G' c := by
        have := (div_eq_iff hypos.ne').mp hsc.symm; linarith
      have hc_le : |c| ≤ |y| := by rw [abs_of_pos hc.1, abs_of_pos hypos]; linarith [hc.2]
      have hGc := hG'_bound c hc_le
      change |G y| ≤ ε * y ^ 2
      rw [hGy, abs_mul]
      have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
      calc |y| * |G' c| ≤ |y| * (ε * |c|) := mul_le_mul_of_nonneg_left hGc (abs_nonneg y)
        _ ≤ |y| * (ε * |y|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_le hε_nn) (abs_nonneg y)
        _ = ε * (|y| * |y|) := by ring
        _ = ε * y ^ 2 := by rw [hsq]

lemma parabolic_ux_tau_bound {T x₀ t₀ r α β ε τ : ℝ} {u uₜ uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hτ_pos : 0 < τ) (hτ_le_r : τ ≤ r) (hr_lt_t₀ : r < t₀) (ht₀T : t₀ < T)
    (hsqrt_le_r : Real.sqrt τ ≤ r) (hux_val : uₓ x₀ t₀ = 0)
    (huxx_close : ∀ y σ : ℝ, |y| ≤ r → 0 ≤ σ → σ ≤ r → |uₓₓ (x₀ + y) (t₀ - σ) - α| < ε)
    (hut_close : ∀ y σ : ℝ, |y| ≤ r → 0 ≤ σ → σ ≤ r → |uₜ (x₀ + y) (t₀ - σ) - β| < ε)
    (hsol : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = fCounter (u x t)) :
    |uₓ x₀ (t₀ - τ)| ≤ 3 * ε * Real.sqrt τ := by
  have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨by linarith, ht₀T.le⟩
  have hts_Ioc : t₀ - τ ∈ Ioc 0 T := ⟨by linarith, by linarith⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hτ_pos hτ_le_r
  set h := Real.sqrt τ
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hτ_pos
  have hh_sq : h ^ 2 = τ := Real.sq_sqrt hτ_pos.le
  have h1 : |u (x₀ + h) (t₀ - τ) - u (x₀ - h) (t₀ - τ) - 2 * h * uₓ x₀ (t₀ - τ)| ≤ 2 * ε * h ^ 2 :=
    parabolic_sym_diff hh_pos hsqrt_le_r (fun z => (hsol z (t₀ - τ) hts_Ioc).2.1)
      (fun z => (hsol z (t₀ - τ) hts_Ioc).2.2.1) (fun y hy => huxx_close y τ hy hτ_pos.le hτ_le_r)
  have h2 : |u (x₀ + h) t₀ - u (x₀ - h) t₀| ≤ 2 * ε * h ^ 2 := by
    have := parabolic_sym_diff hh_pos hsqrt_le_r (fun z => (hsol z t₀ ht₀_Ioc).2.1)
      (fun z => (hsol z t₀ ht₀_Ioc).2.2.1)
      (fun y hy => by simpa [sub_zero] using huxx_close y 0 hy le_rfl hr_pos.le)
    rwa [hux_val, mul_zero, sub_zero] at this
  have ht_mvt : ∀ y : ℝ, |y| ≤ r → |u (x₀ + y) t₀ - u (x₀ + y) (t₀ - τ) - β * τ| ≤ ε * τ := by
    intro y hy
    have hcont_t : ContinuousOn (u (x₀ + y)) (Icc (t₀ - τ) t₀) :=
      fun s hs => ((hsol (x₀ + y) s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hss⟩ := exists_hasDerivAt_eq_slope (u (x₀ + y)) (uₜ (x₀ + y))
      (by linarith) hcont_t (fun s hs =>
        (hsol (x₀ + y) s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.hasDerivAt
          (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])))
    rw [show t₀ - (t₀ - τ) = τ by ring] at hss
    have hs_eq : t₀ - (t₀ - s) = s := by ring
    have hs_close := hut_close y (t₀ - s) hy (by linarith [hs.2]) (by linarith [hs.1])
    rw [hs_eq] at hs_close
    have heq : u (x₀ + y) t₀ - u (x₀ + y) (t₀ - τ) = τ * uₜ (x₀ + y) s := by
      have := (div_eq_iff hτ_pos.ne').mp hss.symm; linarith
    rw [heq, show τ * uₜ (x₀ + y) s - β * τ = τ * (uₜ (x₀ + y) s - β) by ring,
        abs_mul, abs_of_pos hτ_pos, mul_comm ε τ]
    exact mul_le_mul_of_nonneg_left hs_close.le hτ_pos.le
  have h3p := ht_mvt h (by rw [abs_of_pos hh_pos]; exact hsqrt_le_r)
  have h3m := ht_mvt (-h) (by rw [abs_neg, abs_of_pos hh_pos]; exact hsqrt_le_r)
  rw [show x₀ + -h = x₀ - h by ring] at h3m
  have hcomb : 2 * h * |uₓ x₀ (t₀ - τ)| ≤ 6 * ε * τ := by
    have hrew : 2 * h * uₓ x₀ (t₀ - τ) =
        -(u (x₀ + h) (t₀ - τ) - u (x₀ - h) (t₀ - τ) - 2 * h * uₓ x₀ (t₀ - τ)) +
        (u (x₀ + h) t₀ - u (x₀ - h) t₀) -
        (u (x₀ + h) t₀ - u (x₀ + h) (t₀ - τ) - β * τ) +
        (u (x₀ - h) t₀ - u (x₀ - h) (t₀ - τ) - β * τ) := by ring
    have hle : |2 * h * uₓ x₀ (t₀ - τ)| ≤ 6 * ε * τ := by
      calc |2 * h * uₓ x₀ (t₀ - τ)|
          ≤ |u (x₀ + h) (t₀ - τ) - u (x₀ - h) (t₀ - τ) - 2 * h * uₓ x₀ (t₀ - τ)| +
            |u (x₀ + h) t₀ - u (x₀ - h) t₀| +
            |u (x₀ + h) t₀ - u (x₀ + h) (t₀ - τ) - β * τ| +
            |u (x₀ - h) t₀ - u (x₀ - h) (t₀ - τ) - β * τ| := by
              conv_lhs => rw [hrew]
              have ha1 := abs_add_le
                (-(u (x₀ + h) (t₀ - τ) - u (x₀ - h) (t₀ - τ) - 2 * h * uₓ x₀ (t₀ - τ)) +
                  (u (x₀ + h) t₀ - u (x₀ - h) t₀) -
                  (u (x₀ + h) t₀ - u (x₀ + h) (t₀ - τ) - β * τ))
                (u (x₀ - h) t₀ - u (x₀ - h) (t₀ - τ) - β * τ)
              have ha2 := abs_sub
                (-(u (x₀ + h) (t₀ - τ) - u (x₀ - h) (t₀ - τ) - 2 * h * uₓ x₀ (t₀ - τ)) +
                  (u (x₀ + h) t₀ - u (x₀ - h) t₀))
                (u (x₀ + h) t₀ - u (x₀ + h) (t₀ - τ) - β * τ)
              have ha3 := abs_add_le
                (-(u (x₀ + h) (t₀ - τ) - u (x₀ - h) (t₀ - τ) - 2 * h * uₓ x₀ (t₀ - τ)))
                (u (x₀ + h) t₀ - u (x₀ - h) t₀)
              rw [abs_neg] at ha3
              linarith
        _ ≤ 2 * ε * h ^ 2 + 2 * ε * h ^ 2 + ε * τ + ε * τ := by linarith
        _ = 6 * ε * τ := by rw [hh_sq]; ring
    rw [abs_mul, abs_of_pos (by linarith)] at hle
    exact hle
  have hcomb' : (2 * h) * |uₓ x₀ (t₀ - τ)| ≤ (2 * h) * (3 * ε * h) := by
    have : (2 * h) * (3 * ε * h) = 6 * ε * h ^ 2 := by ring
    rw [this, hh_sq]
    exact hcomb
  exact le_of_mul_le_mul_left hcomb' (by linarith)

lemma parabolic_taylor_at_tau {T x₀ t₀ δ R r c₁ α β ε L τ : ℝ} {k : ℕ} {u uₜ uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hr_le_δ : r ≤ δ) (hr_le_R : r ≤ R) (hRt₀ : R < t₀) (ht₀T : t₀ < T)
    (hc₁ : 0 < c₁) (hα_ge : c₁ ≤ α) (hβα : β - α ≥ 1) (hL_gt2 : 2 < L)
    (hL_sq : α / 2 * L ^ 2 ≥ β + 1) (hε_pos : 0 < ε) (hε_c1 : ε ≤ c₁ / 10)
    (hε_α : ε ≤ α / 20) (hε_L : ε ≤ 1 / (2 * (4 * L ^ 2 + 6 * L + 10)))
    (hτ_pos : 0 < τ) (hτ_le_r : τ ≤ r) (h2L_le_r : 2 * L * Real.sqrt τ ≤ r)
    (hu_val : u x₀ t₀ = qSeq k) (hux_val : uₓ x₀ t₀ = 0)
    (huxx_box : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc (t₀ - R) t₀, c₁ ≤ uₓₓ x t)
    (huxx_close : ∀ y σ : ℝ, |y| ≤ r → 0 ≤ σ → σ ≤ r → |uₓₓ (x₀ + y) (t₀ - σ) - α| < ε)
    (hut_close : ∀ y σ : ℝ, |y| ≤ r → 0 ≤ σ → σ ≤ r → |uₜ (x₀ + y) (t₀ - σ) - β| < ε)
    (hsol : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = fCounter (u x t)) :
    u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) < qSeq k ∧
    (∀ y ∈ Icc 0 (Real.sqrt (2 * τ)), u (x₀ + y) (t₀ - τ) ≤ u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ)) ∧
    (∀ y ∈ Icc (Real.sqrt (2 * τ)) δ, u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) ≤ u (x₀ + y) (t₀ - τ)) ∧
    (∀ y ∈ Icc (-Real.sqrt (2 * τ)) 0, u (x₀ + y) (t₀ - τ) ≤ u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ)) ∧
    (∀ y ∈ Icc (-δ) (-Real.sqrt (2 * τ)), u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ) ≤ u (x₀ + y) (t₀ - τ)) ∧
    (∀ y ∈ Icc (L * Real.sqrt τ) (2 * L * Real.sqrt τ), τ / 2 ≤ u (x₀ + y) (t₀ - τ) - qSeq k) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hτ_pos hτ_le_r
  have hτ_le_R : τ ≤ R := le_trans hτ_le_r hr_le_R
  have hα_pos : 0 < α := lt_of_lt_of_le hc₁ hα_ge
  have hsqrt_le_r : Real.sqrt τ ≤ r := by
    nlinarith only [hL_gt2, h2L_le_r, Real.sqrt_nonneg τ]
  have hsqrt2_le_2 : Real.sqrt (2 * τ) ≤ 2 * Real.sqrt τ := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg τ)
  have hsqrt2_le_r : Real.sqrt (2 * τ) ≤ r := by
    nlinarith only [hsqrt2_le_2, h2L_le_r, hL_gt2, Real.sqrt_nonneg τ]
  have hts_Ioc : t₀ - τ ∈ Ioc 0 T := ⟨by linarith, by linarith⟩
  have hux_tau : |uₓ x₀ (t₀ - τ)| ≤ 3 * ε * Real.sqrt τ :=
    parabolic_ux_tau_bound hτ_pos hτ_le_r (lt_of_le_of_lt hr_le_R hRt₀) ht₀T
      hsqrt_le_r hux_val huxx_close hut_close hsol
  have htaylor_y : ∀ y : ℝ, |y| ≤ r →
      |u (x₀ + y) (t₀ - τ) - u x₀ (t₀ - τ) - y * uₓ x₀ (t₀ - τ) - α / 2 * y ^ 2| ≤ ε * y ^ 2 :=
    fun y hy => parabolic_taylor_y_bound hy (fun z => (hsol z (t₀ - τ) hts_Ioc).2.1)
      (fun z => (hsol z (t₀ - τ) hts_Ioc).2.2.1) (fun z hz => huxx_close z τ hz hτ_pos.le hτ_le_r)
  have htaylor_t : |u x₀ (t₀ - τ) - qSeq k + β * τ| ≤ ε * τ := by
    have hcont_t : ContinuousOn (u x₀) (Icc (t₀ - τ) t₀) :=
      fun s hs => ((hsol x₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hss⟩ := exists_hasDerivAt_eq_slope (u x₀) (uₜ x₀)
      (by linarith) hcont_t (fun s hs =>
        (hsol x₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.hasDerivAt
          (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])))
    rw [show t₀ - (t₀ - τ) = τ by ring, hu_val] at hss
    have hs_close := hut_close 0 (t₀ - s) (by simp [hr_pos.le]) (by linarith [hs.2]) (by linarith [hs.1])
    rw [add_zero, show t₀ - (t₀ - s) = s by ring] at hs_close
    have heq : u x₀ (t₀ - τ) - qSeq k = -(τ * uₜ x₀ s) := by
      have := (div_eq_iff hτ_pos.ne').mp hss.symm; linarith
    rw [heq, show -(τ * uₜ x₀ s) + β * τ = -(τ * (uₜ x₀ s - β)) by ring, abs_neg, abs_mul, abs_of_pos hτ_pos, mul_comm ε τ]
    exact mul_le_mul_of_nonneg_left hs_close.le hτ_pos.le
  have hfull_taylor : ∀ y : ℝ, |y| ≤ r →
      |u (x₀ + y) (t₀ - τ) - qSeq k - (α / 2 * y ^ 2 - β * τ)| ≤
        ε * y ^ 2 + 3 * ε * |y| * Real.sqrt τ + ε * τ := by
    intro y hy
    have h1 := htaylor_y y hy
    have h2 : |y * uₓ x₀ (t₀ - τ)| ≤ 3 * ε * |y| * Real.sqrt τ := by
      rw [abs_mul]
      calc |y| * |uₓ x₀ (t₀ - τ)| ≤ |y| * (3 * ε * Real.sqrt τ) := mul_le_mul_of_nonneg_left hux_tau (abs_nonneg y)
        _ = 3 * ε * |y| * Real.sqrt τ := by ring
    have hrew : u (x₀ + y) (t₀ - τ) - qSeq k - (α / 2 * y ^ 2 - β * τ) =
        (u (x₀ + y) (t₀ - τ) - u x₀ (t₀ - τ) - y * uₓ x₀ (t₀ - τ) - α / 2 * y ^ 2) +
        (y * uₓ x₀ (t₀ - τ)) + (u x₀ (t₀ - τ) - qSeq k + β * τ) := by ring
    rw [hrew]
    have htri1 := abs_add_le
      ((u (x₀ + y) (t₀ - τ) - u x₀ (t₀ - τ) - y * uₓ x₀ (t₀ - τ) - α / 2 * y ^ 2) + y * uₓ x₀ (t₀ - τ))
      (u x₀ (t₀ - τ) - qSeq k + β * τ)
    have htri2 := abs_add_le
      (u (x₀ + y) (t₀ - τ) - u x₀ (t₀ - τ) - y * uₓ x₀ (t₀ - τ) - α / 2 * y ^ 2)
      (y * uₓ x₀ (t₀ - τ))
    linarith
  have hux_mono : MonotoneOn (fun y => uₓ (x₀ + y) (t₀ - τ)) (Icc (-δ) δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-δ) δ)
    · exact fun y _ => (hasDerivAt_const_add_comp (hsol (x₀ + y) (t₀ - τ) hts_Ioc).2.2.1).continuousAt.continuousWithinAt
    · exact fun y _ => (hasDerivAt_const_add_comp (hsol (x₀ + y) (t₀ - τ) hts_Ioc).2.2.1).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy_Icc : y ∈ Icc (-δ) δ := interior_subset hy
      have hder : HasDerivAt (fun w => uₓ (x₀ + w) (t₀ - τ)) (uₓₓ (x₀ + y) (t₀ - τ)) y :=
        hasDerivAt_const_add_comp (hsol (x₀ + y) (t₀ - τ) hts_Ioc).2.2.1
      rw [hder.deriv]
      have := huxx_box (x₀ + y) ⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩ (t₀ - τ) ⟨by linarith, by linarith⟩
      linarith
  have hsqrt2_sq : (Real.sqrt (2 * τ)) ^ 2 = 2 * τ := Real.sq_sqrt (by linarith)
  have hsqrt2_pos : 0 < Real.sqrt (2 * τ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt2_le_δ : Real.sqrt (2 * τ) ≤ δ := le_trans hsqrt2_le_r hr_le_δ
  have hsqrt2_ge_1 : Real.sqrt τ ≤ Real.sqrt (2 * τ) := Real.sqrt_le_sqrt (by linarith)
  have hux_pos_rt2 : 0 < uₓ (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) := by
    have hcont : ContinuousOn (fun y => uₓ (x₀ + y) (t₀ - τ)) (Icc 0 (Real.sqrt (2 * τ))) :=
      fun y _ => (hasDerivAt_const_add_comp (hsol (x₀ + y) (t₀ - τ) hts_Ioc).2.2.1).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun y => uₓ (x₀ + y) (t₀ - τ))
      (fun y => uₓₓ (x₀ + y) (t₀ - τ)) hsqrt2_pos hcont
      (fun y _ => hasDerivAt_const_add_comp (hsol (x₀ + y) (t₀ - τ) hts_Ioc).2.2.1)
    rw [add_zero, sub_zero] at hsc
    have hc_ge : c₁ ≤ uₓₓ (x₀ + c) (t₀ - τ) :=
      huxx_box (x₀ + c) ⟨by linarith [hc.1], by linarith [hc.2]⟩ (t₀ - τ) ⟨by linarith, by linarith⟩
    have heq : uₓ (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) - uₓ x₀ (t₀ - τ) =
        Real.sqrt (2 * τ) * uₓₓ (x₀ + c) (t₀ - τ) := by
      have := (div_eq_iff hsqrt2_pos.ne').mp hsc.symm; linarith
    have hlow : -(3 * ε * Real.sqrt τ) ≤ uₓ x₀ (t₀ - τ) := (abs_le.mp hux_tau).1
    nlinarith only [hsqrt2_pos, hsqrt2_ge_1, hc_ge, heq, hlow, hc₁, hε_c1, Real.sqrt_pos.mpr hτ_pos]
  have hux_neg_rt2 : uₓ (x₀ - Real.sqrt (2 * τ)) (t₀ - τ) < 0 := by
    have hcont : ContinuousOn (fun y => uₓ (x₀ + y) (t₀ - τ)) (Icc (-Real.sqrt (2 * τ)) 0) :=
      fun y _ => (hasDerivAt_const_add_comp (hsol (x₀ + y) (t₀ - τ) hts_Ioc).2.2.1).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun y => uₓ (x₀ + y) (t₀ - τ))
      (fun y => uₓₓ (x₀ + y) (t₀ - τ)) (by linarith) hcont
      (fun y _ => hasDerivAt_const_add_comp (hsol (x₀ + y) (t₀ - τ) hts_Ioc).2.2.1)
    rw [add_zero, sub_neg_eq_add, zero_add, show x₀ + -Real.sqrt (2 * τ) = x₀ - Real.sqrt (2 * τ) by ring] at hsc
    have hc_ge : c₁ ≤ uₓₓ (x₀ + c) (t₀ - τ) :=
      huxx_box (x₀ + c) ⟨by linarith [hc.1], by linarith [hc.2]⟩ (t₀ - τ) ⟨by linarith, by linarith⟩
    have heq : uₓ x₀ (t₀ - τ) - uₓ (x₀ - Real.sqrt (2 * τ)) (t₀ - τ) =
        Real.sqrt (2 * τ) * uₓₓ (x₀ + c) (t₀ - τ) := by
      have := (div_eq_iff hsqrt2_pos.ne').mp hsc.symm; linarith
    have hup : uₓ x₀ (t₀ - τ) ≤ 3 * ε * Real.sqrt τ := (abs_le.mp hux_tau).2
    nlinarith only [hsqrt2_pos, hsqrt2_ge_1, hc_ge, heq, hup, hc₁, hε_c1, Real.sqrt_pos.mpr hτ_pos]
  have hαε : 8 * ε * τ ≤ α * τ := by nlinarith only [hε_α, hτ_pos, hα_pos]
  have hu0_le_Mp : u x₀ (t₀ - τ) ≤ u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) := by
    have h1 := htaylor_y (Real.sqrt (2 * τ)) (by rw [abs_of_pos hsqrt2_pos]; exact hsqrt2_le_r)
    have h2 := (abs_le.mp h1).1
    rw [hsqrt2_sq] at h2
    have h3 : -(3 * ε * Real.sqrt τ) ≤ uₓ x₀ (t₀ - τ) := (abs_le.mp hux_tau).1
    have h4 : -(6 * ε * τ) ≤ Real.sqrt (2 * τ) * uₓ x₀ (t₀ - τ) := by
      have hneg : -(3 * ε * Real.sqrt τ) ≤ 0 := by
        have : 0 ≤ 3 * ε * Real.sqrt τ := by positivity
        linarith
      calc -(6 * ε * τ) = -(6 * ε * (Real.sqrt τ) ^ 2) := by rw [Real.sq_sqrt hτ_pos.le]
        _ = (2 * Real.sqrt τ) * (-(3 * ε * Real.sqrt τ)) := by ring
        _ ≤ Real.sqrt (2 * τ) * (-(3 * ε * Real.sqrt τ)) :=
            mul_le_mul_of_nonpos_right hsqrt2_le_2 hneg
        _ ≤ Real.sqrt (2 * τ) * uₓ x₀ (t₀ - τ) :=
            mul_le_mul_of_nonneg_left h3 hsqrt2_pos.le
    linarith
  have hu0_le_Mm : u x₀ (t₀ - τ) ≤ u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ) := by
    have h1 := htaylor_y (-Real.sqrt (2 * τ)) (by rw [abs_neg, abs_of_pos hsqrt2_pos]; exact hsqrt2_le_r)
    have h2 := (abs_le.mp h1).1
    rw [show x₀ + -Real.sqrt (2 * τ) = x₀ - Real.sqrt (2 * τ) by ring, neg_sq, hsqrt2_sq] at h2
    have h3 : uₓ x₀ (t₀ - τ) ≤ 3 * ε * Real.sqrt τ := (abs_le.mp hux_tau).2
    have h4 : -(6 * ε * τ) ≤ -Real.sqrt (2 * τ) * uₓ x₀ (t₀ - τ) := by
      have hneg : -(3 * ε * Real.sqrt τ) ≤ 0 := by
        have : 0 ≤ 3 * ε * Real.sqrt τ := by positivity
        linarith
      have h3' : -(3 * ε * Real.sqrt τ) ≤ -uₓ x₀ (t₀ - τ) := by linarith
      calc -(6 * ε * τ) = -(6 * ε * (Real.sqrt τ) ^ 2) := by rw [Real.sq_sqrt hτ_pos.le]
        _ = (2 * Real.sqrt τ) * (-(3 * ε * Real.sqrt τ)) := by ring
        _ ≤ Real.sqrt (2 * τ) * (-(3 * ε * Real.sqrt τ)) :=
            mul_le_mul_of_nonpos_right hsqrt2_le_2 hneg
        _ ≤ Real.sqrt (2 * τ) * (-uₓ x₀ (t₀ - τ)) :=
            mul_le_mul_of_nonneg_left h3' hsqrt2_pos.le
        _ = -Real.sqrt (2 * τ) * uₓ x₀ (t₀ - τ) := by ring
    linarith
  have hu_le_of_ux_nonneg : ∀ a b : ℝ, a ≤ b → (∀ z ∈ Icc a b, 0 ≤ uₓ (x₀ + z) (t₀ - τ)) →
      u (x₀ + a) (t₀ - τ) ≤ u (x₀ + b) (t₀ - τ) := by
    intro a b hab hnonneg
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn (fun z => u (x₀ + z) (t₀ - τ)) (Icc a b) :=
        fun z _ => (hasDerivAt_const_add_comp (hsol (x₀ + z) (t₀ - τ) hts_Ioc).2.1).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun z => u (x₀ + z) (t₀ - τ))
        (fun z => uₓ (x₀ + z) (t₀ - τ)) hlt hcont
        (fun z _ => hasDerivAt_const_add_comp (hsol (x₀ + z) (t₀ - τ) hts_Ioc).2.1)
      have hc_nn := hnonneg c ⟨hc.1.le, hc.2.le⟩
      have hge : 0 ≤ (u (x₀ + b) (t₀ - τ) - u (x₀ + a) (t₀ - τ)) / (b - a) := by linarith
      rcases div_nonneg_iff.mp hge with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hu_le_of_ux_nonpos : ∀ a b : ℝ, a ≤ b → (∀ z ∈ Icc a b, uₓ (x₀ + z) (t₀ - τ) ≤ 0) →
      u (x₀ + b) (t₀ - τ) ≤ u (x₀ + a) (t₀ - τ) := by
    intro a b hab hnonpos
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn (fun z => u (x₀ + z) (t₀ - τ)) (Icc a b) :=
        fun z _ => (hasDerivAt_const_add_comp (hsol (x₀ + z) (t₀ - τ) hts_Ioc).2.1).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun z => u (x₀ + z) (t₀ - τ))
        (fun z => uₓ (x₀ + z) (t₀ - τ)) hlt hcont
        (fun z _ => hasDerivAt_const_add_comp (hsol (x₀ + z) (t₀ - τ) hts_Ioc).2.1)
      have hc_np := hnonpos c ⟨hc.1.le, hc.2.le⟩
      have hle : (u (x₀ + b) (t₀ - τ) - u (x₀ + a) (t₀ - τ)) / (b - a) ≤ 0 := by linarith
      have := mul_nonpos_of_nonpos_of_nonneg hle (show 0 ≤ b - a by linarith)
      rw [div_mul_cancel₀ _ (by linarith)] at this
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hft := hfull_taylor (Real.sqrt (2 * τ)) (by rw [abs_of_pos hsqrt2_pos]; exact hsqrt2_le_r)
    have hup := (abs_le.mp hft).2
    rw [abs_of_pos hsqrt2_pos, hsqrt2_sq] at hup
    have hε_small : 9 * ε < 1 := by
      have hL_den : 2 * (4 * L ^ 2 + 6 * L + 10) > 10 := by nlinarith only [hL_gt2]
      have : ε ≤ 1 / 10 := le_trans hε_L (one_div_le_one_div_of_le (by norm_num) hL_den.le)
      linarith
    have hmul : 3 * ε * Real.sqrt (2 * τ) * Real.sqrt τ ≤ 6 * ε * τ := by
      calc 3 * ε * Real.sqrt (2 * τ) * Real.sqrt τ
          = (3 * ε * Real.sqrt τ) * Real.sqrt (2 * τ) := by ring
        _ ≤ (3 * ε * Real.sqrt τ) * (2 * Real.sqrt τ) :=
            mul_le_mul_of_nonneg_left hsqrt2_le_2 (by positivity)
        _ = 6 * ε * (Real.sqrt τ) ^ 2 := by ring
        _ = 6 * ε * τ := by rw [Real.sq_sqrt hτ_pos.le]
    nlinarith only [hup, hmul, hε_small, hβα, hτ_pos]
  · intro y hy
    by_cases hsign : 0 ≤ uₓ (x₀ + y) (t₀ - τ)
    · exact hu_le_of_ux_nonneg y (Real.sqrt (2 * τ)) hy.2 fun z hz =>
        le_trans hsign (hux_mono ⟨by linarith [hy.1], le_trans hy.2 hsqrt2_le_δ⟩
          ⟨by linarith [hz.1, hy.1], le_trans hz.2 hsqrt2_le_δ⟩ hz.1)
    · push Not at hsign
      have h1 : u (x₀ + y) (t₀ - τ) ≤ u (x₀ + 0) (t₀ - τ) :=
        hu_le_of_ux_nonpos 0 y hy.1 fun z hz =>
          le_trans (hux_mono ⟨by linarith [hz.1], le_trans (le_trans hz.2 hy.2) hsqrt2_le_δ⟩
            ⟨by linarith [hy.1], le_trans hy.2 hsqrt2_le_δ⟩ hz.2) hsign.le
      rw [add_zero] at h1
      exact le_trans h1 hu0_le_Mp
  · intro y hy
    exact hu_le_of_ux_nonneg (Real.sqrt (2 * τ)) y hy.1 fun z hz =>
      le_trans hux_pos_rt2.le (hux_mono ⟨by linarith, hsqrt2_le_δ⟩
        ⟨by linarith [hz.1], le_trans hz.2 hy.2⟩ hz.1)
  · intro y hy
    by_cases hsign : uₓ (x₀ + y) (t₀ - τ) ≤ 0
    · have := hu_le_of_ux_nonpos (-Real.sqrt (2 * τ)) y hy.1 fun z hz =>
        le_trans (hux_mono ⟨by linarith [hz.1], by linarith [hz.2, hy.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ hz.2) hsign
      rwa [show x₀ + -Real.sqrt (2 * τ) = x₀ - Real.sqrt (2 * τ) by ring] at this
    · push Not at hsign
      have h1 : u (x₀ + y) (t₀ - τ) ≤ u (x₀ + 0) (t₀ - τ) :=
        hu_le_of_ux_nonneg y 0 hy.2 fun z hz =>
          le_trans hsign.le (hux_mono ⟨by linarith [hy.1], by linarith [hy.2]⟩
            ⟨by linarith [hz.1, hy.1], by linarith [hz.2]⟩ hz.1)
      rw [add_zero] at h1
      exact le_trans h1 hu0_le_Mm
  · intro y hy
    have := hu_le_of_ux_nonpos y (-Real.sqrt (2 * τ)) hy.2 fun z hz =>
      le_trans (hux_mono ⟨le_trans hy.1 hz.1, by linarith [hz.2]⟩
        ⟨by linarith, by linarith⟩ hz.2) hux_neg_rt2.le
    rwa [show x₀ + -Real.sqrt (2 * τ) = x₀ - Real.sqrt (2 * τ) by ring] at this
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
    have hy_le_r : |y| ≤ r := by rw [abs_of_pos hy_pos]; exact le_trans hy.2 h2L_le_r
    have hft := hfull_taylor y hy_le_r
    have hlow := (abs_le.mp hft).1
    rw [abs_of_pos hy_pos] at hlow
    have hy_sq_lo : L ^ 2 * τ ≤ y ^ 2 := by
      have hLrt_nn : 0 ≤ L * Real.sqrt τ := by positivity
      calc L ^ 2 * τ = (L * Real.sqrt τ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hτ_pos.le]
        _ ≤ y ^ 2 := by nlinarith only [hy.1, hLrt_nn]
    have hy_sq_hi : y ^ 2 ≤ 4 * L ^ 2 * τ := by
      calc y ^ 2 ≤ (2 * L * Real.sqrt τ) ^ 2 := by nlinarith only [hy.2, hy_pos]
        _ = 4 * L ^ 2 * τ := by rw [mul_pow, mul_pow, Real.sq_sqrt hτ_pos.le]; ring
    have hy_rt_hi : y * Real.sqrt τ ≤ 2 * L * τ := by
      calc y * Real.sqrt τ ≤ (2 * L * Real.sqrt τ) * Real.sqrt τ :=
            mul_le_mul_of_nonneg_right hy.2 (Real.sqrt_nonneg τ)
        _ = 2 * L * (Real.sqrt τ) ^ 2 := by ring
        _ = 2 * L * τ := by rw [Real.sq_sqrt hτ_pos.le]
    have hε_bound : ε * (4 * L ^ 2 + 6 * L + 1) ≤ 1 / 2 := by
      have hpos_den : (0 : ℝ) < 4 * L ^ 2 + 6 * L + 10 := by positivity
      have h1 : ε * (4 * L ^ 2 + 6 * L + 10) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hε_L hpos_den.le
        have hsimp : 1 / (2 * (4 * L ^ 2 + 6 * L + 10)) * (4 * L ^ 2 + 6 * L + 10) = 1 / 2 := by
          field_simp [hpos_den.ne']
        linarith
      nlinarith only [h1, hε_pos]
    have herr : ε * y ^ 2 + 3 * ε * y * Real.sqrt τ + ε * τ ≤ (1 / 2 : ℝ) * τ := by
      nlinarith only [hε_pos, hy_sq_hi, hy_rt_hi, hε_bound, hτ_pos]
    have hmain : τ ≤ α / 2 * y ^ 2 - β * τ := by
      have : (β + 1) * τ ≤ α / 2 * y ^ 2 := by
        calc (β + 1) * τ ≤ (α / 2 * L ^ 2) * τ := mul_le_mul_of_nonneg_right hL_sq hτ_pos.le
          _ = α / 2 * (L ^ 2 * τ) := by ring
          _ ≤ α / 2 * y ^ 2 := mul_le_mul_of_nonneg_left hy_sq_lo (by positivity)
      linarith
    linarith

lemma parabolic_taylor_bounds {T x₀ t₀ δ R c₁ : ℝ} {k : ℕ} {u uₜ uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hRt₀ : R < t₀) (ht₀T : t₀ < T) (hc₁ : 0 < c₁)
    (hu_val : u x₀ t₀ = qSeq k) (hux_val : uₓ x₀ t₀ = 0)
    (huxx_box : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc (t₀ - R) t₀, c₁ ≤ uₓₓ x t)
    (huₜ_cont : ContinuousOn (fun z : ℝ × ℝ => uₜ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (huₓₓ_cont : ContinuousOn (fun z : ℝ × ℝ => uₓₓ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (hsol : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = fCounter (u x t)) :
    ∃ R₀ L : ℝ, 0 < R₀ ∧ R₀ ≤ R ∧ 2 < L ∧
      (∀ τ ∈ Ioc 0 R₀, 2 * L * Real.sqrt τ ≤ δ ∧ τ / 2 ≤ Real.exp (-2)) ∧
      (∀ τ ∈ Ioc 0 R₀,
        u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) < qSeq k ∧
        (∀ y ∈ Icc 0 (Real.sqrt (2 * τ)), u (x₀ + y) (t₀ - τ) ≤ u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ)) ∧
        (∀ y ∈ Icc (Real.sqrt (2 * τ)) δ, u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) ≤ u (x₀ + y) (t₀ - τ)) ∧
        (∀ y ∈ Icc (-Real.sqrt (2 * τ)) 0, u (x₀ + y) (t₀ - τ) ≤ u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ)) ∧
        (∀ y ∈ Icc (-δ) (-Real.sqrt (2 * τ)), u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ) ≤ u (x₀ + y) (t₀ - τ)) ∧
        (∀ y ∈ Icc (L * Real.sqrt τ) (2 * L * Real.sqrt τ), τ / 2 ≤ u (x₀ + y) (t₀ - τ) - qSeq k)) := by
  have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨by linarith, ht₀T.le⟩
  set α : ℝ := uₓₓ x₀ t₀
  set β : ℝ := uₜ x₀ t₀
  have hα_ge : c₁ ≤ α := huxx_box x₀ ⟨by linarith, by linarith⟩ t₀ ⟨by linarith, le_rfl⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hc₁ hα_ge
  have hβα : β - α ≥ 1 := by
    have hpde := (hsol x₀ t₀ ht₀_Ioc).2.2.2
    rw [hu_val] at hpde
    linarith [fCounter_ge_one (qSeq k)]
  have hβ_pos : 0 < β := by linarith
  set L : ℝ := Real.sqrt (2 * (β + 1) / α) + 3
  have hL_gt2 : 2 < L := by linarith [Real.sqrt_nonneg (2 * (β + 1) / α)]
  have hL_sq : α / 2 * L ^ 2 ≥ β + 1 := by
    have h1 : Real.sqrt (2 * (β + 1) / α) ≤ L := by dsimp [L]; linarith
    have h2 : 2 * (β + 1) / α ≤ L ^ 2 := by
      have hnn : 0 ≤ 2 * (β + 1) / α := by positivity
      calc 2 * (β + 1) / α = (Real.sqrt (2 * (β + 1) / α)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ L ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * (β + 1) / α)]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ α / 2 by positivity)
    have h4 : α / 2 * (2 * (β + 1) / α) = β + 1 := by field_simp [hα_pos.ne']
    linarith
  set ε : ℝ := min (min (c₁ / 10) (α / 20)) (1 / (2 * (4 * L ^ 2 + 6 * L + 10)))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε_c1 : ε ≤ c₁ / 10 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_α : ε ≤ α / 20 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_L : ε ≤ 1 / (2 * (4 * L ^ 2 + 6 * L + 10)) := min_le_right _ _
  obtain ⟨r₁, hr₁, hr₁_spec⟩ :=
    Metric.continuousOn_iff.mp huₓₓ_cont (x₀, t₀) ⟨Set.mem_univ _, ht₀_Ioc⟩ ε hε_pos
  obtain ⟨r₂, hr₂, hr₂_spec⟩ :=
    Metric.continuousOn_iff.mp huₜ_cont (x₀, t₀) ⟨Set.mem_univ _, ht₀_Ioc⟩ ε hε_pos
  set r : ℝ := min (min r₁ r₂ / 2) (min δ R)
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min hδ hR)
  have hr_le_δ : r ≤ δ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_R : r ≤ R := le_trans (min_le_right _ _) (min_le_right _ _)
  have huxx_close : ∀ y τ : ℝ, |y| ≤ r → 0 ≤ τ → τ ≤ r → |uₓₓ (x₀ + y) (t₀ - τ) - α| < ε := by
    intro y τ hy hτ0 hτr
    have ht_Ioc : t₀ - τ ∈ Ioc 0 T := ⟨by linarith, by linarith⟩
    have hd : dist (x₀ + y, t₀ - τ) (x₀, t₀) < r₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hr_lt : r < r₁ := by linarith [min_le_left (min r₁ r₂ / 2) (min δ R), min_le_left r₁ r₂]
      refine max_lt ?_ ?_
      · simpa using lt_of_le_of_lt hy hr_lt
      · rw [show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_nonneg hτ0]
        exact lt_of_le_of_lt hτr hr_lt
    simpa [Real.dist_eq, α] using hr₁_spec (x₀ + y, t₀ - τ) ⟨Set.mem_univ _, ht_Ioc⟩ hd
  have hut_close : ∀ y τ : ℝ, |y| ≤ r → 0 ≤ τ → τ ≤ r → |uₜ (x₀ + y) (t₀ - τ) - β| < ε := by
    intro y τ hy hτ0 hτr
    have ht_Ioc : t₀ - τ ∈ Ioc 0 T := ⟨by linarith, by linarith⟩
    have hd : dist (x₀ + y, t₀ - τ) (x₀, t₀) < r₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hr_lt : r < r₂ := by linarith [min_le_left (min r₁ r₂ / 2) (min δ R), min_le_right r₁ r₂]
      refine max_lt ?_ ?_
      · simpa using lt_of_le_of_lt hy hr_lt
      · rw [show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_nonneg hτ0]
        exact lt_of_le_of_lt hτr hr_lt
    simpa [Real.dist_eq, β] using hr₂_spec (x₀ + y, t₀ - τ) ⟨Set.mem_univ _, ht_Ioc⟩ hd
  set R₀ : ℝ := min (min r (r ^ 2 / (4 * L ^ 2))) (2 * Real.exp (-2))
  have hR₀_pos : 0 < R₀ := lt_min (lt_min hr_pos (by positivity)) (by positivity)
  have hR₀_le_r : R₀ ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
  have hR₀_le_R : R₀ ≤ R := le_trans hR₀_le_r hr_le_R
  refine ⟨R₀, L, hR₀_pos, hR₀_le_R, hL_gt2, ?_, ?_⟩
  · intro τ hτ
    have hτ_sq : τ ≤ r ^ 2 / (4 * L ^ 2) :=
      le_trans hτ.2 (le_trans (min_le_left _ _) (min_le_right _ _))
    have h2L : 2 * L * Real.sqrt τ ≤ r := by
      have hmul : 4 * L ^ 2 * τ ≤ r ^ 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L ^ 2)).mp hτ_sq
        linarith
      have hsq : (2 * L * Real.sqrt τ) ^ 2 ≤ r ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hτ.1.le]; nlinarith
      nlinarith [Real.sqrt_nonneg τ]
    refine ⟨le_trans h2L hr_le_δ, ?_⟩
    have h2e : τ ≤ 2 * Real.exp (-2) := le_trans hτ.2 (min_le_right _ _)
    linarith
  · intro τ hτ
    have hτ_pos : 0 < τ := hτ.1
    have hτ_le_r : τ ≤ r := le_trans hτ.2 hR₀_le_r
    have h2L_le_r : 2 * L * Real.sqrt τ ≤ r := by
      have hτ_sq : τ ≤ r ^ 2 / (4 * L ^ 2) :=
        le_trans hτ.2 (le_trans (min_le_left _ _) (min_le_right _ _))
      have hmul : 4 * L ^ 2 * τ ≤ r ^ 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L ^ 2)).mp hτ_sq
        linarith
      have hsq : (2 * L * Real.sqrt τ) ^ 2 ≤ r ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hτ.1.le]; nlinarith
      nlinarith [Real.sqrt_nonneg τ]
    exact parabolic_taylor_at_tau hδ hr_le_δ hr_le_R hRt₀ ht₀T hc₁ hα_ge hβα hL_gt2
      hL_sq hε_pos hε_c1 hε_α hε_L hτ_pos hτ_le_r h2L_le_r hu_val hux_val
      huxx_box huxx_close hut_close hsol

/-! ### Part 5: Heat kernel, Fubini, IBP upper bound, and singular integral divergence -/

noncomputable def HK (y τ : ℝ) : ℝ :=
  (Real.sqrt τ)⁻¹ * Real.exp (-(y ^ 2) / (4 * τ))

noncomputable def HK_y (y τ : ℝ) : ℝ :=
  -(y / (2 * τ * Real.sqrt τ)) * Real.exp (-(y ^ 2) / (4 * τ))

noncomputable def HK_yy (y τ : ℝ) : ℝ :=
  ((y ^ 2 - 2 * τ) / (4 * τ ^ 2 * Real.sqrt τ)) * Real.exp (-(y ^ 2) / (4 * τ))

noncomputable def HK_yyy (y τ : ℝ) : ℝ :=
  ((6 * y * τ - y ^ 3) / (8 * τ ^ 3 * Real.sqrt τ)) * Real.exp (-(y ^ 2) / (4 * τ))

noncomputable def HK_yyyy (y τ : ℝ) : ℝ :=
  ((12 * τ ^ 2 - 12 * y ^ 2 * τ + y ^ 4) / (16 * τ ^ 4 * Real.sqrt τ)) * Real.exp (-(y ^ 2) / (4 * τ))

lemma exp_quad_hasDerivAt_y (y τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun z => Real.exp (-(z ^ 2) / (4 * τ)))
      (-(y / (2 * τ)) * Real.exp (-(y ^ 2) / (4 * τ))) y := by
  have harg : HasDerivAt (fun z => -(z ^ 2) / (4 * τ)) (-(y / (2 * τ))) y := by
    refine (((hasDerivAt_pow 2 y).neg).div_const (4 * τ)).congr_deriv ?_
    field_simp [hτ.ne']
    ring
  refine ((Real.hasDerivAt_exp (-(y ^ 2) / (4 * τ))).comp y harg).congr_deriv ?_
  ring

lemma HK_hasDerivAt_y (y τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun z => HK z τ) (HK_y y τ) y := by
  unfold HK HK_y
  refine ((exp_quad_hasDerivAt_y y τ hτ).const_mul (Real.sqrt τ)⁻¹).congr_deriv ?_
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  field_simp [hτ.ne', hs]

lemma HK_y_hasDerivAt_y (y τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun z => HK_y z τ) (HK_yy y τ) y := by
  unfold HK_y HK_yy
  have h1 : HasDerivAt (fun z => -(z / (2 * τ * Real.sqrt τ))) (-(1 / (2 * τ * Real.sqrt τ))) y := by
    refine (((hasDerivAt_id y).div_const (2 * τ * Real.sqrt τ)).neg).congr_deriv ?_
    ring
  refine (h1.mul (exp_quad_hasDerivAt_y y τ hτ)).congr_deriv ?_
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  field_simp [hτ.ne', hs]
  ring

lemma HK_yy_hasDerivAt_y (y τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun z => HK_yy z τ) (HK_yyy y τ) y := by
  unfold HK_yy HK_yyy
  have h1 : HasDerivAt (fun z => (z ^ 2 - 2 * τ) / (4 * τ ^ 2 * Real.sqrt τ))
      ((2 * y) / (4 * τ ^ 2 * Real.sqrt τ)) y := by
    refine (((hasDerivAt_pow 2 y).sub_const (2 * τ)).div_const (4 * τ ^ 2 * Real.sqrt τ)).congr_deriv ?_
    ring
  refine (h1.mul (exp_quad_hasDerivAt_y y τ hτ)).congr_deriv ?_
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  field_simp [hτ.ne', hs]
  ring

lemma HK_yyy_hasDerivAt_y (y τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun z => HK_yyy z τ) (HK_yyyy y τ) y := by
  unfold HK_yyy HK_yyyy
  have h1 : HasDerivAt (fun z => (6 * z * τ - z ^ 3) / (8 * τ ^ 3 * Real.sqrt τ))
      ((6 * τ - 3 * y ^ 2) / (8 * τ ^ 3 * Real.sqrt τ)) y := by
    have ha : HasDerivAt (fun z => 6 * z * τ) (6 * τ) y := by
      refine (((hasDerivAt_id y).const_mul 6).mul_const τ).congr_deriv ?_; ring
    refine ((ha.sub (hasDerivAt_pow 3 y)).div_const (8 * τ ^ 3 * Real.sqrt τ)).congr_deriv ?_
    ring
  refine (h1.mul (exp_quad_hasDerivAt_y y τ hτ)).congr_deriv ?_
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  field_simp [hτ.ne', hs]
  ring

lemma HK_yy_hasDerivAt_tau (y τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun σ => HK_yy y σ) (HK_yyyy y τ) τ := by
  unfold HK_yy HK_yyyy
  have hs_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hs : Real.sqrt τ ≠ 0 := hs_pos.ne'
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hden : HasDerivAt (fun σ => 4 * σ ^ 2 * Real.sqrt σ)
      (8 * τ * Real.sqrt τ + 4 * τ ^ 2 * (1 / (2 * Real.sqrt τ))) τ := by
    have h4 : HasDerivAt (fun σ => 4 * σ ^ 2) (8 * τ) τ := by
      refine ((hasDerivAt_pow 2 τ).const_mul 4).congr_deriv ?_; ring
    exact h4.mul (Real.hasDerivAt_sqrt hτ.ne')
  have hnum : HasDerivAt (fun σ => y ^ 2 - 2 * σ) (-2) τ := by
    refine (((hasDerivAt_id τ).const_mul 2).const_sub (y ^ 2)).congr_deriv ?_; ring
  have hquot := hnum.div hden (by positivity)
  have hexp_arg : HasDerivAt (fun σ => -(y ^ 2) / (4 * σ)) (y ^ 2 / (4 * τ ^ 2)) τ := by
    have hd : HasDerivAt (fun σ => 4 * σ) 4 τ :=
      ((hasDerivAt_id τ).const_mul 4).congr_deriv (mul_one 4)
    refine ((hasDerivAt_const τ (-(y ^ 2))).div hd (by positivity)).congr_deriv ?_
    field_simp [hτ.ne']
    ring
  have hexp : HasDerivAt (fun σ => Real.exp (-(y ^ 2) / (4 * σ)))
      (y ^ 2 / (4 * τ ^ 2) * Real.exp (-(y ^ 2) / (4 * τ))) τ := by
    refine ((Real.hasDerivAt_exp (-(y ^ 2) / (4 * τ))).comp τ hexp_arg).congr_deriv ?_
    ring
  refine (hquot.mul hexp).congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hsq3 : Real.sqrt τ ^ 3 = τ * Real.sqrt τ := by
    rw [pow_succ, hsq]
  field_simp [hτ.ne', hs]
  rw [hsq]
  ring

lemma HK_yy_hasDerivAt_s (y t₀ s : ℝ) (hs : s < t₀) :
    HasDerivAt (fun σ => HK_yy y (t₀ - σ)) (-HK_yyyy y (t₀ - s)) s := by
  have hτ : 0 < t₀ - s := by linarith
  have hsub : HasDerivAt (fun σ => t₀ - σ) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t₀
  refine ((HK_yy_hasDerivAt_tau y (t₀ - s) hτ).comp s hsub).congr_deriv ?_
  ring

lemma inv_pow_sqrt_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      (τ ^ k * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ)) ≤ C := by
  set c : ℝ := δ ^ 2 / 4
  have hc_pos : 0 < c := by positivity
  set C : ℝ := max 1 (((k + 1).factorial : ℝ) / c ^ (k + 1))
  refine ⟨C, by positivity, fun τ hτ => ?_⟩
  by_cases hτ1 : τ ≤ 1
  · have hsqrt_ge : τ ≤ Real.sqrt τ := by
      calc τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ.le).symm
        _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt (by nlinarith)
    have hpow_le : τ ^ (k + 1) ≤ τ ^ k * Real.sqrt τ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
    have hinv_le : (τ ^ k * Real.sqrt τ)⁻¹ ≤ (τ ^ (k + 1))⁻¹ :=
      inv_anti₀ (by positivity) hpow_le
    have hexp_ge : (c / τ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c / τ) :=
      Real.pow_div_factorial_le_exp (c / τ) (by positivity) (k + 1)
    have hexp_neg : Real.exp (-(δ ^ 2) / (4 * τ)) = (Real.exp (c / τ))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1; dsimp [c]; ring
    have hexp_le : Real.exp (-(δ ^ 2) / (4 * τ)) ≤ ((k + 1).factorial : ℝ) / (c / τ) ^ (k + 1) := by
      rw [hexp_neg]
      have hpos : 0 < (c / τ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
      calc (Real.exp (c / τ))⁻¹ ≤ ((c / τ) ^ (k + 1) / ((k + 1).factorial : ℝ))⁻¹ :=
            inv_anti₀ hpos hexp_ge
        _ = ((k + 1).factorial : ℝ) / (c / τ) ^ (k + 1) := by rw [inv_div]
    have hbound : (τ ^ (k + 1))⁻¹ * (((k + 1).factorial : ℝ) / (c / τ) ^ (k + 1)) =
        ((k + 1).factorial : ℝ) / c ^ (k + 1) := by
      rw [div_pow]
      field_simp [hτ.ne', hc_pos.ne']
    calc (τ ^ k * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ))
        ≤ (τ ^ (k + 1))⁻¹ * (((k + 1).factorial : ℝ) / (c / τ) ^ (k + 1)) :=
          mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = ((k + 1).factorial : ℝ) / c ^ (k + 1) := hbound
      _ ≤ C := le_max_right _ _
  · push Not at hτ1
    have h1_le_pow : 1 ≤ τ ^ k := one_le_pow₀ hτ1.le
    have h1_le_sqrt : 1 ≤ Real.sqrt τ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hτ1.le
    have h1_le : 1 ≤ τ ^ k * Real.sqrt τ := by nlinarith
    have hinv_le : (τ ^ k * Real.sqrt τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
    have hexp_le : Real.exp (-(δ ^ 2) / (4 * τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    calc (τ ^ k * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ))
        ≤ 1 * 1 := mul_le_mul hinv_le hexp_le (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ C := le_max_left _ _

lemma HK_bdry_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      |HK δ τ| ≤ C ∧ |HK (-δ) τ| ≤ C ∧
      |HK_y δ τ| ≤ C ∧ |HK_y (-δ) τ| ≤ C ∧
      |HK_yy δ τ| ≤ C ∧ |HK_yy (-δ) τ| ≤ C ∧
      |HK_yyy δ τ| ≤ C ∧ |HK_yyy (-δ) τ| ≤ C := by
  obtain ⟨C0, hC0, h0⟩ := inv_pow_sqrt_mul_exp_le hδ 0
  obtain ⟨C1, hC1, h1⟩ := inv_pow_sqrt_mul_exp_le hδ 1
  obtain ⟨C2, hC2, h2⟩ := inv_pow_sqrt_mul_exp_le hδ 2
  obtain ⟨C3, hC3, h3⟩ := inv_pow_sqrt_mul_exp_le hδ 3
  set C : ℝ := C0 + δ / 2 * C1 + (δ ^ 2 / 4 * C2 + 1 / 2 * C1) + (3 * δ / 4 * C2 + δ ^ 3 / 8 * C3)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun τ hτ => ?_⟩
  have he0 := h0 τ hτ; simp only [pow_zero, one_mul] at he0
  have he1 := h1 τ hτ; simp only [pow_one] at he1
  have he2 := h2 τ hτ
  have he3 := h3 τ hτ
  have hτ_pos : 0 < τ := hτ
  have hs_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hexp_pos : 0 < Real.exp (-(δ ^ 2) / (4 * τ)) := Real.exp_pos _
  have hHK : |HK δ τ| ≤ C0 := by
    unfold HK; rw [abs_of_pos (by positivity)]; exact he0
  have hHK_neg : |HK (-δ) τ| = |HK δ τ| := by unfold HK; simp
  have hHKy : |HK_y δ τ| ≤ δ / 2 * C1 := by
    unfold HK_y
    rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos hexp_pos]
    have hrew : δ / (2 * τ * Real.sqrt τ) * Real.exp (-(δ ^ 2) / (4 * τ)) =
        δ / 2 * ((τ * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ))) := by
      field_simp [hτ_pos.ne', hs_pos.ne']
    rw [hrew]; exact mul_le_mul_of_nonneg_left he1 (by positivity)
  have hHKy_neg : |HK_y (-δ) τ| = |HK_y δ τ| := by
    unfold HK_y; simp [abs_mul, abs_div]
  have hHKyy : |HK_yy δ τ| ≤ δ ^ 2 / 4 * C2 + 1 / 2 * C1 := by
    unfold HK_yy
    rw [abs_mul, abs_of_pos hexp_pos]
    have htri : |(δ ^ 2 - 2 * τ) / (4 * τ ^ 2 * Real.sqrt τ)| ≤
        δ ^ 2 / (4 * τ ^ 2 * Real.sqrt τ) + 2 * τ / (4 * τ ^ 2 * Real.sqrt τ) := by
      rw [sub_div]
      calc |δ ^ 2 / (4 * τ ^ 2 * Real.sqrt τ) - 2 * τ / (4 * τ ^ 2 * Real.sqrt τ)|
          ≤ |δ ^ 2 / (4 * τ ^ 2 * Real.sqrt τ)| + |2 * τ / (4 * τ ^ 2 * Real.sqrt τ)| := abs_sub _ _
        _ = δ ^ 2 / (4 * τ ^ 2 * Real.sqrt τ) + 2 * τ / (4 * τ ^ 2 * Real.sqrt τ) := by
            rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right htri hexp_pos.le
    have hrew1 : δ ^ 2 / (4 * τ ^ 2 * Real.sqrt τ) * Real.exp (-(δ ^ 2) / (4 * τ)) =
        δ ^ 2 / 4 * ((τ ^ 2 * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ))) := by
      field_simp [hτ_pos.ne', hs_pos.ne']
    have hrew2 : 2 * τ / (4 * τ ^ 2 * Real.sqrt τ) * Real.exp (-(δ ^ 2) / (4 * τ)) =
        1 / 2 * ((τ * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ))) := by
      field_simp [hτ_pos.ne', hs_pos.ne']; ring
    rw [add_mul, hrew1, hrew2] at hmul
    have hb1 := mul_le_mul_of_nonneg_left he2 (show 0 ≤ δ ^ 2 / 4 by positivity)
    have hb2 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    linarith
  have hHKyy_neg : |HK_yy (-δ) τ| = |HK_yy δ τ| := by unfold HK_yy; simp
  have hHKyyy : |HK_yyy δ τ| ≤ 3 * δ / 4 * C2 + δ ^ 3 / 8 * C3 := by
    unfold HK_yyy
    rw [abs_mul, abs_of_pos hexp_pos]
    have htri : |(6 * δ * τ - δ ^ 3) / (8 * τ ^ 3 * Real.sqrt τ)| ≤
        6 * δ * τ / (8 * τ ^ 3 * Real.sqrt τ) + δ ^ 3 / (8 * τ ^ 3 * Real.sqrt τ) := by
      rw [sub_div]
      calc |6 * δ * τ / (8 * τ ^ 3 * Real.sqrt τ) - δ ^ 3 / (8 * τ ^ 3 * Real.sqrt τ)|
          ≤ |6 * δ * τ / (8 * τ ^ 3 * Real.sqrt τ)| + |δ ^ 3 / (8 * τ ^ 3 * Real.sqrt τ)| := abs_sub _ _
        _ = 6 * δ * τ / (8 * τ ^ 3 * Real.sqrt τ) + δ ^ 3 / (8 * τ ^ 3 * Real.sqrt τ) := by
            rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right htri hexp_pos.le
    have hrew1 : 6 * δ * τ / (8 * τ ^ 3 * Real.sqrt τ) * Real.exp (-(δ ^ 2) / (4 * τ)) =
        3 * δ / 4 * ((τ ^ 2 * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ))) := by
      field_simp [hτ_pos.ne', hs_pos.ne']; ring
    have hrew2 : δ ^ 3 / (8 * τ ^ 3 * Real.sqrt τ) * Real.exp (-(δ ^ 2) / (4 * τ)) =
        δ ^ 3 / 8 * ((τ ^ 3 * Real.sqrt τ)⁻¹ * Real.exp (-(δ ^ 2) / (4 * τ))) := by
      field_simp [hτ_pos.ne', hs_pos.ne']
    rw [add_mul, hrew1, hrew2] at hmul
    have hb1 := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 3 * δ / 4 by positivity)
    have hb2 := mul_le_mul_of_nonneg_left he3 (show 0 ≤ δ ^ 3 / 8 by positivity)
    linarith
  have hHKyyy_neg : |HK_yyy (-δ) τ| = |HK_yyy δ τ| := by
    unfold HK_yyy
    have h1 : 6 * -δ * τ - (-δ) ^ 3 = -(6 * δ * τ - δ ^ 3) := by ring
    rw [h1, neg_div, abs_mul, abs_neg, ← abs_mul, neg_sq]
  have h0_le : C0 ≤ C := by dsimp only [C]; linarith [show 0 ≤ δ / 2 * C1 by positivity, show 0 ≤ δ ^ 2 / 4 * C2 + 1 / 2 * C1 by positivity, show 0 ≤ 3 * δ / 4 * C2 + δ ^ 3 / 8 * C3 by positivity]
  have h1_le : δ / 2 * C1 ≤ C := by dsimp only [C]; linarith [show 0 ≤ δ ^ 2 / 4 * C2 + 1 / 2 * C1 by positivity, show 0 ≤ 3 * δ / 4 * C2 + δ ^ 3 / 8 * C3 by positivity]
  have h2_le : δ ^ 2 / 4 * C2 + 1 / 2 * C1 ≤ C := by dsimp only [C]; linarith [show 0 ≤ δ / 2 * C1 by positivity, show 0 ≤ 3 * δ / 4 * C2 + δ ^ 3 / 8 * C3 by positivity]
  have h3_le : 3 * δ / 4 * C2 + δ ^ 3 / 8 * C3 ≤ C := by dsimp only [C]; linarith [show 0 ≤ δ / 2 * C1 by positivity, show 0 ≤ δ ^ 2 / 4 * C2 + 1 / 2 * C1 by positivity]
  refine ⟨le_trans hHK h0_le, by rw [hHK_neg]; exact le_trans hHK h0_le,
          le_trans hHKy h1_le, by rw [hHKy_neg]; exact le_trans hHKy h1_le,
          le_trans hHKyy h2_le, by rw [hHKyy_neg]; exact le_trans hHKyy h2_le,
          le_trans hHKyyy h3_le, by rw [hHKyyy_neg]; exact le_trans hHKyyy h3_le⟩

lemma integral_HK_le_two_pi {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (∫ y in (-δ)..δ, HK y ε) ≤ 2 * Real.pi := by
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hle_pt : ∀ y : ℝ, HK y ε ≤ (Real.sqrt ε)⁻¹ * (1 / (1 + (y / (2 * Real.sqrt ε)) ^ 2)) := by
    intro y
    unfold HK
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 1 + (y / (2 * Real.sqrt ε)) ^ 2 ≤ Real.exp (y ^ 2 / (4 * ε)) := by
      have heq : (y / (2 * Real.sqrt ε)) ^ 2 = y ^ 2 / (4 * ε) := by
        rw [div_pow, mul_pow, hsq]; norm_num
      rw [heq]
      linarith [Real.add_one_le_exp (y ^ 2 / (4 * ε))]
    have hexp_neg : Real.exp (-(y ^ 2) / (4 * ε)) = (Real.exp (y ^ 2 / (4 * ε)))⁻¹ := by
      rw [← Real.exp_neg, neg_div]
    rw [hexp_neg, one_div]
    exact inv_anti₀ (by positivity) h1
  have hcont_HK : Continuous (fun y => HK y ε) := by unfold HK; fun_prop
  have hcont_rhs : Continuous (fun y => (Real.sqrt ε)⁻¹ * (1 / (1 + (y / (2 * Real.sqrt ε)) ^ 2))) := by
    refine continuous_const.mul (continuous_const.div ?_ (fun y => by positivity))
    fun_prop
  have hint_le : (∫ y in (-δ)..δ, HK y ε) ≤
      ∫ y in (-δ)..δ, (Real.sqrt ε)⁻¹ * (1 / (1 + (y / (2 * Real.sqrt ε)) ^ 2)) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hcont_HK.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) (fun y _ => hle_pt y)
  have hderiv : ∀ y, HasDerivAt (fun z => 2 * Real.arctan (z / (2 * Real.sqrt ε)))
      ((Real.sqrt ε)⁻¹ * (1 / (1 + (y / (2 * Real.sqrt ε)) ^ 2))) y := by
    intro y
    have hinner : HasDerivAt (fun z => z / (2 * Real.sqrt ε)) (1 / (2 * Real.sqrt ε)) y := by
      simpa using (hasDerivAt_id y).div_const (2 * Real.sqrt ε)
    refine (((Real.hasDerivAt_arctan (y / (2 * Real.sqrt ε))).comp y hinner).const_mul 2).congr_deriv ?_
    field_simp [hs_pos.ne']
  have hftc : (∫ y in (-δ)..δ, (Real.sqrt ε)⁻¹ * (1 / (1 + (y / (2 * Real.sqrt ε)) ^ 2))) =
      2 * Real.arctan (δ / (2 * Real.sqrt ε)) - 2 * Real.arctan ((-δ) / (2 * Real.sqrt ε)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) (hcont_rhs.intervalIntegrable _ _)
  have h1 := Real.arctan_lt_pi_div_two (δ / (2 * Real.sqrt ε))
  have h2 := Real.neg_pi_div_two_lt_arctan ((-δ) / (2 * Real.sqrt ε))
  linarith

lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : MeasureTheory.Integrable (Function.uncurry (fun x y => F (x, y)))
      ((MeasureTheory.volume.restrict (Ioc a b)).prod (MeasureTheory.volume.restrict (Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    have hF' : ContinuousOn (Function.uncurry (fun x y => F (x, y))) (Icc a b ×ˢ Icc c d) := hF
    exact (hF'.integrableOn_compact hcomp).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

lemma continuousOn_intervalIntegral_left {a b c d : ℝ} (hab : a ≤ b)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun s => ∫ y in a..b, F (y, s)) (Icc c d) := by
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro s hs η hη
  rw [Metric.uniformContinuousOn_iff] at hunif
  set len : ℝ := max (b - a) 1
  have hlen_pos : 0 < len := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif (η / (2 * len)) (by positivity)
  refine ⟨δ, hδ, fun s' hs' hss' => ?_⟩
  rw [Real.dist_eq]
  have hc1 : ContinuousOn (fun y => F (y, s)) (Icc a b) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, hs⟩)
  have hc2 : ContinuousOn (fun y => F (y, s')) (Icc a b) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, hs'⟩)
  rw [← intervalIntegral.integral_sub (hc2.intervalIntegrable_of_Icc hab) (hc1.intervalIntegrable_of_Icc hab)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * len)) (a := a) (b := b)
    (f := fun y => F (y, s') - F (y, s)) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
    have hle_len : b - a ≤ len := le_max_left _ _
    have h1 : η / (2 * len) * (b - a) ≤ η / (2 * len) * len :=
      mul_le_mul_of_nonneg_left hle_len (by positivity)
    have h2 : η / (2 * len) * len = η / 2 := by field_simp [hlen_pos.ne']
    linarith
  · intro y hy
    rw [Set.uIoc_of_le hab] at hy
    have hdist : dist (y, s') (y, s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hss'
    have hcl := hδ_spec (y, s') ⟨Ioc_subset_Icc_self hy, hs'⟩ (y, s) ⟨Ioc_subset_Icc_self hy, hs⟩ hdist
    rw [Real.norm_eq_abs]
    exact le_of_lt (by simpa [Real.dist_eq] using hcl)

lemma continuousOn_curry_left {a b c d s : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hs : s ∈ Icc c d) :
    ContinuousOn (fun y => F (y, s)) (Icc a b) :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy, hs⟩)

lemma continuousOn_curry_right {a b c d y : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hy : y ∈ Icc a b) :
    ContinuousOn (fun s => F (y, s)) (Icc c d) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hy, hs⟩)

lemma continuousOn_intervalIntegral_right {a b c d : ℝ} (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun y => ∫ s in c..d, F (y, s)) (Icc a b) :=
  continuousOn_intervalIntegral_left hcd (F := fun p => F (p.2, p.1))
    (hF.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩))

lemma HK_yy_continuousOn_prod {a b c d : ℝ} (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 p.2) (Icc a b ×ˢ Icc c d) := by
  unfold HK_yy
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < p.2 := lt_of_lt_of_le hc hp.2.1
    positivity
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < p.2 := lt_of_lt_of_le hc hp.2.1
    positivity

lemma HK_yy_continuousOn_sub {a b c d t₀ : ℝ} (hd : d < t₀) :
    ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2)) (Icc a b ×ˢ Icc c d) := by
  unfold HK_yy
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < t₀ - p.2 := by linarith [hp.2.2]
    positivity
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < t₀ - p.2 := by linarith [hp.2.2]
    positivity

lemma HK_yyy_continuousOn_sub {a b c d t₀ : ℝ} (hd : d < t₀) :
    ContinuousOn (fun p : ℝ × ℝ => HK_yyy p.1 (t₀ - p.2)) (Icc a b ×ˢ Icc c d) := by
  unfold HK_yyy
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < t₀ - p.2 := by linarith [hp.2.2]
    positivity
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < t₀ - p.2 := by linarith [hp.2.2]
    positivity

lemma HK_yyyy_continuousOn_sub {a b c d t₀ : ℝ} (hd : d < t₀) :
    ContinuousOn (fun p : ℝ × ℝ => HK_yyyy p.1 (t₀ - p.2)) (Icc a b ×ˢ Icc c d) := by
  unfold HK_yyyy
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < t₀ - p.2 := by linarith [hp.2.2]
    positivity
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have : 0 < t₀ - p.2 := by linarith [hp.2.2]
    positivity

lemma heat_ibp_time_term {T x₀ t₀ δ R₀ ε : ℝ} {u uₜ : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hεR : ε < R₀) (hR₀t₀ : R₀ < t₀) (ht₀T : t₀ < T)
    (hu_on : ContinuousOn (fun p : ℝ × ℝ => u (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)))
    (hut_on : ContinuousOn (fun p : ℝ × ℝ => uₜ (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)))
    (hderiv_t : ∀ x : ℝ, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t) :
    (∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₜ (x₀ + y) s) =
      (∫ y in (-δ)..δ, HK_yy y ε * u (x₀ + y) (t₀ - ε)) -
      (∫ y in (-δ)..δ, HK_yy y R₀ * u (x₀ + y) (t₀ - R₀)) +
      ∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yyyy y (t₀ - s) * u (x₀ + y) s := by
  have hHKyy_on : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2)) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    HK_yy_continuousOn_sub (by linarith)
  have hHKyyyy_on : ContinuousOn (fun p : ℝ × ℝ => HK_yyyy p.1 (t₀ - p.2)) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    HK_yyyy_continuousOn_sub (by linarith)
  have hprod_t : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2) * uₜ (x₀ + p.1) p.2)
      (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) := hHKyy_on.mul hut_on
  have hprod_4 : ContinuousOn (fun p : ℝ × ℝ => HK_yyyy p.1 (t₀ - p.2) * u (x₀ + p.1) p.2)
      (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) := hHKyyyy_on.mul hu_on
  have hswap1 : (∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₜ (x₀ + y) s) =
      ∫ y in (-δ)..δ, ∫ s in (t₀ - R₀)..(t₀ - ε), HK_yy y (t₀ - s) * uₜ (x₀ + y) s :=
    (intervalIntegral_swap_of_continuousOn (by linarith : -δ ≤ δ) (by linarith : t₀ - R₀ ≤ t₀ - ε) hprod_t).symm
  rw [hswap1]
  have hibp_s : ∀ y ∈ Set.uIcc (-δ) δ,
      (∫ s in (t₀ - R₀)..(t₀ - ε), HK_yy y (t₀ - s) * uₜ (x₀ + y) s) =
      (HK_yy y ε * u (x₀ + y) (t₀ - ε) - HK_yy y R₀ * u (x₀ + y) (t₀ - R₀)) +
      ∫ s in (t₀ - R₀)..(t₀ - ε), HK_yyyy y (t₀ - s) * u (x₀ + y) s := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hΦ_d : ∀ s ∈ Set.uIcc (t₀ - R₀) (t₀ - ε),
        HasDerivAt (fun σ => HK_yy y (t₀ - σ)) (-HK_yyyy y (t₀ - s)) s := by
      intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs
      exact HK_yy_hasDerivAt_s y t₀ s (by linarith [hs.2])
    have hu_d : ∀ s ∈ Set.uIcc (t₀ - R₀) (t₀ - ε),
        HasDerivAt (u (x₀ + y)) (uₜ (x₀ + y) s) s := by
      intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs
      exact (hderiv_t (x₀ + y) s ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
    have hΦ'_cont : ContinuousOn (fun s => -HK_yyyy y (t₀ - s)) (Icc (t₀ - R₀) (t₀ - ε)) :=
      (continuousOn_curry_right hHKyyyy_on hy).neg
    have hΦ'_int : IntervalIntegrable (fun s => -HK_yyyy y (t₀ - s)) volume (t₀ - R₀) (t₀ - ε) :=
      hΦ'_cont.intervalIntegrable_of_Icc (by linarith)
    have hu'_int : IntervalIntegrable (fun s => uₜ (x₀ + y) s) volume (t₀ - R₀) (t₀ - ε) :=
      (continuousOn_curry_right hut_on hy).intervalIntegrable_of_Icc (by linarith)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hΦ_d hu_d hΦ'_int hu'_int
    simp only [sub_sub_cancel, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at h
    exact h
  rw [intervalIntegral.integral_congr hibp_s]
  have hc_eps : ContinuousOn (fun y => HK_yy y ε * u (x₀ + y) (t₀ - ε)) (Icc (-δ) δ) :=
    (show Continuous (fun y => HK_yy y ε) by unfold HK_yy; fun_prop).continuousOn.mul
      (continuousOn_curry_left hu_on (show t₀ - ε ∈ Icc (t₀ - R₀) (t₀ - ε) by exact ⟨by linarith, le_rfl⟩))
  have hc_R0 : ContinuousOn (fun y => HK_yy y R₀ * u (x₀ + y) (t₀ - R₀)) (Icc (-δ) δ) :=
    (show Continuous (fun y => HK_yy y R₀) by unfold HK_yy; fun_prop).continuousOn.mul
      (continuousOn_curry_left hu_on (show t₀ - R₀ ∈ Icc (t₀ - R₀) (t₀ - ε) by exact ⟨le_rfl, by linarith⟩))
  have hc_diff : ContinuousOn (fun y => HK_yy y ε * u (x₀ + y) (t₀ - ε) - HK_yy y R₀ * u (x₀ + y) (t₀ - R₀))
      (Icc (-δ) δ) := hc_eps.sub hc_R0
  have hc_int : ContinuousOn (fun y => ∫ s in (t₀ - R₀)..(t₀ - ε), HK_yyyy y (t₀ - s) * u (x₀ + y) s)
      (Icc (-δ) δ) := continuousOn_intervalIntegral_right (by linarith) hprod_4
  rw [intervalIntegral.integral_add
        (hc_diff.intervalIntegrable_of_Icc (by linarith))
        (hc_int.intervalIntegrable_of_Icc (by linarith)),
      intervalIntegral.integral_sub
        (hc_eps.intervalIntegrable_of_Icc (by linarith))
        (hc_R0.intervalIntegrable_of_Icc (by linarith))]
  rw [intervalIntegral_swap_of_continuousOn (by linarith : -δ ≤ δ) (by linarith : t₀ - R₀ ≤ t₀ - ε) hprod_4]

lemma heat_ibp_space_term {T x₀ t₀ δ R₀ ε : ℝ} {u uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hεR : ε < R₀) (hR₀t₀ : R₀ < t₀) (ht₀T : t₀ < T)
    (hu_on : ContinuousOn (fun p : ℝ × ℝ => u (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)))
    (hux_on : ContinuousOn (fun p : ℝ × ℝ => uₓ (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)))
    (huxx_on : ContinuousOn (fun p : ℝ × ℝ => uₓₓ (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)))
    (hderiv_x : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧ HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x) :
    (∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₓₓ (x₀ + y) s) =
      (∫ s in (t₀ - R₀)..(t₀ - ε),
        ((HK_yy δ (t₀ - s) * uₓ (x₀ + δ) s - HK_yy (-δ) (t₀ - s) * uₓ (x₀ - δ) s) -
         (HK_yyy δ (t₀ - s) * u (x₀ + δ) s - HK_yyy (-δ) (t₀ - s) * u (x₀ - δ) s))) +
      ∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yyyy y (t₀ - s) * u (x₀ + y) s := by
  have hHKyy_on : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2)) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    HK_yy_continuousOn_sub (by linarith)
  have hHKyyy_on : ContinuousOn (fun p : ℝ × ℝ => HK_yyy p.1 (t₀ - p.2)) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    HK_yyy_continuousOn_sub (by linarith)
  have hHKyyyy_on : ContinuousOn (fun p : ℝ × ℝ => HK_yyyy p.1 (t₀ - p.2)) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    HK_yyyy_continuousOn_sub (by linarith)
  have hprod_4 : ContinuousOn (fun p : ℝ × ℝ => HK_yyyy p.1 (t₀ - p.2) * u (x₀ + p.1) p.2)
      (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) := hHKyyyy_on.mul hu_on
  set Bdry : ℝ → ℝ := fun s =>
    (HK_yy δ (t₀ - s) * uₓ (x₀ + δ) s - HK_yy (-δ) (t₀ - s) * uₓ (x₀ - δ) s) -
    (HK_yyy δ (t₀ - s) * u (x₀ + δ) s - HK_yyy (-δ) (t₀ - s) * u (x₀ - δ) s)
  have hibp_y : ∀ s ∈ Set.uIcc (t₀ - R₀) (t₀ - ε),
      (∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₓₓ (x₀ + y) s) =
      Bdry s + ∫ y in (-δ)..δ, HK_yyyy y (t₀ - s) * u (x₀ + y) s := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    have hs_pos : 0 < t₀ - s := by linarith [hs.2]
    have hs_Ioc : s ∈ Ioc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1_d : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => HK_yy z (t₀ - s)) (HK_yyy y (t₀ - s)) y :=
      fun y _ => HK_yy_hasDerivAt_y y (t₀ - s) hs_pos
    have h2_d : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => uₓ (x₀ + z) s) (uₓₓ (x₀ + y) s) y :=
      fun y _ => hasDerivAt_const_add_comp (hderiv_x (x₀ + y) s hs_Ioc).2
    have h1_int : IntervalIntegrable (fun y => HK_yyy y (t₀ - s)) volume (-δ) δ :=
      (continuousOn_curry_left hHKyyy_on hs).intervalIntegrable_of_Icc (by linarith)
    have h2_int : IntervalIntegrable (fun y => uₓₓ (x₀ + y) s) volume (-δ) δ :=
      (continuousOn_curry_left huxx_on hs).intervalIntegrable_of_Icc (by linarith)
    have step1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul h1_d h2_d h1_int h2_int
    have h3_d : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => HK_yyy z (t₀ - s)) (HK_yyyy y (t₀ - s)) y :=
      fun y _ => HK_yyy_hasDerivAt_y y (t₀ - s) hs_pos
    have h4_d : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => u (x₀ + z) s) (uₓ (x₀ + y) s) y :=
      fun y _ => hasDerivAt_const_add_comp (hderiv_x (x₀ + y) s hs_Ioc).1
    have h3_int : IntervalIntegrable (fun y => HK_yyyy y (t₀ - s)) volume (-δ) δ :=
      (continuousOn_curry_left hHKyyyy_on hs).intervalIntegrable_of_Icc (by linarith)
    have h4_int : IntervalIntegrable (fun y => uₓ (x₀ + y) s) volume (-δ) δ :=
      (continuousOn_curry_left hux_on hs).intervalIntegrable_of_Icc (by linarith)
    have step2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul h3_d h4_d h3_int h4_int
    rw [show x₀ + -δ = x₀ - δ by ring] at step1 step2
    dsimp only [Bdry]
    linarith
  have hBdry_cont : ContinuousOn Bdry (Icc (t₀ - R₀) (t₀ - ε)) := by
    have hprod_yux : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2) * uₓ (x₀ + p.1) p.2)
        (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) := hHKyy_on.mul hux_on
    have hprod_yu : ContinuousOn (fun p : ℝ × ℝ => HK_yyy p.1 (t₀ - p.2) * u (x₀ + p.1) p.2)
        (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) := hHKyyy_on.mul hu_on
    have h1 := continuousOn_curry_right hprod_yux (show δ ∈ Icc (-δ) δ by exact ⟨by linarith, le_rfl⟩)
    have h2 := continuousOn_curry_right hprod_yux (show -δ ∈ Icc (-δ) δ by exact ⟨le_rfl, by linarith⟩)
    have h3 := continuousOn_curry_right hprod_yu (show δ ∈ Icc (-δ) δ by exact ⟨by linarith, le_rfl⟩)
    have h4 := continuousOn_curry_right hprod_yu (show -δ ∈ Icc (-δ) δ by exact ⟨le_rfl, by linarith⟩)
    have h2' : ContinuousOn (fun s => HK_yy (-δ) (t₀ - s) * uₓ (x₀ - δ) s) (Icc (t₀ - R₀) (t₀ - ε)) := by
      simpa [show x₀ + -δ = x₀ - δ by ring] using h2
    have h4' : ContinuousOn (fun s => HK_yyy (-δ) (t₀ - s) * u (x₀ - δ) s) (Icc (t₀ - R₀) (t₀ - ε)) := by
      simpa [show x₀ + -δ = x₀ - δ by ring] using h4
    exact (h1.sub h2').sub (h3.sub h4')
  rw [intervalIntegral.integral_congr hibp_y]
  exact intervalIntegral.integral_add (hBdry_cont.intervalIntegrable_of_Icc (by linarith))
    ((continuousOn_intervalIntegral_left (by linarith) hprod_4).intervalIntegrable_of_Icc (by linarith))

lemma heat_ibp_eps_term {x₀ t₀ δ ε : ℝ} {u uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hux_c : ContinuousOn (fun y => uₓ (x₀ + y) (t₀ - ε)) (Icc (-δ) δ))
    (huxx_c : ContinuousOn (fun y => uₓₓ (x₀ + y) (t₀ - ε)) (Icc (-δ) δ))
    (hu_d : ∀ y, HasDerivAt (fun z => u z (t₀ - ε)) (uₓ y (t₀ - ε)) y)
    (hux_d : ∀ y, HasDerivAt (fun z => uₓ z (t₀ - ε)) (uₓₓ y (t₀ - ε)) y) :
    (∫ y in (-δ)..δ, HK_yy y ε * u (x₀ + y) (t₀ - ε)) =
      (HK_y δ ε * u (x₀ + δ) (t₀ - ε) - HK_y (-δ) ε * u (x₀ - δ) (t₀ - ε)) -
      (HK δ ε * uₓ (x₀ + δ) (t₀ - ε) - HK (-δ) ε * uₓ (x₀ - δ) (t₀ - ε)) +
      ∫ y in (-δ)..δ, HK y ε * uₓₓ (x₀ + y) (t₀ - ε) := by
  have hu_d' : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => u (x₀ + z) (t₀ - ε)) (uₓ (x₀ + y) (t₀ - ε)) y :=
    fun y _ => hasDerivAt_const_add_comp (hu_d (x₀ + y))
  have hHKy_d : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => HK_y z ε) (HK_yy y ε) y :=
    fun y _ => HK_y_hasDerivAt_y y ε hε
  have hHKyy_int : IntervalIntegrable (fun y => HK_yy y ε) volume (-δ) δ :=
    (show Continuous (fun y => HK_yy y ε) by unfold HK_yy; fun_prop).intervalIntegrable _ _
  have s1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d' hHKy_d
    (hux_c.intervalIntegrable_of_Icc (by linarith)) hHKyy_int
  have hux_d' : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => uₓ (x₀ + z) (t₀ - ε)) (uₓₓ (x₀ + y) (t₀ - ε)) y :=
    fun y _ => hasDerivAt_const_add_comp (hux_d (x₀ + y))
  have hHK_d : ∀ y ∈ Set.uIcc (-δ) δ, HasDerivAt (fun z => HK z ε) (HK_y y ε) y :=
    fun y _ => HK_hasDerivAt_y y ε hε
  have hHKy_int : IntervalIntegrable (fun y => HK_y y ε) volume (-δ) δ :=
    (show Continuous (fun y => HK_y y ε) by unfold HK_y; fun_prop).intervalIntegrable _ _
  have s2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hux_d' hHK_d
    (huxx_c.intervalIntegrable_of_Icc (by linarith)) hHKy_int
  have hcomm1 : (∫ y in (-δ)..δ, HK_yy y ε * u (x₀ + y) (t₀ - ε)) =
      ∫ y in (-δ)..δ, u (x₀ + y) (t₀ - ε) * HK_yy y ε :=
    intervalIntegral.integral_congr fun y _ => mul_comm _ _
  have hcomm2 : (∫ y in (-δ)..δ, HK y ε * uₓₓ (x₀ + y) (t₀ - ε)) =
      ∫ y in (-δ)..δ, uₓₓ (x₀ + y) (t₀ - ε) * HK y ε :=
    intervalIntegral.integral_congr fun y _ => mul_comm _ _
  rw [show x₀ + -δ = x₀ - δ by ring] at s1 s2
  rw [hcomm1, hcomm2, s1, s2]
  ring

lemma heat_ibp_identity {T x₀ t₀ δ R₀ ε : ℝ} {u uₜ uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hεR : ε < R₀) (hR₀t₀ : R₀ < t₀) (ht₀T : t₀ < T)
    (hu_cont : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Icc 0 T))
    (huₜ_cont : ContinuousOn (fun z : ℝ × ℝ => uₜ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (huₓ_cont : ContinuousOn (fun z : ℝ × ℝ => uₓ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (huₓₓ_cont : ContinuousOn (fun z : ℝ × ℝ => uₓₓ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (hsol : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = fCounter (u x t)) :
    (∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * fCounter (u (x₀ + y) s)) =
      (HK_y δ ε * u (x₀ + δ) (t₀ - ε) - HK_y (-δ) ε * u (x₀ - δ) (t₀ - ε)) -
      (HK δ ε * uₓ (x₀ + δ) (t₀ - ε) - HK (-δ) ε * uₓ (x₀ - δ) (t₀ - ε)) +
      (∫ y in (-δ)..δ, HK y ε * uₓₓ (x₀ + y) (t₀ - ε)) -
      (∫ y in (-δ)..δ, HK_yy y R₀ * u (x₀ + y) (t₀ - R₀)) -
      ∫ s in (t₀ - R₀)..(t₀ - ε),
        ((HK_yy δ (t₀ - s) * uₓ (x₀ + δ) s - HK_yy (-δ) (t₀ - s) * uₓ (x₀ - δ) s) -
         (HK_yyy δ (t₀ - s) * u (x₀ + δ) s - HK_yyy (-δ) (t₀ - s) * u (x₀ - δ) s)) := by
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (x₀ + p.1, p.2)) := by fun_prop
  have hsub_pos : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε),
      (x₀ + p.1, p.2) ∈ (Set.univ : Set ℝ) ×ˢ Ioc 0 T :=
    fun p hp => ⟨Set.mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsub_cc : ∀ p ∈ Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε),
      (x₀ + p.1, p.2) ∈ (Set.univ : Set ℝ) ×ˢ Icc 0 T :=
    fun p hp => ⟨Set.mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hu_on : ContinuousOn (fun p : ℝ × ℝ => u (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    hu_cont.comp hmap_cont.continuousOn hsub_cc
  have hut_on : ContinuousOn (fun p : ℝ × ℝ => uₜ (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    huₜ_cont.comp hmap_cont.continuousOn hsub_pos
  have hux_on : ContinuousOn (fun p : ℝ × ℝ => uₓ (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    huₓ_cont.comp hmap_cont.continuousOn hsub_pos
  have huxx_on : ContinuousOn (fun p : ℝ × ℝ => uₓₓ (x₀ + p.1) p.2) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    huₓₓ_cont.comp hmap_cont.continuousOn hsub_pos
  have hHKyy_on : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2)) (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) :=
    HK_yy_continuousOn_sub (by linarith)
  have hprod_t : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2) * uₜ (x₀ + p.1) p.2)
      (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) := hHKyy_on.mul hut_on
  have hprod_xx : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 (t₀ - p.2) * uₓₓ (x₀ + p.1) p.2)
      (Icc (-δ) δ ×ˢ Icc (t₀ - R₀) (t₀ - ε)) := hHKyy_on.mul huxx_on
  have hpde_eq : (∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * fCounter (u (x₀ + y) s)) =
      (∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₜ (x₀ + y) s) -
      (∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₓₓ (x₀ + y) s) := by
    have hcongr_s : ∀ s ∈ Set.uIcc (t₀ - R₀) (t₀ - ε),
        (∫ y in (-δ)..δ, HK_yy y (t₀ - s) * fCounter (u (x₀ + y) s)) =
        (∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₜ (x₀ + y) s) -
        (∫ y in (-δ)..δ, HK_yy y (t₀ - s) * uₓₓ (x₀ + y) s) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hs_Ioc : s ∈ Ioc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hcongr_y : ∀ y ∈ Set.uIcc (-δ) δ,
          HK_yy y (t₀ - s) * fCounter (u (x₀ + y) s) =
          HK_yy y (t₀ - s) * uₜ (x₀ + y) s - HK_yy y (t₀ - s) * uₓₓ (x₀ + y) s := by
        intro y _; rw [← (hsol (x₀ + y) s hs_Ioc).2.2.2]; ring
      rw [intervalIntegral.integral_congr hcongr_y]
      exact intervalIntegral.integral_sub
        ((continuousOn_curry_left hprod_t hs).intervalIntegrable_of_Icc (by linarith))
        ((continuousOn_curry_left hprod_xx hs).intervalIntegrable_of_Icc (by linarith))
    rw [intervalIntegral.integral_congr hcongr_s]
    exact intervalIntegral.integral_sub
      ((continuousOn_intervalIntegral_left (by linarith) hprod_t).intervalIntegrable_of_Icc (by linarith))
      ((continuousOn_intervalIntegral_left (by linarith) hprod_xx).intervalIntegrable_of_Icc (by linarith))
  have ht_eq := heat_ibp_time_term hδ hε hεR hR₀t₀ ht₀T hu_on hut_on (fun x t ht => (hsol x t ht).1)
  have hx_eq := heat_ibp_space_term hδ hε hεR hR₀t₀ ht₀T hu_on hux_on huxx_on
    (fun x t ht => ⟨(hsol x t ht).2.1, (hsol x t ht).2.2.1⟩)
  have htε_mem : t₀ - ε ∈ Icc (t₀ - R₀) (t₀ - ε) := ⟨by linarith, le_rfl⟩
  have htε_Ioc : t₀ - ε ∈ Ioc 0 T := ⟨by linarith, by linarith⟩
  have heps_eq := heat_ibp_eps_term hδ hε
    (continuousOn_curry_left hux_on htε_mem) (continuousOn_curry_left huxx_on htε_mem)
    (fun y => (hsol y (t₀ - ε) htε_Ioc).2.1) (fun y => (hsol y (t₀ - ε) htε_Ioc).2.2.1)
  rw [hpde_eq, ht_eq, hx_eq, heps_eq]
  ring

lemma heat_ibp_upper_bound {T x₀ t₀ δ R₀ : ℝ} {u uₜ uₓ uₓₓ : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hR₀t₀ : R₀ < t₀) (ht₀T : t₀ < T)
    (hu_cont : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Icc 0 T))
    (huₜ_cont : ContinuousOn (fun z : ℝ × ℝ => uₜ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (huₓ_cont : ContinuousOn (fun z : ℝ × ℝ => uₓ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (huₓₓ_cont : ContinuousOn (fun z : ℝ × ℝ => uₓₓ z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Ioc 0 T))
    (hsol : ∀ x : ℝ, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = fCounter (u x t)) :
    ∃ C_up : ℝ, ∀ ε ∈ Ioo 0 R₀,
      (∫ τ in ε..R₀, ∫ y in (-δ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ))) ≤ C_up := by
  have hcomp_box : IsCompact (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (t₀ - R₀) t₀) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub_pos : Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (t₀ - R₀) t₀ ⊆ (Set.univ : Set ℝ) ×ˢ Ioc 0 T :=
    Set.prod_mono (subset_univ _) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hsub_cc : Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (t₀ - R₀) t₀ ⊆ (Set.univ : Set ℝ) ×ˢ Icc 0 T :=
    Set.prod_mono (subset_univ _) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨M₀, hM₀⟩ := hcomp_box.exists_bound_of_continuousOn (hu_cont.mono hsub_cc)
  obtain ⟨M₁, hM₁⟩ := hcomp_box.exists_bound_of_continuousOn (huₓ_cont.mono hsub_pos)
  obtain ⟨M₂, hM₂⟩ := hcomp_box.exists_bound_of_continuousOn (huₓₓ_cont.mono hsub_pos)
  set M : ℝ := max 1 (max M₀ (max M₁ M₂))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbdd_u : ∀ y ∈ Icc (-δ) δ, ∀ s ∈ Icc (t₀ - R₀) t₀, |u (x₀ + y) s| ≤ M := by
    intro y hy s hs
    have := hM₀ (x₀ + y, s) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hs⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
  have hbdd_ux : ∀ y ∈ Icc (-δ) δ, ∀ s ∈ Icc (t₀ - R₀) t₀, |uₓ (x₀ + y) s| ≤ M := by
    intro y hy s hs
    have := hM₁ (x₀ + y, s) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hs⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hbdd_uxx : ∀ y ∈ Icc (-δ) δ, ∀ s ∈ Icc (t₀ - R₀) t₀, |uₓₓ (x₀ + y) s| ≤ M := by
    intro y hy s hs
    have := hM₂ (x₀ + y, s) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hs⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨Cb, hCb, hCb_spec⟩ := HK_bdry_bounds hδ
  set Term2 : ℝ := ∫ y in (-δ)..δ, HK_yy y R₀ * u (x₀ + y) (t₀ - R₀)
  refine ⟨M * (2 * Real.pi) + 4 * Cb * M + |Term2| + 4 * Cb * M * R₀, fun ε hε => ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < R₀ := hε.2
  have hcov : (∫ τ in ε..R₀, ∫ y in (-δ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ))) =
      ∫ s in (t₀ - R₀)..(t₀ - ε), ∫ y in (-δ)..δ, HK_yy y (t₀ - s) * fCounter (u (x₀ + y) s) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun τ => ∫ y in (-δ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ))) t₀
      (a := t₀ - R₀) (b := t₀ - ε)
    have h1 : t₀ - (t₀ - ε) = ε := by ring
    have h2 : t₀ - (t₀ - R₀) = R₀ := by ring
    rw [h1, h2] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [sub_sub_cancel]
  rw [hcov, heat_ibp_identity hδ hε_pos hε_lt hR₀t₀ ht₀T hu_cont huₜ_cont huₓ_cont huₓₓ_cont hsol]
  have h1_bound : (∫ y in (-δ)..δ, HK y ε * uₓₓ (x₀ + y) (t₀ - ε)) ≤ M * (2 * Real.pi) := by
    have hcont_l : ContinuousOn (fun y => HK y ε * uₓₓ (x₀ + y) (t₀ - ε)) (Icc (-δ) δ) := by
      have hHK_c : Continuous (fun y => HK y ε) := by unfold HK; fun_prop
      have hmap : Continuous (fun y : ℝ => (x₀ + y, t₀ - ε)) := by fun_prop
      exact hHK_c.continuousOn.mul (huₓₓ_cont.comp hmap.continuousOn
        (fun y _ => ⟨Set.mem_univ _, by linarith, by linarith⟩))
    have hcont_r : Continuous (fun y => M * HK y ε) := by unfold HK; fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (hcont_l.intervalIntegrable_of_Icc (by linarith)) (hcont_r.intervalIntegrable _ _)
      fun y hy => by
        have hHK_nn : 0 ≤ HK y ε := by unfold HK; positivity
        have huxx_le : uₓₓ (x₀ + y) (t₀ - ε) ≤ M := (abs_le.mp (hbdd_uxx y hy (t₀ - ε) ⟨by linarith, by linarith⟩)).2
        have := mul_le_mul_of_nonneg_left huxx_le hHK_nn
        linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left (integral_HK_le_two_pi hδ hε_pos) hM_pos.le)
  have hbdry_eps := hCb_spec ε hε_pos
  have h2_bound : (HK_y δ ε * u (x₀ + δ) (t₀ - ε) - HK_y (-δ) ε * u (x₀ - δ) (t₀ - ε)) -
      (HK δ ε * uₓ (x₀ + δ) (t₀ - ε) - HK (-δ) ε * uₓ (x₀ - δ) (t₀ - ε)) ≤ 4 * Cb * M := by
    have ha : |HK_y δ ε * u (x₀ + δ) (t₀ - ε)| ≤ Cb * M := by
      rw [abs_mul]; exact mul_le_mul hbdry_eps.2.2.1 (hbdd_u δ ⟨by linarith, le_rfl⟩ (t₀ - ε) ⟨by linarith, by linarith⟩) (abs_nonneg _) hCb
    have hb : |HK_y (-δ) ε * u (x₀ - δ) (t₀ - ε)| ≤ Cb * M := by
      rw [abs_mul]
      have hu := hbdd_u (-δ) ⟨le_rfl, by linarith⟩ (t₀ - ε) ⟨by linarith, by linarith⟩
      rw [show x₀ + -δ = x₀ - δ by ring] at hu
      exact mul_le_mul hbdry_eps.2.2.2.1 hu (abs_nonneg _) hCb
    have hc : |HK δ ε * uₓ (x₀ + δ) (t₀ - ε)| ≤ Cb * M := by
      rw [abs_mul]; exact mul_le_mul hbdry_eps.1 (hbdd_ux δ ⟨by linarith, le_rfl⟩ (t₀ - ε) ⟨by linarith, by linarith⟩) (abs_nonneg _) hCb
    have hd : |HK (-δ) ε * uₓ (x₀ - δ) (t₀ - ε)| ≤ Cb * M := by
      rw [abs_mul]
      have hux := hbdd_ux (-δ) ⟨le_rfl, by linarith⟩ (t₀ - ε) ⟨by linarith, by linarith⟩
      rw [show x₀ + -δ = x₀ - δ by ring] at hux
      exact mul_le_mul hbdry_eps.2.1 hux (abs_nonneg _) hCb
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hc).1, (abs_le.mp hd).2]
  set Bdry : ℝ → ℝ := fun s =>
    (HK_yy δ (t₀ - s) * uₓ (x₀ + δ) s - HK_yy (-δ) (t₀ - s) * uₓ (x₀ - δ) s) -
    (HK_yyy δ (t₀ - s) * u (x₀ + δ) s - HK_yyy (-δ) (t₀ - s) * u (x₀ - δ) s)
  have h3_bound : |∫ s in (t₀ - R₀)..(t₀ - ε), Bdry s| ≤ 4 * Cb * M * R₀ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * Cb * M)
      (a := t₀ - R₀) (b := t₀ - ε) (f := Bdry) ?_
    · rw [Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < (t₀ - ε) - (t₀ - R₀))] at hnorm
      have hlen : (t₀ - ε) - (t₀ - R₀) ≤ R₀ := by linarith
      exact le_trans hnorm (mul_le_mul_of_nonneg_left hlen (by positivity))
    · intro s hs
      rw [Set.uIoc_of_le (by linarith)] at hs
      have hs_Icc : s ∈ Icc (t₀ - R₀) t₀ := ⟨hs.1.le, by linarith [hs.2]⟩
      have hcb := hCb_spec (t₀ - s) (by linarith [hs.2])
      have ha : |HK_yy δ (t₀ - s) * uₓ (x₀ + δ) s| ≤ Cb * M := by
        rw [abs_mul]; exact mul_le_mul hcb.2.2.2.2.1 (hbdd_ux δ ⟨by linarith, le_rfl⟩ s hs_Icc) (abs_nonneg _) hCb
      have hb : |HK_yy (-δ) (t₀ - s) * uₓ (x₀ - δ) s| ≤ Cb * M := by
        rw [abs_mul]
        have hux := hbdd_ux (-δ) ⟨le_rfl, by linarith⟩ s hs_Icc
        rw [show x₀ + -δ = x₀ - δ by ring] at hux
        exact mul_le_mul hcb.2.2.2.2.2.1 hux (abs_nonneg _) hCb
      have hc : |HK_yyy δ (t₀ - s) * u (x₀ + δ) s| ≤ Cb * M := by
        rw [abs_mul]; exact mul_le_mul hcb.2.2.2.2.2.2.1 (hbdd_u δ ⟨by linarith, le_rfl⟩ s hs_Icc) (abs_nonneg _) hCb
      have hd : |HK_yyy (-δ) (t₀ - s) * u (x₀ - δ) s| ≤ Cb * M := by
        rw [abs_mul]
        have hu := hbdd_u (-δ) ⟨le_rfl, by linarith⟩ s hs_Icc
        rw [show x₀ + -δ = x₀ - δ by ring] at hu
        exact mul_le_mul hcb.2.2.2.2.2.2.2 hu (abs_nonneg _) hCb
      rw [Real.norm_eq_abs]
      dsimp [Bdry]
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2,
        (abs_le.mp hc).1, (abs_le.mp hc).2, (abs_le.mp hd).1, (abs_le.mp hd).2]
  linarith [neg_abs_le Term2, (abs_le.mp h3_bound).1]

/-! ### Singular integral lower bound and divergence -/

lemma singular_integral_lower_bound {T x₀ t₀ δ R₀ L : ℝ} {k : ℕ} {u : ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hR₀t₀ : R₀ < t₀) (ht₀T : t₀ < T) (hL : 2 < L)
    (hu_cont : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) ((Set.univ : Set ℝ) ×ˢ Icc 0 T))
    (hgeom : ∀ τ ∈ Ioc 0 R₀, 2 * L * Real.sqrt τ ≤ δ ∧ τ / 2 ≤ Real.exp (-2))
    (htaylor : ∀ τ ∈ Ioc 0 R₀,
      u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) < qSeq k ∧
      (∀ y ∈ Icc 0 (Real.sqrt (2 * τ)), u (x₀ + y) (t₀ - τ) ≤ u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ)) ∧
      (∀ y ∈ Icc (Real.sqrt (2 * τ)) δ, u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ) ≤ u (x₀ + y) (t₀ - τ)) ∧
      (∀ y ∈ Icc (-Real.sqrt (2 * τ)) 0, u (x₀ + y) (t₀ - τ) ≤ u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ)) ∧
      (∀ y ∈ Icc (-δ) (-Real.sqrt (2 * τ)), u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ) ≤ u (x₀ + y) (t₀ - τ)) ∧
      (∀ y ∈ Icc (L * Real.sqrt τ) (2 * L * Real.sqrt τ), τ / 2 ≤ u (x₀ + y) (t₀ - τ) - qSeq k)) :
    ∃ c₀ C_err : ℝ, 0 < c₀ ∧ ∀ ε ∈ Ioo 0 R₀,
      c₀ * (Real.log (-Real.log (ε / 2)) - Real.log (-Real.log (R₀ / 2))) - C_err ≤
        ∫ τ in ε..R₀, ∫ y in (-δ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ)) := by
  obtain ⟨Cb, hCb, hCb_spec⟩ := HK_bdry_bounds hδ
  have hL2 : 0 < L ^ 2 - 2 := by nlinarith only [hL]
  set c₀ : ℝ := (1 / 2 : ℝ) ^ k * L * (L ^ 2 - 2) * Real.exp (-(L ^ 2)) / 4
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, 4 * Cb * R₀, hc₀_pos, fun ε hε => ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < R₀ := hε.2
  -- Pointwise lower bound on the inner integral for each τ ∈ [ε, R₀]
  have hinner : ∀ τ ∈ Icc ε R₀,
      c₀ / (τ * (-Real.log (τ / 2))) - 4 * Cb ≤
        ∫ y in (-δ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ)) := by
    intro τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le hε_pos hτ.1
    have hτ_Ioc : τ ∈ Ioc 0 R₀ := ⟨hτ_pos, hτ.2⟩
    obtain ⟨h2L_le_δ, hτ_half_le⟩ := hgeom τ hτ_Ioc
    obtain ⟨hMp_lt, hpos_lo, hpos_hi, hneg_lo, hneg_hi, hband⟩ := htaylor τ hτ_Ioc
    set Mp : ℝ := u (x₀ + Real.sqrt (2 * τ)) (t₀ - τ)
    set Mm : ℝ := u (x₀ - Real.sqrt (2 * τ)) (t₀ - τ)
    have hu_c : ContinuousOn (fun y => u (x₀ + y) (t₀ - τ)) (Icc (-δ) δ) :=
      hu_cont.comp (show Continuous (fun y : ℝ => (x₀ + y, t₀ - τ)) by fun_prop).continuousOn
        (fun y _ => ⟨Set.mem_univ _, by linarith [hτ.2], by linarith [hτ_pos]⟩)
    have hHKyy_c : Continuous (fun y => HK_yy y τ) := by unfold HK_yy; fun_prop
    have hf_c : ContinuousOn (fun y => fCounter (u (x₀ + y) (t₀ - τ))) (Icc (-δ) δ) :=
      fCounter_continuous.comp_continuousOn hu_c
    have hprod_c : ContinuousOn (fun y => HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ))) (Icc (-δ) δ) :=
      hHKyy_c.continuousOn.mul hf_c
    -- Split [-δ, δ] = [-δ, 0] + [0, δ]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hprod_c.mono (Icc_subset_Icc_right hδ.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hprod_c.mono (Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hδ.le)).symm
    rw [hsplit]
    -- Sign of HK_yy y τ
    have hHKyy_sign_neg : ∀ y : ℝ, |y| ≤ Real.sqrt (2 * τ) → HK_yy y τ ≤ 0 := by
      intro y hy
      unfold HK_yy
      have hsq : y ^ 2 ≤ 2 * τ := by
        calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
          _ ≤ (Real.sqrt (2 * τ)) ^ 2 := by nlinarith only [hy, abs_nonneg y, Real.sqrt_nonneg (2 * τ)]
          _ = 2 * τ := Real.sq_sqrt (by linarith)
      have hnum : y ^ 2 - 2 * τ ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)) (Real.exp_pos _).le
    have hHKyy_sign_pos : ∀ y : ℝ, Real.sqrt (2 * τ) ≤ |y| → 0 ≤ HK_yy y τ := by
      intro y hy
      unfold HK_yy
      have hsq : 2 * τ ≤ y ^ 2 := by
        calc 2 * τ = (Real.sqrt (2 * τ)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ ≤ |y| ^ 2 := by nlinarith only [hy, Real.sqrt_nonneg (2 * τ)]
          _ = y ^ 2 := sq_abs y
      have hnum : 0 ≤ y ^ 2 - 2 * τ := by linarith
      exact mul_nonneg (div_nonneg hnum (by positivity)) (Real.exp_pos _).le
    -- Left half [-δ, 0] ≥ -2 * Cb
    have hleft_ge : -(2 * Cb) ≤ ∫ y in (-δ)..0, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ)) := by
      have hrew : (∫ y in (-δ)..0, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ))) =
          (∫ y in (-δ)..0, HK_yy y τ * (fCounter (u (x₀ + y) (t₀ - τ)) - fCounter Mm)) +
          fCounter Mm * (∫ y in (-δ)..0, HK_yy y τ) := by
        have hc1 : ContinuousOn (fun y => HK_yy y τ * (fCounter (u (x₀ + y) (t₀ - τ)) - fCounter Mm)) (Icc (-δ) 0) :=
          hHKyy_c.continuousOn.mul ((hf_c.mono (Icc_subset_Icc_right hδ.le)).sub continuousOn_const)
        have hc2 : ContinuousOn (fun y => fCounter Mm * HK_yy y τ) (Icc (-δ) 0) :=
          continuousOn_const.mul hHKyy_c.continuousOn
        rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc (by linarith))
              (hc2.intervalIntegrable_of_Icc (by linarith))]
        refine intervalIntegral.integral_congr fun y _ => by ring
      rw [hrew]
      have hnonneg : 0 ≤ ∫ y in (-δ)..0, HK_yy y τ * (fCounter (u (x₀ + y) (t₀ - τ)) - fCounter Mm) := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro y hy
        by_cases hcase : -Real.sqrt (2 * τ) ≤ y
        · have hK : HK_yy y τ ≤ 0 := hHKyy_sign_neg y (by rw [abs_of_nonpos hy.2]; linarith)
          have hf : fCounter (u (x₀ + y) (t₀ - τ)) ≤ fCounter Mm := fCounter_monotone (hneg_lo y ⟨hcase, hy.2⟩)
          exact mul_nonneg_of_nonpos_of_nonpos hK (by linarith)
        · push Not at hcase
          have hK : 0 ≤ HK_yy y τ := hHKyy_sign_pos y (by rw [abs_of_nonpos hy.2]; linarith)
          have hf : fCounter Mm ≤ fCounter (u (x₀ + y) (t₀ - τ)) := fCounter_monotone (hneg_hi y ⟨hy.1, hcase.le⟩)
          exact mul_nonneg hK (by linarith)
      have hftc : (∫ y in (-δ)..0, HK_yy y τ) = HK_y 0 τ - HK_y (-δ) τ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => HK_y_hasDerivAt_y y τ hτ_pos)
          (hHKyy_c.intervalIntegrable _ _)
      have hHKy0 : HK_y 0 τ = 0 := by simp [HK_y]
      rw [hftc, hHKy0, zero_sub]
      have hcb := (hCb_spec τ hτ_pos).2.2.2.1
      have hf_ge := fCounter_ge_one Mm
      have hf_le := fCounter_le_two Mm
      have hmul : -(2 * Cb) ≤ fCounter Mm * (-HK_y (-δ) τ) := by
        have h1 : -Cb ≤ -HK_y (-δ) τ := by linarith [(abs_le.mp hcb).2]
        nlinarith only [h1, hf_ge, hf_le, hCb]
      linarith
    -- Right half [0, δ] ≥ c₀ / (τ * (-log(τ/2))) - 2 * Cb
    have hright_ge : c₀ / (τ * (-Real.log (τ / 2))) - 2 * Cb ≤
        ∫ y in (0 : ℝ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ)) := by
      set fk : ℝ → ℝ := fun w => fCounter w - (1 / 2 : ℝ) ^ k * psi (w - qSeq k)
      have hfk_mono : Monotone fk := fCounter_sub_term_monotone k
      have hfk_c : ContinuousOn (fun y => fk (u (x₀ + y) (t₀ - τ))) (Icc 0 δ) :=
        (hf_c.mono (Icc_subset_Icc_left (by linarith))).sub
          (continuousOn_const.mul ((psi_continuous.comp (continuous_id.sub continuous_const)).comp_continuousOn
            (hu_c.mono (Icc_subset_Icc_left (by linarith)))))
      have hpsi_c : ContinuousOn (fun y => psi (u (x₀ + y) (t₀ - τ) - qSeq k)) (Icc 0 δ) :=
        (psi_continuous.comp (continuous_id.sub continuous_const)).comp_continuousOn
          (hu_c.mono (Icc_subset_Icc_left (by linarith)))
      have hrew : (∫ y in (0 : ℝ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ))) =
          (∫ y in (0 : ℝ)..δ, HK_yy y τ * (fk (u (x₀ + y) (t₀ - τ)) - fk Mp)) +
          (1 / 2 : ℝ) ^ k * (∫ y in (0 : ℝ)..δ, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k)) +
          fCounter Mp * (∫ y in (0 : ℝ)..δ, HK_yy y τ) := by
        have hc1 : ContinuousOn (fun y => HK_yy y τ * (fk (u (x₀ + y) (t₀ - τ)) - fk Mp)) (Icc 0 δ) :=
          hHKyy_c.continuousOn.mul (hfk_c.sub continuousOn_const)
        have hc2 : ContinuousOn (fun y => (1 / 2 : ℝ) ^ k * (HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k))) (Icc 0 δ) :=
          continuousOn_const.mul (hHKyy_c.continuousOn.mul hpsi_c)
        have hc3 : ContinuousOn (fun y => fCounter Mp * HK_yy y τ) (Icc 0 δ) :=
          continuousOn_const.mul hHKyy_c.continuousOn
        have hc12 : ContinuousOn (fun y => HK_yy y τ * (fk (u (x₀ + y) (t₀ - τ)) - fk Mp) +
            (1 / 2 : ℝ) ^ k * (HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k))) (Icc 0 δ) :=
          hc1.add hc2
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hδ.le) (hc2.intervalIntegrable_of_Icc hδ.le),
            ← intervalIntegral.integral_add (hc12.intervalIntegrable_of_Icc hδ.le) (hc3.intervalIntegrable_of_Icc hδ.le)]
        refine intervalIntegral.integral_congr fun y _ => ?_
        have hpsi_Mp : psi (Mp - qSeq k) = 0 := psi_of_nonpos (by linarith)
        dsimp [fk]
        rw [hpsi_Mp, mul_zero, sub_zero]
        ring
      rw [hrew]
      have hpart1_nn : 0 ≤ ∫ y in (0 : ℝ)..δ, HK_yy y τ * (fk (u (x₀ + y) (t₀ - τ)) - fk Mp) := by
        apply intervalIntegral.integral_nonneg hδ.le
        intro y hy
        by_cases hcase : y ≤ Real.sqrt (2 * τ)
        · have hK : HK_yy y τ ≤ 0 := hHKyy_sign_neg y (by rw [abs_of_nonneg hy.1]; exact hcase)
          have hfm : fk (u (x₀ + y) (t₀ - τ)) ≤ fk Mp := hfk_mono (hpos_lo y ⟨hy.1, hcase⟩)
          exact mul_nonneg_of_nonpos_of_nonpos hK (by linarith)
        · push Not at hcase
          have hK : 0 ≤ HK_yy y τ := hHKyy_sign_pos y (by rw [abs_of_nonneg hy.1]; exact hcase.le)
          have hfm : fk Mp ≤ fk (u (x₀ + y) (t₀ - τ)) := hfk_mono (hpos_hi y ⟨hcase.le, hy.2⟩)
          exact mul_nonneg hK (by linarith)
      have hpart3_ge : -(2 * Cb) ≤ fCounter Mp * (∫ y in (0 : ℝ)..δ, HK_yy y τ) := by
        have hftc : (∫ y in (0 : ℝ)..δ, HK_yy y τ) = HK_y δ τ - HK_y 0 τ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => HK_y_hasDerivAt_y y τ hτ_pos)
            (hHKyy_c.intervalIntegrable _ _)
        have hHKy0 : HK_y 0 τ = 0 := by simp [HK_y]
        rw [hftc, hHKy0, sub_zero]
        have hcb := (hCb_spec τ hτ_pos).2.2.1
        have hf_ge := fCounter_ge_one Mp
        have hf_le := fCounter_le_two Mp
        have h1 : -Cb ≤ HK_y δ τ := (abs_le.mp hcb).1
        nlinarith only [h1, hf_ge, hf_le, hCb]
      -- Part 2: drop outside [L√τ, 2L√τ]
      have hpsi_pt_nn : ∀ y ∈ Icc 0 δ, 0 ≤ HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k) := by
        intro y hy
        by_cases hcase : y ≤ Real.sqrt (2 * τ)
        · have hle : u (x₀ + y) (t₀ - τ) ≤ Mp := hpos_lo y ⟨hy.1, hcase⟩
          have hpsi0 : psi (u (x₀ + y) (t₀ - τ) - qSeq k) = 0 := psi_of_nonpos (by linarith)
          rw [hpsi0, mul_zero]
        · push Not at hcase
          have hK : 0 ≤ HK_yy y τ := hHKyy_sign_pos y (by rw [abs_of_nonneg hy.1]; exact hcase.le)
          exact mul_nonneg hK (psi_nonneg _)
      set a₁ : ℝ := L * Real.sqrt τ
      set a₂ : ℝ := 2 * L * Real.sqrt τ
      have ha1_nn : 0 ≤ a₁ := by positivity
      have ha1_le_a2 : a₁ ≤ a₂ := by dsimp [a₁, a₂]; nlinarith only [hL, Real.sqrt_nonneg τ]
      have hprod_psi_c : ContinuousOn (fun y => HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k)) (Icc 0 δ) :=
        hHKyy_c.continuousOn.mul hpsi_c
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hprod_psi_c.mono (Icc_subset_Icc_right (le_trans ha1_le_a2 h2L_le_δ)) |>.intervalIntegrable_of_Icc ha1_nn)
        (hprod_psi_c.mono (Icc_subset_Icc_left ha1_nn) |>.intervalIntegrable_of_Icc (le_trans ha1_le_a2 h2L_le_δ))).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hprod_psi_c.mono (Icc_subset_Icc ha1_nn h2L_le_δ) |>.intervalIntegrable_of_Icc ha1_le_a2)
        (hprod_psi_c.mono (Icc_subset_Icc_left (le_trans ha1_nn ha1_le_a2)) |>.intervalIntegrable_of_Icc h2L_le_δ)).symm
      have hi1_nn : 0 ≤ ∫ y in (0 : ℝ)..a₁, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k) :=
        intervalIntegral.integral_nonneg ha1_nn fun y hy =>
          hpsi_pt_nn y ⟨hy.1, le_trans hy.2 (le_trans ha1_le_a2 h2L_le_δ)⟩
      have hi3_nn : 0 ≤ ∫ y in a₂..δ, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k) :=
        intervalIntegral.integral_nonneg h2L_le_δ fun y hy =>
          hpsi_pt_nn y ⟨le_trans (le_trans ha1_nn ha1_le_a2) hy.1, hy.2⟩
      have hband_ge : (L * (L ^ 2 - 2) * Real.exp (-(L ^ 2)) / 4) / (τ * (-Real.log (τ / 2))) ≤
          ∫ y in a₁..a₂, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k) := by
        set Kmin : ℝ := ((L ^ 2 - 2) * Real.exp (-(L ^ 2)) / (4 * τ * Real.sqrt τ)) * (1 / (-Real.log (τ / 2)))
        have hlog_pos : 0 < -Real.log (τ / 2) := by
          have h1 : Real.log (τ / 2) ≤ -2 := by
            calc Real.log (τ / 2) ≤ Real.log (Real.exp (-2)) := Real.log_le_log (by positivity) hτ_half_le
              _ = -2 := Real.log_exp (-2)
          linarith
        have hpt : ∀ y ∈ Icc a₁ a₂, Kmin ≤ HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k) := by
          intro y hy
          have hy_sq_lo : L ^ 2 * τ ≤ y ^ 2 := by
            calc L ^ 2 * τ = a₁ ^ 2 := by dsimp [a₁]; rw [mul_pow, Real.sq_sqrt hτ_pos.le]
              _ ≤ y ^ 2 := by nlinarith only [hy.1, ha1_nn]
          have hy_sq_hi : y ^ 2 ≤ 4 * L ^ 2 * τ := by
            calc y ^ 2 ≤ a₂ ^ 2 := by nlinarith only [hy.2, hy.1, ha1_nn]
              _ = 4 * L ^ 2 * τ := by dsimp [a₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hτ_pos.le]; ring
          have hHK_lo : (L ^ 2 - 2) * Real.exp (-(L ^ 2)) / (4 * τ * Real.sqrt τ) ≤ HK_yy y τ := by
            unfold HK_yy
            have hnum : (L ^ 2 - 2) * τ ≤ y ^ 2 - 2 * τ := by
              rw [sub_mul]; linarith
            have hexp_lo : Real.exp (-(L ^ 2)) ≤ Real.exp (-(y ^ 2) / (4 * τ)) := by
              apply Real.exp_le_exp.mpr
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * τ)]
              linarith
            have hfrac : (L ^ 2 - 2) / (4 * τ * Real.sqrt τ) ≤ (y ^ 2 - 2 * τ) / (4 * τ ^ 2 * Real.sqrt τ) := by
              have hrew : (L ^ 2 - 2) / (4 * τ * Real.sqrt τ) = ((L ^ 2 - 2) * τ) / (4 * τ ^ 2 * Real.sqrt τ) := by
                have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
                field_simp [hτ_pos.ne', hs]
              rw [hrew]
              exact div_le_div_of_nonneg_right hnum (by positivity)
            have hfrac_nn : 0 ≤ (y ^ 2 - 2 * τ) / (4 * τ ^ 2 * Real.sqrt τ) :=
              le_trans (div_nonneg hL2.le (by positivity)) hfrac
            have hmul := mul_le_mul hfrac hexp_lo (Real.exp_pos _).le hfrac_nn
            have : (L ^ 2 - 2) * Real.exp (-(L ^ 2)) / (4 * τ * Real.sqrt τ) =
                (L ^ 2 - 2) / (4 * τ * Real.sqrt τ) * Real.exp (-(L ^ 2)) := by ring
            linarith
          have hpsi_lo : 1 / (-Real.log (τ / 2)) ≤ psi (u (x₀ + y) (t₀ - τ) - qSeq k) := by
            rw [← psi_of_Ioc (by positivity) hτ_half_le]
            exact psi_monotone (hband y hy)
          exact mul_le_mul hHK_lo hpsi_lo (by positivity) (le_trans (by positivity) hHK_lo)
        have hmono := intervalIntegral.integral_mono_on (μ := volume) ha1_le_a2
          intervalIntegrable_const
          ((hprod_psi_c.mono (Icc_subset_Icc ha1_nn h2L_le_δ)).intervalIntegrable_of_Icc ha1_le_a2)
          hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hcalc : (a₂ - a₁) * Kmin =
            (L * (L ^ 2 - 2) * Real.exp (-(L ^ 2)) / 4) / (τ * (-Real.log (τ / 2))) := by
          dsimp [a₁, a₂, Kmin]
          have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
          field_simp [hτ_pos.ne', hs, hlog_pos.ne']
          ring
        linarith
      have hpart2_ge : c₀ / (τ * (-Real.log (τ / 2))) ≤
          (1 / 2 : ℝ) ^ k * ∫ y in (0 : ℝ)..δ, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k) := by
        rw [hsplit1, hsplit2]
        have h1 : (∫ y in a₁..a₂, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k)) ≤
            (∫ y in (0 : ℝ)..a₁, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k)) +
            ((∫ y in a₁..a₂, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k)) +
             (∫ y in a₂..δ, HK_yy y τ * psi (u (x₀ + y) (t₀ - τ) - qSeq k))) := by linarith
        have h2 := mul_le_mul_of_nonneg_left (le_trans hband_ge h1) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
        have h3 : (1 / 2 : ℝ) ^ k * ((L * (L ^ 2 - 2) * Real.exp (-(L ^ 2)) / 4) / (τ * (-Real.log (τ / 2)))) =
            c₀ / (τ * (-Real.log (τ / 2))) := by dsimp [c₀]; ring
        linarith
      linarith
    linarith
  -- Integrate the lower bound over τ ∈ [ε, R₀]
  have hcont_lo : ContinuousOn (fun τ => c₀ / (τ * (-Real.log (τ / 2))) - 4 * Cb) (Icc ε R₀) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine continuousOn_id.mul (ContinuousOn.neg ?_)
      refine (Real.continuousOn_log.comp (continuousOn_id.div_const 2) ?_)
      intro τ hτ
      have hτ_pos : 0 < τ := lt_of_lt_of_le hε_pos hτ.1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (show (0 : ℝ) < τ / 2 by positivity).ne'
    · intro τ hτ
      have hτ_pos : 0 < τ := lt_of_lt_of_le hε_pos hτ.1
      have hτ_le : τ / 2 ≤ Real.exp (-2) := (hgeom τ ⟨hτ_pos, hτ.2⟩).2
      have hlog : Real.log (τ / 2) ≤ -2 := by
        calc Real.log (τ / 2) ≤ Real.log (Real.exp (-2)) := Real.log_le_log (by positivity) hτ_le
          _ = -2 := Real.log_exp (-2)
      have : 0 < -Real.log (τ / 2) := by linarith
      positivity
  have hcont_hi : ContinuousOn (fun τ => ∫ y in (-δ)..δ, HK_yy y τ * fCounter (u (x₀ + y) (t₀ - τ))) (Icc ε R₀) := by
    have hprod : ContinuousOn (fun p : ℝ × ℝ => HK_yy p.1 p.2 * fCounter (u (x₀ + p.1) (t₀ - p.2)))
        (Icc (-δ) δ ×ˢ Icc ε R₀) := by
      refine (HK_yy_continuousOn_prod hε_pos).mul ?_
      refine fCounter_continuous.comp_continuousOn ?_
      refine hu_cont.comp (show Continuous (fun p : ℝ × ℝ => (x₀ + p.1, t₀ - p.2)) by fun_prop).continuousOn ?_
      intro p hp
      exact ⟨Set.mem_univ _, by linarith [hp.2.2], by linarith [hp.2.1]⟩
    exact continuousOn_intervalIntegral_left (by linarith) hprod
  have hmono_tau := intervalIntegral.integral_mono_on (μ := volume) hε_lt.le
    (hcont_lo.intervalIntegrable_of_Icc hε_lt.le)
    (hcont_hi.intervalIntegrable_of_Icc hε_lt.le) hinner
  -- Evaluate the explicit antiderivative -c₀ * log(-log(τ/2)) - 4*Cb*τ
  have hderiv_F : ∀ τ ∈ Set.uIcc ε R₀,
      HasDerivAt (fun σ => -c₀ * Real.log (-Real.log (σ / 2)) - 4 * Cb * σ)
        (c₀ / (τ * (-Real.log (τ / 2))) - 4 * Cb) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hε_lt.le] at hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le hε_pos hτ.1
    have hτ_le : τ / 2 ≤ Real.exp (-2) := (hgeom τ ⟨hτ_pos, hτ.2⟩).2
    have hlog_le : Real.log (τ / 2) ≤ -2 := by
      calc Real.log (τ / 2) ≤ Real.log (Real.exp (-2)) := Real.log_le_log (by positivity) hτ_le
        _ = -2 := Real.log_exp (-2)
    have hneg_log_pos : 0 < -Real.log (τ / 2) := by linarith
    have h1 : HasDerivAt (fun σ => σ / 2) (1 / 2) τ := by
      simpa using (hasDerivAt_id τ).div_const 2
    have h2 : HasDerivAt (fun σ => -Real.log (σ / 2)) (-(1 / τ)) τ := by
      refine (((Real.hasDerivAt_log (show τ / 2 ≠ 0 by positivity)).comp τ h1).neg).congr_deriv ?_
      field_simp [hτ_pos.ne']
    have h3 : HasDerivAt (fun σ => Real.log (-Real.log (σ / 2))) (-(1 / (τ * (-Real.log (τ / 2))))) τ := by
      refine ((Real.hasDerivAt_log hneg_log_pos.ne').comp τ h2).congr_deriv ?_
      field_simp [hτ_pos.ne', hneg_log_pos.ne']
    have h4 : HasDerivAt (fun σ => -c₀ * Real.log (-Real.log (σ / 2))) (c₀ / (τ * (-Real.log (τ / 2)))) τ := by
      refine (h3.const_mul (-c₀)).congr_deriv ?_
      field_simp [hτ_pos.ne', hneg_log_pos.ne']
    have h5 : HasDerivAt (fun σ => 4 * Cb * σ) (4 * Cb) τ := by
      simpa using (hasDerivAt_id τ).const_mul (4 * Cb)
    exact h4.sub h5
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F
    (hcont_lo.intervalIntegrable_of_Icc hε_lt.le)
  have hval : (-c₀ * Real.log (-Real.log (R₀ / 2)) - 4 * Cb * R₀) -
      (-c₀ * Real.log (-Real.log (ε / 2)) - 4 * Cb * ε) =
      c₀ * (Real.log (-Real.log (ε / 2)) - Real.log (-Real.log (R₀ / 2))) - 4 * Cb * (R₀ - ε) := by ring
  have hrem : 4 * Cb * (R₀ - ε) ≤ 4 * Cb * R₀ := by nlinarith only [hCb, hε_pos]
  linarith

/-! ### Final theorem -/

theorem disproof_main : ¬ (∀ u₀ f : ℝ → ℝ,
    Continuous u₀ → (∃ B : ℝ, ∀ x : ℝ, |u₀ x| ≤ B) →
    Continuous f → (∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B) →
    (∀ α : ℝ, 0 < α → ¬ LocallyHolder f α) →
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → ℝ → ℝ, ClassicalSolution u₀ f T u) := by
  intro hmain
  obtain ⟨T, hT, u, hu_cont, _, hu_init, uₜ, uₓ, uₓₓ, huₜ_cont, huₓ_cont, huₓₓ_cont, hsol⟩ :=
    hmain u₀Counter fCounter u₀Counter_continuous u₀Counter_bounded
      fCounter_continuous fCounter_bounded fCounter_not_locallyHolder
  obtain ⟨x₀, t₀, δ, R, c₁, k, hδ, hR, hRt₀, ht₀T, hc₁, hu_val, hux_val, huxx_box⟩ :=
    exists_dense_singular_point hT hu_cont hu_init huₜ_cont huₓ_cont huₓₓ_cont hsol
  obtain ⟨R₀, L, hR₀, hR₀R, hL, hgeom, htaylor⟩ :=
    parabolic_taylor_bounds hδ hR hRt₀ ht₀T hc₁ hu_val hux_val huxx_box huₜ_cont huₓₓ_cont hsol
  have hR₀t₀ : R₀ < t₀ := lt_of_le_of_lt hR₀R hRt₀
  obtain ⟨C_up, hC_up⟩ :=
    heat_ibp_upper_bound hδ hR₀t₀ ht₀T hu_cont huₜ_cont huₓ_cont huₓₓ_cont hsol
  obtain ⟨c₀, C_err, hc₀, hC_lo⟩ :=
    singular_integral_lower_bound hδ hR₀t₀ ht₀T hL hu_cont hgeom htaylor
  set M_big : ℝ := max 1 (Real.log (-Real.log (R₀ / 2)) + (C_up + C_err + 1) / c₀)
  set ε : ℝ := min (R₀ / 2) (2 * Real.exp (-Real.exp M_big))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < R₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_exp : ε / 2 ≤ Real.exp (-Real.exp M_big) := by
    have : ε ≤ 2 * Real.exp (-Real.exp M_big) := min_le_right _ _
    linarith
  have hlog1 : Real.log (ε / 2) ≤ -Real.exp M_big := by
    calc Real.log (ε / 2) ≤ Real.log (Real.exp (-Real.exp M_big)) := Real.log_le_log (by positivity) hε_exp
      _ = -Real.exp M_big := Real.log_exp _
  have hlog2 : M_big ≤ Real.log (-Real.log (ε / 2)) := by
    calc M_big = Real.log (Real.exp M_big) := (Real.log_exp M_big).symm
      _ ≤ Real.log (-Real.log (ε / 2)) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hup := hC_up ε ⟨hε_pos, hε_lt⟩
  have hlo := hC_lo ε ⟨hε_pos, hε_lt⟩
  have hM_ge : Real.log (-Real.log (R₀ / 2)) + (C_up + C_err + 1) / c₀ ≤ M_big := le_max_right _ _
  have hbig : C_up + C_err + 1 ≤ c₀ * (Real.log (-Real.log (ε / 2)) - Real.log (-Real.log (R₀ / 2))) := by
    have h1 : (C_up + C_err + 1) / c₀ ≤ Real.log (-Real.log (ε / 2)) - Real.log (-Real.log (R₀ / 2)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc₀.le
    have h3 : c₀ * ((C_up + C_err + 1) / c₀) = C_up + C_err + 1 := by field_simp [hc₀.ne']
    linarith
  linarith

end Mo132585Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132585.main) := by
  exact Mo132585Disproof.disproof_main
