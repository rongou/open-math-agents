import OMAStatements.S_mo_282001
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

theorem OMA.solution : type_of% @OMA.S_mo_282001.main := by
  intro u f a b c g₀ g₁ ha hb hc hu hf hpde hbc0 hbc1
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
  have hu_cont : Continuous u := hu.continuous
  have hdu_cont : Continuous (deriv u) := hu1.continuous_deriv le_rfl
  have hddu_cont : Continuous (deriv (deriv u)) := hdu1.continuous_deriv le_rfl
  have hibp :
      ∫ x in (0 : ℝ)..1, (deriv (deriv u) x * u x + (deriv u x) ^ 2) =
        deriv u 1 * u 1 - deriv u 0 * u 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => deriv u t * u t) (deriv (deriv u) x * u x + (deriv u x) ^ 2) x := by
      intro x _
      have h1 := (hdu1.differentiable one_ne_zero x).hasDerivAt
      have h2 := (hu1.differentiable one_ne_zero x).hasDerivAt
      exact (h1.mul h2).congr_deriv (by ring)
    have hcont : Continuous (fun x : ℝ => deriv (deriv u) x * u x + (deriv u x) ^ 2) :=
      (hddu_cont.mul hu_cont).add (hdu_cont.pow 2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hint_ddu : IntervalIntegrable (fun x => deriv (deriv u) x * u x) MeasureTheory.volume 0 1 :=
    (hddu_cont.mul hu_cont).intervalIntegrable 0 1
  have hint_du2 : IntervalIntegrable (fun x => (deriv u x) ^ 2) MeasureTheory.volume 0 1 :=
    (hdu_cont.pow 2).intervalIntegrable 0 1
  have hint_u2 : IntervalIntegrable (fun x => (u x) ^ 2) MeasureTheory.volume 0 1 :=
    (hu_cont.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint_ddu hint_du2] at hibp
  have hfu_eq : ∫ x in (0 : ℝ)..1, f x * u x =
      -(∫ x in (0 : ℝ)..1, deriv (deriv u) x * u x) + c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) := by
    have hcongr : ∫ x in (0 : ℝ)..1, f x * u x =
        ∫ x in (0 : ℝ)..1, (-(deriv (deriv u) x * u x) + c * (u x) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      dsimp only
      rw [← hpde x hx]
      ring
    have hint_nddu : IntervalIntegrable (fun x => -(deriv (deriv u) x * u x)) MeasureTheory.volume 0 1 :=
      hint_ddu.neg
    have hint_cu2 : IntervalIntegrable (fun x => c * (u x) ^ 2) MeasureTheory.volume 0 1 :=
      hint_u2.const_mul c
    rw [hcongr, intervalIntegral.integral_add hint_nddu hint_cu2,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hdu0 : deriv u 0 = (b * u 0 - g₀) / a := by
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
    linarith
  have hdu1' : deriv u 1 = (g₁ - b * u 1) / a := by
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
    linarith
  have henergy :
      (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) +
        c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) +
        (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) =
      (∫ x in (0 : ℝ)..1, f x * u x) + (1 / a) * (g₀ * u 0 + g₁ * u 1) := by
    rw [hfu_eq]
    have ha0 : a ≠ 0 := ha.ne'
    have hcomb : (deriv u 1 * u 1 - deriv u 0 * u 0) + (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) =
        (1 / a) * (g₀ * u 0 + g₁ * u 1) := by
      rw [hdu0, hdu1']
      field_simp [ha0]
      ring
    linarith
  refine ⟨henergy, ?_, ?_, ?_⟩
  · intro hf0 hg0 hg1 x hx
    have hfu0 : ∫ t in (0 : ℝ)..1, f t * u t = 0 := by
      have : ∫ t in (0 : ℝ)..1, f t * u t = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        simp [hf0 t ht]
      rw [this, intervalIntegral.integral_zero]
    rw [hfu0, hg0, hg1] at henergy
    have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv u t) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
    have h2_nn : 0 ≤ c * (∫ t in (0 : ℝ)..1, (u t) ^ 2) :=
      mul_nonneg hc (intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _)
    have h3_nn : 0 ≤ (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) := by positivity
    have hdu_int0 : ∫ t in (0 : ℝ)..1, (deriv u t) ^ 2 = 0 := by linarith
    have hu0_sq : (u 0) ^ 2 = 0 := by
      have hba : 0 < b / a := div_pos hb ha
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp hu0_sq
    have hdu_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv u t = 0 := by
      intro t ht
      by_contra hne
      have hpos : 0 < ∫ s in (0 : ℝ)..1, (deriv u s) ^ 2 :=
        intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
          (hdu_cont.pow 2).continuousOn (fun s _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hne⟩
      linarith
    have hftc : ∫ t in (0 : ℝ)..x, deriv u t = u x - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hu1.differentiable one_ne_zero t).hasDerivAt)
        (hdu_cont.intervalIntegrable 0 x)
    have hint0 : ∫ t in (0 : ℝ)..x, deriv u t = 0 := by
      have : ∫ t in (0 : ℝ)..x, deriv u t = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx.1] at ht
        exact hdu_zero t ⟨ht.1, le_trans ht.2 hx.2⟩
      rw [this, intervalIntegral.integral_zero]
    linarith
  · have hyoung0 : (1 / a) * (g₀ * u 0) ≤ (b / (2 * a)) * (u 0) ^ 2 + (1 / (2 * a * b)) * g₀ ^ 2 := by
      have hsq : 0 ≤ (b * u 0 - g₀) ^ 2 := sq_nonneg _
      have hab_pos : 0 < 2 * a * b := by positivity
      have hdiff : (b / (2 * a)) * (u 0) ^ 2 + (1 / (2 * a * b)) * g₀ ^ 2 - (1 / a) * (g₀ * u 0) =
          (b * u 0 - g₀) ^ 2 / (2 * a * b) := by
        field_simp [ha.ne', hb.ne']
        ring
      have hnn : 0 ≤ (b * u 0 - g₀) ^ 2 / (2 * a * b) := div_nonneg hsq hab_pos.le
      linarith
    have hyoung1 : (1 / a) * (g₁ * u 1) ≤ (b / (2 * a)) * (u 1) ^ 2 + (1 / (2 * a * b)) * g₁ ^ 2 := by
      have hsq : 0 ≤ (b * u 1 - g₁) ^ 2 := sq_nonneg _
      have hab_pos : 0 < 2 * a * b := by positivity
      have hdiff : (b / (2 * a)) * (u 1) ^ 2 + (1 / (2 * a * b)) * g₁ ^ 2 - (1 / a) * (g₁ * u 1) =
          (b * u 1 - g₁) ^ 2 / (2 * a * b) := by
        field_simp [ha.ne', hb.ne']
        ring
      have hnn : 0 ≤ (b * u 1 - g₁) ^ 2 / (2 * a * b) := div_nonneg hsq hab_pos.le
      linarith
    have hsplit : (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) =
        (b / (2 * a)) * ((u 0) ^ 2 + (u 1) ^ 2) + (b / (2 * a)) * (u 0) ^ 2 + (b / (2 * a)) * (u 1) ^ 2 := by
      ring
    linarith
  · intro x hx
    have heq : deriv (deriv u) x = c * u x - f x := by linarith [hpde x hx]
    rw [heq]
    calc |c * u x - f x|
        ≤ |c * u x| + |f x| := abs_sub _ _
      _ = c * |u x| + |f x| := by rw [abs_mul, abs_of_nonneg hc]
      _ = |f x| + c * |u x| := by ring
