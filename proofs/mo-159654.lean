import OMAStatements.S_mo_159654
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.W240.pdf_meas (α β : ℝ) : Measurable (betaPDF α β) :=
  (measurable_betaPDFReal α β).ennreal_ofReal

open MeasureTheory ProbabilityTheory in
theorem OMA.W240.pdf_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 hα hβ).le
  · rw [betaPDFReal, if_neg hx]

open MeasureTheory ProbabilityTheory in
theorem OMA.W240.int_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂betaMeasure α β = ∫ x, betaPDFReal α β x * g x := by
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (OMA.W240.pdf_meas α β)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  rw [smul_eq_mul, betaPDF, ENNReal.toReal_ofReal (OMA.W240.pdf_nonneg hα hβ x)]

open MeasureTheory ProbabilityTheory in
theorem OMA.W240.hae (α β : ℝ) : ∀ᵐ x ∂betaMeasure α β, 0 < x ∧ x < 1 := by
  unfold betaMeasure
  rw [ae_withDensity_iff (OMA.W240.pdf_meas α β)]
  refine ae_of_all _ fun x hx => ?_
  by_contra hc
  rw [not_and_or, not_lt, not_lt] at hc
  rcases hc with h | h
  · exact hx (betaPDF_eq_zero_of_nonpos h)
  · exact hx (betaPDF_eq_zero_of_one_le h)

open MeasureTheory ProbabilityTheory in
theorem OMA.W240.mom {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    ∫ x, (1 - x) ^ m ∂betaMeasure α β = beta α (β + m) / beta α β := by
  have hβm : 0 < β + m := by positivity
  have hp : ∀ x, betaPDFReal α β x * (1 - x) ^ m =
      (beta α (β + m) / beta α β) * betaPDFReal α (β + m) x := by
    intro x
    unfold betaPDFReal
    split_ifs with hx
    · have h1 : 0 < 1 - x := by linarith [hx.2]
      have hb1 := (beta_pos hα hβ).ne'
      have hb2 := (beta_pos hα hβm).ne'
      rw [show β + m - 1 = (β - 1) + m by ring, Real.rpow_add h1, Real.rpow_natCast]
      field_simp
    · simp
  have h1 : ∫ x, betaPDFReal α (β + m) x = 1 := by
    have := isProbabilityMeasureBeta hα hβm
    have h2 := OMA.W240.int_eq hα hβm (fun _ => (1 : ℝ))
    simpa using h2.symm
  rw [OMA.W240.int_eq hα hβ]
  simp_rw [hp]
  rw [integral_const_mul, h1, mul_one]

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro α β a hα hβ ha
  have hP := isProbabilityMeasureBeta hα hβ
  have hae := OMA.W240.hae α β
  set s : ℝ := 1 / (a + 1) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  set f : ℕ → ℝ → ℝ := fun n x => (s * (1 - x)) ^ (n + 1) / ((n : ℝ) + 1) with hf
  set h : ℝ → ℝ := fun x => -Real.log (1 - s * (1 - x)) with hh
  have ht : ∀ x, 0 < x → x < 1 → 0 < s * (1 - x) ∧ s * (1 - x) < 1 := by
    intro x h0 h1
    refine ⟨by apply mul_pos hs0; linarith, ?_⟩
    nlinarith
  have hsum : ∀ x, 0 < x → x < 1 → HasSum (fun n => f n x) (h x) := by
    intro x h0 h1
    obtain ⟨t0, t1⟩ := ht x h0 h1
    exact Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_lt]; constructor <;> linarith)
  have hlog : ∀ x, 0 < x → x < 1 → Real.log (x + a) = Real.log (a + 1) - h x := by
    intro x h0 h1
    obtain ⟨t0, t1⟩ := ht x h0 h1
    have : x + a = (a + 1) * (1 - s * (1 - x)) := by
      rw [hs]; field_simp; ring
    rw [this, Real.log_mul (by linarith) (by linarith)]
    simp [hh]
  have hbound : ∀ n, ∀ᵐ x ∂betaMeasure α β, ‖f n x‖ ≤ s ^ (n + 1) := by
    intro n
    filter_upwards [hae] with x hx
    obtain ⟨t0, t1⟩ := ht x hx.1 hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [div_le_iff₀ (by linarith)]
    have : (s * (1 - x)) ^ (n + 1) ≤ s ^ (n + 1) := by
      apply pow_le_pow_left₀ t0.le
      nlinarith
    nlinarith [pow_pos hs0 (n + 1)]
  have hfint : ∀ n, Integrable (f n) (betaMeasure α β) := by
    intro n
    refine Integrable.of_bound ?_ _ (hbound n)
    exact (by fun_prop : Continuous (f n)).aestronglyMeasurable
  have hmom : ∀ n, ∫ x, f n x ∂betaMeasure α β =
      beta α (β + (n : ℝ) + 1) / beta α β / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1) := by
    intro n
    have := OMA.W240.mom hα hβ (n + 1)
    simp only [hf, mul_pow, div_eq_mul_inv]
    rw [integral_mul_const, integral_const_mul]
    simp only [div_eq_mul_inv] at this
    rw [this]
    push_cast
    rw [hs]
    ring_nf
  have hnorm : Summable fun n => ∫ x, ‖f n x‖ ∂betaMeasure α β := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hs0.le hs1).mul_left s)
    have := norm_integral_le_of_norm_le_const (μ := betaMeasure α β)
      (f := fun x => ‖f n x‖) (by simpa using hbound n)
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
    rw [pow_succ'] at this
    exact (le_abs_self _).trans this
  have hswap := integral_tsum_of_summable_integral_norm hfint hnorm
  have hG : ∫ x, (∑' n, f n x) ∂betaMeasure α β = ∫ x, h x ∂betaMeasure α β := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    exact (hsum x hx.1 hx.2).tsum_eq
  have hhint : Integrable h (betaMeasure α β) := by
    refine Integrable.of_bound ?_ (-Real.log (1 - s)) ?_
    · exact (by fun_prop : Measurable h).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      obtain ⟨t0, t1⟩ := ht x hx.1 hx.2
      have l1 : Real.log (1 - s * (1 - x)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have l2 : Real.log (1 - s) ≤ Real.log (1 - s * (1 - x)) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp [hh]; linarith)]
      simp only [hh]
      linarith
  have hL : ∫ x, Real.log (x + a) ∂betaMeasure α β =
      ∫ x, (Real.log (a + 1) - h x) ∂betaMeasure α β := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    exact hlog x hx.1 hx.2
  rw [hL, integral_sub (integrable_const _) hhint, integral_const, probReal_univ, one_smul,
    ← hG, ← hswap]
  congr 1
  exact tsum_congr hmom
