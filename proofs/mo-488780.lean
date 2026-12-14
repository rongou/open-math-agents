import OMAStatements.S_mo_488780
import Mathlib

open OMA.S_mo_488780 in
theorem lower_488780 (p q : ℂ) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = p) (h1 : γ 1 = q) :
    ‖(q ^ 3 / 3 - q) - (p ^ 3 / 3 - p)‖ ≤ len γ := by
  have hdiff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hcont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hder : ∀ t : ℝ, HasDerivAt (fun s => γ s ^ 3 / 3 - γ s) ((γ t ^ 2 - 1) * deriv γ t) t := by
    intro t
    have h : HasDerivAt (fun s => γ s ^ 3 / 3 - γ s)
        (((3 : ℕ) : ℂ) * γ t ^ (3 - 1) * deriv γ t / 3 - deriv γ t) t :=
      (((hdiff t).hasDerivAt.pow 3).div_const 3).sub (hdiff t).hasDerivAt
    convert h using 1
    norm_num
    ring
  have hint : IntervalIntegrable (fun t => (γ t ^ 2 - 1) * deriv γ t) MeasureTheory.volume 0 1 :=
    (((hγ.continuous.pow 2).sub continuous_const).mul hcont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint
  rw [h0, h1] at hftc
  rw [← hftc, len]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
  congr 1
  ext t
  rw [norm_mul]

open OMA.S_mo_488780 in
theorem seg_488780 : len (fun t : ℝ => ((2 * t - 1 : ℝ) : ℂ)) = 4 / 3 := by
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => ((2 * t - 1 : ℝ) : ℂ)) t = 2 := by
    intro t
    have h : HasDerivAt (fun t : ℝ => ((2 * t - 1 : ℝ) : ℂ)) ((2 : ℝ) : ℂ) t := by
      have := (((hasDerivAt_id t).const_mul 2).sub_const 1).ofReal_comp
      simpa using this
    rw [h.deriv]; norm_num
  unfold len
  simp only [hd]
  have : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      ‖((2 * t - 1 : ℝ) : ℂ) ^ 2 - 1‖ * ‖(2:ℂ)‖ = 8 * t - 8 * t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨ha, hb⟩ := ht
    have e : ((2 * t - 1 : ℝ) : ℂ) ^ 2 - 1 = (((2 * t - 1) ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith),
      show ‖(2:ℂ)‖ = 2 by simp]
    ring
  rw [intervalIntegral.integral_congr this,
    intervalIntegral.integral_sub
      (f := fun x : ℝ => 8 * x) (g := fun x : ℝ => 8 * x ^ 2)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  norm_num

open OMA.S_mo_488780 in
theorem OMA.solution : type_of% @OMA.S_mo_488780.main := by
  have hlow : ∀ p q : ℂ, ‖(q ^ 3 / 3 - q) - (p ^ 3 / 3 - p)‖ ≤ mdist p q := by
    intro p q
    have : Nonempty {γ : ℝ → ℂ // ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q} :=
      ⟨⟨fun t => p + (t : ℂ) * (q - p),
        contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const), by simp, by simp⟩⟩
    exact le_ciInf fun γ => lower_488780 p q γ.1 γ.2.1 γ.2.2.1 γ.2.2.2
  refine ⟨hlow, le_antisymm ?_ ?_⟩
  · have hbdd : BddBelow (Set.range fun γ : {γ : ℝ → ℂ // ContDiff ℝ 1 γ ∧ γ 0 = -1 ∧ γ 1 = 1} =>
        len γ.1) := by
      refine ⟨‖((1:ℂ) ^ 3 / 3 - 1) - ((-1) ^ 3 / 3 - (-1))‖, ?_⟩
      rintro _ ⟨γ, rfl⟩
      exact lower_488780 _ _ γ.1 γ.2.1 γ.2.2.1 γ.2.2.2
    refine (ciInf_le hbdd ⟨fun t : ℝ => ((2 * t - 1 : ℝ) : ℂ),
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const), by norm_num, by norm_num⟩).trans ?_
    rw [seg_488780]
  · have := hlow (-1) 1
    refine le_trans (le_of_eq ?_) this
    have e : ((1:ℂ) ^ 3 / 3 - 1) - ((-1) ^ 3 / 3 - (-1)) = ((-4/3 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    norm_num
