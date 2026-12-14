import OMAStatements.S_mo_154533
import Mathlib

namespace OMA.MO154533
open Complex Filter Topology MeasureTheory

noncomputable def f : ℝ → ℂ := fun t => ((Real.exp (-t) : ℝ) : ℂ)

lemma mellin_f (s : ℂ) (hs : 0 < s.re) : mellin f s = Gamma s := by
  rw [Gamma_eq_integral hs, GammaIntegral, mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [f, smul_eq_mul]
  ring

lemma conv_f : MellinConvergent f (1/2 : ℝ) := by
  have h := GammaIntegral_convergent (s := ((1/2 : ℝ) : ℂ)) (by simp)
  unfold MellinConvergent
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [f, smul_eq_mul]
  ring

lemma cosh_lower (y : ℝ) : (1 + y ^ 2) ^ 2 / 2 ≤ Real.cosh (Real.pi * y) := by
  have hpi := Real.pi_gt_three
  have h1 : Real.exp (Real.pi * |y| / 2) ≥ 1 + Real.pi * |y| / 2 + (Real.pi * |y| / 2) ^ 2 / 2 :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have h2 : Real.exp (Real.pi * |y|) = Real.exp (Real.pi * |y| / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.cosh (Real.pi * y) ≥ Real.exp (Real.pi * |y|) / 2 := by
    rw [Real.cosh_eq]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; have := Real.exp_pos (-(Real.pi * y)); linarith
    · rw [abs_of_nonpos hy]
      have := Real.exp_pos (Real.pi * y)
      have e : -(Real.pi * y) = Real.pi * -y := by ring
      rw [e]; linarith
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  have hA : 1 + y ^ 2 ≤ 1 + Real.pi * |y| / 2 + (Real.pi * |y| / 2) ^ 2 / 2 := by
    have : y ^ 2 ≤ (Real.pi * |y| / 2) ^ 2 / 2 := by
      rw [← hy2]
      have hp9 : 9 ≤ Real.pi ^ 2 := by nlinarith
      nlinarith [sq_nonneg |y|, mul_le_mul_of_nonneg_right hp9 (sq_nonneg |y|)]
    nlinarith [abs_nonneg y, Real.pi_pos]
  have hB : (1 + y ^ 2) ^ 2 ≤ Real.exp (Real.pi * |y| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_trans hA h1) 2
  linarith

lemma normSq_Gamma_half (y : ℝ) :
    ‖Gamma ((1/2 : ℝ) + y * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  set z : ℂ := (1/2 : ℝ) + y * I
  have hz : 1 - z = (starRingEnd ℂ) z := by
    apply Complex.ext <;> simp [z] <;> norm_num
  have hrefl := Gamma_mul_Gamma_one_sub z
  rw [hz, Gamma_conj, Complex.mul_conj] at hrefl
  have hsin : Complex.sin (Real.pi * z) = (Real.cosh (Real.pi * y) : ℂ) := by
    have : (Real.pi : ℂ) * z = (Real.pi / 2 : ℝ) + ((Real.pi * y : ℝ) : ℂ) * I := by
      simp only [z]; push_cast; ring
    rw [this, Complex.sin_add_mul_I]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two,
      ← Complex.ofReal_cosh]
    simp
  rw [hsin] at hrefl
  have hn : (Complex.normSq (Gamma z) : ℂ) = ((Real.pi / Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    rw [hrefl]; push_cast; ring
  have := Complex.ofReal_injective hn
  rw [← Complex.normSq_eq_norm_sq]; exact this

lemma norm_Gamma_half_le (y : ℝ) :
    ‖Gamma ((1/2 : ℝ) + y * I)‖ ≤ Real.sqrt (2 * Real.pi) * (1 + y ^ 2)⁻¹ := by
  have h := normSq_Gamma_half y
  have hc := cosh_lower y
  have hcpos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hle : ‖Gamma ((1/2 : ℝ) + y * I)‖ ^ 2 ≤ (Real.sqrt (2 * Real.pi) * (1 + y ^ 2)⁻¹) ^ 2 := by
    rw [h, mul_pow, Real.sq_sqrt (by positivity), inv_pow]
    rw [div_le_iff₀ hcpos]
    have : 2 * Real.pi * ((1 + y ^ 2) ^ 2)⁻¹ * ((1 + y ^ 2) ^ 2 / 2) = Real.pi := by
      field_simp
    have hpi := Real.pi_pos
    have hinv : 0 ≤ 2 * Real.pi * ((1 + y ^ 2) ^ 2)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc hinv]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

lemma Gamma_cont : Continuous (fun y : ℝ => Gamma ((1/2 : ℝ) + y * I)) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hd : DifferentiableAt ℂ Gamma ((1/2 : ℝ) + y * I) := by
    apply differentiableAt_Gamma
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact (hd.continuousAt).comp (x := y)
    (Continuous.continuousAt (by fun_prop : Continuous (fun y : ℝ => ((1/2:ℝ):ℂ) + (y:ℂ) * I)))

lemma vint : VerticalIntegrable (mellin f) (1/2 : ℝ) := by
  unfold VerticalIntegrable
  have heq : (fun y : ℝ => mellin f ((1/2 : ℝ) + y * I)) = fun y : ℝ => Gamma ((1/2 : ℝ) + y * I) := by
    funext y; exact mellin_f _ (by simp)
  rw [heq]
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (Real.sqrt (2 * Real.pi)))
    Gamma_cont.aestronglyMeasurable (Eventually.of_forall (fun y => norm_Gamma_half_le y))

lemma inv_eq (x : ℝ) (hx : 0 < x) :
    mellinInv (1/2 : ℝ) (mellin f) x = ((Real.exp (-x) : ℝ) : ℂ) :=
  mellinInv_mellin_eq (1/2 : ℝ) f hx conv_f vint
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt

noncomputable def φ0 : ℂ → ℂ := fun s => 1 / (s - 1)

lemma g_eq (x : ℝ) (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, Gamma (((3/2 : ℝ) : ℂ) + y * I) * φ0 (((3/2 : ℝ) : ℂ) + y * I) *
      (x : ℂ) ^ (-(((3/2 : ℝ) : ℂ) + y * I)) = ((x⁻¹ * Real.exp (-x) : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hint : ∀ y : ℝ, Gamma (((3/2 : ℝ) : ℂ) + y * I) * φ0 (((3/2 : ℝ) : ℂ) + y * I) *
      (x : ℂ) ^ (-(((3/2 : ℝ) : ℂ) + y * I)) =
      (x : ℂ)⁻¹ * ((x : ℂ) ^ (-(((1/2 : ℝ) : ℂ) + y * I)) • mellin f (((1/2 : ℝ) : ℂ) + y * I)) := by
    intro y
    have hz : ((1/2 : ℝ) : ℂ) + y * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have h32 : ((3/2 : ℝ) : ℂ) + y * I = (((1/2 : ℝ) : ℂ) + y * I) + 1 := by push_cast; ring
    rw [mellin_f _ (by simp), h32, Gamma_add_one _ hz, φ0]
    have e1 : -((((1/2 : ℝ) : ℂ) + y * I) + 1) = -1 + -(((1/2 : ℝ) : ℂ) + y * I) := by ring
    rw [e1, Complex.cpow_add _ _ hx0, Complex.cpow_neg_one, smul_eq_mul]
    have e2 : (((1/2 : ℝ) : ℂ) + y * I) + 1 - 1 = ((1/2 : ℝ) : ℂ) + y * I := by ring
    rw [e2]
    field_simp
  simp_rw [hint]
  rw [integral_const_mul]
  have hm := inv_eq x hx
  unfold mellinInv at hm
  rw [Complex.real_smul] at hm
  push_cast at hm ⊢
  calc (1 / (2 * (Real.pi : ℂ))) * ((x : ℂ)⁻¹ *
        ∫ y : ℝ, (x : ℂ) ^ (-(1 / 2 + (y : ℂ) * I)) • mellin f (1 / 2 + (y : ℂ) * I))
      = (x : ℂ)⁻¹ * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (x : ℂ) ^ (-(1 / 2 + (y : ℂ) * I)) • mellin f (1 / 2 + (y : ℂ) * I)) := by ring
    _ = (x : ℂ)⁻¹ * Complex.exp (-(x : ℂ)) := by rw [hm]

end OMA.MO154533

open OMA.MO154533 Filter Topology Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154533.main) := by
  intro h
  have hconn : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1
  have hdiff : DifferentiableOn ℂ φ0 ({1}ᶜ : Set ℂ) := by
    intro s hs
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    apply DifferentiableAt.differentiableWithinAt
    unfold φ0
    fun_prop (disch := exact hs')
  have hstrip : {s : ℂ | (6/5 : ℝ) < s.re ∧ s.re < 2} ⊆ ({1}ᶜ : Set ℂ) := by
    intro s hs h1
    rw [Set.mem_singleton_iff] at h1
    rw [h1] at hs; simp at hs; norm_num at hs
  have hbound : ∀ s : ℂ, (6/5 : ℝ) < s.re → s.re < 2 →
      ‖φ0 s‖ < 6 * Real.exp (Real.pi / 2 * |s.im|) := by
    intro s h1 h2
    have hre : (1/5 : ℝ) < ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      simp at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    have hn : ‖φ0 s‖ = 1 / ‖s - 1‖ := by simp [φ0]
    have h5 : 1 / ‖s - 1‖ < 5 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have he : (1:ℝ) ≤ Real.exp (Real.pi / 2 * |s.im|) :=
      Real.one_le_exp (by positivity)
    rw [hn]; linarith
  have key := h φ0 {1}ᶜ (6/5) 2 6 isOpen_compl_singleton hconn hdiff (by simp) hstrip
    (by norm_num) hbound (3/2) (by norm_num) (by norm_num)
  have hφ0 : φ0 0 = -1 := by simp [φ0]
  rw [hφ0] at key
  have hn := key.norm
  simp only [norm_neg, norm_one] at hn
  have hb : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, Gamma (((3/2 : ℝ) : ℂ) + y * I) *
      φ0 (((3/2 : ℝ) : ℂ) + y * I) * (x : ℂ) ^ (-(((3/2 : ℝ) : ℂ) + y * I))‖ < 2 :=
    hn.eventually (gt_mem_nhds (by norm_num))
  have hs : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/6 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hb1, hs1, hp1⟩ := (hb.and (hs.and hp)).exists
  rw [g_eq x hp1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb1
  have he : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hx5 : 5 ≤ x⁻¹ * (1 - x) := by
    rw [inv_mul_eq_div, le_div_iff₀ hp1]; linarith
  have := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp1.le)
  linarith
