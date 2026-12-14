import OMAStatements.S_mo_470760
import Mathlib

namespace OMA.W227
open MeasureTheory ProbabilityTheory Set

noncomputable def bmp : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def rho : ℝ → ℝ := bmp.normed volume

lemma rho_cont : Continuous rho := (bmp.contDiff_normed (n := 0)).continuous

lemma rho_supp : Function.support rho = Metric.ball 0 1 := bmp.support_normed_eq

lemma rho_nonneg (z : ℝ) : 0 ≤ rho z := bmp.nonneg_normed z

lemma rho_int : ∫ z, rho z = 1 := bmp.integral_normed

lemma rho_neg (z : ℝ) : rho (-z) = rho z := bmp.normed_neg z

lemma rho_hcs : HasCompactSupport rho := bmp.hasCompactSupport_normed

lemma rho_moll : OMA.S_mo_470760.IsMollifier rho := by
  refine ⟨bmp.contDiff_normed, rho_hcs, rho_nonneg, rho_neg, ?_, rho_int⟩
  rw [rho_supp]
  intro z hz
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
  exact ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩

lemma int_mul {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun z => rho z * g z) :=
  (rho_cont.mul hg).integrable_of_hasCompactSupport (rho_hcs.mul_right)

noncomputable def m (δ : ℝ) : ℝ := ∫ z, rho z * Real.cos (δ * z)

lemma mollify_cos (δ x : ℝ) :
    OMA.S_mo_470760.mollify rho Real.cos δ x = m δ * Real.cos x := by
  unfold OMA.S_mo_470760.mollify m
  have hs : ∫ z, rho z * Real.sin (δ * z) = 0 := by
    have h := integral_neg_eq_self (fun z => rho z * Real.sin (δ * z)) volume
    simp only [rho_neg, mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  have : (fun z => rho z * Real.cos (x - δ * z)) =
      fun z => Real.cos x * (rho z * Real.cos (δ * z)) + Real.sin x * (rho z * Real.sin (δ * z)) := by
    funext z; rw [Real.cos_sub]; ring
  rw [this, integral_add, integral_const_mul, integral_const_mul, hs]
  · ring
  · exact (int_mul (by fun_prop)).const_mul _
  · exact (int_mul (by fun_prop)).const_mul _

lemma heat_bound {v : ℝ → ℝ} (B : ℝ) (hv : ∀ x, |v x| ≤ B) (t x : ℝ) :
    |OMA.S_mo_470760.heat v t x| ≤ B := by
  unfold OMA.S_mo_470760.heat
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 (2 * t.toNNReal))
    (f := fun y => v (x + y)) (C := B) (Filter.Eventually.of_forall (fun y => hv (x + y)))
  simpa using this

lemma heatValues_bdd {v : ℝ → ℝ} (B : ℝ) (hv : ∀ x, |v x| ≤ B) (k : ℕ) :
    ∀ a ∈ OMA.S_mo_470760.heatValues k v, a ≤ B := by
  rintro a ⟨t, x, ht, ht1, rfl⟩
  have h1 : t ^ k ≤ 1 := pow_le_one₀ ht.le ht1
  have h2 := heat_bound B hv t x
  have h3 : 0 ≤ |OMA.S_mo_470760.heat v t x| := abs_nonneg _
  nlinarith [pow_nonneg ht.le k]

lemma K_val : ∫ y, Real.cos (0 + y) ∂gaussianReal 0 (2 * (1:ℝ).toNNReal) = Real.exp (-1) := by
  have h := charFun_gaussianReal (μ := 0) (v := 2) 1
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp (((1:ℝ):ℂ) * (x:ℂ) * Complex.I)) (gaussianReal 0 2) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop) (Filter.Eventually.of_forall ?_)
    intro x
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h3 := integral_re (𝕜 := ℂ) hi
  rw [h] at h3
  simp only [zero_add, Real.toNNReal_one, mul_one]
  have e1 : (fun x : ℝ => RCLike.re (Complex.exp (((1:ℝ):ℂ) * (x:ℂ) * Complex.I))) = Real.cos := by
    funext x
    rw [← Complex.ofReal_mul, one_mul]
    exact Complex.exp_ofReal_mul_I_re x
  rw [e1] at h3
  have e2 : (((1:ℝ):ℂ) * ((0:ℝ):ℂ) * Complex.I - ((2:NNReal):ℝ) * ((1:ℝ):ℂ) ^ 2 / 2) = ((-1:ℝ):ℂ) := by
    push_cast; ring
  rw [e2] at h3
  have e3 : RCLike.re (Complex.exp ((-1:ℝ):ℂ)) = Real.exp (-1) := Complex.exp_ofReal_re _
  rw [e3] at h3
  exact h3

lemma rho_integrable : Integrable rho := rho_cont.integrable_of_hasCompactSupport rho_hcs

lemma one_sub_cos_ge (y : ℝ) (hy : |y| ≤ 1) : y ^ 2 / 4 ≤ 1 - Real.cos y := by
  have h := Real.cos_bound hy
  have h1 : |y| ^ 4 ≤ |y| ^ 2 := pow_le_pow_of_le_one (abs_nonneg y) hy (by norm_num)
  have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
  have h3 := le_abs_self (Real.cos y - (1 - y ^ 2 / 2))
  nlinarith

noncomputable def c0 : ℝ := ∫ z, rho z * z ^ 2

lemma c0_pos : 0 < c0 := by
  unfold c0
  have hint : Integrable (fun z => rho z * z ^ 2) := int_mul (by fun_prop)
  rw [integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (rho_nonneg z) (sq_nonneg z)) hint]
  have hsub : Ioo (0:ℝ) 1 ⊆ Function.support (fun z => rho z * z ^ 2) := by
    intro z hz
    have hz' : z ∈ Function.support rho := by
      rw [rho_supp, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hz.2
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz' ⊢
    exact ⟨hz', (pow_pos hz.1 2).ne'⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

lemma m_bound (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : δ ^ 2 / 4 * c0 ≤ 1 - m δ := by
  have e : 1 - m δ = ∫ z, (rho z - rho z * Real.cos (δ * z)) := by
    rw [integral_sub rho_integrable (int_mul (by fun_prop)), rho_int]; rfl
  rw [e, c0, ← integral_const_mul]
  apply integral_mono ((int_mul (by fun_prop)).const_mul _)
    (rho_integrable.sub (int_mul (by fun_prop)))
  intro z
  by_cases hz : rho z = 0
  · simp [hz]
  · have hz' : z ∈ Function.support rho := hz
    rw [rho_supp, Metric.mem_ball, Real.dist_eq, sub_zero] at hz'
    have hy : |δ * z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h0]
      nlinarith [abs_nonneg z]
    have := one_sub_cos_ge (δ * z) hy
    have hr := rho_nonneg z
    show δ ^ 2 / 4 * (rho z * z ^ 2) ≤ rho z - rho z * Real.cos (δ * z)
    nlinarith

end OMA.W227

open OMA.W227 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_470760.main := by
  have hv : ∀ δ x, Real.cos x - OMA.S_mo_470760.mollify rho Real.cos δ x
      = (1 - m δ) * Real.cos x := by
    intro δ x; rw [mollify_cos]; ring
  have hvb : ∀ δ x, |Real.cos x - OMA.S_mo_470760.mollify rho Real.cos δ x| ≤ |1 - m δ| := by
    intro δ x
    rw [hv, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
  have bdd1 : BddAbove (OMA.S_mo_470760.heatValues 1 Real.cos) :=
    ⟨1, heatValues_bdd 1 Real.abs_cos_le_one 1⟩
  refine ⟨rho, Real.cos, rho_moll, Real.contDiff_cos, Real.abs_cos_le_one, bdd1,
    fun δ _ => ⟨_, heatValues_bdd _ (hvb δ) 3⟩, ?_⟩
  intro C η hC hη
  have hK : 0 < c0 * Real.exp (-1) := mul_pos c0_pos (Real.exp_pos _)
  set δ := min (min (η / 2) 1) (c0 * Real.exp (-1) / 8 / C) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) one_pos) (by positivity)
  have hδη : δ < η := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ c0 * Real.exp (-1) / 8 / C := min_le_right _ _
  refine ⟨δ, hδ0, hδη, ?_⟩
  have hn1 : OMA.S_mo_470760.heatNorm 1 Real.cos ≤ 1 := by
    apply csSup_le (⟨1 ^ 1 * |OMA.S_mo_470760.heat Real.cos 1 0|, 1, 0, one_pos, le_rfl, rfl⟩ :
      (OMA.S_mo_470760.heatValues 1 Real.cos).Nonempty)
    exact heatValues_bdd 1 Real.abs_cos_le_one 1
  have hn0 : 0 ≤ OMA.S_mo_470760.heatNorm 1 Real.cos := by
    apply le_csSup_of_le bdd1 ⟨1, 0, one_pos, le_rfl, rfl⟩
    positivity
  have hheat : OMA.S_mo_470760.heat
      (fun x => Real.cos x - OMA.S_mo_470760.mollify rho Real.cos δ x) 1 0
      = (1 - m δ) * Real.exp (-1) := by
    unfold OMA.S_mo_470760.heat
    simp_rw [hv]
    rw [integral_const_mul, K_val]
  have hn3 : (1 - m δ) * Real.exp (-1) ≤ OMA.S_mo_470760.heatNorm 3
      (fun x => Real.cos x - OMA.S_mo_470760.mollify rho Real.cos δ x) := by
    refine le_trans (le_abs_self _) (le_csSup ⟨_, heatValues_bdd _ (hvb δ) 3⟩ ?_)
    refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    rw [hheat, one_pow, one_mul]
  have hm := m_bound δ hδ0.le hδ1
  have key1 : C * δ ^ 4 * OMA.S_mo_470760.heatNorm 1 Real.cos ≤ C * δ ^ 4 :=
    mul_le_of_le_one_right (by positivity) hn1
  have key2 : C * δ ≤ c0 * Real.exp (-1) / 8 := by
    rw [le_div_iff₀ hC] at hδc; linarith
  have key3 : C * δ ^ 4 ≤ δ ^ 2 * (c0 * Real.exp (-1) / 8) := by
    have : δ ^ 4 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
    have h3 : C * δ ^ 3 = δ ^ 2 * (C * δ) := by ring
    nlinarith [sq_nonneg δ]
  have key4 : δ ^ 2 / 4 * c0 * Real.exp (-1) ≤ (1 - m δ) * Real.exp (-1) :=
    mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  have hd2 : 0 < δ ^ 2 := by positivity
  nlinarith
