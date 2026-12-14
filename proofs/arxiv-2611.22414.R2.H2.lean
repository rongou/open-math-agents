import OMAReductions.R_arxiv_2611_22414_R2
import Mathlib

namespace OMA.P_arxiv_2611_22414_R2_H2

open OMA.S_arxiv_2611_22414 OMA.R_arxiv_2611_22414_R2
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology Interval

/-- Pairwise tangent weight appearing in the spherical Barnes integrand. -/
noncomputable def pairWeight (z : ℂ) : ℂ :=
  -z * Complex.tan ((Real.pi : ℂ) * z)

lemma pairWeight_neg (z : ℂ) : pairWeight (-z) = pairWeight z := by
  unfold pairWeight
  rw [mul_neg, Complex.tan_neg]
  ring

lemma pairWeight_zero : pairWeight 0 = 0 := by
  simp [pairWeight]

/-! ### Part 1: Vertical strip bounds for `Complex.Gamma`, `Complex.tan`, and `pairWeight` -/

lemma norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp

lemma Real_Gamma_le_on_Icc {σ M : ℝ} (h1 : 1 ≤ σ) (hM : σ ≤ M) :
    Real.Gamma σ ≤ Real.Gamma 1 + Real.Gamma M := by
  have hσpos : 0 < σ := by linarith
  have hMpos : 0 < M := by linarith
  rw [Real.Gamma_eq_integral hσpos, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1),
    Real.Gamma_eq_integral hMpos]
  have hint (s : ℝ) (hs : 0 < s) : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := 1)
      (by linarith) (by norm_num) (by norm_num)
    exact h.congr_fun (fun x _ => by simp [mul_comm]) measurableSet_Ioi
  have hint1 := hint 1 (by norm_num)
  have hintM := hint M hMpos
  have hintσ := hint σ hσpos
  rw [← integral_add hint1 hintM]
  refine setIntegral_mono_on hintσ (hint1.add hintM) measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  have hpow : x ^ (σ - 1) ≤ x ^ ((1 : ℝ) - 1) + x ^ (M - 1) := by
    by_cases hx1 : x ≤ 1
    · have hle : x ^ (σ - 1) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by linarith)
      have hnn : 0 ≤ x ^ (M - 1) := Real.rpow_nonneg hx0.le _
      simp only [sub_self, Real.rpow_zero]
      linarith
    · push Not at hx1
      have hle : x ^ (σ - 1) ≤ x ^ (M - 1) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      have hnn : 0 ≤ x ^ ((1 : ℝ) - 1) := Real.rpow_nonneg hx0.le _
      linarith
  have := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-x)).le
  linarith

lemma Gamma_mul_prod_add (s : ℂ) (K : ℕ) (hne : ∀ m < K, s + (m : ℂ) ≠ 0) :
    Complex.Gamma s * (∏ m ∈ Finset.range K, (s + (m : ℂ))) = Complex.Gamma (s + (K : ℂ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih (fun m hm => hne m (by omega))]
    have hK : s + (K : ℂ) ≠ 0 := hne K (by omega)
    rw [show s + ((K + 1 : ℕ) : ℂ) = (s + (K : ℂ)) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hK, mul_comm]

/-- Polynomial vertical decay of `Complex.Gamma` on any vertical strip away from poles. -/
lemma Gamma_vertical_decay (σ₀ σ₁ : ℝ) (K : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ z : ℂ, σ₀ ≤ z.re → z.re ≤ σ₁ →
      (∀ m : ℕ, m < K + ⌈max 0 (1 - σ₀)⌉₊ → η ≤ ‖z + (m : ℂ)‖) →
      ‖Complex.Gamma z‖ ≤ C / (1 + |z.im|) ^ K := by
  let shift : ℕ := ⌈max 0 (1 - σ₀)⌉₊
  let N : ℕ := K + shift
  have hshift : 1 - σ₀ ≤ (shift : ℝ) := (le_max_right 0 (1 - σ₀)).trans (Nat.le_ceil _)
  let M : ℝ := max 1 (σ₁ + (N : ℝ))
  let Gmax : ℝ := Real.Gamma 1 + Real.Gamma M
  have hGmax_pos : 0 < Gmax := by
    have h1 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < Real.Gamma M := Real.Gamma_pos_of_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    linarith
  let c : ℝ := min η 1 / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨Gmax / c ^ N, by positivity, fun z hz0 hz1 hdist => ?_⟩
  have hne : ∀ m < N, z + (m : ℂ) ≠ 0 := fun m hm => by
    intro h0
    have := hdist m hm
    rw [h0, norm_zero] at this
    linarith
  have hrec := Gamma_mul_prod_add z N hne
  have hre1 : 1 ≤ (z + (N : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, N, Nat.cast_add]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  have hreM : (z + (N : ℂ)).re ≤ M := by
    simp only [Complex.add_re, Complex.natCast_re]
    exact le_trans (by linarith) (le_max_right _ _)
  have hnum : ‖Complex.Gamma (z + (N : ℂ))‖ ≤ Gmax :=
    (norm_Gamma_le_Gamma_re (by linarith)).trans (Real_Gamma_le_on_Icc hre1 hreM)
  have hfac : ∀ m ∈ Finset.range N, c * (1 + |z.im|) ≤ ‖z + (m : ℂ)‖ := by
    intro m hm
    have hm' : m < N := Finset.mem_range.mp hm
    have h1 : η ≤ ‖z + (m : ℂ)‖ := hdist m hm'
    have h2 : |z.im| ≤ ‖z + (m : ℂ)‖ := by
      have him : (z + (m : ℂ)).im = z.im := by simp
      rw [← him]
      exact Complex.abs_im_le_norm _
    have hmin1 : min η 1 ≤ η := min_le_left _ _
    have hmin2 : min η 1 ≤ 1 := min_le_right _ _
    have hnn : 0 ≤ |z.im| := abs_nonneg _
    dsimp [c]
    nlinarith
  have hprod_lb : (c * (1 + |z.im|)) ^ N ≤ ‖∏ m ∈ Finset.range N, (z + (m : ℂ))‖ := by
    rw [norm_prod]
    calc (c * (1 + |z.im|)) ^ N
        = ∏ _m ∈ Finset.range N, (c * (1 + |z.im|)) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ m ∈ Finset.range N, ‖z + (m : ℂ)‖ :=
          Finset.prod_le_prod (fun _ _ => by positivity) hfac
  have hprod_pos : 0 < ‖∏ m ∈ Finset.range N, (z + (m : ℂ))‖ :=
    lt_of_lt_of_le (by positivity) hprod_lb
  have hnorm_eq : ‖Complex.Gamma z‖ = ‖Complex.Gamma (z + (N : ℂ))‖ / ‖∏ m ∈ Finset.range N, (z + (m : ℂ))‖ := by
    rw [← hrec, norm_mul, mul_div_cancel_right₀ _ hprod_pos.ne']
  rw [hnorm_eq]
  have hpow_le : (1 + |z.im|) ^ K ≤ (1 + |z.im|) ^ N :=
    pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (Nat.le_add_right K shift)
  have hdenom : c ^ N * (1 + |z.im|) ^ K ≤ ‖∏ m ∈ Finset.range N, (z + (m : ℂ))‖ := by
    calc c ^ N * (1 + |z.im|) ^ K
        ≤ c ^ N * (1 + |z.im|) ^ N := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (c * (1 + |z.im|)) ^ N := (mul_pow _ _ _).symm
      _ ≤ _ := hprod_lb
  calc ‖Complex.Gamma (z + (N : ℂ))‖ / ‖∏ m ∈ Finset.range N, (z + (m : ℂ))‖
      ≤ Gmax / (c ^ N * (1 + |z.im|) ^ K) :=
        div_le_div₀ hGmax_pos.le hnum (by positivity) hdenom
    _ = (Gmax / c ^ N) / (1 + |z.im|) ^ K := by rw [div_div]

/-- Uniform horizontal/tail polynomial decay of `Complex.Gamma` for `|z.im| ≥ 1` (no `η` needed). -/
lemma Gamma_vertical_decay_large_im (σ₀ σ₁ : ℝ) (K : ℕ) :
    ∃ C > 0, ∀ z : ℂ, σ₀ ≤ z.re → z.re ≤ σ₁ → 1 ≤ |z.im| →
      ‖Complex.Gamma z‖ ≤ C / (1 + |z.im|) ^ K := by
  obtain ⟨C, hC, hbound⟩ := Gamma_vertical_decay σ₀ σ₁ K 1 (by norm_num)
  refine ⟨C, hC, fun z hz0 hz1 him => hbound z hz0 hz1 fun m _ => ?_⟩
  have h2 : |z.im| ≤ ‖z + (m : ℂ)‖ := by
    have : (z + (m : ℂ)).im = z.im := by simp
    rw [← this]; exact Complex.abs_im_le_norm _
  linarith

lemma norm_sin_sq_eq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz, Complex.sin_add_mul_I]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  nlinarith

lemma norm_cos_sq_eq (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz, Complex.cos_add_mul_I]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im, zero_sub]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  nlinarith

lemma norm_tan_pi_le_of_cos_ge {z : ℂ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hcos : c ≤ |Real.cos (Real.pi * z.re)|) :
    ‖Complex.tan ((Real.pi : ℂ) * z)‖ ≤ c⁻¹ := by
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  have hre : ((Real.pi : ℂ) * z).re = Real.pi * z.re := by simp
  have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
  have hnum : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤ 1 + Real.sinh (Real.pi * z.im) ^ 2 := by
    rw [norm_sin_sq_eq, hre, him]
    have := Real.sin_sq_le_one (Real.pi * z.re)
    linarith
  have hden : c ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 ≤ ‖Complex.cos ((Real.pi : ℂ) * z)‖ ^ 2 := by
    rw [norm_cos_sq_eq, hre, him]
    have : c ^ 2 ≤ Real.cos (Real.pi * z.re) ^ 2 := by
      have hab : |Real.cos (Real.pi * z.re)| ^ 2 = Real.cos (Real.pi * z.re) ^ 2 := sq_abs _
      nlinarith
    linarith
  have hden_pos : 0 < ‖Complex.cos ((Real.pi : ℂ) * z)‖ := by
    have : 0 < ‖Complex.cos ((Real.pi : ℂ) * z)‖ ^ 2 := by nlinarith [sq_nonneg (Real.sinh (Real.pi * z.im))]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; norm_num at this)
  rw [div_le_iff₀ hden_pos]
  have hsq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤ (c⁻¹ * ‖Complex.cos ((Real.pi : ℂ) * z)‖) ^ 2 := by
    rw [mul_pow, inv_pow, inv_mul_eq_div]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    rw [le_div_iff₀ hc2]
    have hc2_le : c ^ 2 ≤ 1 := by nlinarith
    have hsh : 0 ≤ Real.sinh (Real.pi * z.im) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * z)),
    mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg (Complex.cos ((Real.pi : ℂ) * z)))]

lemma norm_tan_pi_le_of_im_ge {z : ℂ} (him : 1 ≤ |z.im|) :
    ‖Complex.tan ((Real.pi : ℂ) * z)‖ ≤ 2 := by
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  have hre : ((Real.pi : ℂ) * z).re = Real.pi * z.re := by simp
  have him' : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
  have hsinh_ge : 1 ≤ |Real.sinh (Real.pi * z.im)| := by
    have h2 : 2 ≤ |Real.pi * z.im| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have := Real.two_le_pi
      nlinarith
    have hsinh_abs : ∀ t : ℝ, 2 ≤ t → 1 ≤ Real.sinh t := fun t ht => by
      rw [Real.sinh_eq]
      have ha : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have hb : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rcases le_or_gt 0 (Real.pi * z.im) with h | h
    · rw [abs_of_nonneg h] at h2
      have := hsinh_abs _ h2
      rw [abs_of_nonneg (by linarith)]; exact this
    · rw [abs_of_neg h] at h2
      have := hsinh_abs _ h2
      rw [Real.sinh_neg] at this
      rw [abs_of_neg (by linarith)]; linarith
  have hsinh_sq : 1 ≤ Real.sinh (Real.pi * z.im) ^ 2 := by
    have := sq_le_sq.mpr (by rwa [abs_of_nonneg zero_le_one] : |1| ≤ |Real.sinh (Real.pi * z.im)|)
    simpa using this
  have hnum : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤ 1 + Real.sinh (Real.pi * z.im) ^ 2 := by
    rw [norm_sin_sq_eq, hre, him']; linarith [Real.sin_sq_le_one (Real.pi * z.re)]
  have hden : Real.sinh (Real.pi * z.im) ^ 2 ≤ ‖Complex.cos ((Real.pi : ℂ) * z)‖ ^ 2 := by
    rw [norm_cos_sq_eq, hre, him']; linarith [sq_nonneg (Real.cos (Real.pi * z.re))]
  have hden_pos : 0 < ‖Complex.cos ((Real.pi : ℂ) * z)‖ := by
    have : 0 < ‖Complex.cos ((Real.pi : ℂ) * z)‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; norm_num at this)
  rw [div_le_iff₀ hden_pos]
  have hsq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤ (2 * ‖Complex.cos ((Real.pi : ℂ) * z)‖) ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * z)), norm_nonneg (Complex.cos ((Real.pi : ℂ) * z))]

lemma norm_cos_pi_ge_of_dist_half_int {x η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hdist : ∀ k : ℤ, η ≤ |x - ((k : ℝ) + 1 / 2)|) :
    2 * η ≤ |Real.cos (Real.pi * x)| := by
  -- Shift x by an integer k so t = x - k ∈ [-1/2, 1/2], then |t| ≤ 1/2 - η.
  let k : ℤ := round x
  let t : ℝ := x - (k : ℝ)
  have ht_abs : |t| ≤ 1 / 2 := abs_sub_round x
  have hcos_eq : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * t)| := by
    have hx : Real.pi * x = Real.pi * t + (k : ℝ) * Real.pi := by dsimp [t]; ring
    rw [hx, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hcos_eq]
  have ht_le : |t| ≤ 1 / 2 - η := by
    rw [abs_le] at ht_abs ⊢
    constructor
    · have h1 := hdist (k - 1)
      have heq : x - (((k - 1 : ℤ) : ℝ) + 1 / 2) = t + 1 / 2 := by push_cast; dsimp [t]; ring
      rw [heq, abs_of_nonneg (by linarith)] at h1
      linarith
    · have h2 := hdist k
      have heq : x - ((k : ℝ) + 1 / 2) = t - 1 / 2 := by dsimp [t]; ring
      rw [heq, abs_of_nonpos (by linarith)] at h2
      linarith
  -- For |t| ≤ 1/2 - η, π * |t| ∈ [0, π/2 - π*η], so cos(π*t) = sin(π/2 - π*|t|) ≥ (2/π) * (π/2 - π*|t|) = 1 - 2|t| ≥ 2η!
  have hcos_sym : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.cos_neg]
  rw [hcos_sym]
  let θ : ℝ := Real.pi / 2 - Real.pi * |t|
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]; nlinarith [Real.pi_pos]
  have hθ1 : θ ≤ Real.pi / 2 := by
    dsimp [θ]; nlinarith [Real.pi_pos, abs_nonneg t]
  have hsin_eq : Real.cos (Real.pi * |t|) = Real.sin θ := by
    dsimp [θ]; rw [Real.sin_pi_div_two_sub]
  rw [hsin_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]))]
  -- Jordan's inequality: (2 / π) * θ ≤ sin θ for θ ∈ [0, π/2]
  have hjordan : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθ1
  have hlb : 2 * η ≤ 2 / Real.pi * θ := by
    dsimp [θ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi / 2 - Real.pi * |t|) = 1 - 2 * |t| := by
      field_simp [hpi]
    rw [heq]; linarith
  linarith

/-! ### Part 2: 1D Vertical Contour Shift Theorem (`vertical_shift_residue`) -/

/-- Exact value of the vertical integral `∫ y in -R..R, I / ((σ - a) + I * (y - b))` in terms of `log` and `arctan`. -/
lemma vertical_pole_integral (d b R : ℝ) (hd : d ≠ 0) :
    (∫ y : ℝ in (-R)..R, I / ((d : ℂ) + ((y - b : ℝ) : ℂ) * I)) =
      (((Real.log (d ^ 2 + (R - b) ^ 2) - Real.log (d ^ 2 + (-R - b) ^ 2)) / 2 : ℝ) : ℂ) +
      (((Real.arctan ((R - b) / d) - Real.arctan ((-R - b) / d)) : ℝ) : ℂ) * I := by
  let F : ℝ → ℂ := fun y =>
    ((Real.log (d ^ 2 + (y - b) ^ 2) / 2 : ℝ) : ℂ) + ((Real.arctan ((y - b) / d) : ℝ) : ℂ) * I
  have hderiv : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt F (I / ((d : ℂ) + ((y - b : ℝ) : ℂ) * I)) y := by
    intro y _
    have hden_pos : 0 < d ^ 2 + (y - b) ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => Real.log (d ^ 2 + (t - b) ^ 2) / 2)
        ((y - b) / (d ^ 2 + (y - b) ^ 2)) y := by
      have hsq : HasDerivAt (fun t : ℝ => d ^ 2 + (t - b) ^ 2) (2 * (y - b)) y := by
        have hsub : HasDerivAt (fun t : ℝ => t - b) 1 y := (hasDerivAt_id y).sub_const b
        simpa using (hsub.pow 2).const_add (d ^ 2)
      have hlog := hsq.log hden_pos.ne'
      have hdiv := hlog.div_const 2
      have heq : 2 * (y - b) / (d ^ 2 + (y - b) ^ 2) / 2 = (y - b) / (d ^ 2 + (y - b) ^ 2) := by ring
      rwa [heq] at hdiv
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan ((t - b) / d))
        (d / (d ^ 2 + (y - b) ^ 2)) y := by
      have hlin : HasDerivAt (fun t : ℝ => (t - b) / d) (1 / d) y :=
        ((hasDerivAt_id y).sub_const b).div_const d
      have harc := (Real.hasDerivAt_arctan ((y - b) / d)).comp y hlin
      have heq : 1 / (1 + ((y - b) / d) ^ 2) * (1 / d) = d / (d ^ 2 + (y - b) ^ 2) := by
        have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
        have h1d : 1 + ((y - b) / d) ^ 2 = (d ^ 2 + (y - b) ^ 2) / d ^ 2 := by
          field_simp [hd]
        rw [h1d]; field_simp [hd, hden_pos.ne']
      rwa [heq] at harc
    have h1C : HasDerivAt (fun t : ℝ => ((Real.log (d ^ 2 + (t - b) ^ 2) / 2 : ℝ) : ℂ))
        (((y - b) / (d ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) y := h1.ofReal_comp
    have h2C : HasDerivAt (fun t : ℝ => ((Real.arctan ((t - b) / d) : ℝ) : ℂ) * I)
        (((d / (d ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) * I) y := h2.ofReal_comp.mul_const I
    have hsum := h1C.add h2C
    have hnz : (d : ℂ) + ((y - b : ℝ) : ℂ) * I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      exact hd this
    have hdenC : ((d ^ 2 + (y - b) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hder_eq : (((y - b) / (d ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) +
        (((d / (d ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) * I) =
        I / ((d : ℂ) + ((y - b : ℝ) : ℂ) * I) := by
      rw [eq_div_iff hnz]
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add, sub_zero] <;>
        field_simp [hden_pos.ne'] <;> ring
    rwa [hder_eq] at hsum
  have hcont : ContinuousOn (fun y : ℝ => I / ((d : ℂ) + ((y - b : ℝ) : ℂ) * I)) (Set.uIcc (-R) R) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun y _ => ?_
    intro h0
    have := congrArg Complex.re h0
    simp at this
    exact hd this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  push_cast
  ring

/-- The limit as `R → ∞` of `I * ∫_{-R}^R (1 / ((σ₁ + iy) - p) - 1 / ((σ₂ + iy) - p)) dy` is `2πi` when `σ₂ < p.re < σ₁`. -/
lemma tendsto_pole_vertical_diff {σ₁ σ₂ : ℝ} {p : ℂ} (h1 : p.re < σ₁) (h2 : σ₂ < p.re) :
    Tendsto (fun R : ℝ =>
      I * (∫ y : ℝ in (-R)..R, (↑σ₁ + ↑y * I - p)⁻¹) -
      I * (∫ y : ℝ in (-R)..R, (↑σ₂ + ↑y * I - p)⁻¹)) atTop (𝓝 (2 * (Real.pi : ℂ) * I)) := by
  have hlog_lim (d b : ℝ) (hd : d ≠ 0) :
      Tendsto (fun R : ℝ => Real.log (d ^ 2 + (R - b) ^ 2) - Real.log (d ^ 2 + (-R - b) ^ 2))
        atTop (𝓝 0) := by
    have hrat : Tendsto (fun R : ℝ => (d ^ 2 + (R - b) ^ 2) / (d ^ 2 + (-R - b) ^ 2)) atTop (𝓝 1) := by
      have h1' : Tendsto (fun R : ℝ => (d ^ 2 / R ^ 2 + (1 - b / R) ^ 2) /
          (d ^ 2 / R ^ 2 + (-1 - b / R) ^ 2)) atTop (𝓝 ((0 + (1 - 0) ^ 2) / (0 + (-1 - 0) ^ 2))) := by
        have hinv : Tendsto (fun R : ℝ => b / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hinv2 : Tendsto (fun R : ℝ => d ^ 2 / R ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        exact ((hinv2.add ((tendsto_const_nhds.sub hinv).pow 2)).div
          (hinv2.add ((tendsto_const_nhds.sub hinv).pow 2)) (by norm_num))
      have h1'' : ((0 : ℝ) + (1 - 0) ^ 2) / (0 + (-1 - 0) ^ 2) = 1 := by norm_num
      rw [h1''] at h1'
      refine h1'.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hR2 : R ^ 2 ≠ 0 := by positivity
      have hden1 : d ^ 2 + (-R - b) ^ 2 ≠ 0 := by positivity
      have hden2 : d ^ 2 / R ^ 2 + (-1 - b / R) ^ 2 ≠ 0 := by
        have : d ^ 2 / R ^ 2 + (-1 - b / R) ^ 2 = (d ^ 2 + (-R - b) ^ 2) / R ^ 2 := by
          field_simp [hR.ne', hR2]
        rw [this]; positivity
      field_simp [hR.ne', hR2, hden1, hden2]
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards with R
    simp only [Function.comp_apply]
    rw [Real.log_div (by positivity) (by positivity)]
  have harctan_pos (d b : ℝ) (hd : 0 < d) :
      Tendsto (fun R : ℝ => Real.arctan ((R - b) / d) - Real.arctan ((-R - b) / d))
        atTop (𝓝 Real.pi) := by
    have hp : Tendsto (fun R : ℝ => (R - b) / d) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hd
    have hm : Tendsto (fun R : ℝ => (-R - b) / d) atTop atBot := by
      have : Tendsto (fun R : ℝ => -R - b) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
      exact this.atBot_div_const hd
    have h1' := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hp
    have h2' := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hm
    have hsub := h1'.sub h2'
    have heq : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
    rwa [heq] at hsub
  have harctan_neg (d b : ℝ) (hd : d < 0) :
      Tendsto (fun R : ℝ => Real.arctan ((R - b) / d) - Real.arctan ((-R - b) / d))
        atTop (𝓝 (-Real.pi)) := by
    have hpos := harctan_pos (-d) b (by linarith)
    have := hpos.neg
    refine this.congr fun R => ?_
    rw [show (R - b) / (-d) = -((R - b) / d) by ring,
      show (-R - b) / (-d) = -((-R - b) / d) by ring, Real.arctan_neg, Real.arctan_neg]
    ring
  have hside (σ : ℝ) (hd : σ - p.re ≠ 0) :
      ∀ R : ℝ, I * (∫ y : ℝ in (-R)..R, (↑σ + ↑y * I - p)⁻¹) =
        (((Real.log ((σ - p.re) ^ 2 + (R - p.im) ^ 2) - Real.log ((σ - p.re) ^ 2 + (-R - p.im) ^ 2)) / 2 : ℝ) : ℂ) +
        (((Real.arctan ((R - p.im) / (σ - p.re)) - Real.arctan ((-R - p.im) / (σ - p.re))) : ℝ) : ℂ) * I := by
    intro R
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (fun y : ℝ => I * (↑σ + ↑y * I - p)⁻¹) =
        fun y : ℝ => I / (((σ - p.re : ℝ) : ℂ) + ((y - p.im : ℝ) : ℂ) * I) := by
      funext y
      rw [div_eq_mul_inv]
      congr 2
      apply Complex.ext <;> simp
    rw [hcongr, vertical_pole_integral (σ - p.re) p.im R hd]
  have hd1 : 0 < σ₁ - p.re := sub_pos.mpr h1
  have hd2 : σ₂ - p.re < 0 := sub_neg.mpr h2
  have ht1 : Tendsto (fun R : ℝ => I * ∫ y : ℝ in (-R)..R, (↑σ₁ + ↑y * I - p)⁻¹)
      atTop (𝓝 ((Real.pi : ℂ) * I)) := by
    simp_rw [hside σ₁ hd1.ne']
    have ha := (Complex.continuous_ofReal.tendsto 0).comp
      (by simpa using (hlog_lim (σ₁ - p.re) p.im hd1.ne').div_const 2)
    have hb := ((Complex.continuous_ofReal.tendsto Real.pi).comp (harctan_pos (σ₁ - p.re) p.im hd1)).mul_const I
    simpa using ha.add hb
  have ht2 : Tendsto (fun R : ℝ => I * ∫ y : ℝ in (-R)..R, (↑σ₂ + ↑y * I - p)⁻¹)
      atTop (𝓝 (-(Real.pi : ℂ) * I)) := by
    simp_rw [hside σ₂ hd2.ne]
    have ha := (Complex.continuous_ofReal.tendsto 0).comp
      (by simpa using (hlog_lim (σ₂ - p.re) p.im hd2.ne).div_const 2)
    have hb := ((Complex.continuous_ofReal.tendsto (-Real.pi)).comp (harctan_neg (σ₂ - p.re) p.im hd2)).mul_const I
    simpa using ha.add hb
  have hsub := ht1.sub ht2
  have heq : (Real.pi : ℂ) * I - -(Real.pi : ℂ) * I = 2 * (Real.pi : ℂ) * I := by ring
  rwa [heq] at hsub

/-- Horizontal edge integral of `(z - p)⁻¹` tends to `0` as `|y| → ∞`. -/
lemma tendsto_pole_horiz_zero (σ₂ σ₁ : ℝ) (p : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + ((s * R : ℝ) : ℂ) * I - p)⁻¹) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => |σ₁ - σ₂| * (1 / (R + -|p.im|))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => (1 : ℝ) / (R + -|p.im|)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add (tendsto_const_nhds (x := -|p.im|)))
    simpa using h0.const_mul |σ₁ - σ₂|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (|p.im| + 1)] with R hR
  have hden : 0 < R - |p.im| := by linarith
  have hbd : ∀ x ∈ Set.uIoc σ₂ σ₁, ‖((x : ℂ) + ((s * R : ℝ) : ℂ) * I - p)⁻¹‖ ≤ (R - |p.im|)⁻¹ := by
    intro x _
    rw [norm_inv]
    refine inv_anti₀ hden ?_
    have him : |((x : ℂ) + ((s * R : ℝ) : ℂ) * I - p).im| = |s * R - p.im| := by simp
    calc R - |p.im| = |s * R| - |p.im| := by
            rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith [abs_nonneg p.im] : 0 < R)]
      _ ≤ |s * R - p.im| := abs_sub_abs_le_abs_sub _ _
      _ = |((x : ℂ) + ((s * R : ℝ) : ℂ) * I - p).im| := him.symm
      _ ≤ ‖(x : ℂ) + ((s * R : ℝ) : ℂ) * I - p‖ := Complex.abs_im_le_norm _
  calc ‖∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + ((s * R : ℝ) : ℂ) * I - p)⁻¹‖
      ≤ (R - |p.im|)⁻¹ * |σ₁ - σ₂| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = |σ₁ - σ₂| * (1 / (R + -|p.im|)) := by rw [one_div]; ring

/-- 1D Vertical Contour Shift Theorem with finitely many simple poles. -/
theorem vertical_shift_residue {σ₁ σ₂ : ℝ} (hσ : σ₂ < σ₁) (P : Finset ℂ)
    (hP : ∀ p ∈ P, σ₂ < p.re ∧ p.re < σ₁)
    (f : ℂ → ℂ) (res : ℂ → ℂ)
    (hdiff : ∀ z : ℂ, σ₂ ≤ z.re → z.re ≤ σ₁ → z ∉ P → DifferentiableAt ℂ f z)
    (hpole : ∀ p ∈ P, ∃ h : ℂ → ℂ, DifferentiableAt ℂ h p ∧ h p = res p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = h z / (z - p))
    (htail : ∃ C Y : ℝ, 0 ≤ C ∧ 0 ≤ Y ∧ ∀ z : ℂ, σ₂ ≤ z.re → z.re ≤ σ₁ → Y ≤ |z.im| →
      ‖f z‖ ≤ C / (1 + |z.im|) ^ 2) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f (σ₁ + (y : ℂ) * I)) =
      (∑ p ∈ P, res p) + (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f (σ₂ + (y : ℂ) * I)) := by
  classical
  -- Step 1: Extend `g z := f z - ∑ p ∈ P, res p / (z - p)` continuously across each `p ∈ P`.
  have hlim_p : ∀ p ∈ P, ∃ L : ℂ, Tendsto (fun z => f z - ∑ q ∈ P, res q / (z - q)) (𝓝[≠] p) (𝓝 L) := by
    intro p hp
    obtain ⟨h, hh, hhp, heq⟩ := hpole p hp
    have hslope : Tendsto (fun z => (h z - h p) / (z - p)) (𝓝[≠] p) (𝓝 (deriv h p)) := by
      have := hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt
      refine this.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
      simp only [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
    have hrest : ContinuousAt (fun z => ∑ q ∈ P.erase p, res q / (z - q)) p := by
      change Tendsto (fun z => ∑ q ∈ P.erase p, res q / (z - q)) (𝓝 p) (𝓝 (∑ q ∈ P.erase p, res q / (p - q)))
      exact tendsto_finsetSum _ fun q hq =>
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)).tendsto
    refine ⟨deriv h p - ∑ q ∈ P.erase p, res q / (p - q), ?_⟩
    have hcomb := hslope.sub (hrest.tendsto.mono_left nhdsWithin_le_nhds)
    refine hcomb.congr' ?_
    filter_upwards [heq, self_mem_nhdsWithin] with z hfz hz
    rw [← Finset.add_sum_erase _ _ hp, hfz, hhp]
    ring
  let g : ℂ → ℂ := fun z =>
    if hz : z ∈ P then (hlim_p z hz).choose else f z - ∑ q ∈ P, res q / (z - q)
  have hg_off : ∀ z ∉ P, g z = f z - ∑ q ∈ P, res q / (z - q) := fun z hz => dif_neg hz
  have hg_cont : ∀ z : ℂ, σ₂ ≤ z.re → z.re ≤ σ₁ → ContinuousAt g z := by
    intro z hz2 hz1
    by_cases hz : z ∈ P
    · rw [continuousAt_iff_punctured_nhds]
      have hgz : g z = (hlim_p z hz).choose := dif_pos hz
      rw [hgz]
      refine (hlim_p z hz).choose_spec.congr' ?_
      have hopen : ((P : Set ℂ) \ {z})ᶜ ∈ 𝓝 z :=
        (Set.Finite.isClosed ((P.finite_toSet).sdiff)).isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hw hne
      have hwP : w ∉ P := fun h => hw ⟨h, hne⟩
      rw [hg_off w hwP]
    · have hf_cont : ContinuousAt f z := (hdiff z hz2 hz1 hz).continuousAt
      have hsum_cont : ContinuousAt (fun w => ∑ q ∈ P, res q / (w - q)) z := by
        change Tendsto (fun w => ∑ q ∈ P, res q / (w - q)) (𝓝 z) (𝓝 (∑ q ∈ P, res q / (z - q)))
        exact tendsto_finsetSum _ fun q hq =>
          (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
            (sub_ne_zero.mpr (fun (h : z = q) => hz (h ▸ hq)))).tendsto
      have hopen : (P : Set ℂ)ᶜ ∈ 𝓝 z :=
        P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
      refine (hf_cont.sub hsum_cont).congr ?_
      filter_upwards [hopen] with w hw
      exact (hg_off w hw).symm
  have hg_diff : ∀ z : ℂ, σ₂ ≤ z.re → z.re ≤ σ₁ → z ∉ P → DifferentiableAt ℂ g z := by
    intro z hz2 hz1 hz
    have hsum_diff : DifferentiableAt ℂ (fun w => ∑ q ∈ P, res q / (w - q)) z :=
      DifferentiableAt.fun_sum fun q hq =>
        (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _))
          (sub_ne_zero.mpr (fun h => hz (h ▸ hq)))
    have hopen : (P : Set ℂ)ᶜ ∈ 𝓝 z := P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
    refine ((hdiff z hz2 hz1 hz).sub hsum_diff).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with w hw
    exact hg_off w hw
  -- Step 2: Integrability of `y ↦ f (σ + I * y)` on `ℝ` for `σ ∈ {σ₁, σ₂}` (no poles on the lines).
  have hf_int_line : ∀ σ : ℝ, σ₂ ≤ σ → σ ≤ σ₁ → (∀ p ∈ P, p.re ≠ σ) →
      Integrable (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * I)) volume := by
    intro σ hσ2 hσ1 hnoP
    have hcont : Continuous (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro y
      have hnotP : (σ : ℂ) + (y : ℂ) * I ∉ P := fun h => hnoP _ h (by simp)
      have hdf := (hdiff ((σ : ℂ) + (y : ℂ) * I) (by simp [hσ2]) (by simp [hσ1]) hnotP).continuousAt
      exact ContinuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) hdf (by fun_prop)
    obtain ⟨C, Y, hC, hY, htail_bd⟩ := htail
    -- Bound on compact `[-Y, Y]`
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Y) (b := Y)).exists_bound_of_continuousOn hcont.continuousOn
    let Kbd : ℝ := max (max M 0 * (1 + Y) ^ 2) C
    have hKbd_nn : 0 ≤ Kbd := le_trans hC (le_max_right _ _)
    have hdom_int : Integrable (fun y : ℝ => Kbd * (1 + y ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq).const_mul Kbd
    -- Wait: `(1 + |y|)^2 ≥ 1 + y^2`, so `Kbd / (1 + |y|)^2 ≤ Kbd * (1 + y^2)⁻¹`!
    refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hsq : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by
      have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      nlinarith [abs_nonneg y]
    have h1y_pos : 0 < 1 + y ^ 2 := by positivity
    by_cases hy : Y ≤ |y|
    · have h1 := htail_bd ((σ : ℂ) + (y : ℂ) * I) (by simp [hσ2]) (by simp [hσ1]) (by simp [hy])
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, add_zero, zero_add] at h1
      calc ‖f ((σ : ℂ) + (y : ℂ) * I)‖
          ≤ C / (1 + |y|) ^ 2 := h1
        _ ≤ Kbd / (1 + |y|) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ Kbd / (1 + y ^ 2) := div_le_div_of_nonneg_left hKbd_nn h1y_pos hsq
        _ = Kbd * (1 + y ^ 2)⁻¹ := div_eq_mul_inv _ _
    · push Not at hy
      have hy_mem : y ∈ Set.Icc (-Y) Y := abs_le.mp hy.le
      have h1 : ‖f ((σ : ℂ) + (y : ℂ) * I)‖ ≤ M := hM y hy_mem
      have h2 : 1 + y ^ 2 ≤ (1 + Y) ^ 2 := by
        have : y ^ 2 ≤ Y ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hY]; exact hy.le)
        nlinarith
      have hMle : max M 0 * (1 + Y) ^ 2 ≤ Kbd := le_max_left _ _
      rw [← div_eq_mul_inv, le_div_iff₀ h1y_pos]
      calc ‖f ((σ : ℂ) + (y : ℂ) * I)‖ * (1 + y ^ 2)
          ≤ max M 0 * (1 + Y) ^ 2 :=
            mul_le_mul (le_trans h1 (le_max_left _ _)) h2 h1y_pos.le (le_max_right _ _)
        _ ≤ Kbd := hMle
  have hf_int1 := hf_int_line σ₁ hσ.le le_rfl (fun p hp => (hP p hp).2.ne)
  have hf_int2 := hf_int_line σ₂ le_rfl hσ.le (fun p hp => (hP p hp).1.ne')
  -- Step 3: For all large `R`, apply Cauchy–Goursat to `g` on `[σ₂, σ₁] × [-R, R]`.
  obtain ⟨C, Y, hC, hY, htail_bd⟩ := htail
  let R₀ : ℝ := max (max Y 1) ((∑ p ∈ P, |p.im|) + 1)
  have hrect : ∀ R : ℝ, R₀ ≤ R →
      I * (∫ y : ℝ in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (-R)..R, f ((σ₂ : ℂ) + (y : ℂ) * I)) =
      (∑ p ∈ P, res p * (I * (∫ y : ℝ in (-R)..R, ((σ₁ : ℂ) + (y : ℂ) * I - p)⁻¹) -
        I * (∫ y : ℝ in (-R)..R, ((σ₂ : ℂ) + (y : ℂ) * I - p)⁻¹))) +
      ((∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + (R : ℂ) * I)) -
       (∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I))) -
      (∑ p ∈ P, res p * ((∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + (R : ℂ) * I - p)⁻¹) -
        (∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + ((-R : ℝ) : ℂ) * I - p)⁻¹))) := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_right Y 1).trans ((le_max_left _ _).trans hR))
    have hR_p : ∀ p ∈ P, |p.im| < R := fun p hp => by
      have hle : |p.im| ≤ ∑ q ∈ P, |q.im| := Finset.single_le_sum (f := fun q : ℂ => |q.im|) (fun _ _ => abs_nonneg _) hp
      have : (∑ q ∈ P, |q.im|) + 1 ≤ R := (le_max_right _ _).trans hR
      linarith
    let z0 : ℂ := (σ₂ : ℂ) + ((-R : ℝ) : ℂ) * I
    let w0 : ℂ := (σ₁ : ℂ) + (R : ℂ) * I
    have hz0_re : z0.re = σ₂ := by simp [z0]
    have hz0_im : z0.im = -R := by simp [z0]
    have hw0_re : w0.re = σ₁ := by simp [w0]
    have hw0_im : w0.im = R := by simp [w0]
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g z0 w0 (P : Set ℂ) P.countable_toSet
      (fun u hu => (hg_cont u (by rw [hz0_re, hw0_re, Set.uIcc_of_le hσ.le] at hu; exact hu.1.1)
        (by rw [hz0_re, hw0_re, Set.uIcc_of_le hσ.le] at hu; exact hu.1.2)).continuousWithinAt)
      (fun u hu => hg_diff u
        (by rw [hz0_re, hw0_re, min_eq_left hσ.le] at hu; exact hu.1.1.1.le)
        (by rw [hz0_re, hw0_re, max_eq_right hσ.le] at hu; exact hu.1.1.2.le)
        hu.2)
    rw [hz0_re, hz0_im, hw0_re, hw0_im] at hcg
    simp only [smul_eq_mul] at hcg
    -- Rewrite `g` as `f - ∑ res / (z - p)` on all 4 boundary edges
    have hedge_v (σ : ℝ) (hσ2 : σ₂ ≤ σ) (hσ1 : σ ≤ σ₁) (hnoP : ∀ p ∈ P, p.re ≠ σ) :
        (∫ y : ℝ in (-R)..R, g ((σ : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in (-R)..R, f ((σ : ℂ) + (y : ℂ) * I)) -
        ∑ p ∈ P, res p * (∫ y : ℝ in (-R)..R, ((σ : ℂ) + (y : ℂ) * I - p)⁻¹) := by
      have hcongr : EqOn (fun y : ℝ => g ((σ : ℂ) + (y : ℂ) * I))
          (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * I) - ∑ p ∈ P, res p * ((σ : ℂ) + (y : ℂ) * I - p)⁻¹)
          (Set.uIcc (-R) R) := by
        intro y _
        dsimp only
        have hnotP : (σ : ℂ) + (y : ℂ) * I ∉ P := fun h => hnoP _ h (by simp)
        rw [hg_off _ hnotP]
        simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_congr hcongr]
      have hf_ii : IntervalIntegrable (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * I)) volume (-R) R := by
        refine (ContinuousOn.intervalIntegrable fun y _ => ?_)
        have hnotP : (σ : ℂ) + (y : ℂ) * I ∉ P := fun h => hnoP _ h (by simp)
        exact (ContinuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I)
          (hdiff _ (by simp [hσ2]) (by simp [hσ1]) hnotP).continuousAt (by fun_prop)).continuousWithinAt
      have hp_ii : ∀ p ∈ P, IntervalIntegrable (fun y : ℝ => res p * ((σ : ℂ) + (y : ℂ) * I - p)⁻¹) volume (-R) R := by
        intro p hp
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ (by fun_prop) fun y _ h0 => ?_))
        have := congrArg Complex.re h0
        simp at this
        exact hnoP p hp (by linarith)
      have hsum_ii : IntervalIntegrable (fun y : ℝ => ∑ p ∈ P, res p * ((σ : ℂ) + (y : ℂ) * I - p)⁻¹) volume (-R) R := by
        have h := IntervalIntegrable.sum P hp_ii
        rwa [show (∑ p ∈ P, fun y : ℝ => res p * ((σ : ℂ) + (y : ℂ) * I - p)⁻¹) =
            (fun y : ℝ => ∑ p ∈ P, res p * ((σ : ℂ) + (y : ℂ) * I - p)⁻¹) by funext y; simp] at h
      rw [intervalIntegral.integral_sub hf_ii hsum_ii, intervalIntegral.integral_finsetSum hp_ii]
      congr 1
      refine Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _
    have hedge_h (y0 : ℝ) (hnoP : ∀ p ∈ P, p.im ≠ y0) :
        (∫ x : ℝ in σ₂..σ₁, g ((x : ℂ) + (y0 : ℂ) * I)) =
        (∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + (y0 : ℂ) * I)) -
        ∑ p ∈ P, res p * (∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + (y0 : ℂ) * I - p)⁻¹) := by
      have hcongr : EqOn (fun x : ℝ => g ((x : ℂ) + (y0 : ℂ) * I))
          (fun x : ℝ => f ((x : ℂ) + (y0 : ℂ) * I) - ∑ p ∈ P, res p * ((x : ℂ) + (y0 : ℂ) * I - p)⁻¹)
          (Set.uIcc σ₂ σ₁) := by
        intro x _
        dsimp only
        have hnotP : (x : ℂ) + (y0 : ℂ) * I ∉ P := fun h => hnoP _ h (by simp)
        rw [hg_off _ hnotP]
        simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_congr hcongr]
      have hf_ii : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y0 : ℂ) * I)) volume σ₂ σ₁ := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le hσ.le] at hx
        have hnotP : (x : ℂ) + (y0 : ℂ) * I ∉ P := fun h => hnoP _ h (by simp)
        exact (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (y0 : ℂ) * I)
          (hdiff _ (by simp [hx.1]) (by simp [hx.2]) hnotP).continuousAt (by fun_prop)).continuousWithinAt
      have hp_ii : ∀ p ∈ P, IntervalIntegrable (fun x : ℝ => res p * ((x : ℂ) + (y0 : ℂ) * I - p)⁻¹) volume σ₂ σ₁ := by
        intro p hp
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => ?_))
        have := congrArg Complex.im h0
        simp at this
        exact hnoP p hp (by linarith)
      have hsum_ii : IntervalIntegrable (fun x : ℝ => ∑ p ∈ P, res p * ((x : ℂ) + (y0 : ℂ) * I - p)⁻¹) volume σ₂ σ₁ := by
        have h := IntervalIntegrable.sum P hp_ii
        rwa [show (∑ p ∈ P, fun x : ℝ => res p * ((x : ℂ) + (y0 : ℂ) * I - p)⁻¹) =
            (fun x : ℝ => ∑ p ∈ P, res p * ((x : ℂ) + (y0 : ℂ) * I - p)⁻¹) by funext x; simp] at h
      rw [intervalIntegral.integral_sub hf_ii hsum_ii, intervalIntegral.integral_finsetSum hp_ii]
      congr 1
      refine Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _
    have hv1 := hedge_v σ₁ hσ.le le_rfl (fun p hp => (hP p hp).2.ne)
    have hv2 := hedge_v σ₂ le_rfl hσ.le (fun p hp => (hP p hp).1.ne')
    have hh1 := hedge_h R (fun p hp => by have := (abs_lt.mp (hR_p p hp)).2; linarith)
    have hh2 := hedge_h (-R) (fun p hp => by have := (abs_lt.mp (hR_p p hp)).1; linarith)
    rw [hv1, hv2, hh1, hh2] at hcg
    have hcomm (σ : ℝ) : (∑ i ∈ P, I * (res i * ∫ y : ℝ in (-R)..R, ((σ : ℂ) + (y : ℂ) * I - i)⁻¹)) =
        ∑ i ∈ P, res i * (I * ∫ y : ℝ in (-R)..R, ((σ : ℂ) + (y : ℂ) * I - i)⁻¹) :=
      Finset.sum_congr rfl fun _ _ => by ring
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at hcg ⊢
    rw [hcomm σ₁, hcomm σ₂] at hcg
    linear_combination hcg
  -- Step 4: Take `R → ∞` on both sides of `hrect`.
  have hLHS : Tendsto (fun R : ℝ =>
      I * (∫ y : ℝ in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (-R)..R, f ((σ₂ : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 (I * (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
          I * (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * I)))) := by
    have ht1 := (intervalIntegral_tendsto_integral hf_int1 tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have ht2 := (intervalIntegral_tendsto_integral hf_int2 tendsto_neg_atTop_atBot tendsto_id).const_mul I
    exact ht1.sub ht2
  have hhoriz_f (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Tendsto (fun R : ℝ => ∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + ((s * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun R : ℝ => (1 + R) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_const_nhds.add_atTop tendsto_id)
    have hlim : Tendsto (fun R : ℝ => C / (1 + R) ^ 2 * |σ₁ - σ₂|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hpow2).mul_const |σ₁ - σ₂|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (max Y 0)] with R hR
    have hR0 : 0 ≤ R := (le_max_right Y 0).trans hR
    have hRY : Y ≤ R := (le_max_left Y 0).trans hR
    have hsR : |s * R| = R := by
      rcases hs with rfl | rfl <;> simp [abs_of_nonneg hR0]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hσ.le] at hx
    have hb := htail_bd ((x : ℂ) + ((s * R : ℝ) : ℂ) * I) (by simp [hx.1.le]) (by simp [hx.2]) (by simp [hsR, hRY])
    simpa [hsR] using hb
  have hhf1 : Tendsto (fun R : ℝ => ∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_f 1 (Or.inl rfl)
  have hhf2 : Tendsto (fun R : ℝ => ∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_f (-1) (Or.inr rfl)
  have hhp1 (p : ℂ) : Tendsto (fun R : ℝ => ∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + (R : ℂ) * I - p)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_pole_horiz_zero σ₂ σ₁ p 1 (Or.inl rfl)
  have hhp2 (p : ℂ) : Tendsto (fun R : ℝ => ∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + ((-R : ℝ) : ℂ) * I - p)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_pole_horiz_zero σ₂ σ₁ p (-1) (Or.inr rfl)
  have hRHS : Tendsto (fun R : ℝ =>
      (∑ p ∈ P, res p * (I * (∫ y : ℝ in (-R)..R, ((σ₁ : ℂ) + (y : ℂ) * I - p)⁻¹) -
        I * (∫ y : ℝ in (-R)..R, ((σ₂ : ℂ) + (y : ℂ) * I - p)⁻¹))) +
      ((∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + (R : ℂ) * I)) -
       (∫ x : ℝ in σ₂..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I))) -
      (∑ p ∈ P, res p * ((∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + (R : ℂ) * I - p)⁻¹) -
        (∫ x : ℝ in σ₂..σ₁, ((x : ℂ) + ((-R : ℝ) : ℂ) * I - p)⁻¹)))) atTop
      (𝓝 ((∑ p ∈ P, res p * (2 * (Real.pi : ℂ) * I)) + (0 - 0) - (∑ p ∈ P, res p * (0 - 0)))) :=
    ((tendsto_finsetSum P fun p hp =>
      (tendsto_pole_vertical_diff (hP p hp).2 (hP p hp).1).const_mul (res p)).add
      (hhf1.sub hhf2)).sub
      (tendsto_finsetSum P fun p _ => ((hhp1 p).sub (hhp2 p)).const_mul (res p))
  have heq : I * (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * I)) =
      (∑ p ∈ P, res p) * (2 * (Real.pi : ℂ) * I) := by
    have huniq := tendsto_nhds_unique hLHS (hRHS.congr' (by
      filter_upwards [eventually_ge_atTop R₀] with R hR
      exact (hrect R hR).symm))
    simp only [sub_zero, add_zero, mul_zero, Finset.sum_const_zero] at huniq
    rw [huniq, Finset.sum_mul]
  have h2piI : 2 * (Real.pi : ℂ) * I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hdiv := congrArg (fun z : ℂ => z / (2 * (Real.pi : ℂ) * I)) heq
  rw [mul_div_cancel_right₀ _ h2piI] at hdiv
  have hdiv_lhs : (I * (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * I))) / (2 * (Real.pi : ℂ) * I) =
      (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
      (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * I)) := by
    field_simp [h2pi, I_ne_zero]
  rw [hdiv_lhs] at hdiv
  linear_combination hdiv

end OMA.P_arxiv_2611_22414_R2_H2

/-!
Module B for `arxiv-2611.22414.R2.H2`:
The Grassmannian determinant / circle-average identity.

For any `m h : ℕ`, any `shell : Finset α` with `shell.card = m + h`, and any `s : α → ℂ`
injective on `shell`, define:
  `Φ u = ∑ S ∈ shell.powersetCard h, Complex.exp (-u * ∑ j ∈ S, s j) / ∏ i ∈ shell \ S, ∏ j ∈ S, (s i - s j)`
  `D   = (Matrix.of (fun i j : Fin h => if (j : ℕ) ≤ m + (i : ℕ) then (((m + (i : ℕ) - (j : ℕ)).factorial : ℝ))⁻¹ else 0)).det`
Then for every `c₀ : ℂ` and `r > 0`:
  `Real.circleAverage (fun u => Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) * Φ u) 0 r = (D : ℂ)`.
-/

namespace OMA.P_arxiv_2611_22414_R2_H2_B

open scoped BigOperators Topology
open Filter Complex Metric Matrix

/-! ### Part 1: Entire Taylor remainder of `Complex.exp (-u * c)` -/

noncomputable def expRemAux : ℕ → ℂ → ℂ → ℂ
  | 0, c, u => Complex.exp (-u * c)
  | k + 1, c, u => dslope (expRemAux k c) 0 u

private lemma differentiable_expRemAux (k : ℕ) (c : ℂ) : Differentiable ℂ (expRemAux k c) := by
  induction k with
  | zero =>
    change Differentiable ℂ (fun u => Complex.exp (-u * c))
    fun_prop
  | succ k ih =>
    change Differentiable ℂ (dslope (expRemAux k c) 0)
    rw [← differentiableOn_univ] at ih ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr ih

private lemma expRemAux_expand (k : ℕ) (c u : ℂ) :
    Complex.exp (-u * c) =
      (∑ j ∈ Finset.range k, expRemAux j c 0 * u ^ j) + u ^ k * expRemAux k c u := by
  induction k with
  | zero => simp [expRemAux]
  | succ k ih =>
    have hstep : u * expRemAux (k + 1) c u = expRemAux k c u - expRemAux k c 0 := by
      simpa [expRemAux] using sub_smul_dslope (expRemAux k c) 0 u
    rw [Finset.sum_range_succ, ih]
    have h1 : u ^ (k + 1) * expRemAux (k + 1) c u = u ^ k * (u * expRemAux (k + 1) c u) := by ring
    rw [h1, hstep]
    ring

private lemma summable_exp_term (c u : ℂ) :
    Summable (fun n : ℕ => (-u * c) ^ n / (n.factorial : ℂ)) := by
  refine Summable.of_norm ?_
  have h := Real.summable_pow_div_factorial ‖-u * c‖
  exact h.congr fun n => by simp [norm_pow]

private lemma exp_eq_sum_add_tail (k : ℕ) (c u : ℂ) :
    Complex.exp (-u * c) =
      (∑ j ∈ Finset.range k, (-c) ^ j / (j.factorial : ℂ) * u ^ j) +
      u ^ k * ∑' j : ℕ, (-c) ^ (k + j) / ((k + j).factorial : ℂ) * u ^ j := by
  have hsum : Summable (fun n : ℕ => (-c) ^ n / (n.factorial : ℂ) * u ^ n) := by
    refine (summable_exp_term c u).congr fun n => ?_
    rw [show -u * c = (-c) * u by ring, mul_pow]
    ring
  have hexp : Complex.exp (-u * c) = ∑' n : ℕ, (-c) ^ n / (n.factorial : ℂ) * u ^ n := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n => ?_
    rw [show -u * c = (-c) * u by ring, mul_pow]
    ring
  rw [hexp, ← hsum.sum_add_tsum_nat_add k]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [pow_add]
  ring

private lemma tendsto_exp_tail (k : ℕ) (c : ℂ) :
    Tendsto (fun u : ℂ => ∑' j : ℕ, (-c) ^ (k + j) / ((k + j).factorial : ℂ) * u ^ j)
      (𝓝 0) (𝓝 ((-c) ^ k / (k.factorial : ℂ))) := by
  have hsum_norm : Summable (fun j : ℕ => ‖c‖ ^ (k + j) / ((k + j).factorial : ℝ)) := by
    have h0 := (Real.summable_pow_div_factorial ‖c‖).comp_injective (add_right_injective k)
    simpa [Function.comp_def, add_comm] using h0
  have hsum_shift : Summable (fun j : ℕ => ‖c‖ ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ)) := by
    have h0 := hsum_norm.comp_injective Nat.succ_injective
    simpa [Function.comp_def] using h0
  let B : ℝ := ∑' j : ℕ, ‖c‖ ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ)
  have hB : 0 ≤ B := tsum_nonneg fun j => by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one (div_pos hε (by positivity : 0 < B + 1)))]
    with u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hu1 : ‖u‖ ≤ 1 := (lt_of_lt_of_le hu (min_le_left _ _)).le
  have hu2 : ‖u‖ < ε / (B + 1) := lt_of_lt_of_le hu (min_le_right _ _)
  have hsum_u : Summable (fun j : ℕ => (-c) ^ (k + j) / ((k + j).factorial : ℂ) * u ^ j) := by
    refine Summable.of_norm_bounded (g := fun j => ‖c‖ ^ (k + j) / ((k + j).factorial : ℝ)) hsum_norm fun j => ?_
    simp only [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    calc ‖c‖ ^ (k + j) / ((k + j).factorial : ℝ) * ‖u‖ ^ j
        ≤ ‖c‖ ^ (k + j) / ((k + j).factorial : ℝ) * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg u) hu1
      _ = ‖c‖ ^ (k + j) / ((k + j).factorial : ℝ) := mul_one _
  have hsplit := hsum_u.tsum_eq_zero_add
  rw [dist_eq_norm, hsplit]
  simp only [add_zero, pow_zero, mul_one, add_sub_cancel_left]
  have hsum_u1 : Summable (fun j : ℕ => (-c) ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℂ) * u ^ (j + 1)) :=
    hsum_u.comp_injective Nat.succ_injective
  have hnorm_le : ‖∑' j : ℕ, (-c) ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℂ) * u ^ (j + 1)‖ ≤ ‖u‖ * B := by
    calc ‖∑' j : ℕ, (-c) ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℂ) * u ^ (j + 1)‖
        ≤ ∑' j : ℕ, ‖(-c) ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℂ) * u ^ (j + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_u1.norm
      _ ≤ ∑' j : ℕ, ‖u‖ * (‖c‖ ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ)) := by
          refine Summable.tsum_le_tsum (fun j => ?_) hsum_u1.norm (hsum_shift.mul_left ‖u‖)
          simp only [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, pow_succ]
          calc ‖c‖ ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ) * (‖u‖ ^ j * ‖u‖)
              = ‖u‖ * (‖c‖ ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ) * ‖u‖ ^ j) := by ring
            _ ≤ ‖u‖ * (‖c‖ ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ) * 1) := by
                gcongr; exact pow_le_one₀ (norm_nonneg u) hu1
            _ = ‖u‖ * (‖c‖ ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ)) := by ring
      _ = ‖u‖ * B := tsum_mul_left
  calc ‖∑' j : ℕ, (-c) ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℂ) * u ^ (j + 1)‖
      ≤ ‖u‖ * B := hnorm_le
    _ ≤ ‖u‖ * (B + 1) := by gcongr; linarith
    _ < (ε / (B + 1)) * (B + 1) := by gcongr
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma expRemAux_zero (k : ℕ) (c : ℂ) :
    expRemAux k c 0 = (-c) ^ k / (k.factorial : ℂ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcont : Tendsto (expRemAux k c) (𝓝[≠] 0) (𝓝 (expRemAux k c 0)) :=
      (differentiable_expRemAux k c).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htail : Tendsto (fun u : ℂ => ∑' j : ℕ, (-c) ^ (k + j) / ((k + j).factorial : ℂ) * u ^ j)
        (𝓝[≠] 0) (𝓝 ((-c) ^ k / (k.factorial : ℂ))) :=
      (tendsto_exp_tail k c).mono_left nhdsWithin_le_nhds
    have heq : expRemAux k c =ᶠ[𝓝[≠] 0]
        (fun u : ℂ => ∑' j : ℕ, (-c) ^ (k + j) / ((k + j).factorial : ℂ) * u ^ j) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hne : u ^ k ≠ 0 := pow_ne_zero k hu
      have h1 := expRemAux_expand k c u
      have h2 := exp_eq_sum_add_tail k c u
      have hsum_eq : (∑ j ∈ Finset.range k, expRemAux j c 0 * u ^ j) =
          ∑ j ∈ Finset.range k, (-c) ^ j / (j.factorial : ℂ) * u ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
      rw [hsum_eq] at h1
      exact mul_left_cancel₀ hne (by linear_combination h2 - h1)
    exact tendsto_nhds_unique hcont (htail.congr' heq.symm)

theorem exp_taylor_rem (Z : ℕ) (c : ℂ) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧
      ∀ u : ℂ, Complex.exp (-u * c) =
        (∑ k ∈ Finset.range (Z + 1), (-c) ^ k / (k.factorial : ℂ) * u ^ k) +
        u ^ (Z + 1) * R u := by
  refine ⟨expRemAux (Z + 1) c, differentiable_expRemAux (Z + 1) c, fun u => ?_⟩
  rw [expRemAux_expand (Z + 1) c u]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [expRemAux_zero k c]

/-! ### Part 2: Finite-set minimum sum lemma -/

private lemma finset_orderIso_ge (S : Finset ℕ) (i : Fin S.card) :
    (i : ℕ) ≤ (S.orderIsoOfFin rfl i : ℕ) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (S.orderIsoOfFin rfl ⟨k, by omega⟩ : ℕ) < (S.orderIsoOfFin rfl ⟨k + 1, hk⟩ : ℕ) :=
      (S.orderIsoOfFin rfl).strictMono (show (⟨k, by omega⟩ : Fin S.card) < ⟨k + 1, hk⟩ by
        simp [Fin.lt_def])
    have hk' : k ≤ (S.orderIsoOfFin rfl ⟨k, by omega⟩ : ℕ) := ih (by omega)
    change k + 1 ≤ _
    omega

private lemma finset_sum_ge_range (S : Finset ℕ) :
    (∑ k ∈ Finset.range S.card, k) ≤ ∑ x ∈ S, x := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hS : (∑ x ∈ S, x) = ∑ i : Fin S.card, (e i : ℕ) := by
    rw [← Finset.sum_coe_sort S (fun x => x)]
    exact (Fintype.sum_equiv e.toEquiv (fun i => (e i : ℕ)) (fun x : S => (x : ℕ)) (fun _ => rfl)).symm
  rw [hS, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => finset_orderIso_ge S i

private lemma finset_eq_range_of_sum_eq (S : Finset ℕ)
    (hsum : (∑ x ∈ S, x) = ∑ k ∈ Finset.range S.card, k) :
    S = Finset.range S.card := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hS : (∑ x ∈ S, x) = ∑ i : Fin S.card, (e i : ℕ) := by
    rw [← Finset.sum_coe_sort S (fun x => x)]
    exact (Fintype.sum_equiv e.toEquiv (fun i => (e i : ℕ)) (fun x : S => (x : ℕ)) (fun _ => rfl)).symm
  rw [hS, ← Fin.sum_univ_eq_sum_range] at hsum
  have heq : ∀ i : Fin S.card, (e i : ℕ) = (i : ℕ) := by
    intro i
    have := (Finset.sum_eq_sum_iff_of_le (fun j _ => finset_orderIso_ge S j)).mp hsum.symm i (Finset.mem_univ i)
    exact this.symm
  ext x
  simp only [Finset.mem_range]
  constructor
  · intro hx
    let i := e.symm ⟨x, hx⟩
    have hi : (e i : ℕ) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rw [← hi, heq i]
    exact i.isLt
  · intro hx
    have hval : (e ⟨x, hx⟩ : ℕ) = x := heq ⟨x, hx⟩
    rw [← hval]
    exact (e ⟨x, hx⟩).2

/-! ### Part 3: Block matrix `M(u)` and its two determinant evaluations -/

/-- The `(m + h) × (m + h)` matrix with first `m` columns `s r ^ a` and last `h` columns
`s r ^ b * exp (-u * s r)`. -/
private noncomputable def grassMatrix {m h : ℕ} (s : Fin (m + h) → ℂ) (u : ℂ) :
    Matrix (Fin (m + h)) (Fin (m + h)) ℂ :=
  Matrix.of fun r c =>
    if (c : ℕ) < m then s r ^ (c : ℕ)
    else s r ^ ((c : ℕ) - m) * Complex.exp (-u * s r)

/-- The Grassmannian sum over `h`-subsets of `Fin (m + h)`. -/
noncomputable def grassPhi {m h : ℕ} (s : Fin (m + h) → ℂ) (u : ℂ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (m + h))).powersetCard h,
    Complex.exp (-u * ∑ j ∈ S, s j) /
      ∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j)

/-- The confluent reciprocal-factorial determinant matching `H2`. -/
noncomputable def confluentDet (m h : ℕ) : ℝ :=
  (Matrix.of fun i j : Fin h =>
    if (j : ℕ) ≤ m + (i : ℕ) then (((m + (i : ℕ) - (j : ℕ)).factorial : ℝ))⁻¹ else 0).det

/-- The canonical order-preserving shuffle sending the first `m` indices to `Sᶜ`
and the last `h` indices to `S`. -/
private noncomputable def blockShuffle {m h : ℕ} (S : Finset (Fin (m + h))) (hS : S.card = h) :
    Equiv.Perm (Fin (m + h)) := by
  have hSc : Sᶜ.card = m := by
    have := Finset.card_compl S
    simp only [Fintype.card_fin] at this
    omega
  let eOut : Fin m ≃o ↥(Sᶜ) := Sᶜ.orderIsoOfFin hSc
  let eIn : Fin h ≃o ↥S := S.orderIsoOfFin hS
  let eSum : Fin m ⊕ Fin h ≃ Fin (m + h) := finSumFinEquiv
  let ePart : (Fin m ⊕ Fin h) ≃ Fin (m + h) :=
    (Equiv.sumCongr eOut.toEquiv eIn.toEquiv).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x => if hx : x ∈ Sᶜ then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, by simpa using hx⟩
        left_inv := by
          rintro (⟨x, hx⟩ | ⟨x, hx⟩)
          · simp [hx]
          · have : x ∉ Sᶜ := by simpa using hx
            simp [this]
        right_inv := by
          intro x; by_cases hx : x ∈ Sᶜ <;> simp [hx] }
  exact eSum.symm.trans ePart

private lemma blockShuffle_lt {m h : ℕ} (S : Finset (Fin (m + h))) (hS : S.card = h)
    (a : Fin m) :
    blockShuffle S hS (finSumFinEquiv (Sum.inl a)) =
      (Sᶜ.orderIsoOfFin (by have := Finset.card_compl S; simp at this; omega) a : Fin (m + h)) := by
  simp [blockShuffle]

private lemma blockShuffle_ge {m h : ℕ} (S : Finset (Fin (m + h))) (hS : S.card = h)
    (b : Fin h) :
    blockShuffle S hS (finSumFinEquiv (Sum.inr b)) = (S.orderIsoOfFin hS b : Fin (m + h)) := by
  simp [blockShuffle]

/-- Block-diagonal permutation acting by `τ₁` on the first `m` indices and `τ₂` on the last `h`. -/
private def blockPerm {m h : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin h)) :
    Equiv.Perm (Fin (m + h)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr τ₁ τ₂).trans finSumFinEquiv)

private lemma blockPerm_sign {m h : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin h)) :
    Equiv.Perm.sign (blockPerm τ₁ τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  unfold blockPerm
  have h1 : (finSumFinEquiv.symm.trans ((Equiv.sumCongr τ₁ τ₂).trans finSumFinEquiv)) =
      Equiv.permCongr finSumFinEquiv (Equiv.sumCongr τ₁ τ₂) := by
    ext x; rfl
  rw [h1, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma blockPerm_inl {m h : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin h))
    (a : Fin m) :
    blockPerm τ₁ τ₂ (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (τ₁ a)) := by
  simp [blockPerm]

private lemma blockPerm_inr {m h : ℕ} (τ₁ : Equiv.Perm (Fin m)) (τ₂ : Equiv.Perm (Fin h))
    (b : Fin h) :
    blockPerm τ₁ τ₂ (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (τ₂ b)) := by
  simp [blockPerm]

/-- Vandermonde factorization under `blockShuffle S hS`: avoids counting permutation inversions! -/
private lemma vandermonde_blockShuffle {m h : ℕ} (s : Fin (m + h) → ℂ)
    (S : Finset (Fin (m + h))) (hS : S.card = h) :
    have hSc : Sᶜ.card = m := by have := Finset.card_compl S; simp at this; omega
    ((Equiv.Perm.sign (blockShuffle S hS) : ℤ) : ℂ) *
      (Matrix.vandermonde (fun a : Fin m => s (Sᶜ.orderIsoOfFin hSc a))).det *
      (Matrix.vandermonde (fun b : Fin h => s (S.orderIsoOfFin hS b))).det *
      (∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j)) =
    (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det := by
  intro hSc
  let sh := blockShuffle S hS
  let eOut := Sᶜ.orderIsoOfFin hSc
  let eIn := S.orderIsoOfFin hS
  have hsub : Matrix.vandermonde (s ∘ sh) = (Matrix.vandermonde s).submatrix sh id := by
    ext i j; rfl
  have hdet1 : (Matrix.vandermonde (s ∘ sh)).det =
      ((Equiv.Perm.sign sh : ℤ) : ℂ) * (Matrix.vandermonde s).det := by
    rw [hsub, Matrix.det_permute]
  have hprod : (Matrix.vandermonde (s ∘ sh)).det =
      (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
      (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det *
      (∏ a : Fin m, ∏ b : Fin h, (s (eIn b) - s (eOut a))) := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Matrix.det_vandermonde]
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    let embInl : Fin m ↪ Fin (m + h) :=
      ⟨fun a' => finSumFinEquiv (Sum.inl a'), fun _ _ h' => Sum.inl.inj (finSumFinEquiv.injective h')⟩
    let embInr : Fin h ↪ Fin (m + h) :=
      ⟨fun b => finSumFinEquiv (Sum.inr b), fun _ _ h' => Sum.inr.inj (finSumFinEquiv.injective h')⟩
    have hL : (∏ a : Fin m, ∏ j ∈ Finset.Ioi (finSumFinEquiv (Sum.inl a)),
          ((s ∘ sh) j - (s ∘ sh) (finSumFinEquiv (Sum.inl a)))) =
        (∏ a : Fin m, ∏ a' ∈ Finset.Ioi a, (s (eOut a') - s (eOut a))) *
        (∏ a : Fin m, ∏ b : Fin h, (s (eIn b) - s (eOut a))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hsplit : Finset.Ioi (finSumFinEquiv (Sum.inl a)) =
          (Finset.Ioi a).map embInl ∪ Finset.univ.map embInr := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
          embInl, embInr]
        obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
        cases y with
        | inl a' =>
          constructor
          · intro hlt; left
            refine ⟨a', ?_, rfl⟩
            change (a : ℕ) < (a' : ℕ)
            simp only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] at hlt
            exact hlt
          · rintro (⟨a'', ha'', heq⟩ | ⟨b, heq⟩)
            · have h2 : a'' = a' := Sum.inl.inj (finSumFinEquiv.injective heq)
              subst h2
              simp only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd]
              exact ha''
            · exfalso; exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
        | inr b =>
          constructor
          · intro _; right; exact ⟨b, rfl⟩
          · intro _
            simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
              Fin.val_castAdd, Fin.val_natAdd]
            omega
      have hdisj : Disjoint ((Finset.Ioi a).map embInl) (Finset.univ.map embInr) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨a', _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨b, _, heq⟩
        exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
      rw [hsplit, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      congr 1
      · refine Finset.prod_congr rfl fun a' _ => ?_
        change s (blockShuffle S hS (finSumFinEquiv (Sum.inl a'))) -
            s (blockShuffle S hS (finSumFinEquiv (Sum.inl a))) = _
        rw [blockShuffle_lt, blockShuffle_lt]
      · refine Finset.prod_congr rfl fun b _ => ?_
        change s (blockShuffle S hS (finSumFinEquiv (Sum.inr b))) -
            s (blockShuffle S hS (finSumFinEquiv (Sum.inl a))) = _
        rw [blockShuffle_ge, blockShuffle_lt]
    have hR : (∏ b : Fin h, ∏ j ∈ Finset.Ioi (finSumFinEquiv (Sum.inr b)),
          ((s ∘ sh) j - (s ∘ sh) (finSumFinEquiv (Sum.inr b)))) =
        ∏ b : Fin h, ∏ b' ∈ Finset.Ioi b, (s (eIn b') - s (eIn b)) := by
      refine Finset.prod_congr rfl fun b _ => ?_
      have hset : Finset.Ioi (finSumFinEquiv (Sum.inr b)) = (Finset.Ioi b).map embInr := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, embInr]
        obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
        cases y with
        | inl a' =>
          constructor
          · intro hlt
            simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
              Fin.val_castAdd, Fin.val_natAdd] at hlt
            omega
          · rintro ⟨b', _, heq⟩
            exfalso; exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
        | inr b' =>
          constructor
          · intro hlt
            refine ⟨b', ?_, rfl⟩
            simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hlt ⊢
            omega
          · rintro ⟨b'', hb'', heq⟩
            have h2 : b'' = b' := Sum.inr.inj (finSumFinEquiv.injective heq)
            subst h2
            simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hb'' ⊢
            omega
      rw [hset, Finset.prod_map]
      refine Finset.prod_congr rfl fun b' _ => ?_
      change s (blockShuffle S hS (finSumFinEquiv (Sum.inr b'))) -
          s (blockShuffle S hS (finSumFinEquiv (Sum.inr b))) = _
      rw [blockShuffle_ge, blockShuffle_ge]
    rw [hL, hR]
    ring
  have hcross : (∏ a : Fin m, ∏ b : Fin h, (s (eIn b) - s (eOut a))) =
      (-1 : ℂ) ^ (h * m) * ∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j) := by
    have hneg : (∏ a : Fin m, ∏ b : Fin h, (s (eIn b) - s (eOut a))) =
        (-1 : ℂ) ^ (h * m) * ∏ a : Fin m, ∏ b : Fin h, (s (eOut a) - s (eIn b)) := by
      have h1 : ∀ a : Fin m, (∏ b : Fin h, (s (eIn b) - s (eOut a))) =
          (-1 : ℂ) ^ h * ∏ b : Fin h, (s (eOut a) - s (eIn b)) := fun a => by
        calc ∏ b : Fin h, (s (eIn b) - s (eOut a))
            = ∏ b : Fin h, ((-1 : ℂ) * (s (eOut a) - s (eIn b))) :=
              Finset.prod_congr rfl fun b _ => by ring
          _ = (∏ _b : Fin h, (-1 : ℂ)) * ∏ b : Fin h, (s (eOut a) - s (eIn b)) :=
              Finset.prod_mul_distrib
          _ = (-1 : ℂ) ^ h * ∏ b : Fin h, (s (eOut a) - s (eIn b)) := by simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul]
    rw [hneg]
    congr 1
    rw [← Finset.prod_coe_sort Sᶜ (fun i => ∏ j ∈ S, (s i - s j))]
    refine Fintype.prod_equiv eOut.toEquiv
      (fun a => ∏ b : Fin h, (s (eOut a) - s (eIn b)))
      (fun i : ↥(Sᶜ) => ∏ j ∈ S, (s (i : Fin (m + h)) - s j)) fun a => ?_
    change (∏ b : Fin h, (s (eOut a) - s (eIn b))) = ∏ j ∈ S, (s (eOut a) - s j)
    rw [← Finset.prod_coe_sort S (fun j => s (eOut a) - s j)]
    exact Fintype.prod_equiv eIn.toEquiv (fun b => s (eOut a) - s (eIn b))
      (fun j : ↥S => s (eOut a) - s (j : Fin (m + h))) fun _ => rfl
  have hsq : (((Equiv.Perm.sign sh : ℤ) : ℂ)) * (((Equiv.Perm.sign sh : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign sh) with h1 | h1 <;> simp [h1]
  have hneg_sq : ((-1 : ℂ) ^ (h * m)) * ((-1 : ℂ) ^ (h * m)) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hcross] at hprod
  have hcomb : ((Equiv.Perm.sign sh : ℤ) : ℂ) * (Matrix.vandermonde s).det =
      (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
      (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det *
      ((-1 : ℂ) ^ (h * m) * ∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j)) := hdet1.symm.trans hprod
  have hstep := congrArg (fun z : ℂ => ((Equiv.Perm.sign sh : ℤ) : ℂ) * (-1 : ℂ) ^ (h * m) * z) hcomb
  calc ((Equiv.Perm.sign sh : ℤ) : ℂ) *
        (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
        (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det *
        (∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j))
      = ((Equiv.Perm.sign sh : ℤ) : ℂ) * (-1 : ℂ) ^ (h * m) *
          ((Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
          (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det *
          ((-1 : ℂ) ^ (h * m) * ∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j))) := by
        linear_combination (-( ((Equiv.Perm.sign sh : ℤ) : ℂ) *
          (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
          (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det *
          ∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j) )) * hneg_sq
    _ = ((Equiv.Perm.sign sh : ℤ) : ℂ) * (-1 : ℂ) ^ (h * m) *
          (((Equiv.Perm.sign sh : ℤ) : ℂ) * (Matrix.vandermonde s).det) := hstep.symm
    _ = (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det := by
        linear_combination ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det) * hsq

/-- Side 1: `det M(u) = (-1)^(h*m) * V(s) * Φ(u)`. -/
theorem det_grassMatrix_eq_vandermonde_mul_phi {m h : ℕ} (s : Fin (m + h) → ℂ)
    (hs : Function.Injective s) (u : ℂ) :
    (grassMatrix s u).det = (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * grassPhi s u := by
  classical
  let colHi : Finset (Fin (m + h)) := Finset.univ.map
    ⟨fun b : Fin h => finSumFinEquiv (Sum.inr b), fun _ _ h' => by
      have := finSumFinEquiv.injective h'; simpa using this⟩
  let toSub (σ : Equiv.Perm (Fin (m + h))) : Finset (Fin (m + h)) := colHi.image σ
  have hmem : ∀ σ : Equiv.Perm (Fin (m + h)),
      toSub σ ∈ (Finset.univ : Finset (Fin (m + h))).powersetCard h := by
    intro σ
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ σ.injective, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.det_apply']
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin (m + h))).powersetCard h) (g := toSub) (fun σ _ => hmem σ)]
  unfold grassPhi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hSm => ?_
  have hS : S.card = h := (Finset.mem_powersetCard.mp hSm).2
  have hSc : Sᶜ.card = m := by have := Finset.card_compl S; simp at this; omega
  let sh := blockShuffle S hS
  let eOut := Sᶜ.orderIsoOfFin hSc
  let eIn := S.orderIsoOfFin hS
  -- Biject the fiber `{σ | toSub σ = S}` with `Perm (Fin m) × Perm (Fin h)` via `(τ₁, τ₂) ↦ sh * blockPerm τ₁ τ₂`.
  have hbij : (∑ σ ∈ Finset.univ.filter (fun σ => toSub σ = S),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin (m + h), grassMatrix s u (σ c) c) =
      ∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin h),
        ((Equiv.Perm.sign (sh * blockPerm p.1 p.2) : ℤ) : ℂ) *
          ∏ c : Fin (m + h), grassMatrix s u ((sh * blockPerm p.1 p.2) c) c := by
    symm
    refine Finset.sum_bij (fun p _ => sh * blockPerm p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      simp only [toSub, colHi, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and,
        Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
        change sh (blockPerm p.1 p.2 (finSumFinEquiv (Sum.inr b))) ∈ S
        rw [blockPerm_inr, blockShuffle_ge]; exact (eIn (p.2 b)).2
      · intro hx
        let b := p.2.symm (eIn.symm ⟨x, hx⟩)
        refine ⟨finSumFinEquiv (Sum.inr b), ⟨b, rfl⟩, ?_⟩
        rw [blockPerm_inr, Equiv.apply_symm_apply, blockShuffle_ge]
        exact congrArg Subtype.val (eIn.apply_symm_apply ⟨x, hx⟩)
    · intro p₁ _ p₂ _ heq
      have hbp : blockPerm p₁.1 p₁.2 = blockPerm p₂.1 p₂.2 := mul_left_cancel heq
      refine Prod.ext (Equiv.ext fun a => ?_) (Equiv.ext fun b => ?_)
      · have h1 := congrArg (fun π => π (finSumFinEquiv (Sum.inl a))) hbp
        rw [blockPerm_inl, blockPerm_inl] at h1
        exact Sum.inl.inj (finSumFinEquiv.injective h1)
      · have h2 := congrArg (fun π => π (finSumFinEquiv (Sum.inr b))) hbp
        rw [blockPerm_inr, blockPerm_inr] at h2
        exact Sum.inr.inj (finSumFinEquiv.injective h2)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      let ρ := sh⁻¹ * σ
      have hρ_inr : ∀ b : Fin h, ∃ b' : Fin h, ρ (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr b') := by
        intro b
        have hmemS : σ (finSumFinEquiv (Sum.inr b)) ∈ S := by
          rw [← hσ]
          exact Finset.mem_image.mpr ⟨finSumFinEquiv (Sum.inr b),
            Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩, rfl⟩
        refine ⟨eIn.symm ⟨σ (finSumFinEquiv (Sum.inr b)), hmemS⟩, ?_⟩
        apply sh.injective
        have hsh_inv : sh (ρ (finSumFinEquiv (Sum.inr b))) = σ (finSumFinEquiv (Sum.inr b)) := by
          change (sh * (sh⁻¹ * σ)) (finSumFinEquiv (Sum.inr b)) = _
          rw [mul_inv_cancel_left]
        rw [hsh_inv, blockShuffle_ge]
        exact (congrArg Subtype.val (eIn.apply_symm_apply ⟨σ (finSumFinEquiv (Sum.inr b)), hmemS⟩)).symm
      have hρ_inl : ∀ a : Fin m, ∃ a' : Fin m, ρ (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl a') := by
        intro a
        have hnotS : σ (finSumFinEquiv (Sum.inl a)) ∉ S := by
          rw [← hσ]
          intro hmem'
          rcases Finset.mem_image.mp hmem' with ⟨c, hc, heqc⟩
          rcases Finset.mem_map.mp hc with ⟨b, _, rfl⟩
          exact Sum.inr_ne_inl (finSumFinEquiv.injective (σ.injective heqc))
        have hmemSc : σ (finSumFinEquiv (Sum.inl a)) ∈ Sᶜ := Finset.mem_compl.mpr hnotS
        refine ⟨eOut.symm ⟨σ (finSumFinEquiv (Sum.inl a)), hmemSc⟩, ?_⟩
        apply sh.injective
        have hsh_inv : sh (ρ (finSumFinEquiv (Sum.inl a))) = σ (finSumFinEquiv (Sum.inl a)) := by
          change (sh * (sh⁻¹ * σ)) (finSumFinEquiv (Sum.inl a)) = _
          rw [mul_inv_cancel_left]
        rw [hsh_inv, blockShuffle_lt]
        exact (congrArg Subtype.val (eOut.apply_symm_apply ⟨σ (finSumFinEquiv (Sum.inl a)), hmemSc⟩)).symm
      let f₁ : Fin m → Fin m := fun a => (hρ_inl a).choose
      let f₂ : Fin h → Fin h := fun b => (hρ_inr b).choose
      have hf₁_spec : ∀ a, ρ (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (f₁ a)) :=
        fun a => (hρ_inl a).choose_spec
      have hf₂_spec : ∀ b, ρ (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (f₂ b)) :=
        fun b => (hρ_inr b).choose_spec
      have hf₁_inj : Function.Injective f₁ := fun a₁ a₂ h12 => by
        have hρeq : ρ (finSumFinEquiv (Sum.inl a₁)) = ρ (finSumFinEquiv (Sum.inl a₂)) := by
          rw [hf₁_spec a₁, hf₁_spec a₂, h12]
        exact Sum.inl.inj (finSumFinEquiv.injective (ρ.injective hρeq))
      have hf₂_inj : Function.Injective f₂ := fun b₁ b₂ h12 => by
        have hρeq : ρ (finSumFinEquiv (Sum.inr b₁)) = ρ (finSumFinEquiv (Sum.inr b₂)) := by
          rw [hf₂_spec b₁, hf₂_spec b₂, h12]
        exact Sum.inr.inj (finSumFinEquiv.injective (ρ.injective hρeq))
      let τ₁ : Equiv.Perm (Fin m) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
      let τ₂ : Equiv.Perm (Fin h) := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
      refine ⟨(τ₁, τ₂), Finset.mem_univ _, ?_⟩
      have hρ_eq : blockPerm τ₁ τ₂ = ρ := by
        ext c
        obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
        cases y with
        | inl a => rw [blockPerm_inl, hf₁_spec]; rfl
        | inr b => rw [blockPerm_inr, hf₂_spec]; rfl
      rw [hρ_eq, mul_inv_cancel_left]
  rw [hbij]
  -- Evaluate each term of the product over `p = (τ₁, τ₂)`.
  have hterm : ∀ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin h),
      ((Equiv.Perm.sign (sh * blockPerm p.1 p.2) : ℤ) : ℂ) *
        ∏ c : Fin (m + h), grassMatrix s u ((sh * blockPerm p.1 p.2) c) c =
      (((Equiv.Perm.sign sh : ℤ) : ℂ) * Complex.exp (-u * ∑ j ∈ S, s j)) *
        (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ∏ a : Fin m, s (eOut (p.1 a)) ^ (a : ℕ)) *
        (((Equiv.Perm.sign p.2 : ℤ) : ℂ) * ∏ b : Fin h, s (eIn (p.2 b)) ^ (b : ℕ)) := by
    intro ⟨τ₁, τ₂⟩
    rw [map_mul, blockPerm_sign]
    push_cast
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    have hL : (∏ a : Fin m, grassMatrix s u ((sh * blockPerm τ₁ τ₂) (finSumFinEquiv (Sum.inl a)))
          (finSumFinEquiv (Sum.inl a))) =
        ∏ a : Fin m, s (eOut (τ₁ a)) ^ (a : ℕ) := by
      refine Finset.prod_congr rfl fun a _ => ?_
      have harg : (sh * blockPerm τ₁ τ₂) (finSumFinEquiv (Sum.inl a)) = (eOut (τ₁ a) : Fin (m + h)) := by
        change sh (blockPerm τ₁ τ₂ (finSumFinEquiv (Sum.inl a))) = _
        rw [blockPerm_inl, blockShuffle_lt]
      rw [harg]
      simp [grassMatrix, finSumFinEquiv_apply_left, a.isLt]
    have hR : (∏ b : Fin h, grassMatrix s u ((sh * blockPerm τ₁ τ₂) (finSumFinEquiv (Sum.inr b)))
          (finSumFinEquiv (Sum.inr b))) =
        Complex.exp (-u * ∑ j ∈ S, s j) * ∏ b : Fin h, s (eIn (τ₂ b)) ^ (b : ℕ) := by
      have h1 : (∏ b : Fin h, grassMatrix s u ((sh * blockPerm τ₁ τ₂) (finSumFinEquiv (Sum.inr b)))
            (finSumFinEquiv (Sum.inr b))) =
          ∏ b : Fin h, (s (eIn (τ₂ b)) ^ (b : ℕ) * Complex.exp (-u * s (eIn (τ₂ b)))) := by
        refine Finset.prod_congr rfl fun b _ => ?_
        have harg : (sh * blockPerm τ₁ τ₂) (finSumFinEquiv (Sum.inr b)) = (eIn (τ₂ b) : Fin (m + h)) := by
          change sh (blockPerm τ₁ τ₂ (finSumFinEquiv (Sum.inr b))) = _
          rw [blockPerm_inr, blockShuffle_ge]
        rw [harg]
        have hnotlt : ¬ (m + (b : ℕ) < m) := by omega
        simp [grassMatrix, finSumFinEquiv_apply_right, hnotlt]
      rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum, mul_comm]
      congr 2
      rw [← Finset.mul_sum]
      congr 1
      rw [Equiv.sum_comp τ₂ (fun b => s (eIn b))]
      rw [← Finset.sum_coe_sort S (fun j => s j)]
      exact Fintype.sum_equiv eIn.toEquiv (fun b => s (eIn b))
        (fun j : ↥S => s (j : Fin (m + h))) fun _ => rfl
    change ((Equiv.Perm.sign sh : ℤ) : ℂ) *
        (((Equiv.Perm.sign τ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign τ₂ : ℤ) : ℂ)) *
        ((∏ a : Fin m, grassMatrix s u ((sh * blockPerm τ₁ τ₂) (finSumFinEquiv (Sum.inl a)))
            (finSumFinEquiv (Sum.inl a))) *
         (∏ b : Fin h, grassMatrix s u ((sh * blockPerm τ₁ τ₂) (finSumFinEquiv (Sum.inr b)))
            (finSumFinEquiv (Sum.inr b)))) = _
    rw [hL, hR]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hfac : (∑ τ₁ : Equiv.Perm (Fin m), ∑ τ₂ : Equiv.Perm (Fin h),
        (((Equiv.Perm.sign sh : ℤ) : ℂ) * Complex.exp (-u * ∑ j ∈ S, s j)) *
          (((Equiv.Perm.sign τ₁ : ℤ) : ℂ) * ∏ a : Fin m, s (eOut (τ₁ a)) ^ (a : ℕ)) *
          (((Equiv.Perm.sign τ₂ : ℤ) : ℂ) * ∏ b : Fin h, s (eIn (τ₂ b)) ^ (b : ℕ))) =
      ((Equiv.Perm.sign sh : ℤ) : ℂ) * Complex.exp (-u * ∑ j ∈ S, s j) *
        (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
        (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hV1 : (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det =
        ∑ τ₁ : Equiv.Perm (Fin m), ((Equiv.Perm.sign τ₁ : ℤ) : ℂ) * ∏ a : Fin m, s (eOut (τ₁ a)) ^ (a : ℕ) := by
      rw [Matrix.det_apply']; rfl
    have hV2 : (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det =
        ∑ τ₂ : Equiv.Perm (Fin h), ((Equiv.Perm.sign τ₂ : ℤ) : ℂ) * ∏ b : Fin h, s (eIn (τ₂ b)) ^ (b : ℕ) := by
      rw [Matrix.det_apply']; rfl
    rw [hV1, hV2]
  rw [hfac]
  have hden : (∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    refine sub_ne_zero.mpr fun heq => ?_
    have hij := hs heq
    subst hij
    exact (Finset.mem_compl.mp hi) hj
  have hvand := vandermonde_blockShuffle s S hS
  rw [mul_div_assoc', eq_div_iff hden]
  calc ((Equiv.Perm.sign sh : ℤ) : ℂ) * Complex.exp (-u * ∑ j ∈ S, s j) *
        (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
        (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det *
        (∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j))
      = Complex.exp (-u * ∑ j ∈ S, s j) *
        (((Equiv.Perm.sign sh : ℤ) : ℂ) *
          (Matrix.vandermonde (fun a : Fin m => s (eOut a))).det *
          (Matrix.vandermonde (fun b : Fin h => s (eIn b))).det *
          (∏ i ∈ Sᶜ, ∏ j ∈ S, (s i - s j))) := by ring
    _ = Complex.exp (-u * ∑ j ∈ S, s j) * ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det) := by
        rw [hvand]
    _ = (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * Complex.exp (-u * ∑ j ∈ S, s j) := by ring

/-- Side 2: `det M(u) = (-1)^(h*m) * V(s) * D * u^(h*m) + u^(h*m + 1) * g(u)` with `g` entire. -/
theorem det_grassMatrix_taylor {m h : ℕ} (s : Fin (m + h) → ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ u : ℂ, (grassMatrix s u).det =
        (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * (confluentDet m h : ℂ) * u ^ (h * m) +
        u ^ (h * m + 1) * g u := by
  classical
  let Z : ℕ := h * m
  have hrem : ∀ r : Fin (m + h), ∃ R : ℂ → ℂ, Differentiable ℂ R ∧
      ∀ u : ℂ, Complex.exp (-u * s r) =
        (∑ k ∈ Finset.range (Z + 1), (-s r) ^ k / (k.factorial : ℂ) * u ^ k) +
        u ^ (Z + 1) * R u := fun r => exp_taylor_rem Z (s r)
  let R : Fin (m + h) → ℂ → ℂ := fun r => (hrem r).choose
  have hR_diff : ∀ r, Differentiable ℂ (R r) := fun r => (hrem r).choose_spec.1
  have hR_eq : ∀ r u, Complex.exp (-u * s r) =
      (∑ k ∈ Finset.range (Z + 1), (-s r) ^ k / (k.factorial : ℂ) * u ^ k) +
      u ^ (Z + 1) * R r u := fun r u => (hrem r).choose_spec.2 u
  -- Column pieces for `j : Fin h` and `t : Fin (Z + 2)` with `u ^ t` factored out.
  let term (j : Fin h) (t : Fin (Z + 2)) (u : ℂ) (r : Fin (m + h)) : ℂ :=
    if (t : ℕ) < Z + 1 then
      ((-1 : ℂ) ^ (t : ℕ) / ((t : ℕ).factorial : ℂ)) * s r ^ ((j : ℕ) + (t : ℕ))
    else
      s r ^ (j : ℕ) * R r u
  have hcol_expand (j : Fin h) (u : ℂ) (r : Fin (m + h)) :
      s r ^ (j : ℕ) * Complex.exp (-u * s r) =
        ∑ t : Fin (Z + 2), u ^ (t : ℕ) * term j t u r := by
    rw [Fin.sum_univ_castSucc]
    have hlast : u ^ ((Fin.last (Z + 1) : Fin (Z + 2)) : ℕ) * term j (Fin.last (Z + 1)) u r =
        s r ^ (j : ℕ) * (u ^ (Z + 1) * R r u) := by
      simp only [term, Fin.val_last, lt_self_iff_false, ↓reduceIte]
      ring
    rw [hlast, hR_eq r u, mul_add, Finset.mul_sum]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [term, Fin.val_castSucc, k.isLt, ↓reduceIte]
    rw [pow_add, show (-s r) ^ (k : ℕ) = (-1 : ℂ) ^ (k : ℕ) * s r ^ (k : ℕ) by rw [← mul_pow]; ring]
    ring
  -- Matrix for a fixed multi-index `f : Fin h → Fin (Z + 2)` (without the `u` powers).
  let Af (f : Fin h → Fin (Z + 2)) (u : ℂ) : Matrix (Fin (m + h)) (Fin (m + h)) ℂ :=
    Matrix.of fun r c =>
      if hc : (c : ℕ) < m then s r ^ (c : ℕ)
      else term ⟨(c : ℕ) - m, by omega⟩ (f ⟨(c : ℕ) - m, by omega⟩) u r
  have hAf_diff (f : Fin h → Fin (Z + 2)) : Differentiable ℂ (fun u => (Af f u).det) := by
    have h1 : (fun u => (Af f u).det) =
        fun u => ∑ σ : Equiv.Perm (Fin (m + h)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin (m + h), Af f u (σ c) c := by
      funext u; exact Matrix.det_apply' _
    rw [h1]
    refine Differentiable.fun_sum fun σ _ => Differentiable.const_mul ?_ _
    refine Differentiable.fun_finsetProd fun c _ => ?_
    dsimp only [Af, Matrix.of_apply, term]
    split_ifs with hc ht
    · exact differentiable_const _
    · exact differentiable_const _
    · exact (hR_diff (σ c)).const_mul _
  -- Expand `(grassMatrix s u).det` over all `f : Fin h → Fin (Z + 2)`.
  let deg (f : Fin h → Fin (Z + 2)) : ℕ := ∑ j : Fin h, (f j : ℕ)
  have hdet_sum (u : ℂ) :
      (grassMatrix s u).det = ∑ f : Fin h → Fin (Z + 2), u ^ deg f * (Af f u).det := by
    rw [Matrix.det_apply']
    have hstep1 : ∀ σ : Equiv.Perm (Fin (m + h)),
        ∏ c : Fin (m + h), grassMatrix s u (σ c) c =
          ∑ f : Fin h → Fin (Z + 2), u ^ deg f * ∏ c : Fin (m + h), Af f u (σ c) c := by
      intro σ
      rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      have hL : (∏ a : Fin m, grassMatrix s u (σ (finSumFinEquiv (Sum.inl a)))
            (finSumFinEquiv (Sum.inl a))) =
          ∏ a : Fin m, s (σ (finSumFinEquiv (Sum.inl a))) ^ (a : ℕ) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        simp [grassMatrix, finSumFinEquiv_apply_left, a.isLt]
      have hR : (∏ j : Fin h, grassMatrix s u (σ (finSumFinEquiv (Sum.inr j)))
            (finSumFinEquiv (Sum.inr j))) =
          ∑ f : Fin h → Fin (Z + 2),
            u ^ deg f * ∏ j : Fin h, term j (f j) u (σ (finSumFinEquiv (Sum.inr j))) := by
        have h1 : (∏ j : Fin h, grassMatrix s u (σ (finSumFinEquiv (Sum.inr j)))
              (finSumFinEquiv (Sum.inr j))) =
            ∏ j : Fin h, ∑ t : Fin (Z + 2), u ^ (t : ℕ) * term j t u (σ (finSumFinEquiv (Sum.inr j))) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
          simp only [grassMatrix, Matrix.of_apply, finSumFinEquiv_apply_right, Fin.val_natAdd,
            hnotlt, ↓reduceIte, add_tsub_cancel_left]
          exact hcol_expand j u (σ (finSumFinEquiv (Sum.inr j)))
        rw [h1, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hL, hR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      have hAfL : (∏ a : Fin m, Af f u (σ (finSumFinEquiv (Sum.inl a)))
            (finSumFinEquiv (Sum.inl a))) =
          ∏ a : Fin m, s (σ (finSumFinEquiv (Sum.inl a))) ^ (a : ℕ) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        simp [Af, finSumFinEquiv_apply_left, a.isLt]
      have hAfR : (∏ j : Fin h, Af f u (σ (finSumFinEquiv (Sum.inr j)))
            (finSumFinEquiv (Sum.inr j))) =
          ∏ j : Fin h, term j (f j) u (σ (finSumFinEquiv (Sum.inr j))) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
        simp only [Af, Matrix.of_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, hnotlt,
          ↓reduceDIte, add_tsub_cancel_left, Fin.eta]
      rw [hAfL, hAfR]
      ring
    simp_rw [hstep1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  -- Column exponent map for `f` with `deg f ≤ Z`.
  let expCol (f : Fin h → Fin (Z + 2)) (c : Fin (m + h)) : ℕ :=
    if hc : (c : ℕ) < m then (c : ℕ) else ((c : ℕ) - m) + (f ⟨(c : ℕ) - m, by omega⟩ : ℕ)
  have hexpCol_sum (f : Fin h → Fin (Z + 2)) :
      (∑ c : Fin (m + h), expCol f c) = (∑ k ∈ Finset.range m, k) + (∑ j ∈ Finset.range h, j) + deg f := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hL : (∑ a : Fin m, expCol f (finSumFinEquiv (Sum.inl a))) = ∑ k ∈ Finset.range m, k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [expCol, finSumFinEquiv_apply_left, a.isLt]
    have hR : (∑ j : Fin h, expCol f (finSumFinEquiv (Sum.inr j))) =
        (∑ j ∈ Finset.range h, j) + deg f := by
      have h1 : (∑ j : Fin h, expCol f (finSumFinEquiv (Sum.inr j))) =
          ∑ j : Fin h, ((j : ℕ) + (f j : ℕ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
        simp only [expCol, finSumFinEquiv_apply_right, Fin.val_natAdd, hnotlt, ↓reduceDIte,
          add_tsub_cancel_left, Fin.eta]
      rw [h1, Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
    rw [hL, hR]
    ring
  have hrange_sum :
      (∑ k ∈ Finset.range (m + h), k) = (∑ k ∈ Finset.range m, k) + (∑ j ∈ Finset.range h, j) + Z := by
    rw [Finset.sum_range_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    dsimp [Z]; ring
  -- Factor `Af f u` when `deg f ≤ Z`.
  have hAf_factor (f : Fin h → Fin (Z + 2)) (hf : deg f ≤ Z) (u : ℂ) :
      (Af f u).det =
        ((-1 : ℂ) ^ deg f * ∏ j : Fin h, (((f j : ℕ).factorial : ℂ))⁻¹) *
        (Matrix.of fun r c : Fin (m + h) => s r ^ expCol f c).det := by
    have hfj_lt : ∀ j : Fin h, (f j : ℕ) < Z + 1 := fun j => by
      have hle : (f j : ℕ) ≤ deg f :=
        Finset.single_le_sum (f := fun j : Fin h => (f j : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let v : Fin (m + h) → ℂ := fun c =>
      if hc : (c : ℕ) < m then 1
      else (-1 : ℂ) ^ (f ⟨(c : ℕ) - m, by omega⟩ : ℕ) / (((f ⟨(c : ℕ) - m, by omega⟩ : ℕ).factorial : ℂ))
    have hmat : Af f u = Matrix.of fun r c => v c * (Matrix.of fun r c => s r ^ expCol f c) r c := by
      ext r c
      simp only [Af, Matrix.of_apply, v, expCol]
      split_ifs with hc
      · ring
      · simp only [term, hfj_lt ⟨(c : ℕ) - m, by omega⟩, ↓reduceIte]
    rw [hmat, Matrix.det_mul_row v (Matrix.of fun r c => s r ^ expCol f c)]
    congr 1
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    have hL : (∏ a : Fin m, v (finSumFinEquiv (Sum.inl a))) = 1 :=
      Finset.prod_eq_one fun a _ => by simp [v, finSumFinEquiv_apply_left, a.isLt]
    have hR : (∏ j : Fin h, v (finSumFinEquiv (Sum.inr j))) =
        (-1 : ℂ) ^ deg f * ∏ j : Fin h, (((f j : ℕ).factorial : ℂ))⁻¹ := by
      have h1 : (∏ j : Fin h, v (finSumFinEquiv (Sum.inr j))) =
          ∏ j : Fin h, ((-1 : ℂ) ^ (f j : ℕ) * (((f j : ℕ).factorial : ℂ))⁻¹) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
        simp only [v, finSumFinEquiv_apply_right, Fin.val_natAdd, hnotlt, ↓reduceDIte,
          add_tsub_cancel_left, Fin.eta, div_eq_mul_inv]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hL, hR, one_mul]
  -- Case `deg f < Z`: determinant vanishes.
  have hAf_zero_of_lt (f : Fin h → Fin (Z + 2)) (hf : deg f < Z) (u : ℂ) :
      (Af f u).det = 0 := by
    rw [hAf_factor f hf.le u]
    have hnotinj : ¬ Function.Injective (expCol f) := by
      intro hinj
      let Img := Finset.univ.image (expCol f)
      have hcard : Img.card = m + h := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsum_img : (∑ x ∈ Img, x) = ∑ c : Fin (m + h), expCol f c :=
        Finset.sum_image fun _ _ _ _ h' => hinj h'
      have hge := finset_sum_ge_range Img
      rw [hcard, hsum_img, hexpCol_sum, hrange_sum] at hge
      omega
    rw [Function.not_injective_iff] at hnotinj
    rcases hnotinj with ⟨c₁, c₂, heq, hne⟩
    have hzero : (Matrix.of fun r c : Fin (m + h) => s r ^ expCol f c).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun r => by simp [heq]
    rw [hzero, mul_zero]
  -- Case `deg f = Z`: sum equals `(-1)^Z * V(s) * confluentDet m h`.
  have hsum_eqZ (u : ℂ) :
      (∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z), (Af f u).det) =
      (-1 : ℂ) ^ Z * (Matrix.vandermonde s).det * (confluentDet m h : ℂ) := by
    -- Filter further to injective `expCol f` (non-injective ones have det = 0).
    have hdrop : (∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z), (Af f u).det) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z ∧ Function.Injective (expCol f)),
          (Af f u).det := by
      symm
      refine Finset.sum_subset (fun f hf => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact hf.1) fun f hf hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hf hnot
      have hnotinj := hnot hf
      rw [Function.not_injective_iff] at hnotinj
      rcases hnotinj with ⟨c₁, c₂, heq, hne⟩
      rw [hAf_factor f hf.le u, Matrix.det_zero_of_column_eq hne (fun r => by simp [heq]), mul_zero]
    rw [hdrop]
    -- Rewrite `confluentDet m h` as a sum over valid permutations `σ : Perm (Fin h)`.
    let validPerm (σ : Equiv.Perm (Fin h)) : Prop := ∀ j : Fin h, (j : ℕ) ≤ m + (σ j : ℕ)
    have hD_cast' : (confluentDet m h : ℂ) =
        ∑ σ ∈ Finset.univ.filter validPerm,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin h, (((m + (σ j : ℕ) - (j : ℕ)).factorial : ℂ))⁻¹ := by
      unfold confluentDet
      rw [Matrix.det_apply']
      push_cast
      have hterm_eq : ∀ σ : Equiv.Perm (Fin h),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ j : Fin h, (((if (j : ℕ) ≤ m + (σ j : ℕ) then
              (((m + (σ j : ℕ) - (j : ℕ)).factorial : ℝ))⁻¹ else 0) : ℝ) : ℂ) =
          if validPerm σ then
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin h, (((m + (σ j : ℕ) - (j : ℕ)).factorial : ℂ))⁻¹
          else 0 := by
        intro σ
        by_cases hv : validPerm σ
        · rw [if_pos hv]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [if_pos (hv j)]; push_cast; rfl
        · rw [if_neg hv]
          simp only [validPerm, not_forall] at hv
          rcases hv with ⟨j₀, hj₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [if_neg hj₀]; exact Complex.ofReal_zero), mul_zero]
      simp_rw [Matrix.of_apply, hterm_eq]
      rw [← Finset.sum_filter]
    rw [hD_cast', Finset.mul_sum]
    -- Biject `{σ | validPerm σ}` with `{f | deg f = Z ∧ Injective (expCol f)}`.
    have hvalid_sum : ∀ σ : Equiv.Perm (Fin h), validPerm σ →
        (∑ j : Fin h, (m + (σ j : ℕ) - (j : ℕ))) = Z := by
      intro σ hv
      have h1 : (∑ j : Fin h, (m + (σ j : ℕ) - (j : ℕ))) + (∑ j : Fin h, (j : ℕ)) =
          ∑ j : Fin h, (m + (σ j : ℕ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hv j)
      have h2 : (∑ j : Fin h, (m + (σ j : ℕ))) = h * m + ∑ j : Fin h, (j : ℕ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Equiv.sum_comp σ (fun j : Fin h => (j : ℕ))]
      dsimp [Z]; omega
    have hvalid_lt : ∀ σ : Equiv.Perm (Fin h), validPerm σ → ∀ j : Fin h,
        m + (σ j : ℕ) - (j : ℕ) < Z + 2 := by
      intro σ hv j
      have hle : m + (σ j : ℕ) - (j : ℕ) ≤ ∑ k : Fin h, (m + (σ k : ℕ) - (k : ℕ)) :=
        Finset.single_le_sum (f := fun k : Fin h => m + (σ k : ℕ) - (k : ℕ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [hvalid_sum σ hv] at hle
      omega
    symm
    refine Finset.sum_bij
      (fun σ hσ => fun j : Fin h => ⟨m + (σ j : ℕ) - (j : ℕ), hvalid_lt σ (Finset.mem_filter.mp hσ).2 j⟩)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      have hv := (Finset.mem_filter.mp hσ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hvalid_sum σ hv, ?_⟩
      intro c₁ c₂ heq
      obtain ⟨y₁, rfl⟩ := finSumFinEquiv.surjective c₁
      obtain ⟨y₂, rfl⟩ := finSumFinEquiv.surjective c₂
      cases y₁ with
      | inl a₁ =>
        cases y₂ with
        | inl a₂ =>
          simp only [expCol, finSumFinEquiv_apply_left, Fin.val_castAdd, a₁.isLt, a₂.isLt, ↓reduceDIte] at heq
          congr 2; exact Fin.ext heq
        | inr j₂ =>
          have hnotlt : ¬ (m + (j₂ : ℕ) < m) := by omega
          simp only [expCol, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
            Fin.val_natAdd, a₁.isLt, hnotlt, ↓reduceDIte, add_tsub_cancel_left, Fin.eta] at heq
          have := hv j₂
          omega
      | inr j₁ =>
        cases y₂ with
        | inl a₂ =>
          have hnotlt : ¬ (m + (j₁ : ℕ) < m) := by omega
          simp only [expCol, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
            Fin.val_natAdd, a₂.isLt, hnotlt, ↓reduceDIte, add_tsub_cancel_left, Fin.eta] at heq
          have := hv j₁
          omega
        | inr j₂ =>
          have hnotlt₁ : ¬ (m + (j₁ : ℕ) < m) := by omega
          have hnotlt₂ : ¬ (m + (j₂ : ℕ) < m) := by omega
          simp only [expCol, finSumFinEquiv_apply_right, Fin.val_natAdd, hnotlt₁, hnotlt₂,
            ↓reduceDIte, add_tsub_cancel_left, Fin.eta] at heq
          have h1 := hv j₁
          have h2 := hv j₂
          have hσeq : σ j₁ = σ j₂ := Fin.ext (by omega)
          rw [σ.injective hσeq]
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hv₁ := (Finset.mem_filter.mp hσ₁).2
      have hv₂ := (Finset.mem_filter.mp hσ₂).2
      ext j
      have hj := congrArg (fun g => (g j : ℕ)) heq
      dsimp only at hj
      have h1 := hv₁ j
      have h2 := hv₂ j
      omega
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨hdeg, hinj⟩
      let Img := Finset.univ.image (expCol f)
      have hcard : Img.card = m + h := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsum_img : (∑ x ∈ Img, x) = ∑ k ∈ Finset.range Img.card, k := by
        rw [hcard, Finset.sum_image (fun _ _ _ _ h' => hinj h'), hexpCol_sum, hrange_sum, hdeg]
      have hImg : Img = Finset.range (m + h) := by
        simpa [hcard] using finset_eq_range_of_sum_eq Img hsum_img
      have hlt_mh : ∀ c : Fin (m + h), expCol f c < m + h := fun c => by
        have : expCol f c ∈ Img := Finset.mem_image_of_mem _ (Finset.mem_univ c)
        rw [hImg, Finset.mem_range] at this
        exact this
      have hge_m : ∀ j : Fin h, m ≤ (j : ℕ) + (f j : ℕ) := fun j => by
        by_contra hlt
        push Not at hlt
        let a : Fin m := ⟨(j : ℕ) + (f j : ℕ), hlt⟩
        have heq : expCol f (finSumFinEquiv (Sum.inl a)) = expCol f (finSumFinEquiv (Sum.inr j)) := by
          have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
          simp [expCol, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, a.isLt, hnotlt, a]
        exact Sum.inl_ne_inr (finSumFinEquiv.injective (hinj heq))
      let gfun : Fin h → Fin h := fun j =>
        ⟨(j : ℕ) + (f j : ℕ) - m, by
          have h1 := hlt_mh (finSumFinEquiv (Sum.inr j))
          have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
          simp only [expCol, finSumFinEquiv_apply_right, Fin.val_natAdd, hnotlt, ↓reduceDIte,
            add_tsub_cancel_left, Fin.eta] at h1
          omega⟩
      have hg_inj : Function.Injective gfun := fun j₁ j₂ h12 => by
        have hval := congrArg Fin.val h12
        dsimp only [gfun] at hval
        have h1 := hge_m j₁
        have h2 := hge_m j₂
        have heq : expCol f (finSumFinEquiv (Sum.inr j₁)) = expCol f (finSumFinEquiv (Sum.inr j₂)) := by
          have hn1 : ¬ (m + (j₁ : ℕ) < m) := by omega
          have hn2 : ¬ (m + (j₂ : ℕ) < m) := by omega
          simp only [expCol, finSumFinEquiv_apply_right, Fin.val_natAdd, hn1, hn2, ↓reduceDIte,
            add_tsub_cancel_left, Fin.eta]
          omega
        simpa using finSumFinEquiv.injective (hinj heq)
      let σ : Equiv.Perm (Fin h) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
      have hv : validPerm σ := fun j => by
        change (j : ℕ) ≤ m + ((j : ℕ) + (f j : ℕ) - m)
        have := hge_m j
        omega
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
      ext j
      change m + ((j : ℕ) + (f j : ℕ) - m) - (j : ℕ) = (f j : ℕ)
      have := hge_m j
      omega
    · intro σ hσ
      have hv := (Finset.mem_filter.mp hσ).2
      let fσ : Fin h → Fin (Z + 2) := fun j =>
        ⟨m + (σ j : ℕ) - (j : ℕ), hvalid_lt σ hv j⟩
      have hdeg_fσ : deg fσ = Z := hvalid_sum σ hv
      rw [hAf_factor fσ hdeg_fσ.le u, hdeg_fσ]
      have hsub : (Matrix.of fun r c : Fin (m + h) => s r ^ expCol fσ c) =
          (Matrix.vandermonde s).submatrix id (blockPerm (1 : Equiv.Perm (Fin m)) σ) := by
        ext r c
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply]
        obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
        cases y with
        | inl a =>
          rw [blockPerm_inl]
          simp [expCol, finSumFinEquiv_apply_left, a.isLt]
        | inr j =>
          rw [blockPerm_inr]
          have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
          simp only [expCol, finSumFinEquiv_apply_right, Fin.val_natAdd, hnotlt, ↓reduceDIte,
            add_tsub_cancel_left, Fin.eta, fσ]
          congr 1
          have := hv j
          omega
      rw [hsub, Matrix.det_permute', blockPerm_sign, map_one, one_mul]
      simp only [fσ]
      ring
  -- Assemble the `deg f ≥ Z + 1` remainder function `g`.
  let g (u : ℂ) : ℂ :=
    ∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => Z + 1 ≤ deg f),
      u ^ (deg f - (Z + 1)) * (Af f u).det
  refine ⟨g, ?_, fun u => ?_⟩
  · refine Differentiable.fun_sum fun f _ => ?_
    exact (differentiable_pow _).mul (hAf_diff f)
  · rw [hdet_sum u]
    -- Partition `Finset.univ` into `deg < Z`, `deg = Z`, and `Z + 1 ≤ deg`.
    have hpart : (Finset.univ : Finset (Fin h → Fin (Z + 2))) =
        (Finset.univ.filter (fun f => deg f < Z) ∪ Finset.univ.filter (fun f => deg f = Z)) ∪
        Finset.univ.filter (fun f => Z + 1 ≤ deg f) := by
      ext f; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hd1 : Disjoint (Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f < Z))
        (Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hd2 : Disjoint
        (Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f < Z) ∪
          Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z))
        (Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => Z + 1 ≤ deg f)) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      omega
    rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
    have hlt0 : (∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f < Z),
        u ^ deg f * (Af f u).det) = 0 :=
      Finset.sum_eq_zero fun f hf => by
        rw [hAf_zero_of_lt f (Finset.mem_filter.mp hf).2 u, mul_zero]
    have heqZ_term : (∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z),
        u ^ deg f * (Af f u).det) =
        (-1 : ℂ) ^ Z * (Matrix.vandermonde s).det * (confluentDet m h : ℂ) * u ^ Z := by
      calc (∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z),
              u ^ deg f * (Af f u).det)
          = ∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z),
              u ^ Z * (Af f u).det :=
            Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
        _ = u ^ Z * ∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => deg f = Z), (Af f u).det :=
            (Finset.mul_sum _ _ _).symm
        _ = (-1 : ℂ) ^ Z * (Matrix.vandermonde s).det * (confluentDet m h : ℂ) * u ^ Z := by
            rw [hsum_eqZ u]; ring
    have hgt_term : (∑ f ∈ Finset.univ.filter (fun f : Fin h → Fin (Z + 2) => Z + 1 ≤ deg f),
        u ^ deg f * (Af f u).det) = u ^ (Z + 1) * g u := by
      dsimp only [g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hge := (Finset.mem_filter.mp hf).2
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hge]
    rw [hlt0, zero_add, heqZ_term, hgt_term]

/-! ### Part 4: Circle-average theorem on `Fin (m + h)` and arbitrary `Finset` -/

theorem grassmann_circleAverage_fin {m h : ℕ} (s : Fin (m + h) → ℂ)
    (hs : Function.Injective s) (c₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage
      (fun u : ℂ => Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) * grassPhi s u) 0 r =
      (confluentDet m h : ℂ) := by
  have hV_ne : (Matrix.vandermonde s).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun heq => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hs heq)
  have hsign_ne : (-1 : ℂ) ^ (h * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden_ne : (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det ≠ 0 := mul_ne_zero hsign_ne hV_ne
  obtain ⟨g, hg_diff, hg_eq⟩ := det_grassMatrix_taylor s
  let H : ℂ → ℂ := fun u =>
    Complex.exp (-u * c₀) * ((confluentDet m h : ℂ) + u * (g u / ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det)))
  have hH_diff : Differentiable ℂ H := by
    unfold H
    refine Differentiable.mul (by fun_prop) ?_
    exact (differentiable_const _).add (differentiable_id.mul (hg_diff.div_const _))
  have hH_eq : ∀ u : ℂ, u ≠ 0 →
      Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) * grassPhi s u = H u := by
    intro u hu
    have h1 := det_grassMatrix_eq_vandermonde_mul_phi s hs u
    have h2 := hg_eq u
    have h3 : (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * grassPhi s u =
        (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * (confluentDet m h : ℂ) * u ^ (h * m) +
        u ^ (h * m + 1) * g u := h1.symm.trans h2
    have h4 : u ^ (-((h * m : ℕ) : ℤ)) * grassPhi s u =
        (confluentDet m h : ℂ) + u * (g u / ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det)) := by
      rw [_root_.zpow_neg, zpow_natCast]
      have huZ : u ^ (h * m) ≠ 0 := pow_ne_zero _ hu
      have hstep : ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * u ^ (h * m)) *
          ((u ^ (h * m))⁻¹ * grassPhi s u) =
          ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * u ^ (h * m)) *
          ((confluentDet m h : ℂ) + u * (g u / ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det))) := by
        calc ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * u ^ (h * m)) *
              ((u ^ (h * m))⁻¹ * grassPhi s u)
            = (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * grassPhi s u := by
              field_simp [huZ]
          _ = (-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * (confluentDet m h : ℂ) * u ^ (h * m) +
              u ^ (h * m + 1) * g u := h3
          _ = ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det * u ^ (h * m)) *
              ((confluentDet m h : ℂ) + u * (g u / ((-1 : ℂ) ^ (h * m) * (Matrix.vandermonde s).det))) := by
              rw [pow_succ]
              field_simp [hden_ne]
      exact mul_left_cancel₀ (mul_ne_zero hden_ne huZ) hstep
    dsimp only [H]
    rw [mul_assoc, h4]
  have havg_H : Real.circleAverage H 0 r = H 0 := by
    have hdc : DiffContOnCl ℂ H (Metric.ball 0 |r|) := hH_diff.diffContOnCl
    exact hdc.circleAverage
  have havg_eq : Real.circleAverage
      (fun u : ℂ => Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) * grassPhi s u) 0 r =
      Real.circleAverage H 0 r := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    apply hH_eq
    have hnorm : ‖circleMap (0 : ℂ) r θ‖ = r := by
      simpa [Metric.mem_sphere, dist_zero_right] using circleMap_mem_sphere (0 : ℂ) hr.le θ
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  rw [havg_eq, havg_H]
  simp [H]

/-- General `Finset` form of the Grassmannian circle-average identity for Module D. -/
theorem grassmann_circleAverage_finset {α : Type*} [DecidableEq α]
    (shell : Finset α) (m h : ℕ) (hcard : shell.card = m + h)
    (s : α → ℂ) (hs : Set.InjOn s (shell : Set α)) (c₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage
      (fun u : ℂ =>
        Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) *
          ∑ S ∈ shell.powersetCard h,
            Complex.exp (-u * ∑ j ∈ S, s j) /
              ∏ i ∈ shell \ S, ∏ j ∈ S, (s i - s j)) 0 r =
      (confluentDet m h : ℂ) := by
  classical
  let e : Fin (m + h) ≃ shell := (shell.equivFinOfCardEq hcard).symm
  let s' : Fin (m + h) → ℂ := fun k => s (e k).1
  have hs' : Function.Injective s' := fun k₁ k₂ heq => by
    have hsub : (e k₁ : α) = (e k₂ : α) := hs (e k₁).2 (e k₂).2 heq
    exact e.injective (Subtype.ext hsub)
  have hphi_eq : ∀ u : ℂ,
      (∑ S ∈ shell.powersetCard h,
        Complex.exp (-u * ∑ j ∈ S, s j) / ∏ i ∈ shell \ S, ∏ j ∈ S, (s i - s j)) =
      grassPhi s' u := by
    intro u
    unfold grassPhi
    symm
    refine Finset.sum_bij (fun T _ => T.image (fun k => (e k : α))) ?_ ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨_, hTcard⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact (e k).2
      · rw [Finset.card_image_of_injective _ (fun k₁ k₂ heq => e.injective (Subtype.ext heq)), hTcard]
    · intro T₁ _ T₂ _ heq
      ext k
      have hk_inj : Function.Injective (fun k : Fin (m + h) => (e k : α)) :=
        fun k₁ k₂ h' => e.injective (Subtype.ext h')
      have := Finset.ext_iff.mp heq (e k : α)
      simpa [Finset.mem_image, hk_inj.eq_iff] using this
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      let T : Finset (Fin (m + h)) := Finset.univ.filter (fun k => (e k : α) ∈ S)
      have himg : T.image (fun k => (e k : α)) = S := by
        ext x
        simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          refine ⟨e.symm ⟨x, hSsub hx⟩, ?_, ?_⟩
          · simpa [e.apply_symm_apply] using hx
          · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hSsub hx⟩)
      have hTcard : T.card = h := by
        have hk_inj : Function.Injective (fun k : Fin (m + h) => (e k : α)) :=
          fun k₁ k₂ h' => e.injective (Subtype.ext h')
        rw [← Finset.card_image_of_injective T hk_inj, himg, hScard]
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, himg⟩
    · intro T _
      have hk_inj : Function.Injective (fun k : Fin (m + h) => (e k : α)) :=
        fun k₁ k₂ h' => e.injective (Subtype.ext h')
      have hsum_eq : (∑ j ∈ T.image (fun k => (e k : α)), s j) = ∑ k ∈ T, s' k :=
        Finset.sum_image fun _ _ _ _ h' => hk_inj h'
      have hcompl_eq : shell \ T.image (fun k => (e k : α)) = Tᶜ.image (fun k => (e k : α)) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_compl]
        constructor
        · rintro ⟨hx, hnot⟩
          refine ⟨e.symm ⟨x, hx⟩, fun hmem => hnot ⟨e.symm ⟨x, hx⟩, hmem,
            congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩,
            congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨(e k).2, fun ⟨k', hk', heq⟩ => hk ?_⟩
          rwa [hk_inj heq] at hk'
      rw [hsum_eq, hcompl_eq, Finset.prod_image (fun _ _ _ _ h' => hk_inj h')]
      congr 1
      refine Finset.prod_congr rfl fun k₁ _ => ?_
      rw [Finset.prod_image (fun _ _ _ _ h' => hk_inj h')]
  simpa only [hphi_eq] using grassmann_circleAverage_fin s' hs' c₀ hr

end OMA.P_arxiv_2611_22414_R2_H2_B

namespace OMA.P_arxiv_2611_22414_R2_H2_C

open OMA.S_arxiv_2611_22414 OMA.R_arxiv_2611_22414_R2
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology

noncomputable def pairWeight (z : ℂ) : ℂ :=
  -z * Complex.tan ((Real.pi : ℂ) * z)

lemma pairWeight_neg (z : ℂ) : pairWeight (-z) = pairWeight z := by
  unfold pairWeight; rw [mul_neg, Complex.tan_neg]; ring

lemma pairWeight_eq_gammaRatio (z : ℂ) :
    pairWeight z =
      (Complex.Gamma (z + 1 / 2) / Complex.Gamma z) *
      (Complex.Gamma (-z + 1 / 2) / Complex.Gamma (-z)) := by
  by_cases hz : z = 0
  · simp [pairWeight, hz, Complex.Gamma_zero]
  have hnum := Complex.Gamma_mul_Gamma_one_sub (z + 1 / 2)
  rw [show (1 : ℂ) - (z + 1 / 2) = -z + 1 / 2 by ring,
    show (Real.pi : ℂ) * (z + 1 / 2) = (Real.pi : ℂ) * z + (Real.pi : ℂ) / 2 by ring,
    Complex.sin_add_pi_div_two] at hnum
  have hrec := Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz)
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [show (1 : ℂ) - z = -z + 1 by ring, hrec] at href
  have hden : Complex.Gamma z * Complex.Gamma (-z) =
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) / (-z) := by
    apply (eq_div_iff (neg_ne_zero.mpr hz)).mpr
    calc _ = Complex.Gamma z * (-z * Complex.Gamma (-z)) := by ring
         _ = _ := href
  unfold pairWeight
  rw [div_mul_div_comm, hnum, hden, Complex.tan_eq_sin_div_cos]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hs : Complex.sin ((Real.pi : ℂ) * z) = 0
  · simp [hs]
  by_cases hc : Complex.cos ((Real.pi : ℂ) * z) = 0
  · simp [hc]
  field_simp [hc, hs, hpi, hz]

/-! ### Part 3a: Single-ladder parity invariant & universal simple-pole factorization -/

def evenCount (A : Finset ℕ) : ℕ := (A.filter (fun a => a % 2 = 0)).card
def oddCount (A : Finset ℕ) : ℕ := (A.filter (fun a => a % 2 = 1)).card

def parityValid (A : Finset ℕ) : Prop :=
  evenCount A = oddCount A ∨ evenCount A = oddCount A + 1

lemma evenCount_add_oddCount (A : Finset ℕ) : evenCount A + oddCount A = A.card := by
  unfold evenCount oddCount
  have hdisj : Disjoint (A.filter (fun a => a % 2 = 0)) (A.filter (fun a => a % 2 = 1)) := by
    rw [Finset.disjoint_filter]
    intro a _ h0 h1; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext a
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  · intro ha; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> [left; right] <;> exact ⟨ha, h⟩

lemma parityValid_empty : parityValid ∅ := Or.inl rfl

lemma parityValid_insert {A : Finset ℕ} {b : ℕ} (hA : parityValid A) (hb : b ∉ A)
    (hp : b % 2 = A.card % 2) : parityValid (insert b A) := by
  have hsum := evenCount_add_oddCount A
  rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
  · have hev : evenCount (insert b A) = evenCount A + 1 := by
      unfold evenCount
      rw [Finset.filter_insert, if_pos hb0, Finset.card_insert_of_notMem (by simp [hb])]
    have hodd : oddCount (insert b A) = oddCount A := by
      unfold oddCount
      rw [Finset.filter_insert, if_neg (by omega)]
    rcases hA with h | h
    · right; omega
    · omega
  · have hev : evenCount (insert b A) = evenCount A := by
      unfold evenCount
      rw [Finset.filter_insert, if_neg (by omega)]
    have hodd : oddCount (insert b A) = oddCount A + 1 := by
      unfold oddCount
      rw [Finset.filter_insert, if_pos hb1, Finset.card_insert_of_notMem (by simp [hb])]
    rcases hA with h | h
    · omega
    · left; omega

lemma parityValid_range (e : ℕ) : parityValid (Finset.range e) := by
  induction e with
  | zero => exact parityValid_empty
  | succ e ih =>
    rw [Finset.range_add_one]
    exact parityValid_insert ih Finset.notMem_range_self (by simp)

noncomputable def g0 (t : ℂ) : ℂ :=
  Complex.Gamma (t + 1 / 2) * Complex.Gamma (-t + 1 / 2) /
    (Complex.Gamma (t + 1) * Complex.Gamma (-t + 1))

lemma differentiableAt_g0_zero : DifferentiableAt ℂ g0 0 := by
  unfold g0
  have hg_pos (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (t + 1 / 2)) 0 :=
    (hg_pos ((0 : ℂ) + 1 / 2) (by norm_num)).comp (f := fun t : ℂ => t + 1 / 2) (0 : ℂ) (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (-t + 1 / 2)) 0 :=
    (hg_pos (-(0 : ℂ) + 1 / 2) (by norm_num)).comp (f := fun t : ℂ => -t + 1 / 2) (0 : ℂ) (by fun_prop)
  have h3 : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (t + 1)) 0 :=
    (hg_pos ((0 : ℂ) + 1) (by norm_num)).comp (f := fun t : ℂ => t + 1) (0 : ℂ) (by fun_prop)
  have h4 : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (-t + 1)) 0 :=
    (hg_pos (-(0 : ℂ) + 1) (by norm_num)).comp (f := fun t : ℂ => -t + 1) (0 : ℂ) (by fun_prop)
  have hden : Complex.Gamma ((0 : ℂ) + 1) * Complex.Gamma (-(0 : ℂ) + 1) ≠ 0 := by
    simp [Complex.Gamma_one]
  exact (h1.mul h2).div (h3.mul h4) hden

lemma g0_zero_ne_zero : g0 0 ≠ 0 := by
  unfold g0
  simp only [zero_add, neg_zero, Complex.Gamma_one, mul_one, div_one]
  have h := Complex.Gamma_ne_zero_of_re_pos (s := (1 / 2 : ℂ)) (by norm_num)
  exact mul_ne_zero h h

lemma tan_pi_eq_mul_g0 {t : ℂ} (ht : t ≠ 0) :
    Complex.tan ((Real.pi : ℂ) * t) = t * g0 t := by
  have hp := pairWeight_eq_gammaRatio t
  unfold pairWeight at hp
  have h1 : Complex.Gamma (t + 1) = t * Complex.Gamma t := Complex.Gamma_add_one t ht
  have h2 : Complex.Gamma (-t + 1) = -t * Complex.Gamma (-t) :=
    Complex.Gamma_add_one (-t) (neg_ne_zero.mpr ht)
  have hgt : Complex.Gamma t = Complex.Gamma (t + 1) / t := eq_div_of_mul_eq ht (by rw [mul_comm, h1])
  have hgnt : Complex.Gamma (-t) = Complex.Gamma (-t + 1) / (-t) :=
    eq_div_of_mul_eq (neg_ne_zero.mpr ht) (by rw [mul_comm, h2])
  rw [hgt, hgnt] at hp
  unfold g0
  have hneg : -t ≠ 0 := neg_ne_zero.mpr ht
  apply mul_left_cancel₀ hneg
  rw [hp]
  by_cases h10 : Complex.Gamma (t + 1) = 0
  · simp [h10]
  by_cases h20 : Complex.Gamma (-t + 1) = 0
  · simp [h20]
  field_simp [ht, hneg, h10, h20]

lemma tan_pi_add_int (t : ℂ) (k : ℤ) :
    Complex.tan ((Real.pi : ℂ) * (t + (k : ℂ))) = Complex.tan ((Real.pi : ℂ) * t) := by
  rw [mul_add, mul_comm (Real.pi : ℂ) (k : ℂ), Complex.tan_add_int_mul_pi]

lemma tan_pi_add_int_add_half (t : ℂ) (k : ℤ) :
    Complex.tan ((Real.pi : ℂ) * (t + (k : ℂ) + 1 / 2)) = -(Complex.tan ((Real.pi : ℂ) * t))⁻¹ := by
  have heq : (Real.pi : ℂ) * (t + (k : ℂ) + 1 / 2) =
      ((Real.pi : ℂ) * t + (Real.pi : ℂ) / 2) + (k : ℂ) * (Real.pi : ℂ) := by ring
  rw [heq, Complex.tan_add_int_mul_pi, Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos,
    Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two, inv_div]
  ring

/-- Single-ladder product `Γ(w) * ∏_{a ∈ A} pairWeight(w + a/2)`. -/
noncomputable def P_ladder (A : Finset ℕ) (w : ℂ) : ℂ :=
  Complex.Gamma w * ∏ a ∈ A, pairWeight (w + (a : ℂ) / 2)

/-- Helper: `Gamma (-m + t) * ∏_{k < m} (-m + k + t) = Gamma t` for `t` near `0`. -/
lemma Gamma_neg_nat_mul_prod (m : ℕ) (t : ℂ) (ht : ∀ k < m, -(m : ℂ) + (k : ℂ) + t ≠ 0) :
    Complex.Gamma (-(m : ℂ) + t) * (∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ) + t)) =
      Complex.Gamma t := by
  have h := Complex.Gamma_add_one
  have hprod : ∀ K : ℕ, (∀ k < K, (-(m : ℂ) + t) + (k : ℂ) ≠ 0) →
      Complex.Gamma (-(m : ℂ) + t) * (∏ k ∈ Finset.range K, ((-(m : ℂ) + t) + (k : ℂ))) =
        Complex.Gamma ((-(m : ℂ) + t) + (K : ℂ)) := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hne
      rw [Finset.prod_range_succ, ← mul_assoc, ih (fun k hk => hne k (by omega))]
      rw [show -(m : ℂ) + t + ((K + 1 : ℕ) : ℂ) = (-(m : ℂ) + t + (K : ℂ)) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ (hne K (by omega)), mul_comm]
  have hm := hprod m (fun k hk => by convert ht k hk using 1; ring)
  rw [show -(m : ℂ) + t + (m : ℂ) = t by ring] at hm
  convert hm using 2
  refine Finset.prod_congr rfl fun k _ => by ring

/-- Every `parityValid` ladder has AT MOST a simple pole at `w = -b/2`:
    - If `b ∉ A` and `b % 2 = A.card % 2`, it has a simple pole (residue given by an explicit holomorphic function at `0`).
    - Otherwise, it has a removable singularity (so `t * P_ladder A (-b/2 + t)` is differentiable at `0` with value `0`). -/
theorem P_ladder_simple_pole {A : Finset ℕ} (hA : parityValid A) (b : ℕ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧
      (¬ (b ∉ A ∧ b % 2 = A.card % 2) → h 0 = 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), P_ladder A (-(b : ℂ) / 2 + t) = h t / t := by
  classical
  -- Step 1: Factor `Gamma (-b/2 + t)` as `t^(-pG) * hG t` where `hG` is differentiable at 0
  let pG : ℕ := if b % 2 = 0 then 1 else 0
  have hG_ex : ∃ hG : ℂ → ℂ, DifferentiableAt ℂ hG 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Complex.Gamma (-(b : ℂ) / 2 + t) = hG t / t ^ pG := by
    by_cases hb0 : b % 2 = 0
    · let m : ℕ := b / 2
      have hbm : (-(b : ℂ) / 2) = -(m : ℂ) := by
        have : b = 2 * m := by omega
        rw [this]; push_cast; ring
      let hG : ℂ → ℂ := fun t => Complex.Gamma (t + 1) / (∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ) + t))
      have hden0 : (∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ) + (0 : ℂ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        have hk' : k < m := Finset.mem_range.mp hk
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk'
        linarith
      have hdiffG : DifferentiableAt ℂ hG 0 := by
        unfold hG
        have hnum : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (t + 1)) 0 := by
          have hg1 : DifferentiableAt ℂ Complex.Gamma ((0 : ℂ) + 1) := by
            apply Complex.differentiableAt_Gamma
            intro k hk; have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
          exact hg1.comp (f := fun t : ℂ => t + 1) (0 : ℂ) (by fun_prop)
        have hden : DifferentiableAt ℂ (fun t : ℂ => ∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ) + t)) 0 :=
          DifferentiableAt.fun_finsetProd fun k _ => by fun_prop
        exact hnum.div hden hden0
      refine ⟨hG, hdiffG, ?_⟩
      have hsmall : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖ < 1 := by
        have hb : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)
        exact Filter.mem_of_superset hb fun t ht => by simpa [Metric.mem_ball, dist_zero_right] using ht
      filter_upwards [hsmall, self_mem_nhdsWithin] with t ht hne
      have hne_m : ∀ k < m, -(m : ℂ) + (k : ℂ) + t ≠ 0 := fun k hk h0 => by
        have hre := congrArg Complex.re h0
        simp at hre
        have h1 : |t.re| ≤ ‖t‖ := Complex.abs_re_le_norm t
        have hlt : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 ht)).2]
      have hprod_ne : (∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ) + t)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk => hne_m k (Finset.mem_range.mp hk)
      have hrec := Gamma_neg_nat_mul_prod m t hne_m
      have hg1 : Complex.Gamma (t + 1) = t * Complex.Gamma t := Complex.Gamma_add_one t hne
      simp only [pG, if_pos hb0, pow_one, hbm, hG]
      rw [eq_div_iff hne, eq_div_iff hprod_ne]
      calc Complex.Gamma (-(m : ℂ) + t) * t * (∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ) + t))
          = t * (Complex.Gamma (-(m : ℂ) + t) * (∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ) + t))) := by ring
        _ = t * Complex.Gamma t := by rw [hrec]
        _ = Complex.Gamma (t + 1) := hg1.symm
    · refine ⟨fun t => Complex.Gamma (-(b : ℂ) / 2 + t), ?_, ?_⟩
      · have hne : ∀ k : ℕ, -(b : ℂ) / 2 + (0 : ℂ) ≠ -(k : ℂ) := fun k hk => by
          have hre := congrArg Complex.re hk
          simp at hre
          have h2 : (b : ℝ) = 2 * (k : ℝ) := by linarith
          have hnat : b = 2 * k := by exact_mod_cast h2
          omega
        exact (Complex.differentiableAt_Gamma (-(b : ℂ) / 2 + (0 : ℂ)) hne).comp
          (f := fun t : ℂ => -(b : ℂ) / 2 + t) (0 : ℂ) (by fun_prop)
      · filter_upwards with t
        simp [pG, if_neg hb0]
  obtain ⟨hG, hhG_diff, hhG_eq⟩ := hG_ex
  -- Step 2: Factor each `a ∈ A` as `t^(e_a) * f_a(t)`!
  -- Partition `A` into:
  --   `A_eq` = {a ∈ A | a = b} (contributes `t^2`)
  --   `A_same` = {a ∈ A | a ≠ b ∧ a % 2 = b % 2} (contributes `t^1`)
  --   `A_opp` = {a ∈ A | a % 2 ≠ b % 2} (contributes `t^(-1)`)
  let A_eq := A.filter (fun a => a = b)
  let A_same := A.filter (fun a => a ≠ b ∧ a % 2 = b % 2)
  let A_opp := A.filter (fun a => a % 2 ≠ b % 2)
  have hpart : ∀ a ∈ A, (a ∈ A_eq ∨ a ∈ A_same ∨ a ∈ A_opp) := by
    intro a ha
    by_cases h1 : a = b
    · left; exact Finset.mem_filter.mpr ⟨ha, h1⟩
    · by_cases h2 : a % 2 = b % 2
      · right; left; exact Finset.mem_filter.mpr ⟨ha, h1, h2⟩
      · right; right; exact Finset.mem_filter.mpr ⟨ha, h2⟩
  have hdisj1 : Disjoint A_eq A_same := by rw [Finset.disjoint_filter]; intro a _ h1 h2; exact h2.1 h1
  have hdisj2 : Disjoint (A_eq ∪ A_same) A_opp := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_union, Finset.mem_filter, A_eq, A_same, A_opp] at ha1 ha2
    rcases ha1 with ⟨_, rfl⟩ | ⟨_, _, h⟩
    · exact ha2.2 rfl
    · exact ha2.2 h
  have hunion : A = (A_eq ∪ A_same) ∪ A_opp := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, A_eq, A_same, A_opp]
    constructor
    · intro ha; by_cases h1 : a = b; · exact Or.inl (Or.inl ⟨ha, h1⟩)
      by_cases h2 : a % 2 = b % 2; · exact Or.inl (Or.inr ⟨ha, h1, h2⟩)
      exact Or.inr ⟨ha, h2⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  -- Explicit holomorphic functions for each piece
  let f_eq : ℂ → ℂ := fun t => -g0 t
  let f_same (a : ℕ) : ℂ → ℂ := fun t => -(t + ((a : ℂ) - (b : ℂ)) / 2) * g0 t
  let f_opp (a : ℕ) : ℂ → ℂ := fun t => (t + ((a : ℂ) - (b : ℂ)) / 2) / g0 t
  have h_eq : ∀ a ∈ A_eq, ∀ t : ℂ, t ≠ 0 →
      pairWeight (-(b : ℂ) / 2 + t + (a : ℂ) / 2) = t ^ 2 * f_eq t := by
    intro a ha t ht
    have hab : a = b := (Finset.mem_filter.mp ha).2
    rw [hab, show -(b : ℂ) / 2 + t + (b : ℂ) / 2 = t by ring]
    unfold pairWeight f_eq
    rw [tan_pi_eq_mul_g0 ht]; ring
  have h_same : ∀ a ∈ A_same, ∀ t : ℂ, t ≠ 0 →
      pairWeight (-(b : ℂ) / 2 + t + (a : ℂ) / 2) = t * f_same a t := by
    intro a ha t ht
    have hmod : a % 2 = b % 2 := (Finset.mem_filter.mp ha).2.2
    let k : ℤ := ((a : ℤ) - (b : ℤ)) / 2
    have hk : ((a : ℂ) - (b : ℂ)) / 2 = (k : ℂ) := by
      have h2 : (a : ℤ) - (b : ℤ) = 2 * k := by omega
      have h2C : (a : ℂ) - (b : ℂ) = 2 * (k : ℂ) := by exact_mod_cast h2
      rw [h2C]; ring
    rw [show -(b : ℂ) / 2 + t + (a : ℂ) / 2 = t + ((a : ℂ) - (b : ℂ)) / 2 by ring]
    unfold pairWeight f_same
    rw [hk, tan_pi_add_int t k, tan_pi_eq_mul_g0 ht]
    ring
  have h_opp : ∀ a ∈ A_opp, ∀ t : ℂ, t ≠ 0 → g0 t ≠ 0 →
      pairWeight (-(b : ℂ) / 2 + t + (a : ℂ) / 2) = f_opp a t / t := by
    intro a ha t ht hg0
    have hmod : a % 2 ≠ b % 2 := (Finset.mem_filter.mp ha).2
    let k : ℤ := ((a : ℤ) - (b : ℤ) - 1) / 2
    have hk : ((a : ℂ) - (b : ℂ)) / 2 = (k : ℂ) + 1 / 2 := by
      have h2 : (a : ℤ) - (b : ℤ) = 2 * k + 1 := by omega
      have h2C : (a : ℂ) - (b : ℂ) = 2 * (k : ℂ) + 1 := by exact_mod_cast h2
      rw [h2C]; ring
    rw [show -(b : ℂ) / 2 + t + (a : ℂ) / 2 = t + ((a : ℂ) - (b : ℂ)) / 2 by ring]
    unfold pairWeight f_opp
    rw [hk, show t + ((k : ℂ) + 1 / 2) = t + (k : ℂ) + 1 / 2 by ring,
      tan_pi_add_int_add_half t k, tan_pi_eq_mul_g0 ht]
    field_simp [ht, hg0]
  -- Count total numerator power `numP := 2 * A_eq.card + A_same.card` vs denominator power `denP := pG + A_opp.card`!
  let numP : ℕ := 2 * A_eq.card + A_same.card
  let denP : ℕ := pG + A_opp.card
  have hord : denP ≤ numP + 1 := by
    have hsum := evenCount_add_oddCount A
    have hcard_eq : A_eq.card = if b ∈ A then 1 else 0 := by
      by_cases hbA : b ∈ A
      · have : A_eq = {b} := by ext a; simp [A_eq]; exact fun h => h ▸ hbA
        simp [this, hbA]
      · have : A_eq = ∅ := by ext a; simp [A_eq]; exact fun h1 h2 => hbA (h2 ▸ h1)
        simp [this, hbA]
    have hcard_same_plus_eq : A_eq.card + A_same.card = if b % 2 = 0 then evenCount A else oddCount A := by
      rw [← Finset.card_union_of_disjoint hdisj1]
      by_cases hb0 : b % 2 = 0
      · simp only [if_pos hb0, evenCount]
        congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, A_eq, A_same]
        constructor
        · rintro (⟨ha, rfl⟩ | ⟨ha, _, hm⟩) <;> exact ⟨ha, by omega⟩
        · rintro ⟨ha, hm⟩; by_cases h : a = b; · exact Or.inl ⟨ha, h⟩
          exact Or.inr ⟨ha, h, by omega⟩
      · simp only [if_neg hb0, oddCount]
        congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, A_eq, A_same]
        constructor
        · rintro (⟨ha, rfl⟩ | ⟨ha, _, hm⟩) <;> exact ⟨ha, by omega⟩
        · rintro ⟨ha, hm⟩; by_cases h : a = b; · exact Or.inl ⟨ha, h⟩
          exact Or.inr ⟨ha, h, by omega⟩
    have hcard_opp : A_opp.card = if b % 2 = 0 then oddCount A else evenCount A := by
      by_cases hb0 : b % 2 = 0
      · simp only [if_pos hb0, oddCount]
        congr 1; ext a; simp [A_opp]; omega
      · simp only [if_neg hb0, evenCount]
        congr 1; ext a; simp [A_opp]; omega
    dsimp only [numP, denP, pG]
    by_cases hb0 : b % 2 = 0 <;> simp only [hb0, ↓reduceIte] at hcard_same_plus_eq hcard_opp ⊢ <;>
      rcases hA with h | h <;> omega
  have hord_strict : ¬ (b ∉ A ∧ b % 2 = A.card % 2) → denP ≤ numP := by
    intro hnot
    have hsum := evenCount_add_oddCount A
    have hcard_eq : A_eq.card = if b ∈ A then 1 else 0 := by
      by_cases hbA : b ∈ A
      · have : A_eq = {b} := by ext a; simp [A_eq]; exact fun h => h ▸ hbA
        simp [this, hbA]
      · have : A_eq = ∅ := by ext a; simp [A_eq]; exact fun h1 h2 => hbA (h2 ▸ h1)
        simp [this, hbA]
    have hcard_same_plus_eq : A_eq.card + A_same.card = if b % 2 = 0 then evenCount A else oddCount A := by
      rw [← Finset.card_union_of_disjoint hdisj1]
      by_cases hb0 : b % 2 = 0
      · simp only [if_pos hb0, evenCount]
        congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, A_eq, A_same]
        constructor
        · rintro (⟨ha, rfl⟩ | ⟨ha, _, hm⟩) <;> exact ⟨ha, by omega⟩
        · rintro ⟨ha, hm⟩; by_cases h : a = b; · exact Or.inl ⟨ha, h⟩
          exact Or.inr ⟨ha, h, by omega⟩
      · simp only [if_neg hb0, oddCount]
        congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, A_eq, A_same]
        constructor
        · rintro (⟨ha, rfl⟩ | ⟨ha, _, hm⟩) <;> exact ⟨ha, by omega⟩
        · rintro ⟨ha, hm⟩; by_cases h : a = b; · exact Or.inl ⟨ha, h⟩
          exact Or.inr ⟨ha, h, by omega⟩
    have hcard_opp : A_opp.card = if b % 2 = 0 then oddCount A else evenCount A := by
      by_cases hb0 : b % 2 = 0
      · simp only [if_pos hb0, oddCount]
        congr 1; ext a; simp [A_opp]; omega
      · simp only [if_neg hb0, evenCount]
        congr 1; ext a; simp [A_opp]; omega
    dsimp only [numP, denP, pG]
    by_cases hbA : b ∈ A <;> by_cases hb0 : b % 2 = 0
    · simp only [hbA, hb0, ↓reduceIte] at hcard_eq hcard_same_plus_eq hcard_opp ⊢
      rcases hA with h | h <;> omega
    · simp only [hbA, hb0, ↓reduceIte] at hcard_eq hcard_same_plus_eq hcard_opp ⊢
      rcases hA with h | h <;> omega
    · simp only [hbA, hb0, ↓reduceIte] at hcard_eq hcard_same_plus_eq hcard_opp ⊢
      have hne_mod : b % 2 ≠ A.card % 2 := fun hm => hnot ⟨hbA, hm⟩
      rcases hA with h | h <;> omega
    · simp only [hbA, hb0, ↓reduceIte] at hcard_eq hcard_same_plus_eq hcard_opp ⊢
      have hne_mod : b % 2 ≠ A.card % 2 := fun hm => hnot ⟨hbA, hm⟩
      rcases hA with h | h <;> omega
  -- Put `H t := t ^ (numP + 1 - denP) * hG t * (∏ _ ∈ A_eq, f_eq t) * (∏ a ∈ A_same, f_same a t) * (∏ a ∈ A_opp, f_opp a t)`!
  let H : ℂ → ℂ := fun t =>
    t ^ (numP + 1 - denP) * (hG t * (∏ _a ∈ A_eq, f_eq t) * (∏ a ∈ A_same, f_same a t) * (∏ a ∈ A_opp, f_opp a t))
  have hH_diff : DifferentiableAt ℂ H 0 := by
    have hd1 : DifferentiableAt ℂ (fun t : ℂ => t ^ (numP + 1 - denP)) 0 := differentiableAt_id.pow _
    have hd_eq : DifferentiableAt ℂ (fun t : ℂ => ∏ _a ∈ A_eq, f_eq t) 0 :=
      DifferentiableAt.fun_finsetProd fun _ _ => differentiableAt_g0_zero.neg
    have hd_same : DifferentiableAt ℂ (fun t : ℂ => ∏ a ∈ A_same, f_same a t) 0 :=
      DifferentiableAt.fun_finsetProd fun a _ =>
        ((differentiableAt_id.add (differentiableAt_const _)).neg).mul differentiableAt_g0_zero
    have hd_opp : DifferentiableAt ℂ (fun t : ℂ => ∏ a ∈ A_opp, f_opp a t) 0 :=
      DifferentiableAt.fun_finsetProd fun a _ =>
        (differentiableAt_id.add (differentiableAt_const _)).div differentiableAt_g0_zero g0_zero_ne_zero
    exact hd1.mul (((hhG_diff.mul hd_eq).mul hd_same).mul hd_opp)
  refine ⟨H, hH_diff, ?_, ?_⟩
  · intro hnot
    have hpos : 0 < numP + 1 - denP := by have := hord_strict hnot; omega
    dsimp [H]
    rw [zero_pow hpos.ne', zero_mul]
  · have hg0_nz : ∀ᶠ t : ℂ in 𝓝[≠] 0, g0 t ≠ 0 :=
      nhdsWithin_le_nhds (differentiableAt_g0_zero.continuousAt.eventually_ne g0_zero_ne_zero)
    filter_upwards [hhG_eq, hg0_nz, self_mem_nhdsWithin] with t htG htg0 htne
    unfold P_ladder
    rw [htG, hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
    have hp1 : (∏ a ∈ A_eq, pairWeight (-(b : ℂ) / 2 + t + (a : ℂ) / 2)) =
        t ^ (2 * A_eq.card) * (∏ _a ∈ A_eq, f_eq t) := by
      rw [Finset.prod_congr rfl fun a ha => h_eq a ha t htne, Finset.prod_mul_distrib,
        Finset.prod_const, ← pow_mul]
    have hp2 : (∏ a ∈ A_same, pairWeight (-(b : ℂ) / 2 + t + (a : ℂ) / 2)) =
        t ^ A_same.card * (∏ a ∈ A_same, f_same a t) := by
      rw [Finset.prod_congr rfl fun a ha => h_same a ha t htne, Finset.prod_mul_distrib,
        Finset.prod_const]
    have hp3 : (∏ a ∈ A_opp, pairWeight (-(b : ℂ) / 2 + t + (a : ℂ) / 2)) =
        (∏ a ∈ A_opp, f_opp a t) / t ^ A_opp.card := by
      rw [Finset.prod_congr rfl fun a ha => h_opp a ha t htne htg0, Finset.prod_div_distrib,
        Finset.prod_const]
    rw [hp1, hp2, hp3]
    dsimp only [H]
    have hpow_eq : t ^ (numP + 1 - denP) * t ^ denP = t ^ numP * t := by
      rw [← pow_add, Nat.sub_add_cancel hord, pow_succ]
    have ht_den : t ^ denP ≠ 0 := pow_ne_zero _ htne
    have ht_pG : t ^ pG ≠ 0 := pow_ne_zero _ htne
    have ht_opp : t ^ A_opp.card ≠ 0 := pow_ne_zero _ htne
    have hpow_num : t ^ (2 * A_eq.card) * t ^ A_same.card = t ^ numP := by
      dsimp [numP]; rw [pow_add]
    have hpow_den : t ^ pG * t ^ A_opp.card = t ^ denP := by
      dsimp [denP]; rw [pow_add]
    rw [eq_div_iff htne]
    calc hG t / t ^ pG * (t ^ (2 * A_eq.card) * (∏ _a ∈ A_eq, f_eq t) *
            (t ^ A_same.card * ∏ a ∈ A_same, f_same a t) * ((∏ a ∈ A_opp, f_opp a t) / t ^ A_opp.card)) * t
        = (hG t * (∏ _a ∈ A_eq, f_eq t) * (∏ a ∈ A_same, f_same a t) * (∏ a ∈ A_opp, f_opp a t)) *
            ((t ^ numP * t) / t ^ denP) := by
          rw [← hpow_num, ← hpow_den, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ = (hG t * (∏ _a ∈ A_eq, f_eq t) * (∏ a ∈ A_same, f_same a t) * (∏ a ∈ A_opp, f_opp a t)) *
            t ^ (numP + 1 - denP) := by
          rw [← hpow_eq, mul_div_cancel_right₀ _ ht_den]
      _ = _ := by ring

/-- The unique simple-pole residue of `P_ladder A` at `w = -b/2` (equals `0` when removable). -/
noncomputable def ladderRes (A : Finset ℕ) (b : ℕ) : ℂ :=
  open Classical in
  if hA : parityValid A then (P_ladder_simple_pole hA b).choose 0 else 0

lemma tendsto_P_ladder_res {A : Finset ℕ} (hA : parityValid A) (b : ℕ) :
    Tendsto (fun t : ℂ => t * P_ladder A (-(b : ℂ) / 2 + t)) (𝓝[≠] 0) (𝓝 (ladderRes A b)) := by
  have hspec := (P_ladder_simple_pole hA b).choose_spec
  have hval : ladderRes A b = (P_ladder_simple_pole hA b).choose 0 := by
    unfold ladderRes; exact dif_pos hA
  rw [hval]
  refine (hspec.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hspec.2.2, self_mem_nhdsWithin] with t ht hne
  rw [ht, mul_div_cancel₀ _ hne]

/-- For contiguous filled ladders `A = range e` and next site `b = e`,
    `ladderRes (range e) e = Γ((e+1)/2) / Γ(1/2)` (from `R2.unshifted_ladder_residue`). -/
lemma ladderRes_range (e : ℕ) :
    ladderRes (Finset.range e) e =
      ((Real.Gamma (((e : ℝ) + 1) / 2) / Real.Gamma (1 / 2) : ℝ) : ℂ) := by
  have h1 := tendsto_P_ladder_res (parityValid_range e) e
  have h2 := unshifted_ladder_residue e
  have heq : (fun t : ℂ => t * P_ladder (Finset.range e) (-(e : ℂ) / 2 + t)) =
      (fun u : ℂ => u * (Complex.Gamma (u - (e : ℂ) / 2) *
        ∏ k ∈ Finset.range e, pairWeight (u - (e : ℂ) / 2 + (k : ℂ) / 2))) := by
    funext u
    unfold P_ladder
    congr 2
    · congr 1; ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      congr 1; ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### Part 3b: Cross-ladder telescoping & `S`-invariance of `scalar * own * cross` -/

/-- For a single fixed pair of distinct ladders `i ≠ j` and a fixed site `(j, l)`:
    `Γ(w₀) * ∏_{k < e_i} gammaRatio(w₀ + k/2) = Γ(w₀ + e_i / 2)`. -/
lemma gammaRatio_telescope (w₀ : ℂ) (e : ℕ) (hne : ∀ k < e, Complex.Gamma (w₀ + (k : ℂ) / 2) ≠ 0) :
    Complex.Gamma w₀ * (∏ k ∈ Finset.range e,
      Complex.Gamma (w₀ + (k : ℂ) / 2 + 1 / 2) / Complex.Gamma (w₀ + (k : ℂ) / 2)) =
    Complex.Gamma (w₀ + (e : ℂ) / 2) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih (fun k hk => hne k (by omega))]
    have hshift : w₀ + ((e + 1 : ℕ) : ℂ) / 2 = w₀ + (e : ℂ) / 2 + 1 / 2 := by push_cast; ring
    rw [hshift, mul_div_cancel₀ _ (hne e (by omega))]

/-- Full cross-ladder telescoping for a contiguous occupation vector `e : Fin N → ℕ`
    and shifts `δ : Fin N → ℂ` such that `δ i - δ j ∉ (1/2) ℤ` for `i ≠ j`. -/
theorem cross_ladder_telescope {N : ℕ} (ν e : Fin N → ℕ) (δ : Fin N → ℂ)
    (hδ : ∀ i j : Fin N, i ≠ j → ∀ m : ℤ, δ i - δ j ≠ (m : ℂ) / 2) :
    (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.range (e j),
        Complex.Gamma (((ν i : ℂ) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j))) *
    (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∏ k ∈ Finset.range (e i), ∏ l ∈ Finset.range (e j),
          pairWeight ((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j))) =
    ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.range (e j),
      Complex.Gamma ((((ν i + e i : ℕ) : ℂ) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j)) := by
  classical
  let gr (z : ℂ) : ℂ := Complex.Gamma (z + 1 / 2) / Complex.Gamma z
  -- Split `pairWeight(z) = gr(z) * gr(-z)` for every `i < j`, then combine `(i < j)` and `(j < i)` into `i ≠ j`!
  have hsplit :
      (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∏ k ∈ Finset.range (e i), ∏ l ∈ Finset.range (e j),
          pairWeight ((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j))) =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
        ∏ l ∈ Finset.range (e j), ∏ k ∈ Finset.range (e i),
          gr ((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j)) := by
    have h1 : ∀ i j : Fin N,
        (∏ k ∈ Finset.range (e i), ∏ l ∈ Finset.range (e j),
          pairWeight ((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j))) =
        (∏ l ∈ Finset.range (e j), ∏ k ∈ Finset.range (e i),
          gr ((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j))) *
        (∏ k ∈ Finset.range (e i), ∏ l ∈ Finset.range (e j),
          gr ((((ν j : ℂ) + (l : ℂ)) - ((ν i : ℂ) + (k : ℂ))) / 2 + (δ j - δ i))) := by
      intro i j
      simp_rw [pairWeight_eq_gammaRatio]
      change (∏ k ∈ Finset.range (e i), ∏ l ∈ Finset.range (e j),
          gr ((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j)) *
          gr (-((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j)))) = _
      simp_rw [Finset.prod_mul_distrib]
      congr 1
      · exact Finset.prod_comm
      · refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
        congr 1; ring
    simp_rw [h1, Finset.prod_mul_distrib]
    let F (i j : Fin N) : ℂ :=
      ∏ l ∈ Finset.range (e j), ∏ k ∈ Finset.range (e i),
        gr ((((ν i : ℂ) + (k : ℂ)) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j))
    change (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), F i j) *
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), F j i) =
        ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, F i j
    -- Reindex the second product by swapping `(i, j)` to `(j, i)`!
    have hswap : (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), F j i) =
        ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => j < i), F i j := by
      simp_rw [Finset.prod_filter]
      exact Finset.prod_comm
    rw [hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N => i < j))
        (Finset.univ.filter (fun j : Fin N => j < i)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    rw [← Finset.prod_union hdisj]
    congr 1; ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
    · intro h
      rcases lt_or_gt_of_ne h with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
  rw [hsplit, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have htel := gammaRatio_telescope
    (((ν i : ℂ) - ((ν j : ℂ) + (l : ℂ))) / 2 + (δ i - δ j)) (e i) fun k _ => by
      apply Complex.Gamma_ne_zero
      intro m hm
      have heq : δ i - δ j = ((-(2 * (m : ℤ) + (ν i : ℤ) + (k : ℤ) - ((ν j : ℤ) + (l : ℤ))) : ℤ) : ℂ) / 2 := by
        push_cast; linear_combination hm
      exact hδ i j hij _ heq
  convert htel using 2
  · refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [gr]; congr 2 <;> ring
  · push_cast; ring

/-- `S`-invariance of `scalar * own * cross` across all ground-state fillings `e₁, e₂` of level `L`. -/
theorem ground_state_const_invariant {N n L : ℕ} {ν e₁ e₂ : Fin N → ℕ}
    (he₁ : ∑ j, e₁ j = n) (he₂ : ∑ j, e₂ j = n)
    (hf₁ : ∀ j, L - ν j ≤ e₁ j ∧ e₁ j ≤ L + 1 - ν j)
    (hf₂ : ∀ j, L - ν j ≤ e₂ j ∧ e₂ j ≤ L + 1 - ν j) :
    (∏ j, ∏ k ∈ Finset.range (e₁ j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) *
    (∏ j, ∏ k ∈ Finset.range (e₁ j), Real.Gamma (((e₁ j : ℝ) - (k : ℝ)) / 2)) *
    (∏ i, ∏ j ∈ Finset.univ.erase i,
      ∏ l ∈ (Finset.range (e₁ j)).filter (fun l => ν i + e₁ i ≠ ν j + l),
        Real.Gamma (((ν i + e₁ i : ℕ) - (ν j + l : ℝ)) / 2)) =
    (∏ j, ∏ k ∈ Finset.range (e₂ j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) *
    (∏ j, ∏ k ∈ Finset.range (e₂ j), Real.Gamma (((e₂ j : ℝ) - (k : ℝ)) / 2)) *
    (∏ i, ∏ j ∈ Finset.univ.erase i,
      ∏ l ∈ (Finset.range (e₂ j)).filter (fun l => ν i + e₂ i ≠ ν j + l),
        Real.Gamma (((ν i + e₂ i : ℕ) - (ν j + l : ℝ)) / 2)) := by
  classical
  -- Step 1: The multiset of occupied energies `{ν j + l | j : Fin N, l < e j}` is identical for `e₁` and `e₂`!
  let occM (e : Fin N → ℕ) : Multiset ℕ :=
    (Finset.univ : Finset (Fin N)).val.bind fun j => (Finset.range (e j)).val.map (fun l => ν j + l)
  let topM (e : Fin N → ℕ) : Multiset ℕ :=
    (Finset.univ : Finset (Fin N)).val.map fun i => ν i + e i
  have hcount_occ (e : Fin N → ℕ) (he : ∑ j, e j = n)
      (hf : ∀ j, L - ν j ≤ e j ∧ e j ≤ L + 1 - ν j) (E : ℕ) :
      Multiset.count E (occM e) =
        if E < L then (Finset.univ.filter (fun j : Fin N => ν j ≤ E)).card
        else if E = L then n - levelsBelow ν L
        else 0 := by
    have h1 : ∀ j : Fin N, Multiset.count E ((Finset.range (e j)).val.map (fun l => ν j + l)) =
        if ν j ≤ E ∧ E < ν j + e j then 1 else 0 := by
      intro j
      rw [Multiset.count_map]
      have hsub : Multiset.filter (fun l => E = ν j + l) (Finset.range (e j)).val =
          ((Finset.range (e j)).filter (fun l => E = ν j + l)).val := rfl
      rw [hsub, Finset.card_val]
      by_cases hc : ν j ≤ E ∧ E < ν j + e j
      · have hset : (Finset.range (e j)).filter (fun l => E = ν j + l) = {E - ν j} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
        simp [hset, hc]
      · have hset : (Finset.range (e j)).filter (fun l => E = ν j + l) = ∅ := by
          ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        simp [hset, hc]
    have hbind : Multiset.count E (occM e) =
        ∑ j : Fin N, Multiset.count E ((Finset.range (e j)).val.map (fun l => ν j + l)) := by
      unfold occM
      rw [Multiset.count_bind]
      rfl
    rw [hbind]
    simp_rw [h1]
    by_cases hEL : E < L
    · rw [if_pos hEL]
      have hiff : ∀ j : Fin N, (ν j ≤ E ∧ E < ν j + e j) ↔ ν j ≤ E := fun j => by
        have := hf j; omega
      simp_rw [hiff]
      simp [Finset.sum_boole]
    · rw [if_neg hEL]
      by_cases hEq : E = L
      · rw [hEq, if_pos rfl]
        have hsum : (∑ j : Fin N, e j) = (∑ j : Fin N, (L - ν j)) +
            ∑ j : Fin N, (if ν j ≤ L ∧ L < ν j + e j then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := hf j; split_ifs <;> omega
        rw [he] at hsum
        change n = levelsBelow ν L + _ at hsum
        omega
      · rw [if_neg hEq]
        refine Finset.sum_eq_zero fun j _ => ?_
        have := hf j; rw [if_neg (by omega)]
  have hocc_eq : occM e₁ = occM e₂ := by
    rw [Multiset.ext]
    intro E
    rw [hcount_occ e₁ he₁ hf₁ E, hcount_occ e₂ he₂ hf₂ E]
  have hcount_top (e : Fin N → ℕ) (he : ∑ j, e j = n)
      (hf : ∀ j, L - ν j ≤ e j ∧ e j ≤ L + 1 - ν j) (E : ℕ) :
      Multiset.count E (topM e) =
        if E < L then 0
        else if E = L then shellSize ν L - (n - levelsBelow ν L)
        else if E = L + 1 then (n - levelsBelow ν L) + (Finset.univ.filter (fun j : Fin N => ν j = L + 1)).card
        else (Finset.univ.filter (fun j : Fin N => ν j = E)).card := by
    have hmap : Multiset.count E (topM e) = (Finset.univ.filter (fun i : Fin N => ν i + e i = E)).card := by
      unfold topM
      rw [Multiset.count_map]
      have : (Finset.univ.val.filter (fun i : Fin N => E = ν i + e i)).card =
          (Finset.univ.filter (fun i : Fin N => ν i + e i = E)).card := by
        congr 1; ext i; simp [eq_comm]
      exact this
    rw [hmap]
    have hfill_cnt : (Finset.univ.filter (fun i : Fin N => ν i ≤ L ∧ ν i + e i = L + 1)).card = n - levelsBelow ν L := by
      have hsum : (∑ i : Fin N, e i) = (∑ i : Fin N, (L - ν i)) +
          ∑ i : Fin N, (if ν i ≤ L ∧ ν i + e i = L + 1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hf i; split_ifs <;> omega
      rw [Finset.card_filter]
      rw [he] at hsum
      change n = levelsBelow ν L + _ at hsum
      omega
    by_cases hEL : E < L
    · rw [if_pos hEL]
      have : Finset.univ.filter (fun i : Fin N => ν i + e i = E) = ∅ := by
        ext i; simp; have := hf i; omega
      simp [this]
    · rw [if_neg hEL]
      by_cases hEq : E = L
      · rw [hEq, if_pos rfl]
        have hpart : (Finset.univ.filter (fun i : Fin N => ν i ≤ L)).card =
            (Finset.univ.filter (fun i : Fin N => ν i ≤ L ∧ ν i + e i = L)).card +
            (Finset.univ.filter (fun i : Fin N => ν i ≤ L ∧ ν i + e i = L + 1)).card := by
          rw [← Finset.card_union_of_disjoint (by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega)]
          congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hf i; omega
        have heq_set : Finset.univ.filter (fun i : Fin N => ν i + e i = L) =
            Finset.univ.filter (fun i : Fin N => ν i ≤ L ∧ ν i + e i = L) := by
          ext i; simp; omega
        rw [heq_set]; unfold shellSize; omega
      · rw [if_neg hEq]
        by_cases hEq1 : E = L + 1
        · rw [hEq1, if_pos rfl]
          have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N => ν i ≤ L ∧ ν i + e i = L + 1))
              (Finset.univ.filter (fun i : Fin N => ν i = L + 1)) := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
          have hun : Finset.univ.filter (fun i : Fin N => ν i + e i = L + 1) =
              Finset.univ.filter (fun i : Fin N => ν i ≤ L ∧ ν i + e i = L + 1) ∪
              Finset.univ.filter (fun i : Fin N => ν i = L + 1) := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            have := hf i; omega
          rw [hun, Finset.card_union_of_disjoint hdisj, hfill_cnt]
        · rw [if_neg hEq1]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := hf i; omega
  have htop_eq : topM e₁ = topM e₂ := by
    rw [Multiset.ext]
    intro E
    rw [hcount_top e₁ he₁ hf₁ E, hcount_top e₂ he₂ hf₂ E]
  -- Step 2: Express `scalar` in terms of `occM e`, and `own * cross` in terms of `topM e` and `occM e`!
  have hscalar (e : Fin N → ℕ) :
      (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) =
      ((occM e).map (fun E : ℕ => Real.Gamma (((E : ℝ) + 1) / 2))).prod := by
    unfold occM
    rw [Multiset.map_bind, Multiset.prod_bind]
    change (∏ j : Fin N, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) =
      ∏ j : Fin N, (((Finset.range (e j)).val.map (fun l => ν j + l)).map
        (fun E : ℕ => Real.Gamma (((E : ℝ) + 1) / 2))).prod
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Multiset.map_map]
    change (∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) =
      ∏ k ∈ Finset.range (e j), Real.Gamma ((((ν j + k : ℕ) : ℝ) + 1) / 2)
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 2; push_cast; ring
  have hown_cross (e : Fin N → ℕ) :
      (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)) *
      (∏ i, ∏ j ∈ Finset.univ.erase i,
        ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
          Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) =
      ((topM e).map fun T : ℕ =>
        (((occM e).filter (fun E : ℕ => T ≠ E)).map (fun E : ℕ => Real.Gamma (((T : ℝ) - (E : ℝ)) / 2))).prod).prod := by
    have hown_rw : (∏ j : Fin N, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)) =
        ∏ i : Fin N, ∏ l ∈ (Finset.range (e i)).filter (fun l => ν i + e i ≠ ν i + l),
          Real.Gamma (((ν i + e i : ℕ) - (ν i + l : ℝ)) / 2) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hfilt : (Finset.range (e i)).filter (fun l => ν i + e i ≠ ν i + l) = Finset.range (e i) := by
        rw [Finset.filter_eq_self]
        intro l hl; have := Finset.mem_range.mp hl; omega
      rw [hfilt]
      refine Finset.prod_congr rfl fun l _ => ?_
      congr 2; push_cast; ring
    rw [hown_rw, ← Finset.prod_mul_distrib]
    have hcomb : ∀ i : Fin N,
        (∏ l ∈ (Finset.range (e i)).filter (fun l => ν i + e i ≠ ν i + l),
          Real.Gamma (((ν i + e i : ℕ) - (ν i + l : ℝ)) / 2)) *
        (∏ j ∈ Finset.univ.erase i,
          ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
            Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) =
        ∏ j : Fin N, ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
          Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2) := fun i =>
      Finset.mul_prod_erase Finset.univ
        (fun j => ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
          Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) (Finset.mem_univ i)
    simp_rw [hcomb]
    unfold topM occM
    rw [Multiset.map_map]
    change (∏ i : Fin N, ∏ j : Fin N,
        ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
          Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) =
      ∏ i : Fin N, (((Finset.univ.val.bind fun j => (Finset.range (e j)).val.map fun l => ν j + l).filter
        (fun E : ℕ => ν i + e i ≠ E)).map (fun E : ℕ => Real.Gamma ((((ν i + e i : ℕ) : ℝ) - (E : ℝ)) / 2))).prod
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Multiset.filter_bind, Multiset.map_bind, Multiset.prod_bind]
    change (∏ j : Fin N, ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
        Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) =
      ∏ j : Fin N, ((((Finset.range (e j)).val.map fun l => ν j + l).filter
        (fun E : ℕ => ν i + e i ≠ E)).map (fun E : ℕ => Real.Gamma ((((ν i + e i : ℕ) : ℝ) - (E : ℝ)) / 2))).prod
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Multiset.filter_map, Multiset.map_map]
    change (∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
        Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) =
      ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
        Real.Gamma ((((ν i + e i : ℕ) : ℝ) - ((ν j + l : ℕ) : ℝ)) / 2)
    refine Finset.prod_congr rfl fun l _ => ?_
    congr 2; push_cast; ring
  rw [mul_assoc, mul_assoc, hscalar e₁, hscalar e₂, hown_cross e₁, hown_cross e₂, hocc_eq, htop_eq]

end OMA.P_arxiv_2611_22414_R2_H2_C

/-!
Module D1 for `arxiv-2611.22414.R2.H2`:
The `n`-dimensional quarter-step contour shift, uniform vertical decay bounds,
and exact state expansion (`fullShift`) after sweeping levels `k = 0, ..., K`.
-/

namespace OMA.P_arxiv_2611_22414_R2_H2_D

open OMA.S_arxiv_2611_22414 OMA.R_arxiv_2611_22414_R2
open OMA.P_arxiv_2611_22414_R2_H2
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology

abbrev H2C_parityValid := OMA.P_arxiv_2611_22414_R2_H2_C.parityValid
noncomputable abbrev H2C_P_ladder := OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder
noncomputable abbrev H2C_ladderRes := OMA.P_arxiv_2611_22414_R2_H2_C.ladderRes

/-! ### Part 1: Combinatorial helpers (`descFactorial`, `prefixParityValid`, `ReachStates`) -/

lemma descFactorial_mul_descFactorial (n a b : ℕ) :
    n.descFactorial a * (n - a).descFactorial b = n.descFactorial (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, ← Nat.add_assoc, Nat.descFactorial_succ]
    have hsub : n - a - b = n - (a + b) := by omega
    rw [hsub]
    calc n.descFactorial a * ((n - (a + b)) * (n - a).descFactorial b)
        = (n - (a + b)) * (n.descFactorial a * (n - a).descFactorial b) := by ring
      _ = (n - (a + b)) * n.descFactorial (a + b) := by rw [ih]

lemma descFactorial_pascal (s t : ℕ) (ht : 1 ≤ t) :
    t * s.descFactorial (t - 1) + s.descFactorial t = (s + 1).descFactorial t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [Nat.descFactorial_succ, Nat.succ_descFactorial_succ]
  by_cases hrs : r ≤ s
  · have hadd : (r + 1) + (s - r) = s + 1 := by omega
    calc (r + 1) * s.descFactorial r + (s - r) * s.descFactorial r
        = ((r + 1) + (s - r)) * s.descFactorial r := by ring
      _ = (s + 1) * s.descFactorial r := by rw [hadd]
  · have h0 : s.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [h0]

/-- Pinned coordinate on ladder `j` at site `l`. -/
noncomputable def pinVal {N : ℕ} (ν : Fin N → ℕ) (δ : Fin N → ℂ) (j : Fin N) (l : ℕ) : ℂ :=
  -((ν j : ℂ) + (l : ℂ)) / 2 - δ j

/-- Total number of pinned sites across all `N` ladders. -/
def totCard {N : ℕ} (A : Fin N → Finset ℕ) : ℕ :=
  ∑ j : Fin N, (A j).card

/-- Total discrete energy of pinned sites across all `N` ladders. -/
def totEnergy {N : ℕ} (ν : Fin N → ℕ) (A : Fin N → Finset ℕ) : ℕ :=
  ∑ j : Fin N, ∑ l ∈ A j, (ν j + l)

/-- A ladder occupation `S` is prefix-parity-valid iff every initial segment `{a ∈ S | a < t}`
is `parityValid`. This is the exact invariant preserved by level-by-level pinning. -/
def prefixParityValid (S : Finset ℕ) : Prop :=
  ∀ t : ℕ, H2C_parityValid (S.filter (· < t))

lemma prefixParityValid_empty : prefixParityValid ∅ := by
  intro t; simpa using OMA.P_arxiv_2611_22414_R2_H2_C.parityValid_empty

lemma prefixParityValid_parityValid {S : Finset ℕ} (hS : prefixParityValid S) :
    H2C_parityValid S := by
  by_cases hne : S.Nonempty
  · let M := S.max' hne + 1
    have hfilt : S.filter (· < M) = S := Finset.filter_true_of_mem fun a ha =>
      Nat.lt_succ_of_le (Finset.le_max' S a ha)
    simpa [hfilt] using hS M
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact OMA.P_arxiv_2611_22414_R2_H2_C.parityValid_empty

lemma prefixParityValid_range (e : ℕ) : prefixParityValid (Finset.range e) := by
  intro t
  have hfilt : (Finset.range e).filter (· < t) = Finset.range (min e t) := by
    ext x; simp [Finset.mem_filter, Finset.mem_range]
  rw [hfilt]
  exact OMA.P_arxiv_2611_22414_R2_H2_C.parityValid_range (min e t)

lemma prefixParityValid_insert {S : Finset ℕ} (hS : prefixParityValid S) {b : ℕ}
    (hlt : ∀ a ∈ S, a < b) (hmod : b % 2 = S.card % 2) :
    prefixParityValid (insert b S) := by
  intro t
  by_cases htb : t ≤ b
  · have hfilt : (insert b S).filter (· < t) = S.filter (· < t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxt⟩
        · omega
        · exact ⟨hx, hxt⟩
      · rintro ⟨hx, hxt⟩; exact ⟨Or.inr hx, hxt⟩
    rw [hfilt]
    exact hS t
  · have hfilt : (insert b S).filter (· < t) = insert b S := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · omega
      · have := hlt x hxS; omega
    rw [hfilt]
    have hbnot : b ∉ S := fun h => lt_irrefl b (hlt b h)
    exact OMA.P_arxiv_2611_22414_R2_H2_C.parityValid_insert (prefixParityValid_parityValid hS) hbnot hmod

lemma prefixParityValid_filter_lt {S : Finset ℕ} (hS : prefixParityValid S) (b : ℕ) :
    prefixParityValid (S.filter (· < b)) := by
  intro t
  have hfilt : (S.filter (· < b)).filter (· < t) = S.filter (· < min b t) := by
    ext x; simp [Finset.mem_filter, and_assoc]
  rw [hfilt]
  exact hS (min b t)

lemma parityValid_insert_mod {S : Finset ℕ} {b : ℕ} (hb : b ∉ S)
    (hS : H2C_parityValid S) (hins : H2C_parityValid (insert b S)) :
    b % 2 = S.card % 2 := by
  have hsumS : OMA.P_arxiv_2611_22414_R2_H2_C.evenCount S +
      OMA.P_arxiv_2611_22414_R2_H2_C.oddCount S = S.card := by
    unfold OMA.P_arxiv_2611_22414_R2_H2_C.evenCount OMA.P_arxiv_2611_22414_R2_H2_C.oddCount
    have hdisj : Disjoint (S.filter (fun a => a % 2 = 0)) (S.filter (fun a => a % 2 = 1)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ha; by_cases h0 : a % 2 = 0; · exact Or.inl ⟨ha, h0⟩
      exact Or.inr ⟨ha, by omega⟩
  unfold H2C_parityValid OMA.P_arxiv_2611_22414_R2_H2_C.parityValid at hS hins
  by_cases hb0 : b % 2 = 0
  · have hE : OMA.P_arxiv_2611_22414_R2_H2_C.evenCount (insert b S) =
        OMA.P_arxiv_2611_22414_R2_H2_C.evenCount S + 1 := by
      unfold OMA.P_arxiv_2611_22414_R2_H2_C.evenCount
      rw [Finset.filter_insert, if_pos hb0, Finset.card_insert_of_notMem (by simp [hb])]
    have hO : OMA.P_arxiv_2611_22414_R2_H2_C.oddCount (insert b S) =
        OMA.P_arxiv_2611_22414_R2_H2_C.oddCount S := by
      unfold OMA.P_arxiv_2611_22414_R2_H2_C.oddCount
      rw [Finset.filter_insert, if_neg (by omega)]
    rw [hE, hO] at hins
    rcases hS with h | h <;> rcases hins with h' | h' <;> omega
  · have hb1 : b % 2 = 1 := by omega
    have hE : OMA.P_arxiv_2611_22414_R2_H2_C.evenCount (insert b S) =
        OMA.P_arxiv_2611_22414_R2_H2_C.evenCount S := by
      unfold OMA.P_arxiv_2611_22414_R2_H2_C.evenCount
      rw [Finset.filter_insert, if_neg hb0]
    have hO : OMA.P_arxiv_2611_22414_R2_H2_C.oddCount (insert b S) =
        OMA.P_arxiv_2611_22414_R2_H2_C.oddCount S + 1 := by
      unfold OMA.P_arxiv_2611_22414_R2_H2_C.oddCount
      rw [Finset.filter_insert, if_pos hb1, Finset.card_insert_of_notMem (by simp [hb])]
    rw [hE, hO] at hins
    rcases hS with h | h <;> rcases hins with h' | h' <;> omega

/-- Ladders with an active (nonzero residue) simple pole at energy level `k`. -/
def activeLadders {N : ℕ} (ν : Fin N → ℕ) (A : Fin N → Finset ℕ) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => ν j ≤ k ∧ (k - ν j) ∉ A j ∧ (k - ν j) % 2 = (A j).card % 2

/-- Pin one additional site on ladder `j₀` at energy level `k`. -/
def addOne {N : ℕ} (ν : Fin N → ℕ) (k : ℕ) (A : Fin N → Finset ℕ) (j₀ : Fin N) :
    Fin N → Finset ℕ :=
  Function.update A j₀ (insert (k - ν j₀) (A j₀))

/-- Pin a subset `T` of ladders at energy level `k`. -/
def addLevel {N : ℕ} (ν : Fin N → ℕ) (k : ℕ) (A : Fin N → Finset ℕ) (T : Finset (Fin N)) :
    Fin N → Finset ℕ :=
  fun j => if j ∈ T then insert (k - ν j) (A j) else A j

lemma addLevel_empty {N : ℕ} (ν : Fin N → ℕ) (k : ℕ) (A : Fin N → Finset ℕ) :
    addLevel ν k A ∅ = A := by
  funext j; simp [addLevel]

lemma addLevel_insert {N : ℕ} (ν : Fin N → ℕ) (k : ℕ) (A : Fin N → Finset ℕ)
    (j₀ : Fin N) (T : Finset (Fin N)) :
    addLevel ν k (addOne ν k A j₀) T = addLevel ν k A (insert j₀ T) := by
  funext j
  by_cases hj : j = j₀
  · subst hj
    by_cases hT : j ∈ T <;> simp [addLevel, addOne, hT]
  · simp [addLevel, addOne, hj]

lemma activeLadders_addOne {N : ℕ} (ν : Fin N → ℕ) (A : Fin N → Finset ℕ) (k : ℕ) (j₀ : Fin N) :
    activeLadders ν (addOne ν k A j₀) k = (activeLadders ν A k).erase j₀ := by
  ext j
  by_cases hj : j = j₀
  · subst hj
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
    intro h
    have hnot := (Finset.mem_filter.mp h).2.2.1
    simp [addOne] at hnot
  · unfold activeLadders addOne
    simp only [Finset.mem_erase, ne_eq, hj, not_false_eq_true, true_and, Finset.mem_filter,
      Finset.mem_univ]
    rw [Function.update_of_ne hj]

lemma totCard_addLevel {N : ℕ} (ν : Fin N → ℕ) (k : ℕ) (A : Fin N → Finset ℕ)
    (T : Finset (Fin N)) (hnot : ∀ j ∈ T, (k - ν j) ∉ A j) :
    totCard (addLevel ν k A T) = totCard A + T.card := by
  unfold totCard addLevel
  have h1 : ∀ j : Fin N, (if j ∈ T then insert (k - ν j) (A j) else A j).card =
      (A j).card + (if j ∈ T then 1 else 0) := fun j => by
    split_ifs with hj
    · exact Finset.card_insert_of_notMem (hnot j hj)
    · simp
  simp_rw [h1, Finset.sum_add_distrib]
  simp

/-- Finite set of all states reachable after sweeping levels `0, ..., K - 1`. -/
noncomputable def ReachStates {N : ℕ} (ν : Fin N → ℕ) (n K : ℕ) : Finset (Fin N → Finset ℕ) :=
  open Classical in
  (Fintype.piFinset fun j : Fin N => (Finset.range (K - ν j)).powerset).filter fun A =>
    (∀ j : Fin N, prefixParityValid (A j)) ∧ totCard A ≤ n

lemma mem_ReachStates {N : ℕ} (ν : Fin N → ℕ) (n K : ℕ) (A : Fin N → Finset ℕ) :
    A ∈ ReachStates ν n K ↔
      (∀ j : Fin N, A j ⊆ Finset.range (K - ν j)) ∧
      (∀ j : Fin N, prefixParityValid (A j)) ∧
      totCard A ≤ n := by
  classical
  simp [ReachStates, Fintype.mem_piFinset, Finset.mem_powerset]

lemma ReachStates_zero {N : ℕ} (ν : Fin N → ℕ) (n : ℕ) :
    ReachStates ν n 0 = {fun _ => ∅} := by
  ext A
  rw [mem_ReachStates, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, _, _⟩
    funext j
    have h := hsub j
    simp only [Nat.zero_sub, Finset.range_zero, Finset.subset_empty] at h
    exact h
  · rintro rfl
    refine ⟨fun j => by simp, fun _ => prefixParityValid_empty, ?_⟩
    simp [totCard]

/-! ### Part 2: State weights, continuum integrand, and algebraic factorizations -/

/-- Same-ladder residue product for pinned state `A` (with sites ordered strictly increasing). -/
noncomputable def ownWeight {N : ℕ} (A : Fin N → Finset ℕ) : ℂ :=
  ∏ j : Fin N, ∏ l ∈ A j, H2C_ladderRes ((A j).filter (· < l)) l

/-- Complete pinned-particle weight for state `A`. -/
noncomputable def pinWeight {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ)
    (A : Fin N → Finset ℕ) : ℂ :=
  (∏ j : Fin N, ∏ l ∈ A j, (x : ℂ) ^ (pinVal ν δ j l) * Complex.Gamma (1 / 2 - pinVal ν δ j l)) *
  ownWeight A *
  (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ A j,
    Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l)) *
  (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    ∏ l₁ ∈ A i, ∏ l₂ ∈ A j, pairWeight (pinVal ν δ j l₂ - pinVal ν δ i l₁))

lemma pinWeight_empty {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ) :
    pinWeight ν x δ (fun _ => ∅) = 1 := by
  simp [pinWeight, ownWeight]

/-- Continuum integrand for `m` remaining unpinned variables in the presence of pinned state `A`. -/
noncomputable def contIntegrand {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ)
    (A : Fin N → Finset ℕ) (m : ℕ) (z : Fin m → ℂ) : ℂ :=
  (∏ a : Fin m, (x : ℂ) ^ (z a) * Complex.Gamma (1 / 2 - z a) *
      ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z a)) *
  (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
      pairWeight (z a - z b))

/-- Normalized `m`-dimensional vertical-line integral for state `A` and contour abscissas `σ`. -/
noncomputable def mixedInt {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ)
    (A : Fin N → Finset ℕ) (m : ℕ) (σ : Fin m → ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ))⁻¹ ^ m) *
    ∫ v : Fin m → ℝ, contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)

lemma mixedInt_zero {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ)
    (A : Fin N → Finset ℕ) (σ : Fin 0 → ℝ) :
    mixedInt ν x δ A 0 σ = 1 := by
  unfold mixedInt contIntegrand
  simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [MeasureTheory.volume_pi]
  have h1 := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin 0) (μ := (volume : Measure ℝ))
    (fun _ : ℝ => (1 : ℂ))
  simpa using h1

/-- Algebraic update of `pinWeight` upon pinning one new site `(j₀, k - ν j₀)` above all
previously pinned sites on ladder `j₀`. -/
lemma pinWeight_addOne {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ)
    (A : Fin N → Finset ℕ) (k : ℕ) (j₀ : Fin N)
    (hν : ν j₀ ≤ k) (hlt : ∀ l ∈ A j₀, ν j₀ + l < k) :
    pinWeight ν x δ (addOne ν k A j₀) =
      pinWeight ν x δ A *
        ((x : ℂ) ^ (pinVal ν δ j₀ (k - ν j₀)) * Complex.Gamma (1 / 2 - pinVal ν δ j₀ (k - ν j₀)) *
          H2C_ladderRes (A j₀) (k - ν j₀) *
          ∏ i ∈ Finset.univ.erase j₀,
            H2C_P_ladder (A i) ((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ (k - ν j₀))) := by
  classical
  let l₀ := k - ν j₀
  have hl₀_gt : ∀ l ∈ A j₀, l < l₀ := fun l hl => by have := hlt l hl; omega
  have hl₀_not : l₀ ∉ A j₀ := fun h => lt_irrefl l₀ (hl₀_gt l₀ h)
  have hF1 : (∏ j : Fin N, ∏ l ∈ addOne ν k A j₀ j,
        (x : ℂ) ^ (pinVal ν δ j l) * Complex.Gamma (1 / 2 - pinVal ν δ j l)) =
      (∏ j : Fin N, ∏ l ∈ A j,
        (x : ℂ) ^ (pinVal ν δ j l) * Complex.Gamma (1 / 2 - pinVal ν δ j l)) *
      ((x : ℂ) ^ (pinVal ν δ j₀ l₀) * Complex.Gamma (1 / 2 - pinVal ν δ j₀ l₀)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ∏ l ∈ A j, _) (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, ∏ l ∈ addOne ν k A j₀ j,
          (x : ℂ) ^ (pinVal ν δ j l) * Complex.Gamma (1 / 2 - pinVal ν δ j l)) =
        ∏ j ∈ Finset.univ.erase j₀, ∏ l ∈ A j,
          (x : ℂ) ^ (pinVal ν δ j l) * Complex.Gamma (1 / 2 - pinVal ν δ j l) :=
      Finset.prod_congr rfl fun j hj => by simp [addOne, Finset.ne_of_mem_erase hj]
    rw [hrest]
    simp only [addOne, Function.update_self]
    rw [Finset.prod_insert hl₀_not]
    ring
  have hF2 : ownWeight (addOne ν k A j₀) = ownWeight A * H2C_ladderRes (A j₀) l₀ := by
    unfold ownWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ∏ l ∈ A j, _) (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, ∏ l ∈ addOne ν k A j₀ j,
          H2C_ladderRes ((addOne ν k A j₀ j).filter (· < l)) l) =
        ∏ j ∈ Finset.univ.erase j₀, ∏ l ∈ A j, H2C_ladderRes ((A j).filter (· < l)) l :=
      Finset.prod_congr rfl fun j hj => by simp [addOne, Finset.ne_of_mem_erase hj]
    rw [hrest]
    simp only [addOne, Function.update_self]
    rw [Finset.prod_insert hl₀_not]
    have hfilt0 : (insert l₀ (A j₀)).filter (· < l₀) = A j₀ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hl, hlt'⟩
        · omega
        · exact hl
      · intro hl; exact ⟨Or.inr hl, hl₀_gt l hl⟩
    have hfilt_old : (∏ l ∈ A j₀, H2C_ladderRes ((insert l₀ (A j₀)).filter (· < l)) l) =
        ∏ l ∈ A j₀, H2C_ladderRes ((A j₀).filter (· < l)) l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      congr 1
      ext a; simp only [Finset.mem_filter, Finset.mem_insert]
      have hll : l < l₀ := hl₀_gt l hl
      constructor
      · rintro ⟨rfl | ha, hlt'⟩
        · omega
        · exact ⟨ha, hlt'⟩
      · rintro ⟨ha, hlt'⟩; exact ⟨Or.inr ha, hlt'⟩
    rw [hfilt0, hfilt_old]
    ring
  have hF3 : (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ addOne ν k A j₀ j,
        Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l)) =
      (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ A j,
        Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l)) *
      (∏ i ∈ Finset.univ.erase j₀, Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => ∏ j ∈ Finset.univ.erase i, ∏ l ∈ A j,
        Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l)) (Finset.mem_univ j₀)]
    have hj0_eq : (∏ j ∈ Finset.univ.erase j₀, ∏ l ∈ addOne ν k A j₀ j,
          Complex.Gamma ((ν j₀ : ℂ) / 2 + δ j₀ + pinVal ν δ j l)) =
        ∏ j ∈ Finset.univ.erase j₀, ∏ l ∈ A j,
          Complex.Gamma ((ν j₀ : ℂ) / 2 + δ j₀ + pinVal ν δ j l) :=
      Finset.prod_congr rfl fun j hj => by simp [addOne, Finset.ne_of_mem_erase hj]
    have hother : (∏ i ∈ Finset.univ.erase j₀, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ addOne ν k A j₀ j,
          Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l)) =
        (∏ i ∈ Finset.univ.erase j₀, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ A j,
          Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l)) *
        (∏ i ∈ Finset.univ.erase j₀, Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hj0_mem : j₀ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hj0_mem]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun j => ∏ l ∈ A j, _) hj0_mem]
      have hrest : (∏ j ∈ (Finset.univ.erase i).erase j₀, ∏ l ∈ addOne ν k A j₀ j,
            Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l)) =
          ∏ j ∈ (Finset.univ.erase i).erase j₀, ∏ l ∈ A j,
            Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j l) :=
        Finset.prod_congr rfl fun j hj => by simp [addOne, Finset.ne_of_mem_erase hj]
      rw [hrest]
      simp only [addOne, Function.update_self]
      rw [Finset.prod_insert hl₀_not]
      ring
    rw [hj0_eq, hother]
    ring
  have hF4 : (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∏ l₁ ∈ addOne ν k A j₀ i, ∏ l₂ ∈ addOne ν k A j₀ j,
          pairWeight (pinVal ν δ j l₂ - pinVal ν δ i l₁)) =
      (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∏ l₁ ∈ A i, ∏ l₂ ∈ A j, pairWeight (pinVal ν δ j l₂ - pinVal ν δ i l₁)) *
      (∏ i ∈ Finset.univ.erase j₀, ∏ l ∈ A i,
        pairWeight (((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀) + (l : ℂ) / 2)) := by
    have hsplit_pair : ∀ i j : Fin N, i < j →
        (∏ l₁ ∈ addOne ν k A j₀ i, ∏ l₂ ∈ addOne ν k A j₀ j,
          pairWeight (pinVal ν δ j l₂ - pinVal ν δ i l₁)) =
        (∏ l₁ ∈ A i, ∏ l₂ ∈ A j, pairWeight (pinVal ν δ j l₂ - pinVal ν δ i l₁)) *
        (if i = j₀ then ∏ l₂ ∈ A j, pairWeight (((ν j : ℂ) / 2 + δ j + pinVal ν δ j₀ l₀) + (l₂ : ℂ) / 2)
         else if j = j₀ then ∏ l₁ ∈ A i, pairWeight (((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀) + (l₁ : ℂ) / 2)
         else 1) := by
      intro i j hij
      by_cases hi : i = j₀
      · subst i
        have hne : j ≠ j₀ := ne_of_gt hij
        simp only [↓reduceIte, addOne, Function.update_self, Function.update_of_ne hne]
        rw [Finset.prod_insert hl₀_not, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun l₂ _ => ?_
        rw [← pairWeight_neg]
        congr 1; unfold pinVal; ring
      · by_cases hj : j = j₀
        · subst j
          simp only [hi, ↓reduceIte, addOne, Function.update_self, Function.update_of_ne hi]
          have h1 : ∀ l₁ ∈ A i, (∏ l₂ ∈ insert l₀ (A j₀), pairWeight (pinVal ν δ j₀ l₂ - pinVal ν δ i l₁)) =
              (∏ l₂ ∈ A j₀, pairWeight (pinVal ν δ j₀ l₂ - pinVal ν δ i l₁)) *
              pairWeight (pinVal ν δ j₀ l₀ - pinVal ν δ i l₁) := fun l₁ _ => by
            rw [Finset.prod_insert hl₀_not, mul_comm]
          rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun l₁ _ => ?_
          congr 1; unfold pinVal; ring
        · simp [hi, hj, addOne]
    have hrewrite : (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∏ l₁ ∈ addOne ν k A j₀ i, ∏ l₂ ∈ addOne ν k A j₀ j,
            pairWeight (pinVal ν δ j l₂ - pinVal ν δ i l₁)) =
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∏ l₁ ∈ A i, ∏ l₂ ∈ A j, pairWeight (pinVal ν δ j l₂ - pinVal ν δ i l₁)) *
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          if i = j₀ then ∏ l₂ ∈ A j, pairWeight (((ν j : ℂ) / 2 + δ j + pinVal ν δ j₀ l₀) + (l₂ : ℂ) / 2)
          else if j = j₀ then ∏ l₁ ∈ A i, pairWeight (((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀) + (l₁ : ℂ) / 2)
          else 1) := by
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
      exact hsplit_pair i j (Finset.mem_filter.mp hj).2
    rw [hrewrite]
    congr 1
    let g (i : Fin N) : ℂ :=
      ∏ l ∈ A i, pairWeight (((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀) + (l : ℂ) / 2)
    have hsplit_er : (∏ i ∈ Finset.univ.erase j₀, g i) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin N => j₀ < j), g j) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin N => i < j₀), g i) := by
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N => j₀ < j))
          (Finset.univ.filter (fun i : Fin N => i < j₀)) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact lt_asymm h1 h2
      rw [← Finset.prod_union hdisj]
      congr 1; ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    rw [hsplit_er]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => by simp [g]
    · have hinner : ∀ i ∈ Finset.univ.erase j₀,
          (∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            if i = j₀ then g j else if j = j₀ then g i else 1) =
          if i < j₀ then g i else 1 := by
        intro i hi
        have hne : i ≠ j₀ := Finset.ne_of_mem_erase hi
        simp only [hne, ↓reduceIte]
        by_cases hlt' : i < j₀
        · rw [if_pos hlt', Finset.prod_eq_single j₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
        · rw [if_neg hlt']
          refine Finset.prod_eq_one fun j hj => ?_
          have hij : i < j := (Finset.mem_filter.mp hj).2
          have hne' : j ≠ j₀ := fun h => hlt' (h ▸ hij)
          simp [hne']
      rw [Finset.prod_congr rfl hinner]
      rw [← Finset.prod_filter]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  unfold pinWeight
  rw [hF1, hF2, hF3, hF4]
  have hP : (∏ i ∈ Finset.univ.erase j₀,
        H2C_P_ladder (A i) ((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀)) =
      (∏ i ∈ Finset.univ.erase j₀, Complex.Gamma ((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀)) *
      (∏ i ∈ Finset.univ.erase j₀, ∏ l ∈ A i,
        pairWeight (((ν i : ℂ) / 2 + δ i + pinVal ν δ j₀ l₀) + (l : ℂ) / 2)) := by
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hP]
  ring

/-- Splitting off coordinate `idx` from `contIntegrand A (m + 1)`. -/
lemma contIntegrand_insertNth {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ)
    (A : Fin N → Finset ℕ) (m : ℕ) (idx : Fin (m + 1)) (z₀ : ℂ) (z_rest : Fin m → ℂ) :
    contIntegrand ν x δ A (m + 1) (idx.insertNth z₀ z_rest) =
      contIntegrand ν x δ A m z_rest *
        ((x : ℂ) ^ z₀ * Complex.Gamma (1 / 2 - z₀) *
          (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)) *
          (∏ a : Fin m, pairWeight (z₀ - z_rest a))) := by
  classical
  unfold contIntegrand
  let z : Fin (m + 1) → ℂ := idx.insertNth z₀ z_rest
  have h1 : (∏ a : Fin (m + 1), (x : ℂ) ^ (z a) * Complex.Gamma (1 / 2 - z a) *
        ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z a)) =
      ((x : ℂ) ^ z₀ * Complex.Gamma (1 / 2 - z₀) *
        ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)) *
      (∏ a : Fin m, (x : ℂ) ^ (z_rest a) * Complex.Gamma (1 / 2 - z_rest a) *
        ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z_rest a)) := by
    rw [Fin.prod_univ_succAbove _ idx]
    simp [z]
  have h2 : (∏ a : Fin (m + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => a < b),
        pairWeight (z a - z b)) =
      (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
        pairWeight (z_rest a - z_rest b)) *
      (∏ a : Fin m, pairWeight (z₀ - z_rest a)) := by
    rw [Fin.prod_univ_succAbove _ idx]
    have hidx : (∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => idx < b), pairWeight (z idx - z b)) =
        ∏ a ∈ Finset.univ.filter (fun a : Fin m => idx < idx.succAbove a),
          pairWeight (z₀ - z_rest a) := by
      symm
      refine Finset.prod_bij (fun a _ => idx.succAbove a) ?_ ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      · intro a₁ _ a₂ _ heq; exact Fin.succAbove_right_injective heq
      · intro b hb
        have hlt : idx < b := (Finset.mem_filter.mp hb).2
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hlt)
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro a _; simp [z]
    have hother : (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => idx.succAbove a < b),
          pairWeight (z (idx.succAbove a) - z b)) =
        (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
          pairWeight (z_rest a - z_rest b)) *
        (∏ a ∈ Finset.univ.filter (fun a : Fin m => idx.succAbove a < idx),
          pairWeight (z₀ - z_rest a)) := by
      have hper : ∀ a : Fin m,
          (∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => idx.succAbove a < b),
            pairWeight (z (idx.succAbove a) - z b)) =
          (∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b), pairWeight (z_rest a - z_rest b)) *
          (if idx.succAbove a < idx then pairWeight (z₀ - z_rest a) else 1) := by
        intro a
        by_cases hlt : idx.succAbove a < idx
        · rw [if_pos hlt]
          have hmem : idx ∈ Finset.univ.filter (fun b : Fin (m + 1) => idx.succAbove a < b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
          congr 1
          · symm
            refine Finset.prod_bij (fun b' _ => idx.succAbove b') ?_ ?_ ?_ ?_
            · intro b' hb'
              exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne idx b',
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.succAbove_lt_succAbove_iff).mpr (Finset.mem_filter.mp hb').2⟩⟩
            · intro b₁ _ b₂ _ heq; exact Fin.succAbove_right_injective heq
            · intro b hb
              rcases Finset.mem_erase.mp hb with ⟨hne, hfb⟩
              obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
              exact ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Fin.succAbove_lt_succAbove_iff).mp (Finset.mem_filter.mp hfb).2⟩, rfl⟩
            · intro b' _; simp [z]
          · simp only [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            rw [← pairWeight_neg]; congr 1; ring
        · rw [if_neg hlt, mul_one]
          symm
          refine Finset.prod_bij (fun b' _ => idx.succAbove b') ?_ ?_ ?_ ?_
          · intro b' hb'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Fin.succAbove_lt_succAbove_iff).mpr (Finset.mem_filter.mp hb').2⟩
          · intro b₁ _ b₂ _ heq; exact Fin.succAbove_right_injective heq
          · intro b hb
            have hlt' : idx.succAbove a < b := (Finset.mem_filter.mp hb).2
            have hne : b ≠ idx := fun h => hlt (h ▸ hlt')
            obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Fin.succAbove_lt_succAbove_iff).mp hlt'⟩, rfl⟩
          · intro b' _; simp [z]
      rw [Finset.prod_congr rfl fun a _ => hper a, Finset.prod_mul_distrib, ← Finset.prod_filter]
    have hcomb : (∏ a ∈ Finset.univ.filter (fun a : Fin m => idx < idx.succAbove a),
          pairWeight (z₀ - z_rest a)) *
        (∏ a ∈ Finset.univ.filter (fun a : Fin m => idx.succAbove a < idx),
          pairWeight (z₀ - z_rest a)) =
        ∏ a : Fin m, pairWeight (z₀ - z_rest a) := by
      have hdisj : Disjoint (Finset.univ.filter (fun a : Fin m => idx < idx.succAbove a))
          (Finset.univ.filter (fun a : Fin m => idx.succAbove a < idx)) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact lt_asymm h1 h2
      rw [← Finset.prod_union hdisj]
      congr 1; ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (lt_or_gt_of_ne (Fin.succAbove_ne idx a)).symm
    rw [hidx, hother]
    linear_combination (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
      pairWeight (z_rest a - z_rest b)) * hcomb
  rw [h1, h2]
  ring

/-- Absorbing `∏ a, pairWeight (pinVal j₀ l₀ - z_rest a)` into `contIntegrand A m` yields
`contIntegrand (addOne ν k A j₀) m`. -/
lemma contIntegrand_addOne_eq {N : ℕ} (ν : Fin N → ℕ) (x : ℝ) (δ : Fin N → ℂ)
    (A : Fin N → Finset ℕ) (k : ℕ) (j₀ : Fin N) (hnot : (k - ν j₀) ∉ A j₀)
    (m : ℕ) (z_rest : Fin m → ℂ) :
    contIntegrand ν x δ A m z_rest *
        (∏ a : Fin m, pairWeight (pinVal ν δ j₀ (k - ν j₀) - z_rest a)) =
      contIntegrand ν x δ (addOne ν k A j₀) m z_rest := by
  classical
  unfold contIntegrand
  have h1 : (∏ a : Fin m, (x : ℂ) ^ (z_rest a) * Complex.Gamma (1 / 2 - z_rest a) *
        ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z_rest a)) *
      (∏ a : Fin m, pairWeight (pinVal ν δ j₀ (k - ν j₀) - z_rest a)) =
      ∏ a : Fin m, (x : ℂ) ^ (z_rest a) * Complex.Gamma (1 / 2 - z_rest a) *
        ∏ j : Fin N, H2C_P_ladder (addOne ν k A j₀ j) ((ν j : ℂ) / 2 + δ j + z_rest a) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => H2C_P_ladder (addOne ν k A j₀ j) ((ν j : ℂ) / 2 + δ j + z_rest a)) (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀,
          H2C_P_ladder (addOne ν k A j₀ j) ((ν j : ℂ) / 2 + δ j + z_rest a)) =
        ∏ j ∈ Finset.univ.erase j₀, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z_rest a) :=
      Finset.prod_congr rfl fun j hj => by simp [addOne, Finset.ne_of_mem_erase hj]
    rw [hrest]
    have hj0 : H2C_P_ladder (addOne ν k A j₀ j₀) ((ν j₀ : ℂ) / 2 + δ j₀ + z_rest a) =
        H2C_P_ladder (A j₀) ((ν j₀ : ℂ) / 2 + δ j₀ + z_rest a) *
          pairWeight (pinVal ν δ j₀ (k - ν j₀) - z_rest a) := by
      simp only [addOne, Function.update_self, H2C_P_ladder,
        OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder, Finset.prod_insert hnot]
      have hpw : OMA.P_arxiv_2611_22414_R2_H2_C.pairWeight
          (((ν j₀ : ℂ) / 2 + δ j₀ + z_rest a) + ((k - ν j₀ : ℕ) : ℂ) / 2) =
          pairWeight (pinVal ν δ j₀ (k - ν j₀) - z_rest a) := by
        change pairWeight (((ν j₀ : ℂ) / 2 + δ j₀ + z_rest a) + ((k - ν j₀ : ℕ) : ℂ) / 2) = _
        rw [← pairWeight_neg]
        congr 1; unfold pinVal; ring
      rw [hpw]; ring
    rw [hj0]; ring
  calc (∏ a : Fin m, (x : ℂ) ^ (z_rest a) * Complex.Gamma (1 / 2 - z_rest a) *
          ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z_rest a)) *
        (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
          pairWeight (z_rest a - z_rest b)) *
        (∏ a : Fin m, pairWeight (pinVal ν δ j₀ (k - ν j₀) - z_rest a))
      = ((∏ a : Fin m, (x : ℂ) ^ (z_rest a) * Complex.Gamma (1 / 2 - z_rest a) *
            ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z_rest a)) *
          (∏ a : Fin m, pairWeight (pinVal ν δ j₀ (k - ν j₀) - z_rest a))) *
        (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
          pairWeight (z_rest a - z_rest b)) := by ring
    _ = _ := by rw [h1]

/-! ### Part 3: Uniform vertical decay bounds & integrability -/

lemma norm_pairWeight_le_of_dist {z : ℂ} {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hη1 : η ≤ 1 / 4)
    (hre : |z.re| ≤ B) (hdist : ∀ r : ℤ, η ≤ |z.re - ((r : ℝ) + 1 / 2)|) :
    ‖pairWeight z‖ ≤ (2 * η)⁻¹ * (B + 1) * (1 + |z.im|) := by
  have hcos := norm_cos_pi_ge_of_dist_half_int hη hη1 hdist
  have htan := norm_tan_pi_le_of_cos_ge (by positivity : 0 < 2 * η) (by linarith) hcos
  have hz : ‖z‖ ≤ (B + 1) * (1 + |z.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    nlinarith [abs_nonneg z.im]
  unfold pairWeight
  rw [norm_mul, norm_neg]
  calc ‖z‖ * ‖Complex.tan ((Real.pi : ℂ) * z)‖
      ≤ ((B + 1) * (1 + |z.im|)) * (2 * η)⁻¹ :=
        mul_le_mul hz htan (norm_nonneg _) (by positivity)
    _ = (2 * η)⁻¹ * (B + 1) * (1 + |z.im|) := by ring

lemma norm_pairWeight_le_of_im {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (hre : |z.re| ≤ B)
    (him : 1 ≤ |z.im|) :
    ‖pairWeight z‖ ≤ 2 * (B + 1) * (1 + |z.im|) := by
  have htan := norm_tan_pi_le_of_im_ge him
  have hz : ‖z‖ ≤ (B + 1) * (1 + |z.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    nlinarith [abs_nonneg z.im]
  unfold pairWeight
  rw [norm_mul, norm_neg]
  calc ‖z‖ * ‖Complex.tan ((Real.pi : ℂ) * z)‖
      ≤ ((B + 1) * (1 + |z.im|)) * 2 := mul_le_mul hz htan (norm_nonneg _) (by positivity)
    _ = 2 * (B + 1) * (1 + |z.im|) := by ring

lemma one_add_abs_sum_le_mul (a b : ℝ) : 1 + |a - b| ≤ (1 + |a|) * (1 + |b|) := by
  have h1 : |a - b| ≤ |a| + |b| := abs_sub a b
  nlinarith [abs_nonneg a, abs_nonneg b]

lemma norm_pairWeight_diff_le {z w : ℂ} (hre : |z.re - w.re| ≤ 1 / 4) :
    ‖pairWeight (z - w)‖ ≤ 4 * (1 + |z.im|) * (1 + |w.im|) := by
  have hdist : ∀ r : ℤ, (1 / 4 : ℝ) ≤ |(z - w).re - ((r : ℝ) + 1 / 2)| := fun r => by
    simp only [Complex.sub_re]
    rcases le_or_gt (0 : ℤ) r with hr | hr
    · have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [abs_sub_comm, abs_of_nonneg (by linarith [(abs_le.mp hre).2])]
      linarith [(abs_le.mp hre).2]
    · have hr' : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hr
      rw [abs_of_nonneg (by linarith [(abs_le.mp hre).1])]
      linarith [(abs_le.mp hre).1]
  have hcos := norm_cos_pi_ge_of_dist_half_int (by norm_num : (0 : ℝ) < 1 / 4) le_rfl hdist
  have htan := norm_tan_pi_le_of_cos_ge (by norm_num : (0 : ℝ) < 2 * (1 / 4)) (by norm_num) hcos
  have hnorm : ‖z - w‖ ≤ 2 * (1 + |z.im|) * (1 + |w.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - w)
    simp only [Complex.sub_re, Complex.sub_im] at h1
    have h2 := one_add_abs_sum_le_mul z.im w.im
    nlinarith [abs_nonneg z.im, abs_nonneg w.im]
  unfold pairWeight
  rw [norm_mul, norm_neg]
  calc ‖z - w‖ * ‖Complex.tan ((Real.pi : ℂ) * (z - w))‖
      ≤ (2 * (1 + |z.im|) * (1 + |w.im|)) * (2 * (1 / 4 : ℝ))⁻¹ :=
        mul_le_mul hnorm htan (norm_nonneg _) (by positivity)
    _ = 4 * (1 + |z.im|) * (1 + |w.im|) := by ring

lemma differentiableAt_pairWeight_of_dist {z : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4)
    (hdist : ∀ r : ℤ, η ≤ |z.re - ((r : ℝ) + 1 / 2)|) :
    DifferentiableAt ℂ pairWeight z := by
  have hcos := norm_cos_pi_ge_of_dist_half_int hη hη1 hdist
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * z) ≠ 0 := by
    intro h0
    have hsq := norm_cos_sq_eq ((Real.pi : ℂ) * z)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    have hre : ((Real.pi : ℂ) * z).re = Real.pi * z.re := by simp
    rw [hre] at hsq
    have hpos : 0 < Real.cos (Real.pi * z.re) ^ 2 := by
      have : (2 * η) ^ 2 ≤ Real.cos (Real.pi * z.re) ^ 2 := by
        rw [← sq_abs (Real.cos (Real.pi * z.re))]
        exact pow_le_pow_left₀ (by positivity) hcos 2
      nlinarith [sq_pos_of_pos (by positivity : 0 < 2 * η)]
    nlinarith [sq_nonneg (Real.sinh ((Real.pi : ℂ) * z).im)]
  have htan : DifferentiableAt ℂ (fun w => Complex.tan ((Real.pi : ℂ) * w)) z := by
    have heq : (fun w => Complex.tan ((Real.pi : ℂ) * w)) =
        fun w => Complex.sin ((Real.pi : ℂ) * w) / Complex.cos ((Real.pi : ℂ) * w) := by
      funext w; exact Complex.tan_eq_sin_div_cos _
    rw [heq]
    exact (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)).differentiableAt.div
      (Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id)).differentiableAt
      hcos_ne
  unfold pairWeight
  exact (differentiableAt_id.neg).mul htan

/-- Uniform `m`-variable decay bound for `contIntegrand` on safe vertical lines:
independent of `x > 0`, `δ` (with `‖δ j‖ ≤ 1/32`), and `σ` (with `dist(σ a, (1/2)ℤ) ≥ 1/8`
and `|σ a - σ b| ≤ 1/4`). -/
theorem contIntegrand_norm_bound {N : ℕ} (ν : Fin N → ℕ) (A : Fin N → Finset ℕ) (m : ℕ)
    (Mσ : ℝ) (hMσ : 1 ≤ Mσ) :
    ∃ C > 0, ∀ {x : ℝ}, 0 < x → ∀ (δ : Fin N → ℂ), (∀ j, ‖δ j‖ ≤ 1 / 32) →
      ∀ (σ : Fin m → ℝ),
        (∀ a, -Mσ ≤ σ a ∧ σ a ≤ 1 / 8) →
        (∀ a, ∀ r : ℤ, (1 / 8 : ℝ) ≤ |σ a - (r : ℝ) / 2|) →
        (∀ a b, |σ a - σ b| ≤ 1 / 4) →
        ∀ v : Fin m → ℝ,
          ‖contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)‖ ≤
            C * (∏ a : Fin m, x ^ (σ a)) * (∏ a : Fin m, (1 + (v a) ^ 2)⁻¹) := by
  classical
  let K : ℕ := totCard A + 2 * m + 2
  obtain ⟨CG1, hCG1_pos, hCG1⟩ := Gamma_vertical_decay (3 / 8) (Mσ + 1) K (3 / 8) (by norm_num)
  let Mν : ℝ := (∑ j : Fin N, (ν j : ℝ)) + 1
  let MA : ℝ := (∑ j : Fin N, ∑ l ∈ A j, (l : ℝ)) + 1
  obtain ⟨CG2, hCG2_pos, hCG2⟩ :=
    Gamma_vertical_decay (-Mσ - 1) (Mν / 2 + 1) 0 (3 / 32) (by norm_num)
  let Bpw : ℝ := Mν / 2 + Mσ + MA / 2 + 2
  let Cpw1 : ℝ := (2 * (3 / 32 : ℝ))⁻¹ * (Bpw + 1) * 2
  let C1 : ℝ := CG1 * (CG2 * (max Cpw1 1) ^ (totCard A)) ^ N * (4 : ℝ) ^ m
  refine ⟨C1 ^ m, pow_pos (by positivity) m, fun {x} hx δ hδ σ hσ_rng hσ_dist hσ_diff v => ?_⟩
  let z : Fin m → ℂ := fun a => (σ a : ℂ) + (v a : ℂ) * I
  have hP_bd : ∀ (a : Fin m) (j : Fin N),
      ‖H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z a)‖ ≤
        CG2 * (max Cpw1 1 * (1 + |v a|)) ^ (A j).card := by
    intro a j
    let w := (ν j : ℂ) / 2 + δ j + z a
    have hδ_re : |(δ j).re| ≤ 1 / 32 := (Complex.abs_re_le_norm (δ j)).trans (hδ j)
    have hδ_im : |(δ j).im| ≤ 1 / 32 := (Complex.abs_im_le_norm (δ j)).trans (hδ j)
    have hν_le : (ν j : ℝ) ≤ Mν := by
      have : (ν j : ℝ) ≤ ∑ i : Fin N, (ν i : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin N => (ν i : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ j)
      linarith
    have hw_re : w.re = (ν j : ℝ) / 2 + (δ j).re + σ a := by simp [w, z]
    have hw_im : w.im = (δ j).im + v a := by simp [w, z]
    have hG_bd : ‖Complex.Gamma w‖ ≤ CG2 := by
      have h1 := hCG2 w (by linarith [(hσ_rng a).1, (abs_le.mp hδ_re).1, Nat.cast_nonneg (α := ℝ) (ν j)])
        (by linarith [(hσ_rng a).2, (abs_le.mp hδ_re).2]) fun r _ => ?_
      · simpa using h1
      · have hdist_r := hσ_dist a (-(ν j : ℤ) - 2 * (r : ℤ))
        have hre_val : (w + (r : ℂ)).re = (σ a - ((-(ν j : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2) + (δ j).re := by
          simp only [Complex.add_re, Complex.natCast_re, hw_re]; push_cast; ring
        have habs : (3 / 32 : ℝ) ≤ |(w + (r : ℂ)).re| := by
          rw [hre_val]
          have htri := abs_add_le ((σ a - ((-(ν j : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2) + (δ j).re) (-(δ j).re)
          simp only [add_neg_cancel_right, abs_neg] at htri
          linarith
        exact habs.trans (Complex.abs_re_le_norm _)
    have hprod_bd : ‖∏ l ∈ A j, pairWeight (w + (l : ℂ) / 2)‖ ≤
        (max Cpw1 1 * (1 + |v a|)) ^ (A j).card := by
      calc ‖∏ l ∈ A j, pairWeight (w + (l : ℂ) / 2)‖
          = ∏ l ∈ A j, ‖pairWeight (w + (l : ℂ) / 2)‖ := norm_prod _ _
        _ ≤ ∏ _l ∈ A j, (max Cpw1 1 * (1 + |v a|)) := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l hl => ?_
            have hl_le : (l : ℝ) ≤ MA := by
              have h1 : (l : ℝ) ≤ ∑ l' ∈ A j, (l' : ℝ) :=
                Finset.single_le_sum (f := fun l' : ℕ => (l' : ℝ)) (fun _ _ => by positivity) hl
              have h2 : (∑ l' ∈ A j, (l' : ℝ)) ≤ ∑ i : Fin N, ∑ l' ∈ A i, (l' : ℝ) :=
                Finset.single_le_sum (f := fun i : Fin N => ∑ l' ∈ A i, (l' : ℝ))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j)
              linarith
            have hre_bd : |(w + (l : ℂ) / 2).re| ≤ Bpw := by
              have hre' : (w + (l : ℂ) / 2).re = (ν j : ℝ) / 2 + (l : ℝ) / 2 + (δ j).re + σ a := by
                simp [hw_re]; ring
              dsimp only [Bpw]
              rw [hre', abs_le]
              constructor
              · linarith [(hσ_rng a).1, (abs_le.mp hδ_re).1, Nat.cast_nonneg (α := ℝ) (ν j),
                  Nat.cast_nonneg (α := ℝ) l]
              · linarith [(hσ_rng a).2, (abs_le.mp hδ_re).2]
            have hdist_l : ∀ r : ℤ, (3 / 32 : ℝ) ≤ |(w + (l : ℂ) / 2).re - ((r : ℝ) + 1 / 2)| := fun r => by
              have hd := hσ_dist a (2 * r + 1 - (ν j : ℤ) - (l : ℤ))
              have hre' : (w + (l : ℂ) / 2).re - ((r : ℝ) + 1 / 2) =
                  (σ a - ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ) / 2) + (δ j).re := by
                simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, hw_re]
                push_cast; ring
              rw [hre']
              have htri := abs_add_le
                ((σ a - ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ) / 2) + (δ j).re) (-(δ j).re)
              simp only [add_neg_cancel_right, abs_neg] at htri
              linarith
            have hpw := norm_pairWeight_le_of_dist (by positivity : 0 ≤ Bpw)
              (by norm_num : (0 : ℝ) < 3 / 32) (by norm_num) hre_bd hdist_l
            have him_le : 1 + |(w + (l : ℂ) / 2).im| ≤ 2 * (1 + |v a|) := by
              have him' : (w + (l : ℂ) / 2).im = (δ j).im + v a := by simp [hw_im]
              rw [him']
              have htri := abs_add_le (δ j).im (v a)
              linarith [abs_nonneg (v a)]
            calc ‖pairWeight (w + (l : ℂ) / 2)‖
                ≤ (2 * (3 / 32 : ℝ))⁻¹ * (Bpw + 1) * (1 + |(w + (l : ℂ) / 2).im|) := hpw
              _ ≤ (2 * (3 / 32 : ℝ))⁻¹ * (Bpw + 1) * (2 * (1 + |v a|)) := by gcongr
              _ = Cpw1 * (1 + |v a|) := by dsimp [Cpw1]; ring
              _ ≤ max Cpw1 1 * (1 + |v a|) := by gcongr; exact le_max_left _ _
        _ = (max Cpw1 1 * (1 + |v a|)) ^ (A j).card := Finset.prod_const _
    change ‖Complex.Gamma w * ∏ l ∈ A j, pairWeight (w + (l : ℂ) / 2)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hG_bd hprod_bd (norm_nonneg _) hCG2_pos.le
  have hallP_bd : ∀ a : Fin m,
      ‖∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z a)‖ ≤
        (CG2 * (max Cpw1 1) ^ (totCard A)) ^ N * (1 + |v a|) ^ (totCard A) := by
    intro a
    rw [norm_prod]
    calc (∏ j : Fin N, ‖H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z a)‖)
        ≤ ∏ j : Fin N, (CG2 * (max Cpw1 1 * (1 + |v a|)) ^ (A j).card) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hP_bd a j
      _ = (∏ _j : Fin N, CG2) *
            ((∏ j : Fin N, (max Cpw1 1) ^ (A j).card) * (∏ j : Fin N, (1 + |v a|) ^ (A j).card)) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = CG2 ^ N * ((max Cpw1 1) ^ totCard A * (1 + |v a|) ^ totCard A) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, totCard]
      _ ≤ (CG2 * (max Cpw1 1) ^ totCard A) ^ N * (1 + |v a|) ^ totCard A := by
          rw [mul_pow]
          have h1 : (max Cpw1 1) ^ totCard A ≤ ((max Cpw1 1) ^ totCard A) ^ N := by
            by_cases hN0 : N = 0
            · subst hN0
              have ht0 : totCard A = 0 := by simp [totCard]
              simp [ht0]
            · exact le_self_pow₀ (one_le_pow₀ (le_max_right _ _)) hN0
          have hCG2N : 0 ≤ CG2 ^ N := pow_nonneg hCG2_pos.le N
          have h1v : 0 ≤ (1 + |v a|) ^ totCard A := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 hCG2N]
  have hG1_bd : ∀ a : Fin m, ‖Complex.Gamma (1 / 2 - z a)‖ ≤ CG1 / (1 + |v a|) ^ K := by
    intro a
    have hre_a : (1 / 2 - z a).re = 1 / 2 - σ a := by simp [z]
    have him_a : |(1 / 2 - z a).im| = |v a| := by simp [z]
    have h1 := hCG1 (1 / 2 - z a) (by linarith [(hσ_rng a).2]) (by linarith [(hσ_rng a).1]) fun r _ => by
      have hre_r : (1 / 2 - z a + (r : ℂ)).re = 1 / 2 - σ a + (r : ℝ) := by simp [z]
      have hge : (3 / 8 : ℝ) ≤ (1 / 2 - z a + (r : ℂ)).re := by
        linarith [(hσ_rng a).2, Nat.cast_nonneg (α := ℝ) r]
      exact hge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    rwa [him_a] at h1
  have hpair_bd : ‖∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
        pairWeight (z a - z b)‖ ≤
      ∏ a : Fin m, ((4 : ℝ) ^ m * (1 + |v a|) ^ (2 * m)) := by
    rw [norm_prod]
    have h1 : ∀ a : Fin m, ‖∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b),
          pairWeight (z a - z b)‖ ≤
        ∏ b : Fin m, (4 * (1 + |v a|) * (1 + |v b|)) := by
      intro a
      rw [norm_prod]
      calc (∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b), ‖pairWeight (z a - z b)‖)
          ≤ ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b), (4 * (1 + |v a|) * (1 + |v b|)) := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => ?_
            have hdiff_ab : |(z a).re - (z b).re| ≤ 1 / 4 := by simpa [z] using hσ_diff a b
            simpa [z] using norm_pairWeight_diff_le hdiff_ab
        _ ≤ ∏ b : Fin m, (4 * (1 + |v a|) * (1 + |v b|)) := by
            rw [Finset.prod_filter]
            refine Finset.prod_le_prod (fun _ _ => by split_ifs <;> positivity) fun b _ => ?_
            split_ifs
            · exact le_rfl
            · nlinarith [abs_nonneg (v a), abs_nonneg (v b)]
    calc (∏ a : Fin m, ‖∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b), pairWeight (z a - z b)‖)
        ≤ ∏ a : Fin m, ∏ b : Fin m, (4 * (1 + |v a|) * (1 + |v b|)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => h1 a
      _ = (∏ a : Fin m, (4 : ℝ) ^ m) * (∏ a : Fin m, (1 + |v a|) ^ m) * (∏ b : Fin m, (1 + |v b|) ^ m) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [Finset.prod_pow]
      _ = ∏ a : Fin m, ((4 : ℝ) ^ m * (1 + |v a|) ^ (2 * m)) := by
          simp_rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [two_mul, pow_add]; ring
  -- Combine one-body and pairwise bounds
  unfold contIntegrand
  rw [norm_mul, norm_prod]
  have hone_bd : (∏ a : Fin m, ‖(x : ℂ) ^ z a * Complex.Gamma (1 / 2 - z a) *
        ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z a)‖) ≤
      ∏ a : Fin m, (x ^ (σ a) * (CG1 / (1 + |v a|) ^ K) *
        ((CG2 * (max Cpw1 1) ^ totCard A) ^ N * (1 + |v a|) ^ totCard A)) := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre_za : (z a).re = σ a := by simp [z]
    rw [hre_za]
    have hmul1 : x ^ (σ a) * ‖Complex.Gamma (1 / 2 - z a)‖ ≤ x ^ (σ a) * (CG1 / (1 + |v a|) ^ K) :=
      mul_le_mul_of_nonneg_left (hG1_bd a) (Real.rpow_nonneg hx.le _)
    exact mul_le_mul hmul1 (hallP_bd a) (norm_nonneg _) (by positivity)
  calc (∏ a : Fin m, ‖(x : ℂ) ^ z a * Complex.Gamma (1 / 2 - z a) *
          ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z a)‖) *
        ‖∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b : Fin m => a < b), pairWeight (z a - z b)‖
      ≤ (∏ a : Fin m, (x ^ (σ a) * (CG1 / (1 + |v a|) ^ K) *
          ((CG2 * (max Cpw1 1) ^ totCard A) ^ N * (1 + |v a|) ^ totCard A))) *
        (∏ a : Fin m, ((4 : ℝ) ^ m * (1 + |v a|) ^ (2 * m))) :=
        mul_le_mul hone_bd hpair_bd (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ a : Fin m, (C1 * x ^ (σ a) * ((1 + |v a|) ^ (totCard A + 2 * m) / (1 + |v a|) ^ K)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        dsimp only [C1]
        rw [pow_add]; ring
    _ ≤ ∏ a : Fin m, (C1 * x ^ (σ a) * (1 + (v a) ^ 2)⁻¹) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun a _ => ?_
        have hpos1 : 0 < 1 + |v a| := by positivity
        have hpow_cancel : (1 + |v a|) ^ (totCard A + 2 * m) / (1 + |v a|) ^ K =
            ((1 + |v a|) ^ 2)⁻¹ := by
          have hK : K = (totCard A + 2 * m) + 2 := rfl
          rw [hK, pow_add, pow_add]
          field_simp [hpos1.ne']
          rw [← pow_add]
        have hsq_le : 1 + (v a) ^ 2 ≤ (1 + |v a|) ^ 2 := by
          have : (v a) ^ 2 = |v a| ^ 2 := (sq_abs (v a)).symm
          nlinarith [abs_nonneg (v a)]
        have hinv : ((1 + |v a|) ^ 2)⁻¹ ≤ (1 + (v a) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hsq_le
        rw [hpow_cancel]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = C1 ^ m * (∏ a : Fin m, x ^ (σ a)) * (∏ a : Fin m, (1 + (v a) ^ 2)⁻¹) := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma contIntegrand_continuous_on_safe {N : ℕ} (ν : Fin N → ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ ≤ 1 / 32) (A : Fin N → Finset ℕ) (m : ℕ)
    (σ : Fin m → ℝ)
    (hσ_hi : ∀ a, σ a ≤ 1 / 8)
    (hσ_dist : ∀ a, ∀ r : ℤ, (1 / 8 : ℝ) ≤ |σ a - (r : ℝ) / 2|)
    (hσ_diff : ∀ a b, |σ a - σ b| ≤ 1 / 4) :
    Continuous (fun v : Fin m → ℝ => contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)) := by
  have hz_cont : ∀ a : Fin m, Continuous (fun v : Fin m → ℝ => (σ a : ℂ) + (v a : ℂ) * I) := fun a =>
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_apply a)).mul continuous_const)
  unfold contIntegrand
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun a _ => ?_
    refine (Continuous.mul ?_ ?_).mul ?_
    · have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      exact Continuous.const_cpow (hz_cont a) (Or.inl hx0)
    · rw [continuous_iff_continuousAt]
      intro v
      have hG : ContinuousAt Complex.Gamma (1 / 2 - ((σ a : ℂ) + (v a : ℂ) * I)) := by
        refine Complex.continuousAt_Gamma _ fun r hr => ?_
        have hre := congrArg Complex.re hr
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re, Complex.natCast_re] at hre
        linarith [hσ_hi a, Nat.cast_nonneg (α := ℝ) r]
      exact hG.comp (f := fun v : Fin m → ℝ => 1 / 2 - ((σ a : ℂ) + (v a : ℂ) * I))
        (continuous_const.sub (hz_cont a)).continuousAt
    · refine continuous_finsetProd _ fun j _ => ?_
      have hδ_re : |(δ j).re| ≤ 1 / 32 := (Complex.abs_re_le_norm (δ j)).trans (hδ j)
      refine Continuous.mul ?_ ?_
      · rw [continuous_iff_continuousAt]
        intro v
        let w : ℂ := (ν j : ℂ) / 2 + δ j + ((σ a : ℂ) + (v a : ℂ) * I)
        have hG : ContinuousAt Complex.Gamma w := by
          refine Complex.continuousAt_Gamma _ fun r hr => ?_
          have hre := congrArg Complex.re hr
          have hdist := hσ_dist a (-(ν j : ℤ) - 2 * (r : ℤ))
          have hre_w : w.re = (ν j : ℝ) / 2 + (δ j).re + σ a := by simp [w]
          rw [hre_w] at hre
          simp only [Complex.neg_re, Complex.natCast_re] at hre
          have hval : σ a - ((-(ν j : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 = -(δ j).re := by
            push_cast; linarith
          rw [hval, abs_neg] at hdist
          linarith
        exact hG.comp (f := fun v : Fin m → ℝ => (ν j : ℂ) / 2 + δ j + ((σ a : ℂ) + (v a : ℂ) * I))
          (continuous_const.add (hz_cont a)).continuousAt
      · refine continuous_finsetProd _ fun l _ => ?_
        rw [continuous_iff_continuousAt]
        intro v
        let ζ : ℂ := (ν j : ℂ) / 2 + δ j + ((σ a : ℂ) + (v a : ℂ) * I) + (l : ℂ) / 2
        have hdist_l : ∀ r : ℤ, (3 / 32 : ℝ) ≤ |ζ.re - ((r : ℝ) + 1 / 2)| := fun r => by
          have hd := hσ_dist a (2 * r + 1 - (ν j : ℤ) - (l : ℤ))
          have hre_ζ : ζ.re - ((r : ℝ) + 1 / 2) =
              (σ a - ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ) / 2) + (δ j).re := by
            simp only [ζ, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
              sub_zero, add_zero]
            push_cast; ring
          rw [hre_ζ]
          have htri := abs_add_le
            ((σ a - ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ) / 2) + (δ j).re) (-(δ j).re)
          simp only [add_neg_cancel_right, abs_neg] at htri
          linarith
        have hdiff := differentiableAt_pairWeight_of_dist (by norm_num : (0 : ℝ) < 3 / 32)
          (by norm_num) hdist_l
        exact hdiff.continuousAt.comp
          (f := fun v : Fin m → ℝ => (ν j : ℂ) / 2 + δ j + ((σ a : ℂ) + (v a : ℂ) * I) + (l : ℂ) / 2)
          ((continuous_const.add (hz_cont a)).add continuous_const).continuousAt
  · refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
    rw [continuous_iff_continuousAt]
    intro v
    let ζ : ℂ := ((σ a : ℂ) + (v a : ℂ) * I) - ((σ b : ℂ) + (v b : ℂ) * I)
    have hdist_ab : ∀ r : ℤ, (1 / 4 : ℝ) ≤ |ζ.re - ((r : ℝ) + 1 / 2)| := fun r => by
      have hre : ζ.re = σ a - σ b := by simp [ζ]
      rw [hre]
      have hle := hσ_diff a b
      rcases le_or_gt (0 : ℤ) r with hr | hr
      · have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        rw [abs_sub_comm, abs_of_nonneg (by linarith [(abs_le.mp hle).2])]
        linarith [(abs_le.mp hle).2]
      · have hr' : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hr
        rw [abs_of_nonneg (by linarith [(abs_le.mp hle).1])]
        linarith [(abs_le.mp hle).1]
    have hdiff := differentiableAt_pairWeight_of_dist (by norm_num : (0 : ℝ) < 1 / 4) le_rfl hdist_ab
    exact hdiff.continuousAt.comp
      (f := fun v : Fin m → ℝ => ((σ a : ℂ) + (v a : ℂ) * I) - ((σ b : ℂ) + (v b : ℂ) * I))
      ((hz_cont a).sub (hz_cont b)).continuousAt

lemma contIntegrand_integrable {N : ℕ} (ν : Fin N → ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ ≤ 1 / 32) (A : Fin N → Finset ℕ) (m : ℕ)
    (σ : Fin m → ℝ)
    (hσ_hi : ∀ a, σ a ≤ 1 / 8)
    (hσ_dist : ∀ a, ∀ r : ℤ, (1 / 8 : ℝ) ≤ |σ a - (r : ℝ) / 2|)
    (hσ_diff : ∀ a b, |σ a - σ b| ≤ 1 / 4) :
    Integrable (fun v : Fin m → ℝ => contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)) volume := by
  let Mσ : ℝ := (∑ a : Fin m, |σ a|) + 1
  obtain ⟨C, _, hbd⟩ := contIntegrand_norm_bound ν A m Mσ (by
    have : 0 ≤ ∑ a : Fin m, |σ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith)
  have hσ_rng : ∀ a, -Mσ ≤ σ a ∧ σ a ≤ 1 / 8 := fun a => by
    have hle : |σ a| ≤ ∑ b : Fin m, |σ b| :=
      Finset.single_le_sum (f := fun b : Fin m => |σ b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    exact ⟨by linarith [(abs_le.mp hle).1], hσ_hi a⟩
  have hdom : Integrable (fun v : Fin m → ℝ =>
      (C * ∏ a : Fin m, x ^ (σ a)) * ∏ a : Fin m, (1 + (v a) ^ 2)⁻¹) volume := by
    refine Integrable.const_mul ?_ _
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ => integrable_inv_one_add_sq
  refine hdom.mono' (contIntegrand_continuous_on_safe ν hx δ hδ A m σ hσ_hi hσ_dist hσ_diff).aestronglyMeasurable
    (ae_of_all _ fun v => hbd hx δ hδ σ hσ_rng hσ_dist hσ_diff v)

lemma mixedInt_norm_bound {N : ℕ} (ν : Fin N → ℕ) (A : Fin N → Finset ℕ) (m : ℕ)
    (Mσ : ℝ) (hMσ : 1 ≤ Mσ) :
    ∃ C > 0, ∀ {x : ℝ}, 0 < x → ∀ (δ : Fin N → ℂ), (∀ j, ‖δ j‖ ≤ 1 / 32) →
      ∀ (σ : Fin m → ℝ),
        (∀ a, -Mσ ≤ σ a ∧ σ a ≤ 1 / 8) →
        (∀ a, ∀ r : ℤ, (1 / 8 : ℝ) ≤ |σ a - (r : ℝ) / 2|) →
        (∀ a b, |σ a - σ b| ≤ 1 / 4) →
        ‖mixedInt ν x δ A m σ‖ ≤ C * ∏ a : Fin m, x ^ (σ a) := by
  obtain ⟨C, hC, hbd⟩ := contIntegrand_norm_bound ν A m Mσ hMσ
  refine ⟨C * (2⁻¹ : ℝ) ^ m, by positivity, fun {x} hx δ hδ σ hσ_rng hσ_dist hσ_diff => ?_⟩
  unfold mixedInt
  rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hdom_int : Integrable (fun v : Fin m → ℝ =>
      (C * ∏ a : Fin m, x ^ (σ a)) * ∏ a : Fin m, (1 + (v a) ^ 2)⁻¹) volume := by
    refine Integrable.const_mul ?_ _
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ => integrable_inv_one_add_sq
  have hint_le : ‖∫ v : Fin m → ℝ, contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)‖ ≤
      C * (∏ a : Fin m, x ^ (σ a)) * Real.pi ^ m := by
    calc ‖∫ v : Fin m → ℝ, contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)‖
        ≤ ∫ v : Fin m → ℝ, ‖contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : Fin m → ℝ, (C * ∏ a : Fin m, x ^ (σ a)) * ∏ a : Fin m, (1 + (v a) ^ 2)⁻¹ :=
          integral_mono (contIntegrand_integrable ν hx δ hδ A m σ (fun a => (hσ_rng a).2) hσ_dist hσ_diff).norm
            hdom_int (fun v => hbd hx δ hδ σ hσ_rng hσ_dist hσ_diff v)
      _ = (C * ∏ a : Fin m, x ^ (σ a)) * ∫ v : Fin m → ℝ, ∏ a : Fin m, (1 + (v a) ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ = C * (∏ a : Fin m, x ^ (σ a)) * Real.pi ^ m := by
          rw [MeasureTheory.volume_pi,
            MeasureTheory.integral_fintype_prod_eq_pow (fun t : ℝ => (1 + t ^ 2)⁻¹),
            integral_univ_inv_one_add_sq, Fintype.card_fin]
  calc ((2 * Real.pi)⁻¹) ^ m *
        ‖∫ v : Fin m → ℝ, contIntegrand ν x δ A m (fun a => (σ a : ℂ) + (v a : ℂ) * I)‖
      ≤ ((2 * Real.pi)⁻¹) ^ m * (C * (∏ a : Fin m, x ^ (σ a)) * Real.pi ^ m) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C * (2⁻¹ : ℝ) ^ m * ∏ a : Fin m, x ^ (σ a) := by
        calc ((2 * Real.pi)⁻¹) ^ m * (C * (∏ a : Fin m, x ^ (σ a)) * Real.pi ^ m)
            = C * (2⁻¹ : ℝ) ^ m * (∏ a : Fin m, x ^ (σ a)) * ((Real.pi ^ m)⁻¹ * Real.pi ^ m) := by
              rw [mul_inv, mul_pow, inv_pow]; ring
          _ = C * (2⁻¹ : ℝ) ^ m * ∏ a : Fin m, x ^ (σ a) := by
              rw [inv_mul_cancel₀ (pow_ne_zero m Real.pi_ne_zero), mul_one]

/-! ### Part 4: 1-variable vertical shifts (pole-crossing & pole-free) -/

/-- Helper: 1D vertical tail bound for `oneVarFactor` on ANY strip `[σ₂, σ₁]` with width `≤ 1/4`. -/
private lemma oneVarFactor_tail_bound {N : ℕ} (ν : Fin N → ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ ≤ 1 / 32) (A : Fin N → Finset ℕ) (m : ℕ)
    {σ₂ σ₁ : ℝ} (hσ : σ₂ < σ₁) (hσ_hi : σ₁ ≤ 1 / 8) (hwidth : σ₁ - σ₂ ≤ 1 / 4)
    (z_rest : Fin m → ℂ) (hrest_re : ∀ a, σ₂ ≤ (z_rest a).re ∧ (z_rest a).re ≤ σ₁) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 0 ≤ Y ∧ ∀ z₀ : ℂ, σ₂ ≤ z₀.re → z₀.re ≤ σ₁ → Y ≤ |z₀.im| →
      ‖(x : ℂ) ^ z₀ * Complex.Gamma (1 / 2 - z₀) *
        (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)) *
        (∏ a : Fin m, pairWeight (z₀ - z_rest a))‖ ≤ C / (1 + |z₀.im|) ^ 2 := by
  classical
  let K : ℕ := totCard A + m + 2
  obtain ⟨CG1, hCG1_pos, hCG1⟩ := Gamma_vertical_decay (3 / 8) (1 / 2 - σ₂ + 1) K (3 / 8) (by norm_num)
  let Mν : ℝ := (∑ j : Fin N, (ν j : ℝ)) + 1
  let MA : ℝ := (∑ j : Fin N, ∑ l ∈ A j, (l : ℝ)) + 1
  obtain ⟨CG2, hCG2_pos, hCG2⟩ := Gamma_vertical_decay_large_im (σ₂ - 1) (Mν / 2 + 1) 0
  let Bpw : ℝ := Mν / 2 + |σ₂| + MA / 2 + 2
  let Cpw : ℝ := 2 * (Bpw + 1) * 2
  let Mx : ℝ := max (x ^ σ₁) (x ^ σ₂)
  let Mrest : ℝ := ∏ a : Fin m, (4 * (1 + |(z_rest a).im|))
  let Ctot : ℝ := Mx * CG1 * (CG2 * (max Cpw 1) ^ totCard A) ^ N * Mrest
  refine ⟨Ctot, 2, by positivity, by norm_num, fun z₀ hz2 hz1 him => ?_⟩
  have hx_bd : ‖(x : ℂ) ^ z₀‖ ≤ Mx := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    rcases le_or_gt 1 x with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 hz1).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hz2).trans (le_max_right _ _)
  have hG1_bd : ‖Complex.Gamma (1 / 2 - z₀)‖ ≤ CG1 / (1 + |z₀.im|) ^ K := by
    have h1 := hCG1 (1 / 2 - z₀) (by simp; linarith) (by simp; linarith) fun r _ => by
      have hre : (1 / 2 - z₀ + (r : ℂ)).re = 1 / 2 - z₀.re + (r : ℝ) := by simp
      have hge : (3 / 8 : ℝ) ≤ (1 / 2 - z₀ + (r : ℂ)).re := by
        linarith [Nat.cast_nonneg (α := ℝ) r]
      exact hge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    simpa using h1
  have hP_bd : ‖∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)‖ ≤
      (CG2 * (max Cpw 1) ^ totCard A) ^ N * (1 + |z₀.im|) ^ totCard A := by
    rw [norm_prod]
    have hper : ∀ j : Fin N, ‖H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)‖ ≤
        CG2 * (max Cpw 1 * (1 + |z₀.im|)) ^ (A j).card := by
      intro j
      let w := (ν j : ℂ) / 2 + δ j + z₀
      have hδ_re : |(δ j).re| ≤ 1 / 32 := (Complex.abs_re_le_norm _).trans (hδ j)
      have hδ_im : |(δ j).im| ≤ 1 / 32 := (Complex.abs_im_le_norm _).trans (hδ j)
      have hν_le : (ν j : ℝ) ≤ Mν := by
        have : (ν j : ℝ) ≤ ∑ i : Fin N, (ν i : ℝ) :=
          Finset.single_le_sum (f := fun i : Fin N => (ν i : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ j)
        linarith
      have hw_re : w.re = (ν j : ℝ) / 2 + (δ j).re + z₀.re := by simp [w]
      have hw_im : w.im = (δ j).im + z₀.im := by simp [w]
      have hw_im_ge : 1 ≤ |w.im| := by
        rw [hw_im]
        have htri := abs_add_le (z₀.im + (δ j).im) (-(δ j).im)
        simp only [add_neg_cancel_right, abs_neg] at htri
        rw [add_comm (δ j).im z₀.im]
        linarith
      have hG : ‖Complex.Gamma w‖ ≤ CG2 := by
        simpa using hCG2 w (by linarith [(abs_le.mp hδ_re).1, Nat.cast_nonneg (α := ℝ) (ν j)])
          (by linarith [(abs_le.mp hδ_re).2]) hw_im_ge
      have hpw : ‖∏ l ∈ A j, pairWeight (w + (l : ℂ) / 2)‖ ≤ (max Cpw 1 * (1 + |z₀.im|)) ^ (A j).card := by
        rw [norm_prod]
        calc (∏ l ∈ A j, ‖pairWeight (w + (l : ℂ) / 2)‖)
            ≤ ∏ _l ∈ A j, (max Cpw 1 * (1 + |z₀.im|)) := by
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l hl => ?_
              have hl_le : (l : ℝ) ≤ MA := by
                have h1 : (l : ℝ) ≤ ∑ l' ∈ A j, (l' : ℝ) :=
                  Finset.single_le_sum (f := fun l' : ℕ => (l' : ℝ)) (fun _ _ => by positivity) hl
                have h2 : (∑ l' ∈ A j, (l' : ℝ)) ≤ ∑ i : Fin N, ∑ l' ∈ A i, (l' : ℝ) :=
                  Finset.single_le_sum (f := fun i : Fin N => ∑ l' ∈ A i, (l' : ℝ))
                    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j)
                linarith
              have hre_bd : |(w + (l : ℂ) / 2).re| ≤ Bpw := by
                have hre' : (w + (l : ℂ) / 2).re = (ν j : ℝ) / 2 + (l : ℝ) / 2 + (δ j).re + z₀.re := by
                  simp [hw_re]; ring
                dsimp only [Bpw]
                rw [hre', abs_le]
                constructor
                · linarith [(abs_le.mp hδ_re).1, neg_abs_le σ₂, Nat.cast_nonneg (α := ℝ) (ν j),
                    Nat.cast_nonneg (α := ℝ) l]
                · linarith [(abs_le.mp hδ_re).2, abs_nonneg σ₂]
              have him_l : (w + (l : ℂ) / 2).im = w.im := by simp
              have h1 := norm_pairWeight_le_of_im (by positivity : 0 ≤ Bpw) hre_bd (by rwa [him_l])
              have him_le : 1 + |w.im| ≤ 2 * (1 + |z₀.im|) := by
                rw [hw_im]
                have htri := abs_add_le (δ j).im z₀.im
                linarith [abs_nonneg z₀.im]
              calc ‖pairWeight (w + (l : ℂ) / 2)‖
                  ≤ 2 * (Bpw + 1) * (1 + |(w + (l : ℂ) / 2).im|) := h1
                _ ≤ 2 * (Bpw + 1) * (2 * (1 + |z₀.im|)) := by rw [him_l]; gcongr
                _ = Cpw * (1 + |z₀.im|) := by dsimp [Cpw]; ring
                _ ≤ max Cpw 1 * (1 + |z₀.im|) := by gcongr; exact le_max_left _ _
          _ = (max Cpw 1 * (1 + |z₀.im|)) ^ (A j).card := Finset.prod_const _
      change ‖Complex.Gamma w * ∏ l ∈ A j, pairWeight (w + (l : ℂ) / 2)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul hG hpw (norm_nonneg _) hCG2_pos.le
    calc (∏ j : Fin N, ‖H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)‖)
        ≤ ∏ j : Fin N, (CG2 * (max Cpw 1 * (1 + |z₀.im|)) ^ (A j).card) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hper j
      _ = CG2 ^ N * ((max Cpw 1) ^ totCard A * (1 + |z₀.im|) ^ totCard A) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finset.prod_pow_eq_pow_sum, totCard]
      _ ≤ (CG2 * (max Cpw 1) ^ totCard A) ^ N * (1 + |z₀.im|) ^ totCard A := by
          rw [mul_pow]
          have h1 : (max Cpw 1) ^ totCard A ≤ ((max Cpw 1) ^ totCard A) ^ N := by
            by_cases hN0 : N = 0
            · subst hN0
              have ht0 : totCard A = 0 := by simp [totCard]
              rw [ht0]; simp
            · exact le_self_pow₀ (one_le_pow₀ (le_max_right _ _)) hN0
          have hCG2N : 0 ≤ CG2 ^ N := pow_nonneg hCG2_pos.le N
          have h1v : 0 ≤ (1 + |z₀.im|) ^ totCard A := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 hCG2N]
  have hrest_bd : ‖∏ a : Fin m, pairWeight (z₀ - z_rest a)‖ ≤ Mrest * (1 + |z₀.im|) ^ m := by
    rw [norm_prod]
    calc (∏ a : Fin m, ‖pairWeight (z₀ - z_rest a)‖)
        ≤ ∏ a : Fin m, (4 * (1 + |(z_rest a).im|) * (1 + |z₀.im|)) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => ?_
          have hre_d : |z₀.re - (z_rest a).re| ≤ 1 / 4 := by
            rw [abs_le]; constructor <;> linarith [(hrest_re a).1, (hrest_re a).2]
          have h1 := norm_pairWeight_diff_le hre_d
          linarith
      _ = Mrest * (1 + |z₀.im|) ^ m := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [norm_mul, norm_mul, norm_mul]
  have hpos1 : 0 < 1 + |z₀.im| := by positivity
  calc ‖(x : ℂ) ^ z₀‖ * ‖Complex.Gamma (1 / 2 - z₀)‖ *
        ‖∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)‖ *
        ‖∏ a : Fin m, pairWeight (z₀ - z_rest a)‖
      ≤ Mx * (CG1 / (1 + |z₀.im|) ^ K) *
        ((CG2 * (max Cpw 1) ^ totCard A) ^ N * (1 + |z₀.im|) ^ totCard A) *
        (Mrest * (1 + |z₀.im|) ^ m) := by
          gcongr
    _ = Ctot * ((1 + |z₀.im|) ^ (totCard A + m) / (1 + |z₀.im|) ^ K) := by
          dsimp only [Ctot]; rw [pow_add]; ring
    _ = Ctot / (1 + |z₀.im|) ^ 2 := by
          have hK : K = (totCard A + m) + 2 := rfl
          rw [hK, pow_add, pow_add]
          field_simp [hpos1.ne']
          rw [mul_assoc, ← pow_add]

/-- Helper: `P_ladder (A j) ((ν j)/2 + δ j + z)` is differentiable at `z` whenever
`z` lies in `[-k/2 - 1/8, -k/2 + 1/8]` and `z ≠ -k/2 - δ j`. -/
private lemma differentiableAt_P_ladder_on_pole_strip {N : ℕ} (ν : Fin N → ℕ)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ < 1 / 32) (A : Fin N → Finset ℕ) (k : ℕ)
    (j : Fin N) (z : ℂ)
    (hz2 : -(k : ℝ) / 2 - 1 / 8 ≤ z.re) (hz1 : z.re ≤ -(k : ℝ) / 2 + 1 / 8)
    (hne : z ≠ -(k : ℂ) / 2 - δ j) :
    DifferentiableAt ℂ (fun w => H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + w)) z := by
  have hδ_re : |(δ j).re| < 1 / 32 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (hδ j)
  unfold H2C_P_ladder OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder
  refine DifferentiableAt.mul ?_ ?_
  · have hG : DifferentiableAt ℂ Complex.Gamma ((ν j : ℂ) / 2 + δ j + z) := by
      refine Complex.differentiableAt_Gamma _ fun r hr => ?_
      have hre := congrArg Complex.re hr
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re] at hre
      have h2r : ν j + 2 * r = k := by
        have hlo : -((k : ℝ) + 1) < -((ν j : ℝ) + 2 * (r : ℝ)) := by
          linarith [(abs_lt.mp hδ_re).1, (abs_lt.mp hδ_re).2]
        have hhi : -((ν j : ℝ) + 2 * (r : ℝ)) < -((k : ℝ) - 1) := by
          linarith [(abs_lt.mp hδ_re).1, (abs_lt.mp hδ_re).2]
        have h1 : (ν j + 2 * r : ℝ) < (k + 1 : ℝ) := by linarith
        have h2 : (k : ℝ) < (ν j + 2 * r + 1 : ℝ) := by linarith
        have h1' : ν j + 2 * r < k + 1 := by exact_mod_cast h1
        have h2' : k < ν j + 2 * r + 1 := by exact_mod_cast h2
        omega
      have hz_eq : z = -(k : ℂ) / 2 - δ j := by
        have hcast : ((ν j : ℂ) + 2 * (r : ℂ)) = (k : ℂ) := by exact_mod_cast h2r
        linear_combination hr - hcast / 2
      exact hne hz_eq
    exact hG.comp (f := fun w : ℂ => (ν j : ℂ) / 2 + δ j + w) z (by fun_prop)
  · refine DifferentiableAt.fun_finsetProd fun l hl => ?_
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * ((ν j : ℂ) / 2 + δ j + z + (l : ℂ) / 2)) ≠ 0 := by
      intro h0
      rw [Complex.cos_eq_zero_iff] at h0
      rcases h0 with ⟨r, hr⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have harg : (ν j : ℂ) / 2 + δ j + z + (l : ℂ) / 2 = (r : ℂ) + 1 / 2 := by
        apply mul_left_cancel₀ hpi
        linear_combination hr
      have hre := congrArg Complex.re harg
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.intCast_re,
        Complex.one_re] at hre
      have heq_int : (2 * r + 1 : ℤ) - (ν j : ℤ) - (l : ℤ) = -(k : ℤ) := by
        have hlo : (-(k : ℝ) - 1) < (2 * (r : ℝ) + 1 - (ν j : ℝ) - (l : ℝ)) := by
          linarith [(abs_lt.mp hδ_re).1, (abs_lt.mp hδ_re).2]
        have hhi : (2 * (r : ℝ) + 1 - (ν j : ℝ) - (l : ℝ)) < (-(k : ℝ) + 1) := by
          linarith [(abs_lt.mp hδ_re).1, (abs_lt.mp hδ_re).2]
        have h1 : (-(k : ℤ) - 1 : ℤ) < 2 * r + 1 - (ν j : ℤ) - (l : ℤ) := by
          exact_mod_cast (by push_cast; linarith : ((-(k : ℤ) - 1 : ℤ) : ℝ) <
            ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ))
        have h2 : 2 * r + 1 - (ν j : ℤ) - (l : ℤ) < -(k : ℤ) + 1 := by
          exact_mod_cast (by push_cast; linarith : ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ) <
            ((-(k : ℤ) + 1 : ℤ) : ℝ))
        omega
      have hz_eq : z = -(k : ℂ) / 2 - δ j := by
        have hcast : ((2 * (r : ℂ) + 1) - (ν j : ℂ) - (l : ℂ)) = -(k : ℂ) := by
          exact_mod_cast heq_int
        linear_combination harg + hcast / 2
      exact hne hz_eq
    have htan : DifferentiableAt ℂ (fun w => Complex.tan ((Real.pi : ℂ) * ((ν j : ℂ) / 2 + δ j + w + (l : ℂ) / 2))) z := by
      have heq : (fun w => Complex.tan ((Real.pi : ℂ) * ((ν j : ℂ) / 2 + δ j + w + (l : ℂ) / 2))) =
          fun w => Complex.sin ((Real.pi : ℂ) * ((ν j : ℂ) / 2 + δ j + w + (l : ℂ) / 2)) /
            Complex.cos ((Real.pi : ℂ) * ((ν j : ℂ) / 2 + δ j + w + (l : ℂ) / 2)) := by
        funext w; exact Complex.tan_eq_sin_div_cos _
      rw [heq]
      exact (Complex.differentiable_sin.comp (by fun_prop)).differentiableAt.div
        (Complex.differentiable_cos.comp (by fun_prop)).differentiableAt hcos_ne
    change DifferentiableAt ℂ (fun w => -((ν j : ℂ) / 2 + δ j + w + (l : ℂ) / 2) *
      Complex.tan ((Real.pi : ℂ) * ((ν j : ℂ) / 2 + δ j + w + (l : ℂ) / 2))) z
    exact ((differentiableAt_const _ |>.add differentiableAt_id |>.add (differentiableAt_const _)).neg).mul htan

/-- 1-variable pole-crossing shift across energy level `k` (`-k/2 + 1/8 → -k/2 - 1/8`). -/
theorem shiftOneVar_pole {N : ℕ} (ν : Fin N → ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ < 1 / 32)
    (hδ_inj : ∀ i j : Fin N, i ≠ j → δ i ≠ δ j)
    (A : Fin N → Finset ℕ) (k : ℕ)
    (hA_pv : ∀ j, H2C_parityValid (A j))
    (hA_le : ∀ j, ∀ l ∈ A j, ν j + l ≤ k)
    (m : ℕ) (idx : Fin (m + 1)) (σ : Fin (m + 1) → ℝ)
    (hσ_idx : σ idx = -(k : ℝ) / 2 + 1 / 8)
    (hσ_rest : ∀ a : Fin m, σ (idx.succAbove a) = -(k : ℝ) / 2 + 1 / 8 ∨
      σ (idx.succAbove a) = -(k : ℝ) / 2 - 1 / 8) :
    pinWeight ν x δ A * mixedInt ν x δ A (m + 1) σ =
      (∑ j ∈ activeLadders ν A k,
        pinWeight ν x δ (addOne ν k A j) *
          mixedInt ν x δ (addOne ν k A j) m (σ ∘ idx.succAbove)) +
      pinWeight ν x δ A *
        mixedInt ν x δ A (m + 1) (Function.update σ idx (-(k : ℝ) / 2 - 1 / 8)) := by
  classical
  let σ₁ : ℝ := -(k : ℝ) / 2 + 1 / 8
  let σ₂ : ℝ := -(k : ℝ) / 2 - 1 / 8
  have hσ_lt : σ₂ < σ₁ := by dsimp [σ₁, σ₂]; linarith
  have hδ_le : ∀ j, ‖δ j‖ ≤ 1 / 32 := fun j => (hδ j).le
  -- Safe line conditions for `σ`, `σ ∘ idx.succAbove`, and `update σ idx σ₂`.
  have hsafe_val : ∀ s : ℝ, (s = σ₁ ∨ s = σ₂) →
      s ≤ 1 / 8 ∧ (∀ r : ℤ, (1 / 8 : ℝ) ≤ |s - (r : ℝ) / 2|) := by
    intro s hs
    refine ⟨?_, fun r => ?_⟩
    · rcases hs with rfl | rfl <;> dsimp [σ₁, σ₂] <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    · rcases hs with rfl | rfl
      · dsimp [σ₁]
        have hEq : -(k : ℝ) / 2 + 1 / 8 - (r : ℝ) / 2 = (((-(k : ℤ) - r : ℤ) : ℝ) / 2) + 1 / 8 := by
          push_cast; ring
        rw [hEq]
        rcases le_or_gt (0 : ℤ) (-(k : ℤ) - r) with hm | hm
        · have hm' : (0 : ℝ) ≤ ((-(k : ℤ) - r : ℤ) : ℝ) := by exact_mod_cast hm
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hm' : ((-(k : ℤ) - r : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
          rw [abs_of_nonpos (by linarith)]; linarith
      · dsimp [σ₂]
        have hEq : -(k : ℝ) / 2 - 1 / 8 - (r : ℝ) / 2 = (((-(k : ℤ) - r : ℤ) : ℝ) / 2) - 1 / 8 := by
          push_cast; ring
        rw [hEq]
        rcases le_or_gt (1 : ℤ) (-(k : ℤ) - r) with hm | hm
        · have hm' : (1 : ℝ) ≤ ((-(k : ℤ) - r : ℤ) : ℝ) := by exact_mod_cast hm
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hm' : ((-(k : ℤ) - r : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hm
          rw [abs_of_nonpos (by linarith)]; linarith
  have hσ_mem : ∀ b : Fin (m + 1), σ b = σ₁ ∨ σ b = σ₂ := fun b => by
    by_cases hb : b = idx
    · subst hb; exact Or.inl hσ_idx
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb
      exact hσ_rest a
  have hσ_upd_mem : ∀ b : Fin (m + 1), Function.update σ idx σ₂ b = σ₁ ∨ Function.update σ idx σ₂ b = σ₂ := fun b => by
    by_cases hb : b = idx
    · subst hb; simp
    · simp only [Function.update_of_ne hb]; exact hσ_mem b
  have hdiff_ab : ∀ (τ : Fin (m + 1) → ℝ), (∀ b, τ b = σ₁ ∨ τ b = σ₂) → ∀ a b, |τ a - τ b| ≤ 1 / 4 := by
    intro τ hτ a b
    rcases hτ a with h1 | h1 <;> rcases hτ b with h2 | h2 <;>
      simp only [h1, h2, σ₁, σ₂] <;> ring_nf <;> norm_num
  have hint_σ : Integrable (fun v : Fin (m + 1) → ℝ =>
      contIntegrand ν x δ A (m + 1) (fun a => (σ a : ℂ) + (v a : ℂ) * I)) volume :=
    contIntegrand_integrable ν hx δ hδ_le A (m + 1) σ
      (fun b => (hsafe_val _ (hσ_mem b)).1)
      (fun b => (hsafe_val _ (hσ_mem b)).2)
      (hdiff_ab σ hσ_mem)
  have hint_upd : Integrable (fun v : Fin (m + 1) → ℝ =>
      contIntegrand ν x δ A (m + 1) (fun a => (Function.update σ idx σ₂ a : ℂ) + (v a : ℂ) * I)) volume :=
    contIntegrand_integrable ν hx δ hδ_le A (m + 1) (Function.update σ idx σ₂)
      (fun b => (hsafe_val _ (hσ_upd_mem b)).1)
      (fun b => (hsafe_val _ (hσ_upd_mem b)).2)
      (hdiff_ab _ hσ_upd_mem)
  -- Fubini rewrite of `mixedInt A (m + 1) σ` and `mixedInt A (m + 1) (update σ idx σ₂)`.
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) idx
  have hfub (τ : Fin (m + 1) → ℝ) (hτ_idx : τ idx = σ₁ ∨ τ idx = σ₂)
      (hτ_rest : ∀ a, τ (idx.succAbove a) = σ (idx.succAbove a))
      (hint : Integrable (fun v : Fin (m + 1) → ℝ =>
        contIntegrand ν x δ A (m + 1) (fun a => (τ a : ℂ) + (v a : ℂ) * I)) volume) :
      mixedInt ν x δ A (m + 1) τ =
        ((2 * (Real.pi : ℂ))⁻¹ ^ m) * ∫ v_rest : Fin m → ℝ,
          contIntegrand ν x δ A m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I) *
          ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ,
            ((x : ℂ) ^ ((τ idx : ℂ) + (y : ℂ) * I) *
              Complex.Gamma (1 / 2 - ((τ idx : ℂ) + (y : ℂ) * I)) *
              (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + ((τ idx : ℂ) + (y : ℂ) * I))) *
              (∏ a : Fin m, pairWeight (((τ idx : ℂ) + (y : ℂ) * I) -
                ((σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I))))) := by
    unfold mixedInt
    rw [← hmp.symm.integral_comp']
    have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        contIntegrand ν x δ A (m + 1)
          (fun a => (τ a : ℂ) + (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm p a : ℝ) : ℂ) * I))
        (volume.prod volume) := by
      have hvol : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume := rfl
      rw [← hvol]
      exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm.measurableEmbedding).mpr hint
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_p]
    have hinner : ∀ v_rest : Fin m → ℝ,
        (∫ y : ℝ, contIntegrand ν x δ A (m + 1)
          (fun a => (τ a : ℂ) + (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm (y, v_rest) a : ℝ) : ℂ) * I)) =
        contIntegrand ν x δ A m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I) *
        (∫ y : ℝ, (x : ℂ) ^ ((τ idx : ℂ) + (y : ℂ) * I) *
          Complex.Gamma (1 / 2 - ((τ idx : ℂ) + (y : ℂ) * I)) *
          (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + ((τ idx : ℂ) + (y : ℂ) * I))) *
          (∏ a : Fin m, pairWeight (((τ idx : ℂ) + (y : ℂ) * I) -
            ((σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I)))) := by
      intro v_rest
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hvec : (fun a : Fin (m + 1) =>
          (τ a : ℂ) + (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm (y, v_rest) a : ℝ) : ℂ) * I) =
          idx.insertNth ((τ idx : ℂ) + (y : ℂ) * I)
            (fun a : Fin m => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I) := by
        funext a
        by_cases ha : a = idx
        · subst ha; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, hτ_rest b]
      rw [hvec, contIntegrand_insertNth]
    simp_rw [hinner]
    have hpull : ∀ (g : (Fin m → ℝ) → ℂ) (h : (Fin m → ℝ) → ℂ),
        (∫ v_rest : Fin m → ℝ, g v_rest * ((2 * (Real.pi : ℂ))⁻¹ * h v_rest)) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ v_rest : Fin m → ℝ, g v_rest * h v_rest := fun g h => by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v_rest => by ring)
    rw [hpull, pow_succ]
    ring
  -- Pointwise 1D residue identity for EVERY `v_rest : Fin m → ℝ` via `vertical_shift_residue`.
  have h1D : ∀ v_rest : Fin m → ℝ,
      let z_rest : Fin m → ℂ := fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I
      let f : ℂ → ℂ := fun z₀ =>
        (x : ℂ) ^ z₀ * Complex.Gamma (1 / 2 - z₀) *
          (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)) *
          (∏ a : Fin m, pairWeight (z₀ - z_rest a))
      (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * I)) =
        (∑ j ∈ activeLadders ν A k,
          ((x : ℂ) ^ (pinVal ν δ j (k - ν j)) * Complex.Gamma (1 / 2 - pinVal ν δ j (k - ν j)) *
            H2C_ladderRes (A j) (k - ν j) *
            (∏ i ∈ Finset.univ.erase j, H2C_P_ladder (A i) ((ν i : ℂ) / 2 + δ i + pinVal ν δ j (k - ν j)))) *
          (∏ a : Fin m, pairWeight (pinVal ν δ j (k - ν j) - z_rest a))) +
        (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * I)) := by
    intro v_rest
    dsimp only
    let z_rest : Fin m → ℂ := fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I
    let f : ℂ → ℂ := fun z₀ =>
      (x : ℂ) ^ z₀ * Complex.Gamma (1 / 2 - z₀) *
        (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)) *
        (∏ a : Fin m, pairWeight (z₀ - z_rest a))
    let shell_k : Finset (Fin N) := Finset.univ.filter fun j => ν j ≤ k
    let p_of (j : Fin N) : ℂ := -(k : ℂ) / 2 - δ j
    have hp_inj : Function.Injective p_of := fun j₁ j₂ heq => by
      by_contra hne
      exact hδ_inj j₁ j₂ hne (by linear_combination -heq)
    have hp_eq_pin : ∀ j ∈ shell_k, p_of j = pinVal ν δ j (k - ν j) := fun j hj => by
      have hν : ν j ≤ k := (Finset.mem_filter.mp hj).2
      unfold p_of pinVal
      have hcast : ((ν j : ℂ) + ((k - ν j : ℕ) : ℂ)) = (k : ℂ) := by exact_mod_cast Nat.add_sub_of_le hν
      rw [hcast]
    let P : Finset ℂ := shell_k.image p_of
    let resJ (j : Fin N) : ℂ :=
      ((x : ℂ) ^ (p_of j) * Complex.Gamma (1 / 2 - p_of j) *
        H2C_ladderRes (A j) (k - ν j) *
        (∏ i ∈ Finset.univ.erase j, H2C_P_ladder (A i) ((ν i : ℂ) / 2 + δ i + p_of j))) *
      (∏ a : Fin m, pairWeight (p_of j - z_rest a))
    let res (p : ℂ) : ℂ :=
      if hp : p ∈ P then resJ (Finset.mem_image.mp hp).choose else 0
    have hres_eq : ∀ j ∈ shell_k, res (p_of j) = resJ j := fun j hj => by
      have hmem : p_of j ∈ P := Finset.mem_image_of_mem p_of hj
      dsimp only [res]
      rw [dif_pos hmem]
      have hch := (Finset.mem_image.mp hmem).choose_spec
      rw [hp_inj hch.2]
    have hP_re : ∀ p ∈ P, σ₂ < p.re ∧ p.re < σ₁ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      have hδ_re : |(δ j).re| < 1 / 32 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (hδ j)
      simp only [p_of, Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re, σ₁, σ₂]
      constructor <;> linarith [(abs_lt.mp hδ_re).1, (abs_lt.mp hδ_re).2]
    have hdiff_rest : ∀ (z₀ : ℂ), σ₂ ≤ z₀.re → z₀.re ≤ σ₁ →
        DifferentiableAt ℂ (fun w => (x : ℂ) ^ w * Complex.Gamma (1 / 2 - w) *
          ∏ a : Fin m, pairWeight (w - z_rest a)) z₀ := by
      intro z₀ hz2 hz1
      refine (DifferentiableAt.mul ?_ ?_).mul ?_
      · exact DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      · have hG : DifferentiableAt ℂ Complex.Gamma (1 / 2 - z₀) := by
          refine Complex.differentiableAt_Gamma _ fun r hr => ?_
          have hre := congrArg Complex.re hr
          simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
            Complex.natCast_re] at hre
          dsimp [σ₁] at hz1
          linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]
        exact hG.comp (f := fun w : ℂ => 1 / 2 - w) z₀ (by fun_prop)
      · refine DifferentiableAt.fun_finsetProd fun a _ => ?_
        have hdist_a : ∀ r : ℤ, (1 / 4 : ℝ) ≤ |(z₀ - z_rest a).re - ((r : ℝ) + 1 / 2)| := fun r => by
          have hre_le : |(z₀ - z_rest a).re| ≤ 1 / 4 := by
            simp only [Complex.sub_re, z_rest, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
            rcases hσ_rest a with ha | ha <;> rw [ha, abs_le] <;> dsimp [σ₁, σ₂] at hz1 hz2 ⊢ <;>
              constructor <;> linarith
          rcases le_or_gt (0 : ℤ) r with hr | hr
          · have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            rw [abs_sub_comm, abs_of_nonneg (by linarith [(abs_le.mp hre_le).2])]
            linarith [(abs_le.mp hre_le).2]
          · have hr' : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hr
            rw [abs_of_nonneg (by linarith [(abs_le.mp hre_le).1])]
            linarith [(abs_le.mp hre_le).1]
        exact (differentiableAt_pairWeight_of_dist (by norm_num : (0 : ℝ) < 1 / 4) le_rfl hdist_a).comp
          (f := fun w : ℂ => w - z_rest a) z₀ (by fun_prop)
    have hdiff_f : ∀ z₀ : ℂ, σ₂ ≤ z₀.re → z₀.re ≤ σ₁ → z₀ ∉ P → DifferentiableAt ℂ f z₀ := by
      intro z₀ hz2 hz1 hznot
      have hP_diff : DifferentiableAt ℂ (fun w => ∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + w)) z₀ := by
        refine DifferentiableAt.fun_finsetProd fun j _ => ?_
        by_cases hj : ν j ≤ k
        · have hne : z₀ ≠ p_of j := fun h => hznot (h ▸ Finset.mem_image_of_mem p_of
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
          exact differentiableAt_P_ladder_on_pole_strip ν δ hδ A k j z₀ hz2 hz1 hne
        · -- When `ν j > k`, `A j = ∅` and `Re(ν j / 2 + δ j + z₀) > 0`!
          have hAj_empty : A j = ∅ := by
            by_contra hne
            obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have := hA_le j l hl; omega
          have hP_eq : (fun w => H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + w)) =
              fun w => Complex.Gamma ((ν j : ℂ) / 2 + δ j + w) := by
            funext w; simp [H2C_P_ladder, OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder, hAj_empty]
          rw [hP_eq]
          have hG : DifferentiableAt ℂ Complex.Gamma ((ν j : ℂ) / 2 + δ j + z₀) := by
            refine Complex.differentiableAt_Gamma _ fun r hr => ?_
            have hre := congrArg Complex.re hr
            simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re] at hre
            have hδ_re : |(δ j).re| < 1 / 32 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (hδ j)
            have hν_gt : (k : ℝ) + 1 ≤ (ν j : ℝ) := by exact_mod_cast (show k + 1 ≤ ν j by omega)
            dsimp [σ₂] at hz2
            linarith [(abs_lt.mp hδ_re).1, Nat.cast_nonneg (α := ℝ) r]
          exact hG.comp (f := fun w : ℂ => (ν j : ℂ) / 2 + δ j + w) z₀ (by fun_prop)
      have hf_eq : f = fun w =>
          ((x : ℂ) ^ w * Complex.Gamma (1 / 2 - w) * ∏ a : Fin m, pairWeight (w - z_rest a)) *
          (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + w)) := by
        funext w; dsimp [f]; ring
      rw [hf_eq]
      exact (hdiff_rest z₀ hz2 hz1).mul hP_diff
    have hpole : ∀ p ∈ P, ∃ h : ℂ → ℂ, DifferentiableAt ℂ h p ∧ h p = res p ∧
        ∀ᶠ z₀ in 𝓝[≠] p, f z₀ = h z₀ / (z₀ - p) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j₀, hj₀, rfl⟩
      have hν0 : ν j₀ ≤ k := (Finset.mem_filter.mp hj₀).2
      have hre_p := hP_re (p_of j₀) hp
      -- Apply `P_ladder_simple_pole` to `A j₀` at `b = k - ν j₀`.
      let H0 := (OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder_simple_pole (hA_pv j₀) (k - ν j₀)).choose
      have hH0_spec := (OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder_simple_pole (hA_pv j₀) (k - ν j₀)).choose_spec
      have hH0_val : H0 0 = H2C_ladderRes (A j₀) (k - ν j₀) := by
        unfold H2C_ladderRes OMA.P_arxiv_2611_22414_R2_H2_C.ladderRes
        rw [dif_pos (hA_pv j₀)]
      let restFun : ℂ → ℂ := fun w =>
        ((x : ℂ) ^ w * Complex.Gamma (1 / 2 - w) * ∏ a : Fin m, pairWeight (w - z_rest a)) *
        (∏ i ∈ Finset.univ.erase j₀, H2C_P_ladder (A i) ((ν i : ℂ) / 2 + δ i + w))
      have hrest_diff : DifferentiableAt ℂ restFun (p_of j₀) := by
        refine (hdiff_rest (p_of j₀) hre_p.1.le hre_p.2.le).mul ?_
        refine DifferentiableAt.fun_finsetProd fun i hi => ?_
        have hne_i : p_of j₀ ≠ p_of i := fun h => (Finset.ne_of_mem_erase hi) (hp_inj h).symm
        exact differentiableAt_P_ladder_on_pole_strip ν δ hδ A k i (p_of j₀) hre_p.1.le hre_p.2.le hne_i
      let hfun : ℂ → ℂ := fun w => H0 (w - p_of j₀) * restFun w
      refine ⟨hfun, ?_, ?_, ?_⟩
      · have hH0_diff : DifferentiableAt ℂ H0 (p_of j₀ - p_of j₀) := by
          rw [sub_self]; exact hH0_spec.1
        have h1 : DifferentiableAt ℂ (fun w => H0 (w - p_of j₀)) (p_of j₀) :=
          hH0_diff.comp (f := fun w : ℂ => w - p_of j₀) (p_of j₀) (by fun_prop)
        exact h1.mul hrest_diff
      · rw [hres_eq j₀ hj₀]
        dsimp only [hfun, restFun, resJ]
        rw [sub_self, hH0_val]
        ring
      · have hshift : Tendsto (fun z₀ : ℂ => z₀ - p_of j₀) (𝓝[≠] (p_of j₀)) (𝓝[≠] (0 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun z₀ hz₀ => sub_ne_zero.mpr hz₀⟩
          have hc : ContinuousAt (fun z₀ : ℂ => z₀ - p_of j₀) (p_of j₀) := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [hshift.eventually hH0_spec.2.2] with z₀ hz₀
        have harg : (ν j₀ : ℂ) / 2 + δ j₀ + z₀ = -((k - ν j₀ : ℕ) : ℂ) / 2 + (z₀ - p_of j₀) := by
          have hcast : ((ν j₀ : ℂ) + ((k - ν j₀ : ℕ) : ℂ)) = (k : ℂ) := by
            exact_mod_cast Nat.add_sub_of_le hν0
          dsimp [p_of]
          linear_combination hcast / 2
        have hprod_split : (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)) =
            H2C_P_ladder (A j₀) ((ν j₀ : ℂ) / 2 + δ j₀ + z₀) *
            ∏ i ∈ Finset.univ.erase j₀, H2C_P_ladder (A i) ((ν i : ℂ) / 2 + δ i + z₀) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
        dsimp only [f, hfun, restFun]
        rw [hprod_split, harg]
        have hz₀' : H2C_P_ladder (A j₀) (-((k - ν j₀ : ℕ) : ℂ) / 2 + (z₀ - p_of j₀)) =
            H0 (z₀ - p_of j₀) / (z₀ - p_of j₀) := hz₀
        rw [hz₀']
        ring
    have htail := oneVarFactor_tail_bound ν hx δ hδ_le A m hσ_lt (by dsimp [σ₁]; linarith [Nat.cast_nonneg (α := ℝ) k])
      (by dsimp [σ₁, σ₂]; norm_num) z_rest fun a => by
        rcases hσ_rest a with ha | ha <;> simp [z_rest, ha, σ₁, σ₂] <;> linarith
    have hv := vertical_shift_residue hσ_lt P hP_re f res hdiff_f hpole htail
    rw [hv]
    congr 1
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => hp_inj h)]
    have hsum_eq : (∑ j ∈ shell_k, res (p_of j)) = ∑ j ∈ activeLadders ν A k, resJ j := by
      have hsub : activeLadders ν A k ⊆ shell_k := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
      rw [Finset.sum_congr rfl fun j hj => hres_eq j hj]
      symm
      refine Finset.sum_subset hsub fun j hj hnot => ?_
      have hν : ν j ≤ k := (Finset.mem_filter.mp hj).2
      have hnot_act : ¬ ((k - ν j) ∉ A j ∧ (k - ν j) % 2 = (A j).card % 2) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν, h⟩)
      have hres0 : H2C_ladderRes (A j) (k - ν j) = 0 := by
        unfold H2C_ladderRes OMA.P_arxiv_2611_22414_R2_H2_C.ladderRes
        rw [dif_pos (hA_pv j)]
        exact (OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder_simple_pole (hA_pv j) (k - ν j)).choose_spec.2.1 hnot_act
      simp [resJ, hres0]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_shell : j ∈ shell_k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    simp only [resJ, hp_eq_pin j hj_shell, z_rest]
  -- Now integrate the pointwise 1D shift identity over `v_rest : Fin m → ℝ`!
  have hL := hfub σ (Or.inl hσ_idx) (fun _ => rfl) hint_σ
  have hR := hfub (Function.update σ idx σ₂) (Or.inr (Function.update_self idx σ₂ σ))
    (fun a => Function.update_of_ne (Fin.succAbove_ne idx a) σ₂ σ) hint_upd
  rw [hσ_idx] at hL
  rw [Function.update_self] at hR
  -- Every branch `j ∈ activeLadders ν A k` is integrable on `Fin m → ℝ`!
  have hint_branch : ∀ j ∈ activeLadders ν A k,
      Integrable (fun v_rest : Fin m → ℝ =>
        contIntegrand ν x δ (addOne ν k A j) m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I)) volume := by
    intro j _
    exact contIntegrand_integrable ν hx δ hδ_le (addOne ν k A j) m (σ ∘ idx.succAbove)
      (fun a => (hsafe_val _ (hσ_rest a)).1)
      (fun a => (hsafe_val _ (hσ_rest a)).2)
      (fun a b => hdiff_ab σ hσ_mem (idx.succAbove a) (idx.succAbove b))
  have hint_vrest_R : Integrable (fun v_rest : Fin m → ℝ =>
      contIntegrand ν x δ A m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I) *
      ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ,
        (x : ℂ) ^ ((σ₂ : ℂ) + (y : ℂ) * I) * Complex.Gamma (1 / 2 - ((σ₂ : ℂ) + (y : ℂ) * I)) *
        (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + ((σ₂ : ℂ) + (y : ℂ) * I))) *
        (∏ a : Fin m, pairWeight (((σ₂ : ℂ) + (y : ℂ) * I) -
          ((σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I))))) volume := by
    have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        contIntegrand ν x δ A (m + 1)
          (fun a => (Function.update σ idx σ₂ a : ℂ) +
            (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm p a : ℝ) : ℂ) * I))
        (volume.prod volume) := by
      have hvol : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume := rfl
      rw [← hvol]
      exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm.measurableEmbedding).mpr hint_upd
    have hint_outer := hint_p.integral_prod_right.const_mul (2 * (Real.pi : ℂ))⁻¹
    refine hint_outer.congr (ae_of_all _ fun v_rest => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hvec : (fun a : Fin (m + 1) =>
        (Function.update σ idx σ₂ a : ℂ) +
          (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm (y, v_rest) a : ℝ) : ℂ) * I) =
        idx.insertNth ((σ₂ : ℂ) + (y : ℂ) * I)
          (fun a : Fin m => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I) := by
      funext a
      by_cases ha : a = idx
      · subst ha; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hvec, contIntegrand_insertNth]
    ring
  let I_L : (Fin m → ℝ) → ℂ := fun v_rest =>
    contIntegrand ν x δ A m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I) *
      ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ,
        (x : ℂ) ^ ((σ₁ : ℂ) + (y : ℂ) * I) * Complex.Gamma (1 / 2 - ((σ₁ : ℂ) + (y : ℂ) * I)) *
        (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (∏ a : Fin m, pairWeight (((σ₁ : ℂ) + (y : ℂ) * I) -
          ((σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I))))
  let I_R : (Fin m → ℝ) → ℂ := fun v_rest =>
    contIntegrand ν x δ A m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I) *
      ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ,
        (x : ℂ) ^ ((σ₂ : ℂ) + (y : ℂ) * I) * Complex.Gamma (1 / 2 - ((σ₂ : ℂ) + (y : ℂ) * I)) *
        (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + ((σ₂ : ℂ) + (y : ℂ) * I))) *
        (∏ a : Fin m, pairWeight (((σ₂ : ℂ) + (y : ℂ) * I) -
          ((σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I))))
  have hL' : mixedInt ν x δ A (m + 1) σ = ((2 * (Real.pi : ℂ))⁻¹ ^ m) * ∫ v_rest : Fin m → ℝ, I_L v_rest := hL
  have hR' : mixedInt ν x δ A (m + 1) (Function.update σ idx σ₂) =
      ((2 * (Real.pi : ℂ))⁻¹ ^ m) * ∫ v_rest : Fin m → ℝ, I_R v_rest := hR
  rw [hL', hR']
  have hpw_int : ∀ v_rest : Fin m → ℝ,
      pinWeight ν x δ A * I_L v_rest =
      (∑ j ∈ activeLadders ν A k,
        pinWeight ν x δ (addOne ν k A j) *
          contIntegrand ν x δ (addOne ν k A j) m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I)) +
      pinWeight ν x δ A * I_R v_rest := by
    intro v_rest
    dsimp only [I_L, I_R]
    rw [h1D v_rest, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hν : ν j ≤ k := (Finset.mem_filter.mp hj).2.1
    have hnot : (k - ν j) ∉ A j := (Finset.mem_filter.mp hj).2.2.1
    have hAj_lt : ∀ l ∈ A j, ν j + l < k := fun l hl => by
      have hle := hA_le j l hl
      by_contra hge
      have heq : l = k - ν j := by omega
      exact hnot (heq ▸ hl)
    rw [pinWeight_addOne ν x δ A k j hν hAj_lt, ← contIntegrand_addOne_eq ν x δ A k j hnot]
    ring
  calc pinWeight ν x δ A * (((2 * (Real.pi : ℂ))⁻¹ ^ m) * ∫ v_rest : Fin m → ℝ, I_L v_rest)
      = ((2 * (Real.pi : ℂ))⁻¹ ^ m) * ∫ v_rest : Fin m → ℝ, pinWeight ν x δ A * I_L v_rest := by
        rw [integral_const_mul]; ring
    _ = ((2 * (Real.pi : ℂ))⁻¹ ^ m) * ∫ v_rest : Fin m → ℝ,
          ((∑ j ∈ activeLadders ν A k, pinWeight ν x δ (addOne ν k A j) *
              contIntegrand ν x δ (addOne ν k A j) m (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I)) +
           pinWeight ν x δ A * I_R v_rest) := by
        congr 1; exact integral_congr_ae (ae_of_all _ hpw_int)
    _ = ((2 * (Real.pi : ℂ))⁻¹ ^ m) *
          ((∑ j ∈ activeLadders ν A k, pinWeight ν x δ (addOne ν k A j) *
              ∫ v_rest : Fin m → ℝ, contIntegrand ν x δ (addOne ν k A j) m
                (fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I)) +
           pinWeight ν x δ A * ∫ v_rest : Fin m → ℝ, I_R v_rest) := by
        congr 1
        rw [integral_add
          (integrable_finsetSum _ fun j hj => (hint_branch j hj).const_mul _)
          (hint_vrest_R.const_mul _)]
        rw [integral_finsetSum _ fun j hj => (hint_branch j hj).const_mul _]
        simp_rw [integral_const_mul]
        rfl
    _ = (∑ j ∈ activeLadders ν A k,
          pinWeight ν x δ (addOne ν k A j) *
            mixedInt ν x δ (addOne ν k A j) m (σ ∘ idx.succAbove)) +
        pinWeight ν x δ A * (((2 * (Real.pi : ℂ))⁻¹ ^ m) * ∫ v_rest : Fin m → ℝ, I_R v_rest) := by
        unfold mixedInt
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply]; ring
        · ring

/-- 1-variable pole-free shift between energy levels (`-k/2 - 1/8 → -(k+1)/2 + 1/8`). -/
theorem shiftOneVar_free {N : ℕ} (ν : Fin N → ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ < 1 / 32)
    (A : Fin N → Finset ℕ) (k : ℕ)
    (m : ℕ) (idx : Fin (m + 1)) (σ : Fin (m + 1) → ℝ)
    (hσ_idx : σ idx = -(k : ℝ) / 2 - 1 / 8)
    (hσ_rest : ∀ a : Fin m, σ (idx.succAbove a) = -(k : ℝ) / 2 - 1 / 8 ∨
      σ (idx.succAbove a) = -((k + 1 : ℕ) : ℝ) / 2 + 1 / 8) :
    mixedInt ν x δ A (m + 1) σ =
      mixedInt ν x δ A (m + 1) (Function.update σ idx (-((k + 1 : ℕ) : ℝ) / 2 + 1 / 8)) := by
  classical
  let σ₁ : ℝ := -(k : ℝ) / 2 - 1 / 8
  let σ₂ : ℝ := -((k + 1 : ℕ) : ℝ) / 2 + 1 / 8
  have hσ_eq : σ₂ = -(k : ℝ) / 2 - 3 / 8 := by dsimp [σ₂]; push_cast; ring
  have hσ_lt : σ₂ < σ₁ := by rw [hσ_eq]; dsimp [σ₁]; linarith
  have hδ_le : ∀ j, ‖δ j‖ ≤ 1 / 32 := fun j => (hδ j).le
  have hsafe_val : ∀ s : ℝ, (s = σ₁ ∨ s = σ₂) →
      s ≤ 1 / 8 ∧ (∀ r : ℤ, (1 / 8 : ℝ) ≤ |s - (r : ℝ) / 2|) := by
    intro s hs
    refine ⟨?_, fun r => ?_⟩
    · rcases hs with rfl | rfl
      · dsimp [σ₁]; linarith [Nat.cast_nonneg (α := ℝ) k]
      · rw [hσ_eq]; linarith [Nat.cast_nonneg (α := ℝ) k]
    · rcases hs with rfl | rfl
      · dsimp [σ₁]
        have hEq : -(k : ℝ) / 2 - 1 / 8 - (r : ℝ) / 2 = (((-(k : ℤ) - r : ℤ) : ℝ) / 2) - 1 / 8 := by
          push_cast; ring
        rw [hEq]
        rcases le_or_gt (1 : ℤ) (-(k : ℤ) - r) with hm | hm
        · have hm' : (1 : ℝ) ≤ ((-(k : ℤ) - r : ℤ) : ℝ) := by exact_mod_cast hm
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hm' : ((-(k : ℤ) - r : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hm
          rw [abs_of_nonpos (by linarith)]; linarith
      · dsimp [σ₂]
        have hEq : -((k + 1 : ℕ) : ℝ) / 2 + 1 / 8 - (r : ℝ) / 2 =
            (((-((k + 1 : ℕ) : ℤ) - r : ℤ) : ℝ) / 2) + 1 / 8 := by
          push_cast; ring
        rw [hEq]
        rcases le_or_gt (0 : ℤ) (-((k + 1 : ℕ) : ℤ) - r) with hm | hm
        · have hm' : (0 : ℝ) ≤ ((-((k + 1 : ℕ) : ℤ) - r : ℤ) : ℝ) := by exact_mod_cast hm
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hm' : ((-((k + 1 : ℕ) : ℤ) - r : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
          rw [abs_of_nonpos (by linarith)]; linarith
  have hσ_mem : ∀ b : Fin (m + 1), σ b = σ₁ ∨ σ b = σ₂ := fun b => by
    by_cases hb : b = idx
    · subst hb; exact Or.inl hσ_idx
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb; exact hσ_rest a
  have hσ_upd_mem : ∀ b : Fin (m + 1), Function.update σ idx σ₂ b = σ₁ ∨ Function.update σ idx σ₂ b = σ₂ := fun b => by
    by_cases hb : b = idx
    · subst hb; simp
    · simp only [Function.update_of_ne hb]; exact hσ_mem b
  have hdiff_ab : ∀ (τ : Fin (m + 1) → ℝ), (∀ b, τ b = σ₁ ∨ τ b = σ₂) → ∀ a b, |τ a - τ b| ≤ 1 / 4 := by
    intro τ hτ a b
    rcases hτ a with h1 | h1 <;> rcases hτ b with h2 | h2 <;>
      simp [h1, h2, hσ_eq, σ₁] <;> norm_num
  have hint_σ := contIntegrand_integrable ν hx δ hδ_le A (m + 1) σ
    (fun b => (hsafe_val _ (hσ_mem b)).1) (fun b => (hsafe_val _ (hσ_mem b)).2) (hdiff_ab σ hσ_mem)
  have hint_upd := contIntegrand_integrable ν hx δ hδ_le A (m + 1) (Function.update σ idx σ₂)
    (fun b => (hsafe_val _ (hσ_upd_mem b)).1) (fun b => (hsafe_val _ (hσ_upd_mem b)).2) (hdiff_ab _ hσ_upd_mem)
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) idx
  unfold mixedInt
  rw [← hmp.symm.integral_comp', ← hmp.symm.integral_comp']
  have hint_p1 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      contIntegrand ν x δ A (m + 1)
        (fun a => (σ a : ℂ) + (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm p a : ℝ) : ℂ) * I))
      (volume.prod volume) := by
    have hvol : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume := rfl
    rw [← hvol]
    exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm.measurableEmbedding).mpr hint_σ
  have hint_p2 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      contIntegrand ν x δ A (m + 1)
        (fun a => (Function.update σ idx σ₂ a : ℂ) +
          (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm p a : ℝ) : ℂ) * I))
      (volume.prod volume) := by
    have hvol : (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume := rfl
    rw [← hvol]
    exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm.measurableEmbedding).mpr hint_upd
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_p1,
    MeasureTheory.integral_prod_symm _ hint_p2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v_rest => ?_)
  dsimp only
  let z_rest : Fin m → ℂ := fun a => (σ (idx.succAbove a) : ℂ) + (v_rest a : ℂ) * I
  let f : ℂ → ℂ := fun z₀ =>
    (x : ℂ) ^ z₀ * Complex.Gamma (1 / 2 - z₀) *
      (∏ j : Fin N, H2C_P_ladder (A j) ((ν j : ℂ) / 2 + δ j + z₀)) *
      (∏ a : Fin m, pairWeight (z₀ - z_rest a))
  have hrew : ∀ (τ : Fin (m + 1) → ℝ) (hτ_rest : ∀ a, τ (idx.succAbove a) = σ (idx.succAbove a)),
      (∫ y : ℝ, contIntegrand ν x δ A (m + 1)
        (fun a => (τ a : ℂ) + (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm (y, v_rest) a : ℝ) : ℂ) * I)) =
      contIntegrand ν x δ A m z_rest * (∫ y : ℝ, f ((τ idx : ℂ) + (y : ℂ) * I)) := by
    intro τ hτ_rest
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hvec : (fun a : Fin (m + 1) =>
        (τ a : ℂ) + (((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) idx).symm (y, v_rest) a : ℝ) : ℂ) * I) =
        idx.insertNth ((τ idx : ℂ) + (y : ℂ) * I) z_rest := by
      funext a
      by_cases ha : a = idx
      · subst ha; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, hτ_rest b, z_rest]
    rw [hvec, contIntegrand_insertNth]
  rw [hrew σ (fun _ => rfl), hrew (Function.update σ idx σ₂)
    (fun a => Function.update_of_ne (Fin.succAbove_ne idx a) σ₂ σ), hσ_idx, Function.update_self]
  congr 1
  -- Apply `vertical_shift_residue` with `P = ∅`!
  have hdiff_f : ∀ z₀ : ℂ, σ₂ ≤ z₀.re → z₀.re ≤ σ₁ → z₀ ∉ (∅ : Finset ℂ) → DifferentiableAt ℂ f z₀ := by
    intro z₀ hz2 hz1 _
    rw [hσ_eq] at hz2
    dsimp only [σ₁] at hz1
    have hdist_z : ∀ r : ℤ, (1 / 8 : ℝ) ≤ |z₀.re - (r : ℝ) / 2| := fun r => by
      have hEq : z₀.re - (r : ℝ) / 2 = (z₀.re + (k : ℝ) / 2) + ((-(k : ℤ) - r : ℤ) : ℝ) / 2 := by
        push_cast; ring
      rw [hEq]
      rcases le_or_gt (1 : ℤ) (-(k : ℤ) - r) with hm | hm
      · have hm' : (1 : ℝ) ≤ ((-(k : ℤ) - r : ℤ) : ℝ) := by exact_mod_cast hm
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hm' : ((-(k : ℤ) - r : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hm
        rw [abs_of_nonpos (by linarith)]; linarith
    refine ((DifferentiableAt.mul ?_ ?_).mul ?_).mul ?_
    · exact DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    · have hG : DifferentiableAt ℂ Complex.Gamma (1 / 2 - z₀) := by
        refine Complex.differentiableAt_Gamma _ fun r hr => ?_
        have hre := congrArg Complex.re hr
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
          Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]
      exact hG.comp (f := fun w : ℂ => 1 / 2 - w) z₀ (by fun_prop)
    · refine DifferentiableAt.fun_finsetProd fun j _ => ?_
      have hδ_re : |(δ j).re| < 1 / 32 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (hδ j)
      refine DifferentiableAt.mul ?_ ?_
      · have hG : DifferentiableAt ℂ Complex.Gamma ((ν j : ℂ) / 2 + δ j + z₀) := by
          refine Complex.differentiableAt_Gamma _ fun r hr => ?_
          have hre := congrArg Complex.re hr
          simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re] at hre
          have hd := hdist_z (-(ν j : ℤ) - 2 * (r : ℤ))
          have hval : z₀.re - ((-(ν j : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 = -(δ j).re := by
            push_cast; linarith
          rw [hval, abs_neg] at hd
          linarith
        exact hG.comp (f := fun w : ℂ => (ν j : ℂ) / 2 + δ j + w) z₀ (by fun_prop)
      · refine DifferentiableAt.fun_finsetProd fun l _ => ?_
        have hdist_l : ∀ r : ℤ, (3 / 32 : ℝ) ≤ |((ν j : ℂ) / 2 + δ j + z₀ + (l : ℂ) / 2).re - ((r : ℝ) + 1 / 2)| := fun r => by
          have hd := hdist_z (2 * r + 1 - (ν j : ℤ) - (l : ℤ))
          have hre_l : ((ν j : ℂ) / 2 + δ j + z₀ + (l : ℂ) / 2).re - ((r : ℝ) + 1 / 2) =
              (z₀.re - ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ) / 2) + (δ j).re := by
            simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
            push_cast; ring
          rw [hre_l]
          have htri := abs_add_le
            ((z₀.re - ((2 * r + 1 - (ν j : ℤ) - (l : ℤ) : ℤ) : ℝ) / 2) + (δ j).re) (-(δ j).re)
          simp only [add_neg_cancel_right, abs_neg] at htri
          linarith
        exact (differentiableAt_pairWeight_of_dist (by norm_num : (0 : ℝ) < 3 / 32)
          (by norm_num) hdist_l).comp
          (f := fun w : ℂ => (ν j : ℂ) / 2 + δ j + w + (l : ℂ) / 2) z₀ (by fun_prop)
    · refine DifferentiableAt.fun_finsetProd fun a _ => ?_
      have hre_le : |(z₀ - z_rest a).re| ≤ 1 / 4 := by
        simp only [Complex.sub_re, z_rest, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rcases hσ_rest a with ha | ha <;> rw [ha, abs_le]
        · constructor <;> linarith
        · push_cast; constructor <;> linarith
      have hdist_a : ∀ r : ℤ, (1 / 4 : ℝ) ≤ |(z₀ - z_rest a).re - ((r : ℝ) + 1 / 2)| := fun r => by
        rcases le_or_gt (0 : ℤ) r with hr | hr
        · have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          rw [abs_sub_comm, abs_of_nonneg (by linarith [(abs_le.mp hre_le).2])]
          linarith [(abs_le.mp hre_le).2]
        · have hr' : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hr
          rw [abs_of_nonneg (by linarith [(abs_le.mp hre_le).1])]
          linarith [(abs_le.mp hre_le).1]
      exact (differentiableAt_pairWeight_of_dist (by norm_num : (0 : ℝ) < 1 / 4) le_rfl hdist_a).comp
        (f := fun w : ℂ => w - z_rest a) z₀ (by fun_prop)
  have htail := oneVarFactor_tail_bound ν hx δ hδ_le A m hσ_lt
    (by dsimp [σ₁]; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by rw [hσ_eq]; dsimp [σ₁]; norm_num) z_rest fun a => by
      rcases hσ_rest a with ha | ha
      · simp only [z_rest, ha, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hσ_eq, σ₁]
        constructor <;> linarith
      · simp only [z_rest, ha, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hσ_eq, σ₁]
        push_cast; constructor <;> linarith
  have hv := vertical_shift_residue hσ_lt ∅ (by simp) f (fun _ => 0) hdiff_f (by simp) htail
  simp only [Finset.sum_empty, zero_add] at hv
  have hpi_ne : (2 * (Real.pi : ℂ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact mul_left_cancel₀ hpi_ne hv

/-! ### Part 5: Multi-variable level shift, pole-free shift, and full sweep (`fullShift`) -/

private def sigmaStep (σ₁ σ₂ : ℝ) (m r : ℕ) : Fin m → ℝ :=
  fun a => if (a : ℕ) < r then σ₂ else σ₁

private lemma sigmaStep_zero (σ₁ σ₂ : ℝ) (m : ℕ) :
    sigmaStep σ₁ σ₂ m 0 = fun _ => σ₁ := by
  funext a; simp [sigmaStep]

private lemma sigmaStep_self (σ₁ σ₂ : ℝ) (m : ℕ) :
    sigmaStep σ₁ σ₂ m m = fun _ => σ₂ := by
  funext a; simp [sigmaStep, a.isLt]

private lemma sigmaStep_update (σ₁ σ₂ : ℝ) (m r : ℕ) (hr : r < m) :
    Function.update (sigmaStep σ₁ σ₂ m r) ⟨r, hr⟩ σ₂ = sigmaStep σ₁ σ₂ m (r + 1) := by
  funext a
  by_cases ha : a = ⟨r, hr⟩
  · subst ha; simp [sigmaStep]
  · rw [Function.update_of_ne ha]
    have hne : (a : ℕ) ≠ r := fun h => ha (Fin.ext h)
    simp only [sigmaStep]
    split_ifs with h1 h2 <;> try rfl
    · omega
    · omega

private lemma sigmaStep_comp_succAbove (σ₁ σ₂ : ℝ) (m r : ℕ) (hr : r < m + 1) :
    sigmaStep σ₁ σ₂ (m + 1) r ∘ (⟨r, hr⟩ : Fin (m + 1)).succAbove = sigmaStep σ₁ σ₂ m r := by
  funext a
  simp only [Function.comp_apply, sigmaStep, Fin.succAbove]
  by_cases h1 : a.castSucc < ⟨r, hr⟩
  · have hlt : (a : ℕ) < r := by simpa [Fin.lt_def] using h1
    simp [h1, hlt]
  · have hge : r ≤ (a : ℕ) := by simp [Fin.lt_def] at h1; exact h1
    have hnot1 : ¬ ((a : ℕ) + 1 < r) := by omega
    have hnot2 : ¬ ((a : ℕ) < r) := by omega
    simp [h1, hnot1, hnot2]

/-- Shifting `m` continuum variables across energy level `k` (`-k/2 + 1/8 → -k/2 - 1/8`),
with exact falling-factorial multiplicities `m.descFactorial T.card`. -/
theorem levelShift {N : ℕ} (ν : Fin N → ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ < 1 / 32)
    (hδ_inj : ∀ i j : Fin N, i ≠ j → δ i ≠ δ j)
    (k : ℕ) :
    ∀ (s : ℕ) (m r : ℕ) (_hs : m - r = s) (_hr : r ≤ m)
      (A : Fin N → Finset ℕ) (_hA_pv : ∀ j, H2C_parityValid (A j))
      (_hA_le : ∀ j, ∀ l ∈ A j, ν j + l ≤ k),
      pinWeight ν x δ A * mixedInt ν x δ A m (sigmaStep (-(k : ℝ) / 2 + 1 / 8) (-(k : ℝ) / 2 - 1 / 8) m r) =
        ∑ T ∈ (activeLadders ν A k).powerset.filter (fun T => T.card ≤ s),
          ((s.descFactorial T.card : ℕ) : ℂ) *
            pinWeight ν x δ (addLevel ν k A T) *
            mixedInt ν x δ (addLevel ν k A T) (m - T.card) (fun _ => -(k : ℝ) / 2 - 1 / 8) := by
  classical
  let σ₁ : ℝ := -(k : ℝ) / 2 + 1 / 8
  let σ₂ : ℝ := -(k : ℝ) / 2 - 1 / 8
  intro s
  induction s with
  | zero =>
    intro m r hs hr A _ _
    have hrm : r = m := by omega
    subst hrm
    rw [sigmaStep_self]
    have hfilt : (activeLadders ν A k).powerset.filter (fun T => T.card ≤ 0) = {∅} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Nat.le_zero,
        Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
    rw [hfilt, Finset.sum_singleton, addLevel_empty]
    simp
  | succ s ih =>
    intro m r hs hr A hA_pv hA_le
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hrm' : r < m' + 1 := by omega
    have hstep := shiftOneVar_pole ν hx δ hδ hδ_inj A k hA_pv hA_le m' ⟨r, hrm'⟩
      (sigmaStep σ₁ σ₂ (m' + 1) r)
      (by simp only [sigmaStep, lt_irrefl, ↓reduceIte]; rfl)
      (fun a => by simp only [sigmaStep]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
    rw [sigmaStep_comp_succAbove, sigmaStep_update] at hstep
    rw [hstep]
    have hIH_unpin := ih (m' + 1) (r + 1) (by omega) (by omega) A hA_pv hA_le
    have hIH_pin : ∀ j ∈ activeLadders ν A k,
        pinWeight ν x δ (addOne ν k A j) * mixedInt ν x δ (addOne ν k A j) m' (sigmaStep σ₁ σ₂ m' r) =
        ∑ T' ∈ ((activeLadders ν A k).erase j).powerset.filter (fun T' => T'.card ≤ s),
          ((s.descFactorial T'.card : ℕ) : ℂ) *
            pinWeight ν x δ (addLevel ν k A (insert j T')) *
            mixedInt ν x δ (addLevel ν k A (insert j T')) (m' - T'.card) (fun _ => σ₂) := by
      intro j hj
      have hν : ν j ≤ k := (Finset.mem_filter.mp hj).2.1
      have hnot : (k - ν j) ∉ A j := (Finset.mem_filter.mp hj).2.2.1
      have hmod : (k - ν j) % 2 = (A j).card % 2 := (Finset.mem_filter.mp hj).2.2.2
      have hA1_pv : ∀ i, H2C_parityValid (addOne ν k A j i) := fun i => by
        by_cases hi : i = j
        · subst hi; simp only [addOne, Function.update_self]
          exact OMA.P_arxiv_2611_22414_R2_H2_C.parityValid_insert (hA_pv i) hnot hmod
        · simp [addOne, hi, hA_pv i]
      have hA1_le : ∀ i, ∀ l ∈ addOne ν k A j i, ν i + l ≤ k := fun i l hl => by
        by_cases hi : i = j
        · subst hi
          simp only [addOne, Function.update_self, Finset.mem_insert] at hl
          rcases hl with rfl | hl'
          · omega
          · exact hA_le i l hl'
        · simp only [addOne, Function.update_of_ne hi] at hl
          exact hA_le i l hl
      have h1 := ih m' r (by omega) (by omega) (addOne ν k A j) hA1_pv hA1_le
      rw [activeLadders_addOne] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun T' _ => ?_
      rw [addLevel_insert]
    rw [hIH_unpin, Finset.sum_congr rfl hIH_pin]
    -- Define the common summand `term T` and combine via Pascal's identity for `descFactorial`.
    let term (T : Finset (Fin N)) : ℂ :=
      pinWeight ν x δ (addLevel ν k A T) *
        mixedInt ν x δ (addLevel ν k A T) (m' + 1 - T.card) (fun _ => σ₂)
    let act := activeLadders ν A k
    let S_all := act.powerset.filter fun T => T.card ≤ s + 1
    let S_old := act.powerset.filter fun T => T.card ≤ s
    have hpin_comb : (∑ j ∈ act, ∑ T' ∈ (act.erase j).powerset.filter (fun T' => T'.card ≤ s),
          ((s.descFactorial T'.card : ℕ) : ℂ) *
            pinWeight ν x δ (addLevel ν k A (insert j T')) *
            mixedInt ν x δ (addLevel ν k A (insert j T')) (m' - T'.card) (fun _ => σ₂)) =
        ∑ T ∈ S_all, ((T.card * s.descFactorial (T.card - 1) : ℕ) : ℂ) * term T := by
      -- Reindex pairs `(j, T')` by `T = insert j T'` (a bijection with `{(T, j) | T ∈ S_all, j ∈ T}`)!
      have hcard_eq : ∀ (j : Fin N) (T' : Finset (Fin N)), T' ∈ (act.erase j).powerset →
          m' - T'.card = m' + 1 - (insert j T').card := fun j T' hT' => by
        have hjnot : j ∉ T' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT' h)).1 rfl
        rw [Finset.card_insert_of_notMem hjnot]; omega
      have h1 : (∑ j ∈ act, ∑ T' ∈ (act.erase j).powerset.filter (fun T' => T'.card ≤ s),
            ((s.descFactorial T'.card : ℕ) : ℂ) *
              pinWeight ν x δ (addLevel ν k A (insert j T')) *
              mixedInt ν x δ (addLevel ν k A (insert j T')) (m' - T'.card) (fun _ => σ₂)) =
          ∑ T ∈ S_all, ∑ j ∈ T, ((s.descFactorial (T.card - 1) : ℕ) : ℂ) * term T := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨j, T'⟩ hp
          simp only [Finset.mem_sigma, S_all, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
          rcases hp with ⟨hj, hsub, hcard⟩
          have hjnot : j ∉ T' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self j T'⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hj
            · exact (Finset.mem_erase.mp (hsub hi')).2
          · rw [Finset.card_insert_of_notMem hjnot]; omega
        · rintro ⟨j₁, T₁⟩ hp₁ ⟨j₂, T₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hins, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp₁ hp₂
          have h1not : j₁ ∉ T₁ := fun h => (Finset.mem_erase.mp (hp₁.2.1 h)).1 rfl
          have h2not : j₁ ∉ T₂ := fun h => (Finset.mem_erase.mp (hp₂.2.1 h)).1 rfl
          have hTeq : T₁ = T₂ := by
            have := congrArg (fun U => U.erase j₁) hins
            simpa [Finset.erase_insert h1not, Finset.erase_insert h2not] using this
          subst hTeq; rfl
        · rintro ⟨T, j⟩ hTj
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, S_all] at hTj
          rcases hTj with ⟨⟨hTsub, hTcard⟩, hjT⟩
          refine ⟨⟨j, T.erase j⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨hTsub hjT, fun i hi => ?_, ?_⟩
            · rcases Finset.mem_erase.mp hi with ⟨hne, hiT⟩
              exact Finset.mem_erase.mpr ⟨hne, hTsub hiT⟩
            · have := Finset.card_erase_of_mem hjT; omega
          · simp [Finset.insert_erase hjT]
        · rintro ⟨j, T'⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
          have hjnot : j ∉ T' := fun h => (Finset.mem_erase.mp (hp.2.1 h)).1 rfl
          have hcard' : (insert j T').card - 1 = T'.card := by
            rw [Finset.card_insert_of_notMem hjnot]; omega
          have hm_eq : m' - T'.card = m' + 1 - (insert j T').card := by
            rw [Finset.card_insert_of_notMem hjnot]; omega
          dsimp only [term]
          rw [hcard', hm_eq, mul_assoc]
      rw [h1]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    have hunpin_comb : (∑ T ∈ S_old, ((s.descFactorial T.card : ℕ) : ℂ) *
          pinWeight ν x δ (addLevel ν k A T) *
          mixedInt ν x δ (addLevel ν k A T) (m' + 1 - T.card) (fun _ => σ₂)) =
        ∑ T ∈ S_all, ((s.descFactorial T.card : ℕ) : ℂ) * term T := by
      have hsub : S_old ⊆ S_all := fun T hT => by
        simp only [S_old, S_all, Finset.mem_filter] at hT ⊢
        exact ⟨hT.1, by omega⟩
      have hrew : (∑ T ∈ S_old, ((s.descFactorial T.card : ℕ) : ℂ) *
            pinWeight ν x δ (addLevel ν k A T) *
            mixedInt ν x δ (addLevel ν k A T) (m' + 1 - T.card) (fun _ => σ₂)) =
          ∑ T ∈ S_old, ((s.descFactorial T.card : ℕ) : ℂ) * term T :=
        Finset.sum_congr rfl fun T _ => by dsimp [term]; ring
      rw [hrew]
      refine Finset.sum_subset hsub fun T hT hnot => ?_
      simp only [S_old, S_all, Finset.mem_filter] at hT hnot
      have hgt : s < T.card := by
        by_contra hle; exact hnot ⟨hT.1, Nat.le_of_not_lt hle⟩
      have h0 : s.descFactorial T.card = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      simp [h0]
    rw [hpin_comb, hunpin_comb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp only [term, σ₂]
    by_cases hT0 : T.card = 0
    · simp only [hT0, zero_mul, Nat.cast_zero, zero_add, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    · have hp := descFactorial_pascal s T.card (by omega)
      have hcast : ((T.card * s.descFactorial (T.card - 1) : ℕ) : ℂ) +
          ((s.descFactorial T.card : ℕ) : ℂ) = (((s + 1).descFactorial T.card : ℕ) : ℂ) := by
        exact_mod_cast hp
      linear_combination (pinWeight ν x δ (addLevel ν k A T) *
        mixedInt ν x δ (addLevel ν k A T) (m' + 1 - T.card) (fun _ => σ₂)) * hcast

/-- Shifting `m` continuum variables across a pole-free strip (`-k/2 - 1/8 → -(k+1)/2 + 1/8`). -/
theorem poleFreeShift {N : ℕ} (ν : Fin N → ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ < 1 / 32)
    (A : Fin N → Finset ℕ) (k m : ℕ) :
    mixedInt ν x δ A m (fun _ => -(k : ℝ) / 2 - 1 / 8) =
      mixedInt ν x δ A m (fun _ => -((k + 1 : ℕ) : ℝ) / 2 + 1 / 8) := by
  let σ₁ : ℝ := -(k : ℝ) / 2 - 1 / 8
  let σ₂ : ℝ := -((k + 1 : ℕ) : ℝ) / 2 + 1 / 8
  have hstep : ∀ r ≤ m,
      mixedInt ν x δ A m (sigmaStep σ₁ σ₂ m 0) = mixedInt ν x δ A m (sigmaStep σ₁ σ₂ m r) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [ih (by omega)]
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      subst hm'
      have h1 := shiftOneVar_free ν hx δ hδ A k m' ⟨r, hr⟩ (sigmaStep σ₁ σ₂ (m' + 1) r)
        (by simp only [sigmaStep, lt_irrefl, ↓reduceIte]; rfl)
        (fun a => by simp only [sigmaStep]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
      rw [sigmaStep_update] at h1
      exact h1
  have hfin := hstep m le_rfl
  rw [sigmaStep_zero, sigmaStep_self] at hfin
  exact hfin

/-- Full `n`-dimensional contour sweep from `σ = 1/8` down to `σ = -K/2 - 1/8`,
iterating `levelShift` and `poleFreeShift` for levels `k = 0, 1, ..., K`. -/
theorem fullShift {N : ℕ} (ν : Fin N → ℕ) (n : ℕ) {x : ℝ} (hx : 0 < x)
    (δ : Fin N → ℂ) (hδ : ∀ j, ‖δ j‖ < 1 / 32)
    (hδ_inj : ∀ i j : Fin N, i ≠ j → δ i ≠ δ j) :
    ∀ K : ℕ,
      mixedInt ν x δ (fun _ => ∅) n (fun _ => (1 : ℝ) / 8) =
        ∑ A ∈ ReachStates ν n (K + 1),
          ((n.descFactorial (totCard A) : ℕ) : ℂ) *
            pinWeight ν x δ A *
            mixedInt ν x δ A (n - totCard A) (fun _ => -(K : ℝ) / 2 - 1 / 8) := by
  classical
  -- Helper bijection: `ReachStates ν n (k + 1)` corresponds to pairs `(A ∈ ReachStates ν n k, T ⊆ activeLadders ν A k, T.card ≤ n - totCard A)`.
  have hstep_sum : ∀ k : ℕ,
      (∑ A ∈ ReachStates ν n k,
        ((n.descFactorial (totCard A) : ℕ) : ℂ) *
          pinWeight ν x δ A *
          mixedInt ν x δ A (n - totCard A) (fun _ => -(k : ℝ) / 2 + 1 / 8)) =
      ∑ A' ∈ ReachStates ν n (k + 1),
        ((n.descFactorial (totCard A') : ℕ) : ℂ) *
          pinWeight ν x δ A' *
          mixedInt ν x δ A' (n - totCard A') (fun _ => -(k : ℝ) / 2 - 1 / 8) := by
    intro k
    have hexpand : ∀ A ∈ ReachStates ν n k,
        ((n.descFactorial (totCard A) : ℕ) : ℂ) *
          pinWeight ν x δ A *
          mixedInt ν x δ A (n - totCard A) (fun _ => -(k : ℝ) / 2 + 1 / 8) =
        ∑ T ∈ (activeLadders ν A k).powerset.filter (fun T => T.card ≤ n - totCard A),
          ((n.descFactorial (totCard (addLevel ν k A T)) : ℕ) : ℂ) *
            pinWeight ν x δ (addLevel ν k A T) *
            mixedInt ν x δ (addLevel ν k A T) (n - totCard (addLevel ν k A T)) (fun _ => -(k : ℝ) / 2 - 1 / 8) := by
      intro A hA
      rcases (mem_ReachStates ν n k A).mp hA with ⟨hA_sub, hA_ppv, hA_card⟩
      have hA_pv : ∀ j, H2C_parityValid (A j) := fun j => prefixParityValid_parityValid (hA_ppv j)
      have hA_le : ∀ j, ∀ l ∈ A j, ν j + l ≤ k := fun j l hl => by
        have := Finset.mem_range.mp (hA_sub j hl); omega
      have hls := levelShift ν hx δ hδ hδ_inj k (n - totCard A) (n - totCard A) 0 (by omega)
        (Nat.zero_le _) A hA_pv hA_le
      rw [sigmaStep_zero] at hls
      calc ((n.descFactorial (totCard A) : ℕ) : ℂ) * pinWeight ν x δ A *
            mixedInt ν x δ A (n - totCard A) (fun _ => -(k : ℝ) / 2 + 1 / 8)
          = ((n.descFactorial (totCard A) : ℕ) : ℂ) *
            (pinWeight ν x δ A * mixedInt ν x δ A (n - totCard A) (fun _ => -(k : ℝ) / 2 + 1 / 8)) := by ring
        _ = ((n.descFactorial (totCard A) : ℕ) : ℂ) *
            ∑ T ∈ (activeLadders ν A k).powerset.filter (fun T => T.card ≤ n - totCard A),
              (((n - totCard A).descFactorial T.card : ℕ) : ℂ) *
                pinWeight ν x δ (addLevel ν k A T) *
                mixedInt ν x δ (addLevel ν k A T) (n - totCard A - T.card) (fun _ => -(k : ℝ) / 2 - 1 / 8) := by
            rw [hls]
        _ = ∑ T ∈ (activeLadders ν A k).powerset.filter (fun T => T.card ≤ n - totCard A),
              ((n.descFactorial (totCard (addLevel ν k A T)) : ℕ) : ℂ) *
                pinWeight ν x δ (addLevel ν k A T) *
                mixedInt ν x δ (addLevel ν k A T) (n - totCard (addLevel ν k A T)) (fun _ => -(k : ℝ) / 2 - 1 / 8) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have hTsub : T ⊆ activeLadders ν A k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            have hnot : ∀ j ∈ T, (k - ν j) ∉ A j := fun j hj => (Finset.mem_filter.mp (hTsub hj)).2.2.1
            have htc := totCard_addLevel ν k A T hnot
            rw [htc, Nat.sub_add_eq]
            have hdf : ((n.descFactorial (totCard A) : ℕ) : ℂ) *
                (((n - totCard A).descFactorial T.card : ℕ) : ℂ) =
                ((n.descFactorial (totCard A + T.card) : ℕ) : ℂ) := by
              exact_mod_cast descFactorial_mul_descFactorial n (totCard A) T.card
            linear_combination (pinWeight ν x δ (addLevel ν k A T) *
              mixedInt ν x δ (addLevel ν k A T) (n - totCard A - T.card) (fun _ => -(k : ℝ) / 2 - 1 / 8)) * hdf
    rw [Finset.sum_congr rfl hexpand, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => addLevel ν k p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨A, T⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
      rcases hp with ⟨hA, hTsub, hTcard⟩
      rcases (mem_ReachStates ν n k A).mp hA with ⟨hA_sub, hA_ppv, hA_card⟩
      have hnot : ∀ j ∈ T, (k - ν j) ∉ A j := fun j hj => (Finset.mem_filter.mp (hTsub hj)).2.2.1
      rw [mem_ReachStates]
      refine ⟨fun j => ?_, fun j => ?_, ?_⟩
      · intro l hl
        simp only [addLevel] at hl
        split_ifs at hl with hj
        · have hν : ν j ≤ k := (Finset.mem_filter.mp (hTsub hj)).2.1
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · exact Finset.mem_range.mpr (by omega)
          · have := Finset.mem_range.mp (hA_sub j hl'); exact Finset.mem_range.mpr (by omega)
        · have := Finset.mem_range.mp (hA_sub j hl); exact Finset.mem_range.mpr (by omega)
      · simp only [addLevel]
        split_ifs with hj
        · have hact := (Finset.mem_filter.mp (hTsub hj)).2
          exact prefixParityValid_insert (hA_ppv j)
            (fun a ha => by have := Finset.mem_range.mp (hA_sub j ha); omega) hact.2.2
        · exact hA_ppv j
      · rw [totCard_addLevel ν k A T hnot]; omega
    · rintro ⟨A₁, T₁⟩ hp₁ ⟨A₂, T₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp₁ hp₂
      rcases (mem_ReachStates ν n k A₁).mp hp₁.1 with ⟨hsub₁, _, _⟩
      rcases (mem_ReachStates ν n k A₂).mp hp₂.1 with ⟨hsub₂, _, _⟩
      have hA_eq : A₁ = A₂ := by
        funext j; ext l
        have hj := congrFun heq j
        have hmem := Finset.ext_iff.mp hj l
        simp only [addLevel] at hmem
        constructor
        · intro hl1
          have hlt1 : l < k - ν j := Finset.mem_range.mp (hsub₁ j hl1)
          have h1 : l ∈ (if j ∈ T₁ then insert (k - ν j) (A₁ j) else A₁ j) := by
            split_ifs <;> [exact Finset.mem_insert_of_mem hl1; exact hl1]
          have h2 := hmem.mp h1
          split_ifs at h2 with hj2
          · rcases Finset.mem_insert.mp h2 with rfl | hl2
            · omega
            · exact hl2
          · exact h2
        · intro hl2
          have hlt2 : l < k - ν j := Finset.mem_range.mp (hsub₂ j hl2)
          have h2 : l ∈ (if j ∈ T₂ then insert (k - ν j) (A₂ j) else A₂ j) := by
            split_ifs <;> [exact Finset.mem_insert_of_mem hl2; exact hl2]
          have h1 := hmem.mpr h2
          split_ifs at h1 with hj1
          · rcases Finset.mem_insert.mp h1 with rfl | hl1
            · omega
            · exact hl1
          · exact h1
      subst hA_eq
      have hT_eq : T₁ = T₂ := by
        ext j
        have hj := congrFun heq j
        have hmem := Finset.ext_iff.mp hj (k - ν j)
        simp only [addLevel] at hmem
        have hnotA : (k - ν j) ∉ A₁ j := fun h => by
          have := Finset.mem_range.mp (hsub₁ j h); omega
        by_cases h1 : j ∈ T₁ <;> by_cases h2 : j ∈ T₂ <;> simp [h1, h2, hnotA] at hmem ⊢
      subst hT_eq; rfl
    · intro A' hA'
      rcases (mem_ReachStates ν n (k + 1) A').mp hA' with ⟨hA'_sub, hA'_ppv, hA'_card⟩
      let A : Fin N → Finset ℕ := fun j => (A' j).filter (· < k - ν j)
      let T : Finset (Fin N) := Finset.univ.filter fun j => ν j ≤ k ∧ (k - ν j) ∈ A' j
      have hreconstruct : addLevel ν k A T = A' := by
        funext j; ext l
        simp only [addLevel, T, A, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : ν j ≤ k ∧ (k - ν j) ∈ A' j
        · rw [if_pos hj, Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨hl, _⟩)
            · exact hj.2
            · exact hl
          · intro hl
            have hlt' : l < k + 1 - ν j := Finset.mem_range.mp (hA'_sub j hl)
            by_cases heq : l = k - ν j
            · exact Or.inl heq
            · exact Or.inr ⟨hl, by omega⟩
        · rw [if_neg hj, Finset.mem_filter]
          constructor
          · exact fun h => h.1
          · intro hl
            have hlt' : l < k + 1 - ν j := Finset.mem_range.mp (hA'_sub j hl)
            refine ⟨hl, ?_⟩
            by_contra hge
            have hν : ν j ≤ k := by omega
            have heq : l = k - ν j := by omega
            exact hj ⟨hν, heq ▸ hl⟩
      have hTsub : T ⊆ activeLadders ν A k := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨hν, hmem⟩
        simp only [activeLadders, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : (k - ν j) ∉ A j := by simp [A]
        have hA'_eq : A' j = insert (k - ν j) (A j) := by
          have := congrFun hreconstruct j
          simpa [addLevel, hj] using this.symm
        have hAj_pv : H2C_parityValid (A j) := hA'_ppv j (k - ν j)
        have hA'j_pv : H2C_parityValid (insert (k - ν j) (A j)) := by
          rw [← hA'_eq]; exact prefixParityValid_parityValid (hA'_ppv j)
        exact ⟨hν, hnot, parityValid_insert_mod hnot hAj_pv hA'j_pv⟩
      have hnot : ∀ j ∈ T, (k - ν j) ∉ A j := fun j hj => (Finset.mem_filter.mp (hTsub hj)).2.2.1
      have htc : totCard A + T.card = totCard A' := by
        rw [← totCard_addLevel ν k A T hnot, hreconstruct]
      refine ⟨⟨A, T⟩, ?_, hreconstruct⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, hTsub, by omega⟩
      rw [mem_ReachStates]
      exact ⟨fun j l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2,
        fun j => prefixParityValid_filter_lt (hA'_ppv j) (k - ν j), by omega⟩
  -- Induction on `K`.
  intro K
  induction K with
  | zero =>
    have h0 := hstep_sum 0
    rw [ReachStates_zero, Finset.sum_singleton] at h0
    have htc0 : totCard (fun _ : Fin N => (∅ : Finset ℕ)) = 0 := by simp [totCard]
    rw [htc0, Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul, pinWeight_empty, one_mul] at h0
    simpa using h0
  | succ K ih =>
    rw [ih, ← hstep_sum (K + 1)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [poleFreeShift ν hx δ hδ A K (n - totCard A)]

end OMA.P_arxiv_2611_22414_R2_H2_D

/-!
Module D2 for `arxiv-2611.22414.R2.H2`:
Holomorphicity of the perturbed Barnes integral, non-ground-state decay,
ground-state evaluation via `gamma_collision_coefficient` + `grassmann_circleAverage_finset`,
and the main theorem `OMA.R_arxiv_2611_22414_R2.H2`.
-/

namespace OMA.P_arxiv_2611_22414_R2_H2_D2

open OMA.S_arxiv_2611_22414 OMA.R_arxiv_2611_22414_R2
open OMA.P_arxiv_2611_22414_R2_H2 OMA.P_arxiv_2611_22414_R2_H2_B OMA.P_arxiv_2611_22414_R2_H2_D
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology

/-! ### Part 1: Perturbation slopes and holomorphicity of `mixedInt` on `ball 0 (3/2)` -/

/-- Canonical distinct real slopes `s_j = j`. -/
def shapeSlope {N : ℕ} (j : Fin N) : ℝ := (j : ℕ)

/-- Shape perturbation `δ(x, u, j) = (u / log x) * j`. -/
noncomputable def shapeDelta {N : ℕ} (x : ℝ) (u : ℂ) (j : Fin N) : ℂ :=
  (u / (Real.log x : ℂ)) * (shapeSlope j : ℂ)

lemma shapeDelta_norm_lt {N : ℕ} {x : ℝ} (hx : Real.exp (64 * ((N : ℝ) + 1)) < x)
    {u : ℂ} (hu : ‖u‖ ≤ 2) (j : Fin N) :
    ‖shapeDelta x u j‖ < 1 / 32 := by
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
  have hlog : 64 * ((N : ℝ) + 1) < Real.log x := by
    rwa [Real.lt_log_iff_exp_lt (by linarith)]
  have hlog_pos : 0 < Real.log x := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hj_lt : (j : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
  unfold shapeDelta shapeSlope
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le,
    Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hlog_pos]
  nlinarith [norm_nonneg u, Nat.cast_nonneg (α := ℝ) (j : ℕ)]

lemma shapeDelta_diff_norm_ge {N : ℕ} {x : ℝ} (hx : 1 < x)
    {u : ℂ} (hu : ‖u‖ = 1) {i j : Fin N} (hij : i ≠ j) :
    (Real.log x)⁻¹ ≤ ‖shapeDelta x u i - shapeDelta x u j‖ := by
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hdiff : shapeDelta x u i - shapeDelta x u j =
      (u / (Real.log x : ℂ)) * (((shapeSlope i - shapeSlope j : ℝ) : ℂ)) := by
    unfold shapeDelta; push_cast; ring
  rw [hdiff, norm_mul, norm_div, hu, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le,
    Complex.norm_real, Real.norm_eq_abs, one_div]
  have hge1 : (1 : ℝ) ≤ |shapeSlope i - shapeSlope j| := by
    unfold shapeSlope
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((i : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((j : ℕ) + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  calc (Real.log x)⁻¹ = (Real.log x)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.log x)⁻¹ * |shapeSlope i - shapeSlope j| :=
        mul_le_mul_of_nonneg_left hge1 (inv_nonneg.mpr hlog_pos.le)

lemma shapeDelta_diff_norm_lt {N : ℕ} {x : ℝ} (hx : Real.exp (64 * ((N : ℝ) + 1)) < x)
    {u : ℂ} (hu : ‖u‖ ≤ 1) (i j : Fin N) :
    ‖shapeDelta x u i - shapeDelta x u j‖ < 1 / 32 := by
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
  have hlog : 64 * ((N : ℝ) + 1) < Real.log x := by
    rwa [Real.lt_log_iff_exp_lt (by linarith)]
  have hlog_pos : 0 < Real.log x := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hdiff : shapeDelta x u i - shapeDelta x u j =
      (u / (Real.log x : ℂ)) * (((shapeSlope i - shapeSlope j : ℝ) : ℂ)) := by
    unfold shapeDelta; push_cast; ring
  rw [hdiff, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le,
    Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div, div_lt_iff₀ hlog_pos]
  have hi : (i : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
  have hj : (j : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
  have habs : |shapeSlope i - shapeSlope j| ≤ (N : ℝ) := by
    unfold shapeSlope; rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have h1 : ‖u‖ * |shapeSlope i - shapeSlope j| ≤ 1 * (N : ℝ) :=
    mul_le_mul hu habs (abs_nonneg _) zero_le_one
  linarith

lemma shapeDelta_diff_ne_half_int {N : ℕ} {x : ℝ} (hx : Real.exp (64 * ((N : ℝ) + 1)) < x)
    {u : ℂ} (hu : ‖u‖ = 1) (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    shapeDelta x u i - shapeDelta x u j ≠ (r : ℂ) / 2 := by
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
  intro heq
  by_cases hr0 : r = 0
  · subst hr0
    have hge := shapeDelta_diff_norm_ge hx1 hu hij
    rw [heq] at hge
    simp only [Int.cast_zero, zero_div, norm_zero] at hge
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    linarith [inv_pos.mpr hlog_pos]
  · have hlt := shapeDelta_diff_norm_lt hx hu.le i j
    rw [heq, norm_div, Complex.norm_intCast, Complex.norm_ofNat] at hlt
    have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by
      have : (1 : ℤ) ≤ |r| := Int.one_le_abs hr0
      exact_mod_cast this
    linarith

/-- Holomorphicity of the perturbed Barnes integral on `closedBall 0 1` (via Cauchy derivative estimate). -/
theorem diffContOnCl_mixedInt {N : ℕ} (ν : Fin N → ℕ) (n : ℕ) {x : ℝ}
    (hx : Real.exp (64 * ((N : ℝ) + 1)) < x) :
    DiffContOnCl ℂ (fun u : ℂ => mixedInt ν x (shapeDelta x u) (fun _ => ∅) n (fun _ => (1 : ℝ) / 8))
      (Metric.ball 0 1) := by
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
  have hx0 : 0 < x := by linarith
  let g (u : ℂ) (v : Fin n → ℝ) : ℂ :=
    contIntegrand ν x (shapeDelta x u) (fun _ => ∅) n (fun a => (((1 : ℝ) / 8 : ℝ) : ℂ) + (v a : ℂ) * I)
  have hσ_safe : ∀ a : Fin n, ((1 : ℝ) / 8) ≤ 1 / 8 ∧
      ∀ r : ℤ, (1 / 8 : ℝ) ≤ |(1 / 8 : ℝ) - (r : ℝ) / 2| := fun _ => by
    refine ⟨le_rfl, fun r => ?_⟩
    rcases le_or_gt (1 : ℤ) r with hr | hr
    · have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hr
      rw [abs_of_nonneg (by linarith)]; linarith
  -- Uniform bound on `ball 0 2`.
  obtain ⟨C, hC, hbd⟩ := contIntegrand_norm_bound ν (fun _ => ∅) n 1 le_rfl
  have hg_bd : ∀ u ∈ Metric.ball (0 : ℂ) 2, ∀ v : Fin n → ℝ,
      ‖g u v‖ ≤ (C * x ^ ((n : ℝ) / 8)) * ∏ a : Fin n, (1 + (v a) ^ 2)⁻¹ := by
    intro u hu v
    have hu2 : ‖u‖ ≤ 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < 2).le
    have h1 := hbd hx0 (shapeDelta x u) (fun j => (shapeDelta_norm_lt hx hu2 j).le) (fun _ => 1 / 8)
      (fun _ => ⟨by norm_num, le_rfl⟩) (fun a => (hσ_safe a).2) (fun _ _ => by norm_num) v
    have hprod_x : (∏ _a : Fin n, x ^ ((1 : ℝ) / 8)) = x ^ ((n : ℝ) / 8) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hx0.le]
      congr 1; ring
    rw [hprod_x] at h1
    exact h1
  -- Pointwise holomorphicity in `u` on `ball 0 2`.
  have hg_diff : ∀ v : Fin n → ℝ, DifferentiableOn ℂ (fun u => g u v) (Metric.ball 0 2) := by
    intro v u hu
    have hu2 : ‖u‖ ≤ 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < 2).le
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold g contIntegrand
    refine DifferentiableAt.mul ?_ (differentiableAt_const _)
    refine DifferentiableAt.fun_finsetProd fun a _ => DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.fun_finsetProd fun j _ => ?_
    have hP_eq : (fun w : ℂ => H2C_P_ladder (∅ : Finset ℕ) ((ν j : ℂ) / 2 + shapeDelta x w j + ((((1 : ℝ) / 8 : ℝ) : ℂ) + (v a : ℂ) * I))) =
        fun w : ℂ => Complex.Gamma ((ν j : ℂ) / 2 + shapeDelta x w j + ((((1 : ℝ) / 8 : ℝ) : ℂ) + (v a : ℂ) * I)) := by
      funext w; simp [H2C_P_ladder, OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder]
    rw [hP_eq]
    have hG : DifferentiableAt ℂ Complex.Gamma ((ν j : ℂ) / 2 + shapeDelta x u j + ((((1 : ℝ) / 8 : ℝ) : ℂ) + (v a : ℂ) * I)) := by
      refine Complex.differentiableAt_Gamma _ fun r hr => ?_
      have hre := congrArg Complex.re hr
      have hδ_re : |(shapeDelta x u j).re| < 1 / 32 :=
        lt_of_le_of_lt (Complex.abs_re_le_norm _) (shapeDelta_norm_lt hx hu2 j)
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re] at hre
      linarith [(abs_lt.mp hδ_re).1, Nat.cast_nonneg (α := ℝ) (ν j), Nat.cast_nonneg (α := ℝ) r]
    exact hG.comp (f := fun w : ℂ => (ν j : ℂ) / 2 + shapeDelta x w j + ((((1 : ℝ) / 8 : ℝ) : ℂ) + (v a : ℂ) * I))
      u (by unfold shapeDelta; fun_prop)
  -- Differentiability of `u ↦ ∫ v, g u v` at every `u₀ ∈ ball 0 (3/2)`.
  have hInt_diff : DifferentiableOn ℂ (fun u : ℂ => ∫ v : Fin n → ℝ, g u v) (Metric.ball 0 (3 / 2)) := by
    intro u₀ hu₀
    refine DifferentiableAt.differentiableWithinAt ?_
    have hu₀_norm : ‖u₀‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu₀
    let s : Set ℂ := Metric.ball u₀ (1 / 4)
    have hs_mem : s ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ (by norm_num)
    have hs_sub : ∀ u ∈ s, Metric.closedBall u (1 / 4) ⊆ Metric.ball (0 : ℂ) 2 := by
      intro u hu ζ hζ
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hu
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      calc ‖ζ‖ = ‖(ζ - u) + (u - u₀) + u₀‖ := by congr 1; ring
        _ ≤ ‖ζ - u‖ + ‖u - u₀‖ + ‖u₀‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ < 1 / 4 + 1 / 4 + 3 / 2 := by linarith
        _ = 2 := by norm_num
    have hmeas_g : ∀ u ∈ Metric.ball (0 : ℂ) 2, AEStronglyMeasurable (g u) volume := by
      intro u hu
      have hu2 : ‖u‖ ≤ 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < 2).le
      exact (contIntegrand_continuous_on_safe ν hx0 (shapeDelta x u)
        (fun j => (shapeDelta_norm_lt hx hu2 j).le) (fun _ => ∅) n (fun _ => (1 : ℝ) / 8)
        (fun a => (hσ_safe a).1) (fun a => (hσ_safe a).2) (fun _ _ => by norm_num)).aestronglyMeasurable
    have hmeas_ev : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (g u) volume := by
      filter_upwards [hs_mem] with u hu
      exact hmeas_g u (hs_sub u hu (Metric.mem_closedBall_self (by norm_num)))
    have hint_u₀ : Integrable (g u₀) volume := by
      exact contIntegrand_integrable ν hx0 (shapeDelta x u₀)
        (fun j => (shapeDelta_norm_lt hx (by linarith) j).le) (fun _ => ∅) n (fun _ => (1 : ℝ) / 8)
        (fun a => (hσ_safe a).1) (fun a => (hσ_safe a).2) (fun _ _ => by norm_num)
    let F' (u : ℂ) (v : Fin n → ℝ) : ℂ := deriv (fun w => g w v) u
    have hmeas_F' : AEStronglyMeasurable (F' u₀) volume := by
      let seq (k : ℕ) (v : Fin n → ℝ) : ℂ :=
        (g (u₀ + ((k + 5 : ℕ) : ℂ)⁻¹) v - g u₀ v) * ((k + 5 : ℕ) : ℂ)
      have hseq_meas : ∀ k : ℕ, AEStronglyMeasurable (seq k) volume := fun k => by
        have hk_mem : u₀ + ((k + 5 : ℕ) : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 2 := by
          rw [Metric.mem_ball, dist_zero_right]
          have hinv : ‖(((k + 5 : ℕ) : ℂ)⁻¹)‖ ≤ 1 / 5 := by
            rw [norm_inv, Complex.norm_natCast]
            have : (5 : ℝ) ≤ (k + 5 : ℕ) := by exact_mod_cast (show 5 ≤ k + 5 by omega)
            exact (inv_anti₀ (by norm_num) this).trans_eq (by norm_num)
          calc ‖u₀ + ((k + 5 : ℕ) : ℂ)⁻¹‖ ≤ ‖u₀‖ + ‖(((k + 5 : ℕ) : ℂ)⁻¹)‖ := norm_add_le _ _
            _ < 3 / 2 + 1 / 5 := by linarith
            _ < 2 := by norm_num
        exact ((hmeas_g _ hk_mem).sub (hmeas_g u₀ (by rw [Metric.mem_ball, dist_zero_right]; linarith))).mul_const _
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (ae_of_all _ fun v => ?_)
      have hhd : HasDerivAt (fun w => g w v) (F' u₀ v) u₀ :=
        ((hg_diff v).differentiableAt (Metric.isOpen_ball.mem_nhds (by
          rw [Metric.mem_ball, dist_zero_right]; linarith))).hasDerivAt
      have hslope := hasDerivAt_iff_tendsto_slope.mp hhd
      have htend : Tendsto (fun k : ℕ => u₀ + ((k + 5 : ℕ) : ℂ)⁻¹) atTop (𝓝[≠] u₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
        · have h0 : Tendsto (fun k : ℕ => (((k + 5 : ℕ) : ℝ)⁻¹ : ℂ)) atTop (𝓝 (0 : ℂ)) := by
            have hr : Tendsto (fun k : ℕ => ((k + 5 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5))
            simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
          simpa using (tendsto_const_nhds (x := u₀)).add (h0.congr fun k => by push_cast; rfl)
        · simp only [Set.mem_compl_singleton_iff, ne_eq, add_eq_left, inv_eq_zero, Nat.cast_eq_zero]; omega
      refine (hslope.comp htend).congr fun k => ?_
      simp only [Function.comp_apply, slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul, inv_inv, seq]
      ring
    let bound (v : Fin n → ℝ) : ℝ := (4 * C * x ^ ((n : ℝ) / 8)) * ∏ a : Fin n, (1 + (v a) ^ 2)⁻¹
    have hbound_int : Integrable bound volume := by
      refine Integrable.const_mul ?_ _
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod fun _ => integrable_inv_one_add_sq
    have hF'_le : ∀ᵐ v ∂volume, ∀ u ∈ s, ‖F' u v‖ ≤ bound v := ae_of_all _ fun v u hu => by
      have hdc : DiffContOnCl ℂ (fun w => g w v) (Metric.ball u (1 / 4)) := by
        have hsub_cl := hs_sub u hu
        refine ⟨(hg_diff v).mono (Metric.ball_subset_closedBall.trans hsub_cl),
          (hg_diff v).continuousOn.mono (by rw [closure_ball u (by norm_num)]; exact hsub_cl)⟩
      have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
        hdc fun ζ hζ => hg_bd ζ (hs_sub u hu (Metric.sphere_subset_closedBall hζ)) v
      calc ‖F' u v‖ ≤ ((C * x ^ ((n : ℝ) / 8)) * ∏ a : Fin n, (1 + (v a) ^ 2)⁻¹) / (1 / 4) := h1
        _ = bound v := by dsimp [bound]; ring
    have hF'_deriv : ∀ᵐ v ∂volume, ∀ u ∈ s, HasDerivAt (fun w => g w v) (F' u v) u :=
      ae_of_all _ fun v u hu =>
        ((hg_diff v).differentiableAt (Metric.isOpen_ball.mem_nhds
          (hs_sub u hu (Metric.mem_closedBall_self (by norm_num))))).hasDerivAt
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_ev hint_u₀ hmeas_F'
      hF'_le hbound_int hF'_deriv).2.differentiableAt
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) (3 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hM_diff : DifferentiableOn ℂ
      (fun u : ℂ => mixedInt ν x (shapeDelta x u) (fun _ => ∅) n (fun _ => (1 : ℝ) / 8))
      (Metric.ball 0 (3 / 2)) := by
    unfold mixedInt
    exact hInt_diff.const_mul _
  exact ⟨hM_diff.mono (Metric.ball_subset_closedBall.trans hsub),
    hM_diff.continuousOn.mono (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hsub)⟩

/-! ### Part 2: Non-ground-state energy lower bound and `pinWeight` polynomial-log bound -/

/-- Ground-state occupation vector determined by a shell subset `S ⊆ shell`. -/
def gsOcc {N : ℕ} (ν : Fin N → ℕ) (L : ℕ) (S : Finset (Fin N)) (j : Fin N) : ℕ :=
  if j ∈ S then L + 1 - ν j else L - ν j

/-- Ground-state pinned-site configuration determined by `S ⊆ shell`. -/
def gsState {N : ℕ} (ν : Fin N → ℕ) (L : ℕ) (S : Finset (Fin N)) (j : Fin N) : Finset ℕ :=
  Finset.range (gsOcc ν L S j)

lemma levelsBelow_succ {N : ℕ} (ν : Fin N → ℕ) (L : ℕ) :
    levelsBelow ν (L + 1) = levelsBelow ν L + shellSize ν L := by
  unfold levelsBelow shellSize
  have hpart : ∀ j : Fin N, L + 1 - ν j = (L - ν j) + (if ν j ≤ L then 1 else 0) := fun j => by
    split_ifs <;> omega
  simp_rw [hpart, Finset.sum_add_distrib]
  simp

lemma gsOcc_properties {N n L : ℕ} {ν : Fin N → ℕ}
    (hlo : levelsBelow ν L < n) (_hhi : n ≤ levelsBelow ν (L + 1))
    {S : Finset (Fin N)}
    (hS : S ∈ (Finset.univ.filter (fun j : Fin N => ν j ≤ L)).powersetCard (n - levelsBelow ν L)) :
    (∑ j : Fin N, gsOcc ν L S j) = n ∧
    (∀ j : Fin N, L - ν j ≤ gsOcc ν L S j ∧ gsOcc ν L S j ≤ L + 1 - ν j) ∧
    gsState ν L S ∈ ReachStates ν n (L + 1) ∧
    totCard (gsState ν L S) = n := by
  rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
  have hocc : ∀ j : Fin N, gsOcc ν L S j = (L - ν j) + (if j ∈ S then 1 else 0) := fun j => by
    unfold gsOcc
    split_ifs with hj
    · have hν : ν j ≤ L := (Finset.mem_filter.mp (hSsub hj)).2
      omega
    · omega
  have hsum : (∑ j : Fin N, gsOcc ν L S j) = n := by
    simp_rw [hocc, Finset.sum_add_distrib]
    change levelsBelow ν L + (∑ j : Fin N, if j ∈ S then 1 else 0) = n
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    omega
  have hfill : ∀ j : Fin N, L - ν j ≤ gsOcc ν L S j ∧ gsOcc ν L S j ≤ L + 1 - ν j := fun j => by
    unfold gsOcc; split_ifs <;> omega
  have htc : totCard (gsState ν L S) = n := by
    unfold totCard gsState
    simpa only [Finset.card_range] using hsum
  have hmem : gsState ν L S ∈ ReachStates ν n (L + 1) := by
    rw [mem_ReachStates]
    refine ⟨fun j => Finset.range_mono (hfill j).2, fun j => prefixParityValid_range _, htc.le⟩
  exact ⟨hsum, hfill, hmem, htc⟩

/-- Energy optimality & uniqueness of ground states among all `A ∈ ReachStates ν n (L + 1)`. -/
lemma energy_bound_of_ReachStates {N n L : ℕ} {ν e : Fin N → ℕ}
    (he : ∑ j, e j = n) (hlo : levelsBelow ν L < n) (_hhi : n ≤ levelsBelow ν (L + 1))
    (hfill : ∀ j, L - ν j ≤ e j ∧ e j ≤ L + 1 - ν j)
    {A : Fin N → Finset ℕ} (hA : A ∈ ReachStates ν n (L + 1)) :
    let Emin : ℕ := ∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)
    Emin ≤ totEnergy ν A + (n - totCard A) * L ∧
    (totCard A = n → totEnergy ν A = Emin →
      ∃ S ∈ (Finset.univ.filter (fun j : Fin N => ν j ≤ L)).powersetCard (n - levelsBelow ν L),
        A = gsState ν L S) := by
  classical
  dsimp only
  rcases (mem_ReachStates ν n (L + 1) A).mp hA with ⟨hA_sub, _, hA_card⟩
  -- For ANY `B : Fin N → Finset ℕ` with `∀ j, B j ⊆ range (L + 1 - ν j)` and `totCard B ≤ n`:
  -- `totEnergy ν B + (n - totCard B) * L + ∑ j, ∑ l ∈ B j, (L - (ν j + l)) = n * L`.
  have hbalance : ∀ B : Fin N → Finset ℕ, (∀ j, B j ⊆ Finset.range (L + 1 - ν j)) → totCard B ≤ n →
      totEnergy ν B + (n - totCard B) * L + (∑ j : Fin N, ∑ l ∈ B j, (L - (ν j + l))) = n * L := by
    intro B hB_sub hB_card
    have hsum1 : totEnergy ν B + (∑ j : Fin N, ∑ l ∈ B j, (L - (ν j + l))) = totCard B * L := by
      unfold totEnergy totCard
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ l ∈ B j, (ν j + l) + (L - (ν j + l)) = L := fun l hl => by
        have := Finset.mem_range.mp (hB_sub j hl); omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have h2 : totCard B * L + (n - totCard B) * L = n * L := by
      rw [← add_mul, Nat.add_sub_of_le hB_card]
    omega
  have hEmin_bal : (∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)) +
      (∑ j : Fin N, ∑ l ∈ Finset.range (L - ν j), (L - (ν j + l))) = n * L := by
    have hb := hbalance (fun j => Finset.range (e j)) (fun j => Finset.range_mono (hfill j).2)
      (by simp [totCard, he])
    have htc : totCard (fun j => Finset.range (e j)) = n := by simp [totCard, he]
    rw [htc, Nat.sub_self, zero_mul, add_zero] at hb
    have hdrop : ∀ j : Fin N, (∑ l ∈ Finset.range (e j), (L - (ν j + l))) =
        ∑ l ∈ Finset.range (L - ν j), (L - (ν j + l)) := fun j => by
      symm
      refine Finset.sum_subset (Finset.range_mono (hfill j).1) fun l hl hnot => ?_
      have h1 := Finset.mem_range.mp hl
      have h2 := (hfill j).2
      rw [Finset.mem_range] at hnot
      omega
    simpa [totEnergy, hdrop] using hb
  have hA_bal := hbalance A hA_sub hA_card
  have hdef_le : ∀ j : Fin N, (∑ l ∈ A j, (L - (ν j + l))) ≤
      ∑ l ∈ Finset.range (L - ν j), (L - (ν j + l)) := fun j => by
    have hfilt : (∑ l ∈ A j, (L - (ν j + l))) =
        ∑ l ∈ (A j).filter (· < L - ν j), (L - (ν j + l)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot => ?_
      have h1 := Finset.mem_range.mp (hA_sub j hl)
      simp only [Finset.mem_filter, hl, true_and] at hnot
      omega
    rw [hfilt]
    refine Finset.sum_le_sum_of_subset fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
  have hsum_def_le : (∑ j : Fin N, ∑ l ∈ A j, (L - (ν j + l))) ≤
      ∑ j : Fin N, ∑ l ∈ Finset.range (L - ν j), (L - (ν j + l)) :=
    Finset.sum_le_sum fun j _ => hdef_le j
  refine ⟨by omega, fun hcard_eq henergy_eq => ?_⟩
  have hsum_def_eq : (∑ j : Fin N, ∑ l ∈ A j, (L - (ν j + l))) =
      ∑ j : Fin N, ∑ l ∈ Finset.range (L - ν j), (L - (ν j + l)) := by
    rw [hcard_eq, Nat.sub_self, zero_mul, add_zero, henergy_eq] at hA_bal
    omega
  have hper_eq : ∀ j : Fin N, (∑ l ∈ A j, (L - (ν j + l))) =
      ∑ l ∈ Finset.range (L - ν j), (L - (ν j + l)) := fun j =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hdef_le i)).mp hsum_def_eq j (Finset.mem_univ j)
  have hbelow_sub : ∀ j : Fin N, Finset.range (L - ν j) ⊆ A j := by
    intro j l hl
    by_contra hnot
    have hfilt_sub : (A j).filter (· < L - ν j) ⊆ (Finset.range (L - ν j)).erase l := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haA, halt⟩
      exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ haA), Finset.mem_range.mpr halt⟩
    have hlt_l : 0 < L - (ν j + l) := by have := Finset.mem_range.mp hl; omega
    have h1 : (∑ a ∈ A j, (L - (ν j + a))) ≤ ∑ a ∈ (Finset.range (L - ν j)).erase l, (L - (ν j + a)) := by
      have hfilt : (∑ a ∈ A j, (L - (ν j + a))) =
          ∑ a ∈ (A j).filter (· < L - ν j), (L - (ν j + a)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnota => ?_
        have := Finset.mem_range.mp (hA_sub j ha)
        simp only [Finset.mem_filter, ha, true_and] at hnota
        omega
      rw [hfilt]
      exact Finset.sum_le_sum_of_subset hfilt_sub
    have h2 := Finset.add_sum_erase (Finset.range (L - ν j)) (fun a => L - (ν j + a)) hl
    have h3 := hper_eq j
    omega
  let S : Finset (Fin N) := Finset.univ.filter fun j => ν j ≤ L ∧ (L - ν j) ∈ A j
  have hA_eq : A = gsState ν L S := by
    funext j; ext l
    simp only [gsState, gsOcc, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : ν j ≤ L ∧ (L - ν j) ∈ A j
    · rw [if_pos hj, Finset.mem_range]
      constructor
      · intro hl; exact Finset.mem_range.mp (hA_sub j hl)
      · intro hlt
        by_cases heq : l = L - ν j
        · exact heq ▸ hj.2
        · exact hbelow_sub j (Finset.mem_range.mpr (by omega))
    · rw [if_neg hj, Finset.mem_range]
      constructor
      · intro hl
        have hlt := Finset.mem_range.mp (hA_sub j hl)
        by_contra hge
        have hν : ν j ≤ L := by omega
        have heq : l = L - ν j := by omega
        exact hj ⟨hν, heq ▸ hl⟩
      · intro hlt; exact hbelow_sub j (Finset.mem_range.mpr hlt)
  refine ⟨S, ?_, hA_eq⟩
  rw [Finset.mem_powersetCard]
  refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩, ?_⟩
  have hsum_gs : (∑ j : Fin N, gsOcc ν L S j) = n := by
    have := hcard_eq
    rw [hA_eq] at this
    simpa [totCard, gsState] using this
  have hocc : ∀ j : Fin N, gsOcc ν L S j = (L - ν j) + (if j ∈ S then 1 else 0) := fun j => by
    unfold gsOcc; split_ifs with hj
    · have hν : ν j ≤ L := (Finset.mem_filter.mp hj).2.1; omega
    · omega
  simp_rw [hocc, Finset.sum_add_distrib] at hsum_gs
  change levelsBelow ν L + (∑ j : Fin N, if j ∈ S then 1 else 0) = n at hsum_gs
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id] at hsum_gs
  omega

/-- Lower bound `‖sin(π z)‖ ≥ 2 ‖z‖` for `|z.re| ≤ 1/2`. -/
lemma norm_sin_pi_ge {z : ℂ} (hre : |z.re| ≤ 1 / 2) :
    2 * ‖z‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
  have hsq := norm_sin_sq_eq ((Real.pi : ℂ) * z)
  have hre' : ((Real.pi : ℂ) * z).re = Real.pi * z.re := by simp
  have him' : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
  rw [hre', him'] at hsq
  have hsin_re : 2 * |z.re| ≤ |Real.sin (Real.pi * z.re)| := by
    have h0 : 0 ≤ Real.pi * |z.re| := by positivity
    have h1 : Real.pi * |z.re| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h2 := Real.mul_le_sin h0 h1
    have h3 : 2 / Real.pi * (Real.pi * |z.re|) = 2 * |z.re| := by field_simp [Real.pi_ne_zero]
    rw [h3] at h2
    rcases le_or_gt 0 z.re with hz | hz
    · rw [abs_of_nonneg hz] at h2 ⊢
      exact h2.trans (le_abs_self _)
    · rw [abs_of_neg hz] at h2 ⊢
      rw [mul_neg Real.pi, Real.sin_neg] at h2
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hsinh_im : 2 * |z.im| ≤ |Real.sinh (Real.pi * z.im)| := by
    have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
      rw [Real.sinh_eq]
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h2 : Real.exp (-t) ≤ 1 - t / (1 + t) := by
        have hpos : 0 < 1 + t := by linarith
        have h3 : 1 + t ≤ Real.exp t := h1
        rw [Real.exp_neg]
        have h4 : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ hpos h3
        have h5 : (1 + t)⁻¹ = 1 - t / (1 + t) := by field_simp [hpos.ne']; ring
        linarith
      -- Even simpler: `Real.sinh t ≥ t` from `exp t ≥ 1 + t + t^2/2`? Or `exp (-t) ≤ 1` and `exp t - exp (-t) ≥ 2t`?
      -- Wait: `Real.add_one_le_exp (-t)` gives `1 - t ≤ exp (-t)` (wrong direction!).
      -- Instead: `exp t * exp (-t) = 1`, so `exp t - exp (-t) - 2t = (exp t - 1)^2 / exp t`? Wait:
      -- Check `t = 0`: `sinh 0 = 0`; `exp t ≥ 1 + t + t^2 / 2`? Let's use `Real.sum_le_exp_of_nonneg`!
      have hexp2 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
        have h := Real.sum_le_exp_of_nonneg ht 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hpos : 0 < Real.exp t := Real.exp_pos t
      rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hmul : (Real.exp t)⁻¹ * Real.exp t = 1 := inv_mul_cancel₀ hpos.ne'
      have hstep : (t * 2) * Real.exp t ≤ (Real.exp t - (Real.exp t)⁻¹) * Real.exp t := by
        rw [sub_mul, hmul]
        nlinarith [sq_nonneg t]
      exact le_of_mul_le_mul_right hstep hpos
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    rcases le_or_gt 0 z.im with hz | hz
    · rw [abs_of_nonneg hz]
      calc 2 * z.im ≤ Real.pi * z.im := by nlinarith
        _ ≤ Real.sinh (Real.pi * z.im) := hsinh_ge _ (by positivity)
        _ ≤ |Real.sinh (Real.pi * z.im)| := le_abs_self _
    · rw [abs_of_neg hz]
      have h1 : 2 * (-z.im) ≤ Real.sinh (Real.pi * (-z.im)) := by
        calc 2 * (-z.im) ≤ Real.pi * (-z.im) := by nlinarith
          _ ≤ Real.sinh (Real.pi * (-z.im)) := hsinh_ge _ (by nlinarith [Real.pi_pos])
      rw [mul_neg Real.pi, Real.sinh_neg] at h1
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hsq_le : (2 * ‖z‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
    rw [hsq, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    have h1 : (2 * |z.re|) ^ 2 ≤ Real.sin (Real.pi * z.re) ^ 2 := by
      rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hsin_re 2
    have h2 : (2 * |z.im|) ^ 2 ≤ Real.sinh (Real.pi * z.im) ^ 2 := by
      rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) hsinh_im 2
    have hre_sq : |z.re| ^ 2 = z.re * z.re := by rw [sq_abs, sq]
    have him_sq : |z.im| ^ 2 = z.im * z.im := by rw [sq_abs, sq]
    nlinarith
  nlinarith [norm_nonneg z, norm_nonneg (Complex.sin ((Real.pi : ℂ) * z))]

/-- Polynomial-in-`log x` uniform norm bound on `pinWeight ν x (shapeDelta x u) A` for `u ∈ sphere 0 1`. -/
lemma pinWeight_norm_bound {N L : ℕ} (ν : Fin N → ℕ) (A : Fin N → Finset ℕ)
    (hA_sub : ∀ j, A j ⊆ Finset.range (L + 1 - ν j)) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ {x : ℝ}, Real.exp (64 * ((N : ℝ) + 1)) < x →
      ∀ u ∈ Metric.sphere (0 : ℂ) 1,
        ‖pinWeight ν x (shapeDelta x u) A‖ ≤ C * x ^ (-(totEnergy ν A : ℝ) / 2) * (Real.log x) ^ M := by
  classical
  -- Step 1: Bound `‖Gamma (w)‖` for `w = (q : ℂ)/2 + (δ i - δ j)` (`i ≠ j`) by `CG * (log x)^K_G`.
  let Mν : ℕ := (∑ j : Fin N, ν j) + L + 2
  let KG : ℕ := L + 2
  have hG_Icc : ∀ M : ℝ, 1 ≤ M → ∃ C > 0, ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ M → Real.Gamma σ ≤ C := fun M hM => by
    refine ⟨4 * (Real.Gamma 1 + Real.Gamma (M + 1)), ?_, fun σ hσ1 hσ2 => ?_⟩
    · have h1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1)
      have h2 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < M + 1)
      positivity
    · have hσpos : 0 < σ := by linarith
      have hrec : Real.Gamma (σ + 1) = σ * Real.Gamma σ := Real.Gamma_add_one hσpos.ne'
      have hle := Real_Gamma_le_on_Icc (by linarith : 1 ≤ σ + 1) (by linarith : σ + 1 ≤ M + 1)
      nlinarith [Real.Gamma_pos_of_pos hσpos]
  obtain ⟨CG_top, hCG_top_pos, hCG_top⟩ := hG_Icc ((Mν : ℝ) + (KG : ℝ) + 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) Mν, Nat.cast_nonneg (α := ℝ) KG])
  obtain ⟨CG_one, hCG_one_pos, hCG_one⟩ := hG_Icc ((L : ℝ) + 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hG_cross_bd : ∀ {x : ℝ} (hx : Real.exp (64 * ((N : ℝ) + 1)) < x)
      {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) (i j : Fin N) (hij : i ≠ j) (l : ℕ) (hl : l ∈ A j),
      ‖Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)‖ ≤
        (CG_top * 4 ^ KG) * (Real.log x) ^ KG := by
    intro x hx u hu i j hij l hl
    have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
    have hlog1 : 1 < Real.log x := by
      have : 64 * ((N : ℝ) + 1) < Real.log x := (Real.lt_log_iff_exp_lt (by linarith : 0 < x)).mpr hx
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    let w : ℂ := (ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l
    have hw_eq : w = (((ν i : ℤ) - ((ν j : ℤ) + (l : ℤ)) : ℤ) : ℂ) / 2 +
        (shapeDelta x u i - shapeDelta x u j) := by
      unfold w pinVal; push_cast; ring
    have hνl : ν j + l ≤ L := by have := Finset.mem_range.mp (hA_sub j hl); omega
    have hνi_le : (ν i : ℝ) ≤ Mν := by
      have : ν i ≤ ∑ r : Fin N, ν r :=
        Finset.single_le_sum (f := fun r : Fin N => ν r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast (show ν i ≤ Mν by dsimp [Mν]; omega)
    have hδ_lt : ‖shapeDelta x u i - shapeDelta x u j‖ < 1 / 32 :=
      shapeDelta_diff_norm_lt hx hu_norm.le i j
    have hδ_ge : (Real.log x)⁻¹ ≤ ‖shapeDelta x u i - shapeDelta x u j‖ :=
      shapeDelta_diff_norm_ge hx1 hu_norm hij
    have hfac_ge : ∀ r < KG, (4 * Real.log x)⁻¹ ≤ ‖w + (r : ℂ)‖ := fun r _ => by
      let q : ℤ := (ν i : ℤ) - ((ν j : ℤ) + (l : ℤ)) + 2 * (r : ℤ)
      have hwr : w + (r : ℂ) = (q : ℂ) / 2 + (shapeDelta x u i - shapeDelta x u j) := by
        rw [hw_eq]; dsimp [q]; push_cast; ring
      rw [hwr]
      by_cases hq0 : q = 0
      · rw [hq0]; simp only [Int.cast_zero, zero_div, zero_add]
        calc (4 * Real.log x)⁻¹ ≤ (Real.log x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
          _ ≤ ‖shapeDelta x u i - shapeDelta x u j‖ := hδ_ge
      · have hq1 : (1 : ℝ) / 2 ≤ |(q : ℝ) / 2| := by
          have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
          have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast this
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hre_ge : 1 / 4 ≤ |((q : ℂ) / 2 + (shapeDelta x u i - shapeDelta x u j)).re| := by
          have hre' : ((q : ℂ) / 2 + (shapeDelta x u i - shapeDelta x u j)).re =
              (q : ℝ) / 2 + (shapeDelta x u i - shapeDelta x u j).re := by simp
          rw [hre']
          have hδre : |(shapeDelta x u i - shapeDelta x u j).re| < 1 / 32 :=
            lt_of_le_of_lt (Complex.abs_re_le_norm _) hδ_lt
          have htri := abs_add_le ((q : ℝ) / 2 + (shapeDelta x u i - shapeDelta x u j).re)
            (-(shapeDelta x u i - shapeDelta x u j).re)
          simp only [add_neg_cancel_right, abs_neg] at htri
          linarith
        calc (4 * Real.log x)⁻¹ ≤ (1 / 4 : ℝ) := by
              rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
          _ ≤ |((q : ℂ) / 2 + (shapeDelta x u i - shapeDelta x u j)).re| := hre_ge
          _ ≤ ‖(q : ℂ) / 2 + (shapeDelta x u i - shapeDelta x u j)‖ := Complex.abs_re_le_norm _
    have hrec := Gamma_mul_prod_add w KG fun r hr => by
      intro h0
      have h1 := hfac_ge r hr
      rw [h0, norm_zero] at h1
      have : (0 : ℝ) < (4 * Real.log x)⁻¹ := by positivity
      linarith
    have hprod_ge : ((4 * Real.log x)⁻¹) ^ KG ≤ ‖∏ r ∈ Finset.range KG, (w + (r : ℂ))‖ := by
      rw [norm_prod]
      calc ((4 * Real.log x)⁻¹) ^ KG = ∏ _r ∈ Finset.range KG, (4 * Real.log x)⁻¹ := by simp
        _ ≤ ∏ r ∈ Finset.range KG, ‖w + (r : ℂ)‖ :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun r hr => hfac_ge r (Finset.mem_range.mp hr)
    have hre_top : 1 / 4 ≤ (w + (KG : ℂ)).re ∧ (w + (KG : ℂ)).re ≤ Mν + KG + 2 := by
      have hre' : (w + (KG : ℂ)).re =
          ((ν i : ℝ) - ((ν j : ℝ) + (l : ℝ))) / 2 + ((shapeDelta x u i).re - (shapeDelta x u j).re) + (KG : ℝ) := by
        rw [hw_eq]; simp
      have hδre : |(shapeDelta x u i).re - (shapeDelta x u j).re| < 1 / 32 := by
        simpa only [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm _) hδ_lt
      have hνl' : (ν j : ℝ) + (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast hνl
      rw [hre']
      constructor
      · dsimp [KG]; rw [Nat.cast_add, Nat.cast_ofNat]
        linarith [(abs_lt.mp hδre).1, Nat.cast_nonneg (α := ℝ) (ν i)]
      · linarith [(abs_lt.mp hδre).2, Nat.cast_nonneg (α := ℝ) (ν j), Nat.cast_nonneg (α := ℝ) l]
    have hnum : ‖Complex.Gamma (w + (KG : ℂ))‖ ≤ CG_top :=
      (norm_Gamma_le_Gamma_re (by linarith)).trans (hCG_top _ hre_top.1 hre_top.2)
    have hprod_pos : 0 < ‖∏ r ∈ Finset.range KG, (w + (r : ℂ))‖ :=
      lt_of_lt_of_le (by positivity) hprod_ge
    have hnorm_eq : ‖Complex.Gamma w‖ = ‖Complex.Gamma (w + (KG : ℂ))‖ / ‖∏ r ∈ Finset.range KG, (w + (r : ℂ))‖ := by
      rw [eq_div_iff hprod_pos.ne', ← norm_mul, hrec]
    rw [hnorm_eq]
    calc ‖Complex.Gamma (w + (KG : ℂ))‖ / ‖∏ r ∈ Finset.range KG, (w + (r : ℂ))‖
        ≤ CG_top / ((4 * Real.log x)⁻¹) ^ KG :=
          div_le_div₀ hCG_top_pos.le hnum (by positivity) hprod_ge
      _ = (CG_top * 4 ^ KG) * (Real.log x) ^ KG := by
          rw [inv_pow, div_inv_eq_mul, mul_pow]; ring
  -- Step 2: Bound `‖pairWeight (pinVal j l₂ - pinVal i l₁)‖` for `i < j` by `Cpw * Real.log x`.
  let Bpw : ℝ := (L : ℝ) + 2
  let Cpw : ℝ := Bpw * Real.exp (Real.pi * (1 / 32)) * 2
  have hpw_cross_bd : ∀ {x : ℝ} (hx : Real.exp (64 * ((N : ℝ) + 1)) < x)
      {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) (i j : Fin N) (hij : i ≠ j)
      (l₁ : ℕ) (hl₁ : l₁ ∈ A i) (l₂ : ℕ) (hl₂ : l₂ ∈ A j),
      ‖pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)‖ ≤
        Cpw * Real.log x := by
    intro x hx u hu i j hij l₁ hl₁ l₂ hl₂
    have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
    have hlog1 : 1 < Real.log x := by
      have : 64 * ((N : ℝ) + 1) < Real.log x := (Real.lt_log_iff_exp_lt (by linarith : 0 < x)).mpr hx
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    let w : ℂ := pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁
    let q : ℤ := ((ν i : ℤ) + (l₁ : ℤ)) - ((ν j : ℤ) + (l₂ : ℤ))
    let ζ : ℂ := shapeDelta x u i - shapeDelta x u j
    have hw_eq : w = (q : ℂ) / 2 + ζ := by unfold w pinVal; dsimp [q, ζ]; push_cast; ring
    have hζ_lt : ‖ζ‖ < 1 / 32 := shapeDelta_diff_norm_lt hx hu_norm.le i j
    have hζ_ge : (Real.log x)⁻¹ ≤ ‖ζ‖ := shapeDelta_diff_norm_ge hx1 hu_norm hij
    have h1 : ν i + l₁ ≤ L := by have := Finset.mem_range.mp (hA_sub i hl₁); omega
    have h2 : ν j + l₂ ≤ L := by have := Finset.mem_range.mp (hA_sub j hl₂); omega
    have hw_norm : ‖w‖ ≤ Bpw := by
      rw [hw_eq]
      have hq_le : |(q : ℝ)| ≤ (L : ℝ) := by
        dsimp [q]; push_cast; rw [abs_le]
        have h1' : (ν i : ℝ) + (l₁ : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
        have h2' : (ν j : ℝ) + (l₂ : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ν i), Nat.cast_nonneg (α := ℝ) l₁,
          Nat.cast_nonneg (α := ℝ) (ν j), Nat.cast_nonneg (α := ℝ) l₂]
      calc ‖(q : ℂ) / 2 + ζ‖ ≤ ‖(q : ℂ) / 2‖ + ‖ζ‖ := norm_add_le _ _
        _ = |(q : ℝ)| / 2 + ‖ζ‖ := by rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat]
        _ ≤ Bpw := by dsimp [Bpw]; linarith
    have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ≤ Real.exp (Real.pi * (1 / 32)) := by
      have hsq := norm_sin_sq_eq ((Real.pi : ℂ) * w)
      have him : ((Real.pi : ℂ) * w).im = Real.pi * ζ.im := by rw [hw_eq]; simp
      have hζim : |ζ.im| ≤ 1 / 32 := (Complex.abs_im_le_norm ζ).trans hζ_lt.le
      have hsinh_le : |Real.sinh (Real.pi * ζ.im)| ≤ Real.sinh (Real.pi * (1 / 32)) := by
        have habs : |Real.pi * ζ.im| ≤ Real.pi * (1 / 32) := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
        rcases le_or_gt 0 (Real.pi * ζ.im) with h0 | h0
        · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0)]
          exact Real.sinh_le_sinh.mpr (by rwa [abs_of_nonneg h0] at habs)
        · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr h0.le), ← Real.sinh_neg]
          exact Real.sinh_le_sinh.mpr (by rw [abs_of_neg h0] at habs; linarith)
      have hsq_le : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 ≤ Real.exp (Real.pi * (1 / 32)) ^ 2 := by
        rw [hsq, him]
        have hsin1 := Real.sin_sq_le_one (((Real.pi : ℂ) * w).re)
        have hsh_sq : Real.sinh (Real.pi * ζ.im) ^ 2 ≤ Real.sinh (Real.pi * (1 / 32)) ^ 2 := by
          rw [← sq_abs (Real.sinh (Real.pi * ζ.im))]
          exact pow_le_pow_left₀ (abs_nonneg _) hsinh_le 2
        have hch : 1 + Real.sinh (Real.pi * (1 / 32)) ^ 2 = Real.cosh (Real.pi * (1 / 32)) ^ 2 := by
          linarith [Real.cosh_sq (Real.pi * (1 / 32))]
        have hch_le : Real.cosh (Real.pi * (1 / 32)) ≤ Real.exp (Real.pi * (1 / 32)) := by
          rw [Real.cosh_eq]
          have : Real.exp (-(Real.pi * (1 / 32))) ≤ Real.exp (Real.pi * (1 / 32)) :=
            Real.exp_le_exp.mpr (by linarith [Real.pi_pos])
          linarith
        have hch_sq : Real.cosh (Real.pi * (1 / 32)) ^ 2 ≤ Real.exp (Real.pi * (1 / 32)) ^ 2 :=
          pow_le_pow_left₀ (Real.cosh_pos _).le hch_le 2
        linarith
      nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * w)), Real.exp_pos (Real.pi * (1 / 32))]
    have hcos_ge : (2 * Real.log x)⁻¹ ≤ ‖Complex.cos ((Real.pi : ℂ) * w)‖ := by
      rcases Int.even_or_odd q with ⟨k, hq_eq⟩ | ⟨k, hq_eq⟩
      · have hre_w : w.re = (k : ℝ) + ζ.re := by rw [hw_eq, hq_eq]; simp
        have hζre : |ζ.re| < 1 / 32 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hζ_lt
        have hdist : ∀ r : ℤ, (1 / 4 : ℝ) ≤ |w.re - ((r : ℝ) + 1 / 2)| := fun r => by
          rw [hre_w]
          have hEq : (k : ℝ) + ζ.re - ((r : ℝ) + 1 / 2) = (((k - r : ℤ) : ℝ) - 1 / 2) + ζ.re := by
            push_cast; ring
          rw [hEq]
          have htri := abs_add_le ((((k - r : ℤ) : ℝ) - 1 / 2) + ζ.re) (-ζ.re)
          simp only [add_neg_cancel_right, abs_neg] at htri
          have hhalf : (1 / 2 : ℝ) ≤ |((k - r : ℤ) : ℝ) - 1 / 2| := by
            rcases le_or_gt (1 : ℤ) (k - r) with hm | hm
            · have hm' : (1 : ℝ) ≤ ((k - r : ℤ) : ℝ) := by exact_mod_cast hm
              rw [abs_of_nonneg (by linarith)]; linarith
            · have hm' : ((k - r : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hm
              rw [abs_of_nonpos (by linarith)]; linarith
          linarith
        have hcos_re := norm_cos_pi_ge_of_dist_half_int (by norm_num : (0 : ℝ) < 1 / 4) le_rfl hdist
        have hsq := norm_cos_sq_eq ((Real.pi : ℂ) * w)
        have hre_pi : ((Real.pi : ℂ) * w).re = Real.pi * w.re := by simp
        rw [hre_pi] at hsq
        have hge_half : (1 / 2 : ℝ) ≤ ‖Complex.cos ((Real.pi : ℂ) * w)‖ := by
          have : (1 / 2 : ℝ) ^ 2 ≤ Real.cos (Real.pi * w.re) ^ 2 := by
            rw [← sq_abs (Real.cos _)]
            exact pow_le_pow_left₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ |Real.cos (Real.pi * w.re)|) 2
          nlinarith [sq_nonneg (Real.sinh ((Real.pi : ℂ) * w).im), norm_nonneg (Complex.cos ((Real.pi : ℂ) * w))]
        calc (2 * Real.log x)⁻¹ ≤ (1 / 2 : ℝ) := by
              rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
          _ ≤ ‖Complex.cos ((Real.pi : ℂ) * w)‖ := hge_half
      · have harg : (Real.pi : ℂ) * w = ((Real.pi : ℂ) * ζ + (Real.pi : ℂ) / 2) + (k : ℂ) * (Real.pi : ℂ) := by
          rw [hw_eq, hq_eq]; push_cast; ring
        have hkpi : (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [harg, Complex.cos_add, hkpi, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.sin_int_mul_pi, Complex.ofReal_zero, mul_zero, sub_zero, Complex.cos_add_pi_div_two,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.abs_cos_int_mul_pi, mul_one]
        have hζre : |ζ.re| ≤ 1 / 2 := ((Complex.abs_re_le_norm _).trans hζ_lt.le).trans (by norm_num)
        calc (2 * Real.log x)⁻¹ ≤ 2 * (Real.log x)⁻¹ := by
              rw [mul_inv, inv_eq_one_div]; nlinarith [inv_pos.mpr (by linarith : 0 < Real.log x)]
          _ ≤ 2 * ‖ζ‖ := by gcongr
          _ ≤ ‖Complex.sin ((Real.pi : ℂ) * ζ)‖ := norm_sin_pi_ge hζre
    unfold pairWeight
    rw [Complex.tan_eq_sin_div_cos, norm_mul, norm_neg, norm_div]
    calc ‖w‖ * (‖Complex.sin ((Real.pi : ℂ) * w)‖ / ‖Complex.cos ((Real.pi : ℂ) * w)‖)
        ≤ Bpw * (Real.exp (Real.pi * (1 / 32)) / (2 * Real.log x)⁻¹) := by
          gcongr
      _ = Cpw * Real.log x := by
          dsimp [Cpw]; rw [div_inv_eq_mul]; ring
  -- Step 3: Assemble all 4 factors of `pinWeight`.
  let M1 : ℕ := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (A j).card * KG
  let M2 : ℕ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (A i).card * (A j).card
  let C1 : ℝ := (Real.exp (N : ℝ) * CG_one) ^ totCard A
  let C2 : ℝ := max ‖ownWeight A‖ 1
  let C3 : ℝ := ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (CG_top * 4 ^ KG) ^ (A j).card
  let C4 : ℝ := ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Cpw ^ ((A i).card * (A j).card)
  refine ⟨C1 * C2 * C3 * C4, M1 + M2, by positivity, fun {x} hx u hu => ?_⟩
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  unfold pinWeight
  rw [norm_mul, norm_mul, norm_mul]
  -- Bound factor 1
  have hB1 : ‖∏ j : Fin N, ∏ l ∈ A j, (x : ℂ) ^ pinVal ν (shapeDelta x u) j l *
        Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)‖ ≤
      C1 * x ^ (-(totEnergy ν A : ℝ) / 2) := by
    rw [norm_prod]
    have hper : ∀ (j : Fin N) (l : ℕ), l ∈ A j →
        ‖(x : ℂ) ^ pinVal ν (shapeDelta x u) j l * Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)‖ ≤
        (Real.exp (N : ℝ) * CG_one) * x ^ (-((ν j + l : ℕ) : ℝ) / 2) := fun j l hl => by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre_p : (pinVal ν (shapeDelta x u) j l).re = -((ν j + l : ℕ) : ℝ) / 2 - (shapeDelta x u j).re := by
        unfold pinVal; push_cast; simp
      have hδ_re : (shapeDelta x u j).re = u.re / Real.log x * (j : ℝ) := by
        unfold shapeDelta shapeSlope
        have : (u / (Real.log x : ℂ)) * (((j : ℕ) : ℝ) : ℂ) = u * (((j : ℝ) / Real.log x : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      have hx_pow : x ^ (pinVal ν (shapeDelta x u) j l).re ≤ Real.exp (N : ℝ) * x ^ (-((ν j + l : ℕ) : ℝ) / 2) := by
        rw [hre_p, sub_eq_add_neg, Real.rpow_add hx0, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
        rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp, hδ_re]
        have hcan : Real.log x * -(u.re / Real.log x * (j : ℝ)) = -u.re * (j : ℝ) := by
          field_simp [hlog_pos.ne']
        rw [hcan]
        have hure : |u.re| ≤ 1 := (Complex.abs_re_le_norm u).trans hu_norm.le
        have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
        nlinarith [(abs_le.mp hure).1, Nat.cast_nonneg (α := ℝ) (j : ℕ)]
      have hG_le : ‖Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)‖ ≤ CG_one := by
        have hre_g : (1 / 2 - pinVal ν (shapeDelta x u) j l).re =
            ((ν j + l : ℕ) : ℝ) / 2 + 1 / 2 + (shapeDelta x u j).re := by
          rw [Complex.sub_re, hre_p]; simp; ring
        have hδ_lt : |(shapeDelta x u j).re| < 1 / 32 :=
          lt_of_le_of_lt (Complex.abs_re_le_norm _) (shapeDelta_norm_lt hx (by linarith) j)
        have hνl : ((ν j + l : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (show ν j + l ≤ L by have := Finset.mem_range.mp (hA_sub j hl); omega)
        exact (norm_Gamma_le_Gamma_re (by rw [hre_g]; linarith [(abs_lt.mp hδ_lt).1, Nat.cast_nonneg (α := ℝ) (ν j + l)])).trans
          (hCG_one _ (by rw [hre_g]; linarith [(abs_lt.mp hδ_lt).1, Nat.cast_nonneg (α := ℝ) (ν j + l)])
            (by rw [hre_g]; linarith [(abs_lt.mp hδ_lt).2]))
      calc x ^ (pinVal ν (shapeDelta x u) j l).re * ‖Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)‖
          ≤ (Real.exp (N : ℝ) * x ^ (-((ν j + l : ℕ) : ℝ) / 2)) * CG_one :=
            mul_le_mul hx_pow hG_le (norm_nonneg _) (by positivity)
        _ = (Real.exp (N : ℝ) * CG_one) * x ^ (-((ν j + l : ℕ) : ℝ) / 2) := by ring
    calc (∏ j : Fin N, ‖∏ l ∈ A j, (x : ℂ) ^ pinVal ν (shapeDelta x u) j l *
            Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)‖)
        ≤ ∏ j : Fin N, ∏ l ∈ A j, ((Real.exp (N : ℝ) * CG_one) * x ^ (-((ν j + l : ℕ) : ℝ) / 2)) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_prod]
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l hl => hper j l hl
      _ = (∏ j : Fin N, (Real.exp (N : ℝ) * CG_one) ^ (A j).card) *
          (∏ j : Fin N, ∏ l ∈ A j, x ^ (-((ν j + l : ℕ) : ℝ) / 2)) := by
          rw [Finset.prod_congr rfl fun j _ => by rw [Finset.prod_mul_distrib, Finset.prod_const],
            Finset.prod_mul_distrib]
      _ = C1 * x ^ (-(totEnergy ν A : ℝ) / 2) := by
          congr 1
          · simp [C1, totCard, Finset.prod_pow_eq_pow_sum]
          · simp_rw [← Real.rpow_sum_of_pos hx0]
            congr 1
            unfold totEnergy
            push_cast
            simp_rw [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  -- Bound factor 2
  have hB2 : ‖ownWeight A‖ ≤ C2 := le_max_left _ _
  -- Bound factor 3
  have hB3 : ‖∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ A j,
        Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)‖ ≤
      C3 * (Real.log x) ^ M1 := by
    rw [norm_prod]
    calc (∏ i : Fin N, ‖∏ j ∈ Finset.univ.erase i, ∏ l ∈ A j,
            Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)‖)
        ≤ ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ((CG_top * 4 ^ KG) ^ (A j).card * ((Real.log x) ^ KG) ^ (A j).card) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [norm_prod]
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
          rw [norm_prod]
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          calc (∏ l ∈ A j, ‖Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)‖)
              ≤ ∏ _l ∈ A j, ((CG_top * 4 ^ KG) * (Real.log x) ^ KG) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l hl => hG_cross_bd hx hu i j hij l hl
            _ = (CG_top * 4 ^ KG) ^ (A j).card * ((Real.log x) ^ KG) ^ (A j).card := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
      _ = C3 * (Real.log x) ^ M1 := by
          rw [Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          congr 1
          simp_rw [← pow_mul, mul_comm KG, Finset.prod_pow_eq_pow_sum]; rfl
  -- Bound factor 4
  have hB4 : ‖∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∏ l₁ ∈ A i, ∏ l₂ ∈ A j, pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)‖ ≤
      C4 * (Real.log x) ^ M2 := by
    rw [norm_prod]
    calc (∏ i : Fin N, ‖∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            ∏ l₁ ∈ A i, ∏ l₂ ∈ A j, pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)‖)
        ≤ ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            (Cpw ^ ((A i).card * (A j).card) * (Real.log x) ^ ((A i).card * (A j).card)) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [norm_prod]
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
          have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
          rw [norm_prod]
          calc (∏ l₁ ∈ A i, ‖∏ l₂ ∈ A j, pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)‖)
              ≤ ∏ _l₁ ∈ A i, ∏ _l₂ ∈ A j, (Cpw * Real.log x) := by
                refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l₁ hl₁ => ?_
                rw [norm_prod]
                exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l₂ hl₂ =>
                  hpw_cross_bd hx hu i j hij l₁ hl₁ l₂ hl₂
            _ = Cpw ^ ((A i).card * (A j).card) * (Real.log x) ^ ((A i).card * (A j).card) := by
                simp only [Finset.prod_const, ← pow_mul, mul_pow, mul_comm (A j).card]
      _ = C4 * (Real.log x) ^ M2 := by
          rw [Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          congr 1
          simp_rw [Finset.prod_pow_eq_pow_sum]; rfl
  calc ‖∏ j, ∏ l ∈ A j, _‖ * ‖ownWeight A‖ * ‖∏ i, ∏ j ∈ Finset.univ.erase i, _‖ *
        ‖∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), _‖
      ≤ (C1 * x ^ (-(totEnergy ν A : ℝ) / 2)) * C2 * (C3 * (Real.log x) ^ M1) * (C4 * (Real.log x) ^ M2) := by
        gcongr
    _ = C1 * C2 * C3 * C4 * x ^ (-(totEnergy ν A : ℝ) / 2) * (Real.log x) ^ (M1 + M2) := by
        rw [pow_add]; ring

lemma rpow_neg_mul_log_pow_tendsto_zero (M : ℕ) :
    Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 8) * (Real.log x) ^ M) atTop (𝓝 0) := by
  let r : ℝ := 1 / (8 * ((M : ℝ) + 1))
  have hr : 0 < r := by positivity
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hpow : Tendsto (fun x : ℝ => (Real.log x / x ^ r) ^ M) atTop (𝓝 (0 ^ M)) := h1.pow M
  by_cases hM : M = 0
  · subst hM
    simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)
  · rw [zero_pow hM] at hpow
    have hrem : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 8 + (M : ℝ) * r)) atTop (𝓝 0) := by
      have hneg : 0 < 1 / 8 - (M : ℝ) * r := by
        dsimp [r]; field_simp; linarith
      simpa [show -(1 : ℝ) / 8 + (M : ℝ) * r = -(1 / 8 - (M : ℝ) * r) by ring] using
        tendsto_rpow_neg_atTop hneg
    have hmul := hrem.mul hpow
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [div_pow, ← Real.rpow_mul_natCast hx0.le, mul_comm r (M : ℝ)]
    have hpow_ne : x ^ ((M : ℝ) * r) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hadd : x ^ (-(1 : ℝ) / 8 + (M : ℝ) * r) = x ^ (-(1 : ℝ) / 8) * x ^ ((M : ℝ) * r) :=
      Real.rpow_add hx0 _ _
    rw [hadd]
    field_simp [hpow_ne]

/-! ### Part 3: Ground-state evaluation and main theorem `H2` -/

lemma zero_gap_count_H2 {N n L : ℕ} {ν e : Fin N → ℕ}
    (he : ∑ j, e j = n) (hfill : ∀ j, L - ν j ≤ e j ∧ e j ≤ L + 1 - ν j) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)).card) =
    (n - levelsBelow ν L) * (shellSize ν L - (n - levelsBelow ν L)) := by
  classical
  let filled (j : Fin N) := ν j ≤ L ∧ e j = L + 1 - ν j
  let empty (i : Fin N) := ν i ≤ L ∧ e i = L - ν i
  let f (j : Fin N) : ℕ := if filled j then 1 else 0
  let g (i : Fin N) : ℕ := if empty i then 1 else 0
  have occ (j : Fin N) : e j = (L - ν j) + f j := by
    have := hfill j; dsimp [f, filled]; split_ifs <;> omega
  have onShell (j : Fin N) : f j + g j = if ν j ≤ L then 1 else 0 := by
    have := hfill j; dsimp [f, g, filled, empty]; split_ifs <;> omega
  have hf : ∑ j, f j = n - levelsBelow ν L := by
    have hn : (∑ j, e j) = levelsBelow ν L + ∑ j, f j := by
      unfold levelsBelow; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => occ j
    omega
  have hg : ∑ j, g j = shellSize ν L - (n - levelsBelow ν L) := by
    have hsum : (∑ j, f j) + (∑ j, g j) = shellSize ν L := by
      rw [← Finset.sum_add_distrib]; simp_rw [onShell]; simp [shellSize]
    omega
  have diag (i : Fin N) : g i * f i = 0 := by dsimp [g, f, empty, filled]; split_ifs <;> omega
  have charGap (i j : Fin N) (l : ℕ) (hl : l < e j) :
      ν i + e i = ν j + l ↔ empty i ∧ filled j ∧ l = L - ν j := by
    have := hfill i; have := hfill j; dsimp [empty, filled]; omega
  have perPair (i j : Fin N) :
      ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)).card = g i * f j := by
    by_cases hi : empty i <;> by_cases hj : filled j
    · have hsite : L - ν j < e j := by dsimp [filled] at hj; omega
      have hset : ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)) = {L - ν j} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun ⟨hl, h⟩ => ((charGap i j l hl).mp h).2.2,
          fun h => h ▸ ⟨hsite, (charGap i j _ hsite).mpr ⟨hi, hj, rfl⟩⟩⟩
      simp [hset, f, g, hi, hj]
    all_goals
      have hset : ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl => ?_
        obtain ⟨hr, h⟩ := Finset.mem_filter.mp hl
        obtain ⟨hi', hj', _⟩ := (charGap i j l (Finset.mem_range.mp hr)).mp h
        contradiction
      simp [hset, f, g, hi, hj]
  simp_rw [perPair]
  have hr (i : Fin N) : ∑ j ∈ Finset.univ.erase i, g i * f j = g i * ∑ j, f j := by
    rw [Finset.mul_sum]
    simpa [diag i] using Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun j => g i * f j) (Finset.mem_univ i)
  simp_rw [hr]
  rw [← Finset.sum_mul, hf, hg, mul_comm]

/-- Ground-state algebraic rewrite of `pinWeight` at `gsState ν L S`. -/
lemma gs_pinWeight_rewrite {N n L : ℕ} {ν : Fin N → ℕ}
    (hlo : levelsBelow ν L < n) (hhi : n ≤ levelsBelow ν (L + 1))
    {x : ℝ} (hx : Real.exp (64 * ((N : ℝ) + 1)) < x)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    {S : Finset (Fin N)}
    (hS : S ∈ (Finset.univ.filter (fun j : Fin N => ν j ≤ L)).powersetCard (n - levelsBelow ν L)) :
    let shell : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ν j ≤ L)
    let eS : Fin N → ℕ := gsOcc ν L S
    let Emin : ℕ := totEnergy ν (gsState ν L S)
    let c₀ : ℂ := ∑ j : Fin N, ((L - ν j : ℕ) : ℂ) * (shapeSlope j : ℂ)
    let uT : ℂ := u / (Real.log x : ℂ)
    let Z : ℕ := (n - levelsBelow ν L) * (shellSize ν L - (n - levelsBelow ν L))
    ((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
      ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * pinWeight ν x (shapeDelta x u) (gsState ν L S) =
    Complex.exp (-u * c₀) * Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) * u ^ (-(Z : ℤ)) *
      (uT ^ Z *
        ((∏ j : Fin N, ∏ k ∈ Finset.range (eS j), ((Real.Gamma (((eS j : ℝ) - (k : ℝ)) / 2) : ℝ) : ℂ)) *
          (∏ p ∈ (shell \ S) ×ˢ S, Complex.Gamma (uT * ((shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ)))) *
          (∏ j : Fin N, ∏ k ∈ Finset.range (eS j),
            Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) + uT * (shapeSlope j : ℂ))) *
          (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
            ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
              Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) +
                uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))))) := by
  classical
  dsimp only
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hlog_ne : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  obtain ⟨heS, hfillS, _, htcS⟩ := gsOcc_properties hlo hhi hS
  rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
  let shell : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ν j ≤ L)
  let eS : Fin N → ℕ := gsOcc ν L S
  let uT : ℂ := u / (Real.log x : ℂ)
  let Z : ℕ := (n - levelsBelow ν L) * (shellSize ν L - (n - levelsBelow ν L))
  -- Factor 1: `ownWeight (gsState ν L S) * Γ(1/2)^n = own_S`.
  have hown : ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * ownWeight (gsState ν L S) =
      ∏ j : Fin N, ∏ k ∈ Finset.range (eS j), ((Real.Gamma (((eS j : ℝ) - (k : ℝ)) / 2) : ℝ) : ℂ) := by
    unfold ownWeight gsState
    have hper : ∀ j : Fin N,
        ((Real.Gamma (1 / 2) ^ (eS j) : ℝ) : ℂ) *
          (∏ l ∈ Finset.range (eS j), H2C_ladderRes ((Finset.range (eS j)).filter (· < l)) l) =
        ∏ k ∈ Finset.range (eS j), ((Real.Gamma (((eS j : ℝ) - (k : ℝ)) / 2) : ℝ) : ℂ) := by
      intro j
      have hfilt : ∀ l ∈ Finset.range (eS j), (Finset.range (eS j)).filter (· < l) = Finset.range l := by
        intro l hl; ext a; simp only [Finset.mem_filter, Finset.mem_range]
        have := Finset.mem_range.mp hl; omega
      have hrew : (∏ l ∈ Finset.range (eS j), H2C_ladderRes ((Finset.range (eS j)).filter (· < l)) l) =
          ∏ l ∈ Finset.range (eS j), ((Real.Gamma (((l : ℝ) + 1) / 2) / Real.Gamma (1 / 2) : ℝ) : ℂ) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [hfilt l hl]
        exact OMA.P_arxiv_2611_22414_R2_H2_C.ladderRes_range l
      rw [hrew]
      have hG12_ne : (Real.Gamma (1 / 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
      calc ((Real.Gamma (1 / 2) ^ (eS j) : ℝ) : ℂ) *
            (∏ l ∈ Finset.range (eS j), ((Real.Gamma (((l : ℝ) + 1) / 2) / Real.Gamma (1 / 2) : ℝ) : ℂ))
          = (∏ _l ∈ Finset.range (eS j), (Real.Gamma (1 / 2) : ℂ)) *
            (∏ l ∈ Finset.range (eS j), ((Real.Gamma (((l : ℝ) + 1) / 2) : ℂ) / (Real.Gamma (1 / 2) : ℂ))) := by
            simp [Complex.ofReal_pow, Complex.ofReal_div]
        _ = ∏ l ∈ Finset.range (eS j), ((Real.Gamma (1 / 2) : ℂ) *
              ((Real.Gamma (((l : ℝ) + 1) / 2) : ℂ) / (Real.Gamma (1 / 2) : ℂ))) :=
            (Finset.prod_mul_distrib).symm
        _ = ∏ l ∈ Finset.range (eS j), (Real.Gamma (((l : ℝ) + 1) / 2) : ℂ) :=
            Finset.prod_congr rfl fun l _ => mul_div_cancel₀ _ hG12_ne
        _ = ∏ k ∈ Finset.range (eS j), ((Real.Gamma (((eS j : ℝ) - (k : ℝ)) / 2) : ℝ) : ℂ) := by
            rw [← Finset.prod_range_reflect (fun l => (Real.Gamma (((l : ℝ) + 1) / 2) : ℂ)) (eS j)]
            refine Finset.prod_congr rfl fun k hk => ?_
            have hk' : k < eS j := Finset.mem_range.mp hk
            have hsub : ((eS j - 1 - k : ℕ) : ℝ) + 1 = (eS j : ℝ) - (k : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
            rw [hsub]
    have hpow_n : ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) = ∏ j : Fin N, ((Real.Gamma (1 / 2) ^ (eS j) : ℝ) : ℂ) := by
      rw [← heS, ← Finset.prod_pow_eq_pow_sum]; simp [Complex.ofReal_prod, Complex.ofReal_pow]; rfl
    rw [hpow_n, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hper j
  -- Factor 2: `x^(Emin/2) * ∏ j, ∏ l < eS j, x^(pinVal j l) = exp(-u * c₀) * exp(-u * ∑_{j ∈ S} slope j)`.
  have hexp : ((x ^ ((totEnergy ν (gsState ν L S) : ℝ) / 2) : ℝ) : ℂ) *
      (∏ j : Fin N, ∏ l ∈ Finset.range (eS j), (x : ℂ) ^ pinVal ν (shapeDelta x u) j l) =
      Complex.exp (-u * (∑ j : Fin N, ((L - ν j : ℕ) : ℂ) * (shapeSlope j : ℂ))) *
      Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) := by
    have hlogx : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
    have hcpow : ∀ z : ℂ, (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := fun z => by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'), hlogx, mul_comm]
    have hE_cpow : ((x ^ ((totEnergy ν (gsState ν L S) : ℝ) / 2) : ℝ) : ℂ) =
        Complex.exp ((Real.log x : ℂ) * (((totEnergy ν (gsState ν L S) : ℝ) / 2 : ℝ) : ℂ)) := by
      rw [Real.rpow_def_of_pos hx0, Complex.ofReal_exp, Complex.ofReal_mul]
    rw [hE_cpow]
    simp_rw [hcpow, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hpin_sum : (∑ j : Fin N, ∑ l ∈ Finset.range (eS j), (Real.log x : ℂ) * pinVal ν (shapeDelta x u) j l) =
        -((Real.log x : ℂ) * (((totEnergy ν (gsState ν L S) : ℝ) / 2 : ℝ) : ℂ)) -
        u * (∑ j : Fin N, ((eS j : ℕ) : ℂ) * (shapeSlope j : ℂ)) := by
      have hper : ∀ j : Fin N,
          (∑ l ∈ Finset.range (eS j), (Real.log x : ℂ) * pinVal ν (shapeDelta x u) j l) =
          -((Real.log x : ℂ) * ((∑ l ∈ Finset.range (eS j), ((ν j + l : ℕ) : ℂ)) / 2)) -
          u * (((eS j : ℕ) : ℂ) * (shapeSlope j : ℂ)) := fun j => by
        have h1 : ∀ l ∈ Finset.range (eS j),
            (Real.log x : ℂ) * pinVal ν (shapeDelta x u) j l =
            -((Real.log x : ℂ) * (((ν j + l : ℕ) : ℂ) / 2)) - u * (shapeSlope j : ℂ) := fun l _ => by
          unfold pinVal shapeDelta
          push_cast
          field_simp [hlog_ne]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        ring
      simp_rw [hper, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
      unfold totEnergy gsState
      push_cast
      rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [hpin_sum]
    have hocc_split : (∑ j : Fin N, ((eS j : ℕ) : ℂ) * (shapeSlope j : ℂ)) =
        (∑ j : Fin N, ((L - ν j : ℕ) : ℂ) * (shapeSlope j : ℂ)) + ∑ j ∈ S, (shapeSlope j : ℂ) := by
      have h1 : ∀ j : Fin N, ((eS j : ℕ) : ℂ) * (shapeSlope j : ℂ) =
          ((L - ν j : ℕ) : ℂ) * (shapeSlope j : ℂ) + (if j ∈ S then (shapeSlope j : ℂ) else 0) := fun j => by
        dsimp [eS, gsOcc]
        split_ifs with hj
        · have hν : ν j ≤ L := (Finset.mem_filter.mp (hSsub hj)).2
          have hcast : ((L + 1 - ν j : ℕ) : ℂ) = ((L - ν j : ℕ) : ℂ) + 1 := by
            exact_mod_cast (show L + 1 - ν j = (L - ν j) + 1 by omega)
          rw [hcast]; ring
        · ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hocc_split]
    ring
  -- Factor 3: Cross-ladder telescoping + split into singular `(shell \ S) ×ˢ S` and regular pairs!
  have hcross_tel := OMA.P_arxiv_2611_22414_R2_H2_C.cross_ladder_telescope ν eS (shapeDelta x u)
    (fun i j hij r => shapeDelta_diff_ne_half_int hx hu_norm i j hij r)
  have hcross_eq :
      (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.range (eS j),
          Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)) *
      (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∏ l₁ ∈ Finset.range (eS i), ∏ l₂ ∈ Finset.range (eS j),
            pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)) =
      (∏ p ∈ (shell \ S) ×ˢ S, Complex.Gamma (uT * ((shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ)))) *
      (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
        ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
          Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) +
            uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) := by
    have hL_match :
        (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.range (eS j),
            Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)) *
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            ∏ l₁ ∈ Finset.range (eS i), ∏ l₂ ∈ Finset.range (eS j),
              pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)) =
        ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.range (eS j),
          Complex.Gamma ((((ν i + eS i : ℕ) : ℂ) - ((ν j : ℂ) + (l : ℂ))) / 2 +
            (shapeDelta x u i - shapeDelta x u j)) := by
      convert hcross_tel using 2
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
          Finset.prod_congr rfl fun l _ => by congr 1; unfold pinVal; ring
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
          Finset.prod_congr rfl fun l₁ _ => Finset.prod_congr rfl fun l₂ _ => by
            change pairWeight _ = pairWeight _
            congr 1; unfold pinVal; ring
    rw [hL_match]
    -- Split `Finset.range (eS j)` into `ν i + eS i = ν j + l` and `ν i + eS i ≠ ν j + l`.
    have hsplit_inner : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        (∏ l ∈ Finset.range (eS j),
          Complex.Gamma ((((ν i + eS i : ℕ) : ℂ) - ((ν j : ℂ) + (l : ℂ))) / 2 +
            (shapeDelta x u i - shapeDelta x u j))) =
        (∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i = ν j + l),
          Complex.Gamma (uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) *
        (∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
          Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) +
            uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) := by
      intro i j _
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (eS j)) (fun l => ν i + eS i = ν j + l)]
      congr 1
      · refine Finset.prod_congr rfl fun l hl => ?_
        have heq : ν i + eS i = ν j + l := (Finset.mem_filter.mp hl).2
        have hcast : ((ν i + eS i : ℕ) : ℂ) = (ν j : ℂ) + (l : ℂ) := by exact_mod_cast heq
        congr 1; rw [hcast]; unfold shapeDelta uT; ring
      · refine Finset.prod_congr rfl fun l _ => ?_
        congr 1; unfold shapeDelta uT; push_cast; ring
    simp_rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hsplit_inner i j hj,
      Finset.prod_mul_distrib]
    congr 1
    -- Identify the zero-gap product with `∏ p ∈ (shell \ S) ×ˢ S, Γ(uT * (s p.1 - s p.2))`.
    have hchar : ∀ i j : Fin N,
        (Finset.range (eS j)).filter (fun l => ν i + eS i = ν j + l) =
          if i ∈ shell \ S ∧ j ∈ S then {L - ν j} else ∅ := by
      intro i j
      by_cases hcond : i ∈ shell \ S ∧ j ∈ S
      · rw [if_pos hcond]
        have hi_sh : ν i ≤ L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hcond.1).1).2
        have hi_notS : i ∉ S := (Finset.mem_sdiff.mp hcond.1).2
        have hj_sh : ν j ≤ L := (Finset.mem_filter.mp (hSsub hcond.2)).2
        have hei : eS i = L - ν i := if_neg hi_notS
        have hej : eS j = L + 1 - ν j := if_pos hcond.2
        ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      · rw [if_neg hcond]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl => ?_
        rcases Finset.mem_filter.mp hl with ⟨hlr, heq⟩
        have hl' : l < gsOcc ν L S j := Finset.mem_range.mp hlr
        have heq' : ν i + gsOcc ν L S i = ν j + l := heq
        have h1 := hfillS i; have h2 := hfillS j
        have hi_sh : ν i ≤ L := by omega
        have hi_notS : i ∉ S := by
          intro hiS
          have : gsOcc ν L S i = L + 1 - ν i := if_pos hiS
          omega
        have hj_S : j ∈ S := by
          by_contra hjnot
          have : gsOcc ν L S j = L - ν j := if_neg hjnot
          omega
        exact hcond ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_sh⟩, hi_notS⟩, hj_S⟩
    have hsing_eq : (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
          ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i = ν j + l),
            Complex.Gamma (uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) =
        ∏ i ∈ shell \ S, ∏ j ∈ S, Complex.Gamma (uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ))) := by
      have h1 : ∀ i : Fin N,
          (∏ j ∈ Finset.univ.erase i,
            ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i = ν j + l),
              Complex.Gamma (uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) =
          if i ∈ shell \ S then ∏ j ∈ S, Complex.Gamma (uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ))) else 1 := by
        intro i
        by_cases hi : i ∈ shell \ S
        · rw [if_pos hi]
          have hi_notS : i ∉ S := (Finset.mem_sdiff.mp hi).2
          have hsub_er : S ⊆ Finset.univ.erase i := fun j hj =>
            Finset.mem_erase.mpr ⟨fun h => hi_notS (h ▸ hj), Finset.mem_univ _⟩
          refine (Finset.prod_subset hsub_er ?_).symm.trans ?_
          · intro j _ hjnot; rw [hchar i j, if_neg (fun h => hjnot h.2), Finset.prod_empty]
          · refine Finset.prod_congr rfl fun j hj => ?_
            rw [hchar i j, if_pos ⟨hi, hj⟩, Finset.prod_singleton]
        · rw [if_neg hi]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [hchar i j, if_neg (fun h => hi h.1), Finset.prod_empty]
      simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
    rw [hsing_eq, Finset.prod_product]
  -- Factor 4: Scalar Gamma argument match.
  have hscalar_eq : (∏ j : Fin N, ∏ l ∈ Finset.range (eS j),
        Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)) =
      ∏ j : Fin N, ∏ k ∈ Finset.range (eS j),
        Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) + uT * (shapeSlope j : ℂ)) := by
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l _ => ?_
    congr 1; unfold pinVal shapeDelta uT; push_cast; ring
  -- Factor 5: `((Real.log x) ^ Z)⁻¹ = u ^ (-Z) * uT ^ Z`.
  have hlogZ : (((Real.log x) ^ Z : ℝ) : ℂ)⁻¹ = u ^ (-(Z : ℤ)) * uT ^ Z := by
    rw [_root_.zpow_neg, zpow_natCast]
    dsimp [uT]
    rw [div_pow, Complex.ofReal_pow]
    have huZ : u ^ Z ≠ 0 := pow_ne_zero Z hu_ne
    have hlogZ' : (Real.log x : ℂ) ^ Z ≠ 0 := pow_ne_zero Z hlog_ne
    field_simp [huZ, hlogZ']
  -- Combine all 5 factors!
  unfold pinWeight
  change ((x ^ ((totEnergy ν (gsState ν L S) : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
      ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_div, div_eq_mul_inv, hlogZ]
  have hsplit_one : (∏ j : Fin N, ∏ l ∈ gsState ν L S j,
        (x : ℂ) ^ pinVal ν (shapeDelta x u) j l * Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)) =
      (∏ j : Fin N, ∏ l ∈ Finset.range (eS j), (x : ℂ) ^ pinVal ν (shapeDelta x u) j l) *
      (∏ j : Fin N, ∏ l ∈ Finset.range (eS j), Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)) := by
    simp_rw [gsState, Finset.prod_mul_distrib]; rfl
  rw [hsplit_one]
  calc (((x ^ ((totEnergy ν (gsState ν L S) : ℝ) / 2) : ℝ) : ℂ) * (u ^ (-(Z : ℤ)) * uT ^ Z)) *
        ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) *
        ((∏ j, ∏ l ∈ Finset.range (eS j), (x : ℂ) ^ pinVal ν (shapeDelta x u) j l) *
          (∏ j, ∏ l ∈ Finset.range (eS j), Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)) *
          ownWeight (gsState ν L S) *
          (∏ i, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ gsState ν L S j,
            Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)) *
          (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            ∏ l₁ ∈ gsState ν L S i, ∏ l₂ ∈ gsState ν L S j,
              pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)))
      = (((x ^ ((totEnergy ν (gsState ν L S) : ℝ) / 2) : ℝ) : ℂ) *
          (∏ j, ∏ l ∈ Finset.range (eS j), (x : ℂ) ^ pinVal ν (shapeDelta x u) j l)) *
        u ^ (-(Z : ℤ)) *
        (uT ^ Z *
          (((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * ownWeight (gsState ν L S)) *
          (∏ j, ∏ l ∈ Finset.range (eS j), Complex.Gamma (1 / 2 - pinVal ν (shapeDelta x u) j l)) *
          ((∏ i, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ Finset.range (eS j),
              Complex.Gamma ((ν i : ℂ) / 2 + shapeDelta x u i + pinVal ν (shapeDelta x u) j l)) *
           (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
              ∏ l₁ ∈ Finset.range (eS i), ∏ l₂ ∈ Finset.range (eS j),
                pairWeight (pinVal ν (shapeDelta x u) j l₂ - pinVal ν (shapeDelta x u) i l₁)))) := by
          dsimp [gsState]; ring
    _ = _ := by
          rw [hexp, hown, hscalar_eq, hcross_eq]
          ring

/-- Uniform convergence on `sphere 0 1` of a single ground-state term via `gamma_collision_coefficient`. -/
lemma gs_term_uniform_limit {N n L : ℕ} {ν e : Fin N → ℕ}
    (he : ∑ j, e j = n) (hlo : levelsBelow ν L < n) (hhi : n ≤ levelsBelow ν (L + 1))
    (hfill : ∀ j, L - ν j ≤ e j ∧ e j ≤ L + 1 - ν j)
    {S : Finset (Fin N)}
    (hS : S ∈ (Finset.univ.filter (fun j : Fin N => ν j ≤ L)).powersetCard (n - levelsBelow ν L)) :
    let shell : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ν j ≤ L)
    let Emin : ℕ := ∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)
    let c₀ : ℂ := ∑ j : Fin N, ((L - ν j : ℕ) : ℂ) * (shapeSlope j : ℂ)
    let Z : ℕ := (n - levelsBelow ν L) * (shellSize ν L - (n - levelsBelow ν L))
    let scalar := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)
    let own := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)
    let cross := ∏ i, ∏ j ∈ Finset.univ.erase i,
      ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
        Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)
    ∀ ε > 0, ∀ᶠ x : ℝ in atTop, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      ‖((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
          ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * pinWeight ν x (shapeDelta x u) (gsState ν L S) -
        ((scalar * own * cross : ℝ) : ℂ) *
          Complex.exp (-u * c₀) * u ^ (-(Z : ℤ)) *
          (Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
            ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))‖ ≤ ε := by
  classical
  dsimp only
  obtain ⟨heS, hfillS, hmemS, htcS⟩ := gsOcc_properties hlo hhi hS
  rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
  let shell : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ν j ≤ L)
  let eS : Fin N → ℕ := gsOcc ν L S
  let Emin : ℕ := ∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)
  let c₀ : ℂ := ∑ j : Fin N, ((L - ν j : ℕ) : ℂ) * (shapeSlope j : ℂ)
  let Z : ℕ := (n - levelsBelow ν L) * (shellSize ν L - (n - levelsBelow ν L))
  -- Check `totEnergy ν (gsState ν L S) = Emin`!
  have hE_eq : totEnergy ν (gsState ν L S) = Emin := by
    have h1 := (energy_bound_of_ReachStates he hlo hhi hfill hmemS).1
    rw [htcS, Nat.sub_self, zero_mul, add_zero] at h1
    have he_mem : (fun j => Finset.range (e j)) ∈ ReachStates ν n (L + 1) := by
      rw [mem_ReachStates]
      exact ⟨fun j => Finset.range_mono (hfill j).2, fun j => prefixParityValid_range _,
        by simp [totCard, he]⟩
    have h2 := (energy_bound_of_ReachStates heS hlo hhi hfillS he_mem).1
    have htc_e : totCard (fun j => Finset.range (e j)) = n := by simp [totCard, he]
    rw [htc_e, Nat.sub_self, zero_mul, add_zero] at h2
    exact le_antisymm h2 h1
  -- Apply `gamma_collision_coefficient`!
  let holes : Finset (Fin N × Fin N) := (shell \ S) ×ˢ S
  have hholes_card : holes.card = Z := by
    rw [Finset.card_product, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hScard]
    change (shellSize ν L - (n - levelsBelow ν L)) * (n - levelsBelow ν L) = Z
    dsimp [Z]; ring
  -- Represent `regular` as `Finset ((Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ))`!
  let regCross : Finset (Fin N × Fin N × ℕ) :=
    ((Finset.univ : Finset (Fin N)).biUnion fun i =>
      (Finset.univ.erase i).biUnion fun j =>
        ((Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l)).image fun l => (i, j, l))
  let regular : Finset ((Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ)) :=
    (Finset.univ.biUnion fun j : Fin N => (Finset.range (eS j)).image fun k => Sum.inl (j, k)) ∪
    regCross.image Sum.inr
  let gapFun : (Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ) → ℂ
    | Sum.inl (j, k) => ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) : ℂ)
    | Sum.inr (i, j, l) => ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) : ℂ)
  let dirFun : (Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ) → ℂ
    | Sum.inl (j, _) => (shapeSlope j : ℂ)
    | Sum.inr (i, j, _) => (shapeSlope i : ℂ) - (shapeSlope j : ℂ)
  let ownS_C : ℂ := ∏ j : Fin N, ∏ k ∈ Finset.range (eS j), ((Real.Gamma (((eS j : ℝ) - (k : ℝ)) / 2) : ℝ) : ℂ)
  have hslope_ne : ∀ p ∈ holes, ((shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ)) ≠ 0 := by
    intro ⟨i, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    have hij : i ≠ j := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ hj)
    intro h0
    have hcast : (i : ℕ) = (j : ℕ) := by
      have := sub_eq_zero.mp h0
      unfold shapeSlope at this
      exact_mod_cast this
    exact hij (Fin.ext hcast)
  have hgap_pos : ∀ q ∈ regular, 0 < (gapFun q).re := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hk⟩
      rcases Finset.mem_image.mp hk with ⟨k, _, rfl⟩
      simp only [gapFun, Complex.ofReal_re]
      positivity
    · rcases Finset.mem_image.mp h2 with ⟨⟨i, j, l⟩, hmem, rfl⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨i', _, hmem2⟩
      rcases Finset.mem_biUnion.mp hmem2 with ⟨j', _, hmem3⟩
      rcases Finset.mem_image.mp hmem3 with ⟨l', hl', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      rcases Finset.mem_filter.mp hl' with ⟨hlr, hne⟩
      have hl_lt : l' < gsOcc ν L S j' := Finset.mem_range.mp hlr
      have hne' : ν i' + gsOcc ν L S i' ≠ ν j' + l' := hne
      have h1 := hfillS i'; have h2 := hfillS j'
      have hlt : ν j' + l' < ν i' + gsOcc ν L S i' := by omega
      simp only [gapFun, Complex.ofReal_re]
      have hcast : (ν j' : ℝ) + (l' : ℝ) < ((ν i' + eS i' : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
  have hgap_ne : ∀ q ∈ regular, ∀ m : ℕ, gapFun q ≠ -(m : ℂ) := by
    intro q hq m hm
    have hre := congrArg Complex.re hm
    have hpos := hgap_pos q hq
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcoll := gamma_collision_coefficient holes regular
    (fun p => (shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ)) gapFun dirFun (fun _ => ownS_C)
    hslope_ne hgap_ne continuousAt_const
  -- Show the regular product equals the scalar * cross product (both at `uT` and at `0`).
  have hreg_prod : ∀ uT : ℂ,
      (∏ q ∈ regular, Complex.Gamma (gapFun q + uT * dirFun q)) =
      (∏ j : Fin N, ∏ k ∈ Finset.range (eS j),
        Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) + uT * (shapeSlope j : ℂ))) *
      (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
        ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
          Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) +
            uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) := by
    intro uT
    have hdisj : Disjoint
        (Finset.univ.biUnion fun j : Fin N => (Finset.range (eS j)).image fun k => (Sum.inl (j, k) : (Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ)))
        (regCross.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨j, _, hk⟩
      rcases Finset.mem_image.mp hk with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨t, _, heq⟩
      exact Sum.inr_ne_inl heq
    rw [Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.prod_image (fun k₁ _ k₂ _ h => by simpa using h)]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨k₂, _, heq⟩
        exact hne (by simpa using heq : j₂ = j₁ ∧ k₂ = k₁).1.symm
    · rw [Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
      rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_biUnion]
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.prod_image (fun l₁ _ l₂ _ h => by simpa using h)]
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨l₂, _, heq⟩
          exact hne (by simpa using heq : j₂ = j₁ ∧ l₂ = l₁).1.symm
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx1 with ⟨j₁, _, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨j₂, _, h2⟩
        rcases Finset.mem_image.mp h2 with ⟨l₂, _, heq⟩
        exact hne (by simpa using heq : i₂ = i₁ ∧ j₂ = j₁ ∧ l₂ = l₁).1.symm
  -- Identify the limit constant with `(scalar * own * cross) * (∏_{i ∈ shell \ S, j ∈ S} (s i - s j))⁻¹`!
  have hlim_eq : ownS_C * (∏ p ∈ holes, ((shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ))⁻¹) *
        (∏ q ∈ regular, Complex.Gamma (gapFun q)) =
      (((∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) *
        (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)) *
        (∏ i, ∏ j ∈ Finset.univ.erase i,
          ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
            Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) : ℝ) : ℂ) *
      (∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))⁻¹ := by
    have h0 := hreg_prod 0
    simp only [zero_mul, add_zero] at h0
    rw [h0]
    have hinv_prod : (∏ p ∈ holes, ((shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ))⁻¹) =
        (∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_product]
    rw [hinv_prod]
    have hconst_inv := OMA.P_arxiv_2611_22414_R2_H2_C.ground_state_const_invariant heS he hfillS hfill
    have hcast_eq :
        ((∏ j : Fin N, ∏ k ∈ Finset.range (eS j), Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) : ℂ)) *
          ownS_C *
          (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
            ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
              Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) : ℂ))) =
        (((∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) *
          (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)) *
          (∏ i, ∏ j ∈ Finset.univ.erase i,
            ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
              Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) : ℝ) : ℂ) := by
      simp_rw [Complex.Gamma_ofReal, ownS_C]
      rw [← hconst_inv]
      push_cast; rfl
    calc ownS_C * (∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))⁻¹ *
          ((∏ j, ∏ k ∈ Finset.range (eS j), Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) : ℂ)) *
           (∏ i, ∏ j ∈ Finset.univ.erase i,
             ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
               Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) : ℂ)))
        = ((∏ j, ∏ k ∈ Finset.range (eS j), Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) : ℂ)) *
            ownS_C *
            (∏ i, ∏ j ∈ Finset.univ.erase i,
              ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
                Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) : ℂ))) *
          (∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))⁻¹ := by ring
      _ = _ := by rw [hcast_eq]
  -- Convert `Tendsto ... (𝓝[≠] 0)` into uniform convergence on `sphere 0 1`!
  intro ε hε
  let M_exp : ℝ := Real.exp (‖c₀‖ + ∑ j ∈ S, |shapeSlope j|)
  have hM_pos : 0 < M_exp := Real.exp_pos _
  rw [Metric.tendsto_nhdsWithin_nhds] at hcoll
  obtain ⟨η, hη, hcoll_bd⟩ := hcoll (ε / M_exp) (div_pos hε hM_pos)
  filter_upwards [eventually_gt_atTop (max (Real.exp (64 * ((N : ℝ) + 1))) (Real.exp η⁻¹))] with x hx
  have hx_big : Real.exp (64 * ((N : ℝ) + 1)) < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx_η : Real.exp η⁻¹ < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx_big
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hlog_gt : η⁻¹ < Real.log x := (Real.lt_log_iff_exp_lt (by linarith : 0 < x)).mpr hx_η
  intro u hu
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hrew := gs_pinWeight_rewrite hlo hhi hx_big hu hS
  rw [hE_eq] at hrew
  rw [hrew]
  let uT : ℂ := u / (Real.log x : ℂ)
  have huT_ne : uT ≠ 0 := div_ne_zero (by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm)
    (Complex.ofReal_ne_zero.mpr hlog_pos.ne')
  have huT_dist : dist uT 0 < η := by
    rw [dist_zero_right, norm_div, hu_norm, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le, one_div]
    exact (inv_lt_comm₀ hlog_pos hη).mpr hlog_gt
  have hclose := hcoll_bd huT_ne huT_dist
  rw [dist_eq_norm, hholes_card, hreg_prod uT, hlim_eq] at hclose
  have hexp_norm : ‖Complex.exp (-u * c₀) * Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) * u ^ (-(Z : ℤ))‖ ≤ M_exp := by
    rw [norm_mul, norm_mul, Complex.norm_zpow, hu_norm, one_zpow, mul_one,
      Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (-u * c₀).re ≤ ‖c₀‖ := by
      calc (-u * c₀).re ≤ ‖-u * c₀‖ := Complex.re_le_norm _
        _ = ‖c₀‖ := by rw [norm_mul, norm_neg, hu_norm, one_mul]
    have h2 : (-u * ∑ j ∈ S, (shapeSlope j : ℂ)).re ≤ ∑ j ∈ S, |shapeSlope j| := by
      calc (-u * ∑ j ∈ S, (shapeSlope j : ℂ)).re ≤ ‖-u * ∑ j ∈ S, (shapeSlope j : ℂ)‖ := Complex.re_le_norm _
        _ = ‖∑ j ∈ S, (shapeSlope j : ℂ)‖ := by rw [norm_mul, norm_neg, hu_norm, one_mul]
        _ ≤ ∑ j ∈ S, ‖(shapeSlope j : ℂ)‖ := norm_sum_le _ _
        _ = ∑ j ∈ S, |shapeSlope j| := by simp [Complex.norm_real]
    linarith
  have hfac : Complex.exp (-u * c₀) * Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) * u ^ (-(Z : ℤ)) *
        (uT ^ Z *
          (ownS_C * (∏ p ∈ holes, Complex.Gamma (uT * ((shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ)))) *
            (∏ j : Fin N, ∏ k ∈ Finset.range (eS j),
              Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) + uT * (shapeSlope j : ℂ))) *
            (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
              ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
                Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) +
                  uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))))) -
      (((∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) *
        (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)) *
        (∏ i, ∏ j ∈ Finset.univ.erase i,
          ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
            Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) : ℝ) : ℂ) *
        Complex.exp (-u * c₀) * u ^ (-(Z : ℤ)) *
        (Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
          ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ))) =
      (Complex.exp (-u * c₀) * Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) * u ^ (-(Z : ℤ))) *
      (uT ^ Z *
          (ownS_C * (∏ p ∈ holes, Complex.Gamma (uT * ((shapeSlope p.1 : ℂ) - (shapeSlope p.2 : ℂ)))) *
            ((∏ j : Fin N, ∏ k ∈ Finset.range (eS j),
                Complex.Gamma ((((ν j : ℝ) + (1 + k : ℕ)) / 2 : ℝ) + uT * (shapeSlope j : ℂ))) *
             (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i,
                ∏ l ∈ (Finset.range (eS j)).filter (fun l => ν i + eS i ≠ ν j + l),
                  Complex.Gamma ((((ν i + eS i : ℕ) - (ν j + l : ℝ)) / 2 : ℝ) +
                    uT * ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))))) -
        (((∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)) *
          (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)) *
          (∏ i, ∏ j ∈ Finset.univ.erase i,
            ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
              Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) : ℝ) : ℂ) *
        (∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))⁻¹) := by
    rw [div_eq_mul_inv]; ring
  rw [hfac, norm_mul]
  calc ‖Complex.exp (-u * c₀) * Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) * u ^ (-(Z : ℤ))‖ *
        ‖_‖
      ≤ M_exp * (ε / M_exp) := mul_le_mul hexp_norm hclose.le (norm_nonneg _) hM_pos.le
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Uniform decay to `0` on `sphere 0 1` of any non-ground-state term in `fullShift`. -/
lemma nonGS_term_uniform_tendsto_zero {N n L : ℕ} {ν e : Fin N → ℕ}
    (he : ∑ j, e j = n) (hlo : levelsBelow ν L < n) (hhi : n ≤ levelsBelow ν (L + 1))
    (hfill : ∀ j, L - ν j ≤ e j ∧ e j ≤ L + 1 - ν j)
    (Z : ℕ) (denNorm : ℝ)
    {A : Fin N → Finset ℕ} (hA_reach : A ∈ ReachStates ν n (L + 1))
    (hA_notGS : ∀ S ∈ (Finset.univ.filter (fun j : Fin N => ν j ≤ L)).powersetCard (n - levelsBelow ν L),
      A ≠ gsState ν L S) :
    let Emin : ℕ := ∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)
    ∀ η > 0, ∀ᶠ x : ℝ in atTop, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      ‖((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
        ((Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm) : ℝ) : ℂ) *
        (((n.descFactorial (totCard A) : ℕ) : ℂ) *
          pinWeight ν x (shapeDelta x u) A *
          mixedInt ν x (shapeDelta x u) A (n - totCard A) (fun _ => -(L : ℝ) / 2 - 1 / 8))‖ ≤ η := by
  classical
  dsimp only
  intro η hη
  let Emin : ℕ := ∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)
  rcases (mem_ReachStates ν n (L + 1) A).mp hA_reach with ⟨hA_sub, _, hA_card⟩
  obtain ⟨hE_le, hE_uniq⟩ := energy_bound_of_ReachStates he hlo hhi hfill hA_reach
  have hexp_margin : (Emin : ℝ) / 2 - (totEnergy ν A : ℝ) / 2 +
      ((n - totCard A : ℕ) : ℝ) * (-(L : ℝ) / 2 - 1 / 8) ≤ -(1 : ℝ) / 8 := by
    have hE_le' : (Emin : ℝ) ≤ (totEnergy ν A : ℝ) + ((n - totCard A : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast hE_le
    by_cases hfull : totCard A = n
    · have hne_E : totEnergy ν A ≠ Emin := fun heq => by
        obtain ⟨S, hS, hAS⟩ := hE_uniq hfull heq
        exact hA_notGS S hS hAS
      have hgt : Emin + 1 ≤ totEnergy ν A := by
        rw [hfull, Nat.sub_self, zero_mul, add_zero] at hE_le; omega
      have hgt' : (Emin : ℝ) + 1 ≤ (totEnergy ν A : ℝ) := by exact_mod_cast hgt
      rw [hfull, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      linarith
    · have hpos_m : (1 : ℝ) ≤ ((n - totCard A : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - totCard A by omega)
      linarith
  obtain ⟨Cpin, Mpin, hCpin_pos, hpin_bd⟩ := pinWeight_norm_bound ν A hA_sub
  obtain ⟨Cmix, hCmix_pos, hmix_bd⟩ := mixedInt_norm_bound ν A (n - totCard A) ((L : ℝ) / 2 + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) L])
  let K_A : ℝ := |Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm)| *
    ((n.descFactorial (totCard A) : ℕ) : ℝ) * Cpin * Cmix
  have hKA_nn : 0 ≤ K_A := by positivity
  have htend0 : Tendsto (fun x : ℝ => K_A * (x ^ (-(1 : ℝ) / 8) * (Real.log x) ^ Mpin)) atTop (𝓝 0) := by
    simpa using (rpow_neg_mul_log_pow_tendsto_zero Mpin).const_mul K_A
  filter_upwards [eventually_gt_atTop (Real.exp (64 * ((N : ℝ) + 1))),
    htend0.eventually (Metric.ball_mem_nhds 0 hη)] with x hx hsmall
  have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    have : 64 * ((N : ℝ) + 1) < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
    linarith [Nat.cast_nonneg (α := ℝ) N]
  intro u hu
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hpin := hpin_bd hx u hu
  have hmix := hmix_bd hx0 (shapeDelta x u) (fun j => (shapeDelta_norm_lt hx (by linarith) j).le)
    (fun _ => -(L : ℝ) / 2 - 1 / 8)
    (fun _ => ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) L]⟩)
    (fun _ r => by
      have hEq : -(L : ℝ) / 2 - 1 / 8 - (r : ℝ) / 2 = (((-(L : ℤ) - r : ℤ) : ℝ) / 2) - 1 / 8 := by
        push_cast; ring
      rw [hEq]
      rcases le_or_gt (1 : ℤ) (-(L : ℤ) - r) with hm | hm
      · have hm' : (1 : ℝ) ≤ ((-(L : ℤ) - r : ℤ) : ℝ) := by exact_mod_cast hm
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hm' : ((-(L : ℤ) - r : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hm
        rw [abs_of_nonpos (by linarith)]; linarith)
    (fun _ _ => by rw [sub_self, abs_zero]; norm_num)
  have hmix_prod : (∏ _a : Fin (n - totCard A), x ^ (-(L : ℝ) / 2 - 1 / 8)) =
      x ^ (((n - totCard A : ℕ) : ℝ) * (-(L : ℝ) / 2 - 1 / 8)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hx0.le, mul_comm]
  rw [hmix_prod] at hmix
  have hlogZ_ge : (1 : ℝ) ≤ (Real.log x) ^ Z := one_le_pow₀ hlog1
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
    ← mul_assoc, ← mul_assoc]
  calc (x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z) *
        |Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm)| *
        ((n.descFactorial (totCard A) : ℕ) : ℝ) *
        ‖pinWeight ν x (shapeDelta x u) A‖ *
        ‖mixedInt ν x (shapeDelta x u) A (n - totCard A) (fun _ => -(L : ℝ) / 2 - 1 / 8)‖
      ≤ x ^ ((Emin : ℝ) / 2) * |Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm)| *
        ((n.descFactorial (totCard A) : ℕ) : ℝ) *
        (Cpin * x ^ (-(totEnergy ν A : ℝ) / 2) * (Real.log x) ^ Mpin) *
        (Cmix * x ^ (((n - totCard A : ℕ) : ℝ) * (-(L : ℝ) / 2 - 1 / 8))) := by
          have hdiv_le : x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z ≤ x ^ ((Emin : ℝ) / 2) :=
            div_le_self (Real.rpow_nonneg hx0.le _) hlogZ_ge
          gcongr
    _ = K_A * (x ^ ((Emin : ℝ) / 2 - (totEnergy ν A : ℝ) / 2 +
          ((n - totCard A : ℕ) : ℝ) * (-(L : ℝ) / 2 - 1 / 8)) * (Real.log x) ^ Mpin) := by
          dsimp only [K_A]
          have hpow1 : x ^ ((Emin : ℝ) / 2) * x ^ (-(totEnergy ν A : ℝ) / 2) *
              x ^ (((n - totCard A : ℕ) : ℝ) * (-(L : ℝ) / 2 - 1 / 8)) =
              x ^ ((Emin : ℝ) / 2 - (totEnergy ν A : ℝ) / 2 +
                ((n - totCard A : ℕ) : ℝ) * (-(L : ℝ) / 2 - 1 / 8)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
          linear_combination K_A * (Real.log x) ^ Mpin * hpow1
    _ ≤ K_A * (x ^ (-(1 : ℝ) / 8) * (Real.log x) ^ Mpin) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1.le hexp_margin) (by positivity))
            hKA_nn
    _ ≤ η := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
          exact hsmall.le

/-- Main theorem `OMA.R_arxiv_2611_22414_R2.H2`! -/
theorem H2_proof : OMA.R_arxiv_2611_22414_R2.H2 := by
  classical
  intro N n hN hn ν e L he hlo hhi hfill
  dsimp only
  let C := occupationCost n ν e
  let μ := shellSize ν L
  let h := n - levelsBelow ν L
  let m := μ - h
  let D := confluentDet m h
  let a : ℝ := (C : ℝ) / 2
  let Z := ∑ i, ∑ j ∈ Finset.univ.erase i,
    ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)).card
  let scalar := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j : ℝ) + (1 + k : ℕ)) / 2)
  let own := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j : ℝ) - (k : ℝ)) / 2)
  let cross := ∏ i, ∏ j ∈ Finset.univ.erase i,
    ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
      Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)
  let Q := ∏ j, ∏ v ∈ Finset.Icc 1 n, Real.Gamma (((ν j : ℝ) + v) / 2)
  let Emin : ℕ := ∑ j, ∑ l ∈ Finset.range (e j), (ν j + l)
  let shell : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ν j ≤ L)
  let c₀ : ℂ := ∑ j : Fin N, ((L - ν j : ℕ) : ℂ) * (shapeSlope j : ℂ)
  have hZ_eq : Z = h * m := zero_gap_count_H2 he hfill
  have hh_le_μ : h ≤ μ := by
    have hlev := levelsBelow_succ ν L
    dsimp [h, μ]; omega
  have hshell_card : shell.card = m + h := by
    change μ = m + h; dsimp [m]; omega
  -- Positivity of denominators
  have hsf_pos : 0 < gammaSuperfactorial n := by
    unfold gammaSuperfactorial
    refine Finset.prod_pos fun t ht => Real.Gamma_pos_of_pos ?_
    have : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    positivity
  have hQ_pos : 0 < Q := by
    refine Finset.prod_pos fun j _ => Finset.prod_pos fun v hv => Real.Gamma_pos_of_pos ?_
    have : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    positivity
  let Kconst : ℝ := (scalar * own * cross) / (gammaSuperfactorial n * Q)
  let denNorm : ℝ := gammaSuperfactorial n * Q
  have hdenNorm_pos : 0 < denNorm := mul_pos hsf_pos hQ_pos
  -- Define perturbed analytic function `F x u` and limiting approximation `Ainf u`.
  let F (x : ℝ) (u : ℂ) : ℂ :=
    ((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
    ((Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm) : ℝ) : ℂ) *
    mixedInt ν x (shapeDelta x u) (fun _ => ∅) n (fun _ => (1 : ℝ) / 8)
  let Ainf (u : ℂ) : ℂ :=
    (Kconst : ℂ) *
    (Complex.exp (-u * c₀) * u ^ (-(Z : ℤ)) *
      ∑ S ∈ shell.powersetCard h,
        Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
          ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))
  -- Step 1: Circle average of `Ainf` is identically `D * Kconst`!
  have havg_Ainf : Real.circleAverage Ainf 0 1 = ((D * Kconst : ℝ) : ℂ) := by
    have hs_inj : Set.InjOn (fun j : Fin N => (shapeSlope j : ℂ)) (shell : Set (Fin N)) := by
      intro i _ j _ heq
      dsimp only [shapeSlope] at heq
      exact Fin.ext (by exact_mod_cast heq)
    have hgr := grassmann_circleAverage_finset shell m h hshell_card
      (fun j : Fin N => (shapeSlope j : ℂ)) hs_inj c₀ zero_lt_one
    have hmul : Real.circleAverage (fun u : ℂ => (Kconst : ℂ) *
        (Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) *
          ∑ S ∈ shell.powersetCard h,
            Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
              ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) 0 1 =
        (Kconst : ℂ) * Real.circleAverage (fun u : ℂ =>
          Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) *
          ∑ S ∈ shell.powersetCard h,
            Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
              ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ))) 0 1 := by
      simpa only [smul_eq_mul] using
        Real.circleAverage_fun_smul (a := (Kconst : ℂ)) (c := (0 : ℂ)) (R := (1 : ℝ))
          (f := fun u : ℂ => Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) *
            ∑ S ∈ shell.powersetCard h,
              Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
                ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))
    have hAinf_eq : Ainf = fun u => (Kconst : ℂ) *
        (Complex.exp (-u * c₀) * u ^ (-((h * m : ℕ) : ℤ)) *
          ∑ S ∈ shell.powersetCard h,
            Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
              ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ))) := by
      funext u; simp [Ainf, hZ_eq]
    rw [hAinf_eq, hmul, hgr]
    dsimp [D]; push_cast; ring
  -- Step 2: `Ainf` is continuous on `sphere 0 1`, hence `CircleIntegrable`.
  have hAinf_int : CircleIntegrable Ainf 0 1 := by
    have hcont : ContinuousOn Ainf (Metric.sphere 0 1) := by
      unfold Ainf
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul (by fun_prop) ?_
        exact continuousOn_id.zpow₀ (-(Z : ℤ)) fun u hu => Or.inl (by
          intro h0; simp only [id_eq] at h0
          rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu; norm_num at hu)
      · refine continuousOn_finsetSum _ fun S _ => ContinuousOn.div (by fun_prop) continuousOn_const ?_
        intro _ _
        refine Finset.prod_ne_zero_iff.mpr fun i hi => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hij : i ≠ j := fun h' => (Finset.mem_sdiff.mp hi).2 (h' ▸ hj)
        refine sub_ne_zero.mpr fun h0 => hij (Fin.ext ?_)
        unfold shapeSlope at h0; exact_mod_cast h0
    exact hcont.circleIntegrable zero_le_one
  -- Step 3: Uniform convergence `F x u → Ainf u` on `sphere 0 1`!
  have hF_unif : ∀ ε > 0, ∀ᶠ x : ℝ in atTop, ∀ u ∈ Metric.sphere (0 : ℂ) 1, ‖F x u - Ainf u‖ ≤ ε := by
    intro ε hε
    let GS : Finset (Fin N → Finset ℕ) := (shell.powersetCard h).image (gsState ν L)
    let NonGS : Finset (Fin N → Finset ℕ) := (ReachStates ν n (L + 1)) \ GS
    have hGS_sub : GS ⊆ ReachStates ν n (L + 1) := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
      exact (gsOcc_properties hlo hhi hS).2.2.1
    have hgs_inj : Set.InjOn (gsState ν L) (shell.powersetCard h : Set (Finset (Fin N))) := by
      intro S₁ hS₁ S₂ hS₂ heq
      rcases Finset.mem_powersetCard.mp hS₁ with ⟨hsub₁, _⟩
      rcases Finset.mem_powersetCard.mp hS₂ with ⟨hsub₂, _⟩
      ext j
      have hj := congrArg Finset.card (congrFun heq j)
      simp only [gsState, Finset.card_range, gsOcc] at hj
      by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · have hν : ν j ≤ L := (Finset.mem_filter.mp (hsub₁ h1)).2
        simp only [h1, h2, ↓reduceIte] at hj; omega
      · have hν : ν j ≤ L := (Finset.mem_filter.mp (hsub₂ h2)).2
        simp only [h1, h2, ↓reduceIte] at hj; omega
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    -- (3a) Ground-state sum converges uniformly to `Ainf`!
    let η_gs : ℝ := (ε / 2) * denNorm / (((shell.powersetCard h).card : ℝ) + 1)
    have hη_gs_pos : 0 < η_gs := by positivity
    have hGS_ev : ∀ᶠ x : ℝ in atTop, ∀ S ∈ shell.powersetCard h, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
        ‖((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
            ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * pinWeight ν x (shapeDelta x u) (gsState ν L S) -
          ((scalar * own * cross : ℝ) : ℂ) *
            Complex.exp (-u * c₀) * u ^ (-(Z : ℤ)) *
            (Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
              ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))‖ ≤ η_gs := by
      rw [eventually_all_finset]
      intro S hS
      simpa only [hZ_eq] using gs_term_uniform_limit he hlo hhi hfill hS η_gs hη_gs_pos
    -- (3b) Each non-ground-state term `A ∈ NonGS` tends to `0` uniformly on `sphere 0 1`!
    let η_non : ℝ := (ε / 2) / ((NonGS.card : ℝ) + 1)
    have hη_non_pos : 0 < η_non := by positivity
    have hNonGS_ev : ∀ᶠ x : ℝ in atTop, ∀ A ∈ NonGS, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
        ‖((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
          ((Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm) : ℝ) : ℂ) *
          (((n.descFactorial (totCard A) : ℕ) : ℂ) *
            pinWeight ν x (shapeDelta x u) A *
            mixedInt ν x (shapeDelta x u) A (n - totCard A) (fun _ => -(L : ℝ) / 2 - 1 / 8))‖ ≤ η_non := by
      rw [eventually_all_finset]
      intro A hA
      have hA_reach : A ∈ ReachStates ν n (L + 1) := (Finset.mem_sdiff.mp hA).1
      have hA_notGS : ∀ S ∈ shell.powersetCard h, A ≠ gsState ν L S := fun S hS hAS =>
        (Finset.mem_sdiff.mp hA).2 (Finset.mem_image.mpr ⟨S, hS, hAS.symm⟩)
      exact nonGS_term_uniform_tendsto_zero he hlo hhi hfill Z denNorm hA_reach hA_notGS η_non hη_non_pos
    -- Combine (3a) and (3b) via `fullShift` at level `L`!
    filter_upwards [eventually_gt_atTop (Real.exp (64 * ((N : ℝ) + 1))), hGS_ev, hNonGS_ev]
      with x hx hGS_x hNonGS_x u hu
    have hx1 : 1 < x := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)) hx
    have hx0 : 0 < x := by linarith
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hδ_lt : ∀ j, ‖shapeDelta x u j‖ < 1 / 32 := fun j => shapeDelta_norm_lt hx (by linarith) j
    have hδ_inj : ∀ i j : Fin N, i ≠ j → shapeDelta x u i ≠ shapeDelta x u j := fun i j hij h0 =>
      shapeDelta_diff_ne_half_int hx hu_norm i j hij 0 (by simpa [sub_eq_zero] using h0)
    have hshift := fullShift ν n hx0 (shapeDelta x u) hδ_lt hδ_inj L
    let pref : ℂ := ((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
      ((Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm) : ℝ) : ℂ)
    have hF_split : F x u =
        (∑ S ∈ shell.powersetCard h,
          ((denNorm : ℝ) : ℂ)⁻¹ *
            (((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
              ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * pinWeight ν x (shapeDelta x u) (gsState ν L S))) +
        (∑ A ∈ NonGS,
          pref * (((n.descFactorial (totCard A) : ℕ) : ℂ) *
            pinWeight ν x (shapeDelta x u) A *
            mixedInt ν x (shapeDelta x u) A (n - totCard A) (fun _ => -(L : ℝ) / 2 - 1 / 8))) := by
      dsimp only [F, pref]
      rw [hshift, Finset.mul_sum]
      rw [← Finset.sum_sdiff hGS_sub, add_comm]
      congr 1
      rw [Finset.sum_image hgs_inj]
      refine Finset.sum_congr rfl fun S hS => ?_
      have htc := (gsOcc_properties hlo hhi hS).2.2.2
      rw [htc, Nat.descFactorial_self, Nat.sub_self, mixedInt_zero, mul_one]
      have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hden_ne : (denNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenNorm_pos.ne'
      push_cast
      field_simp [hfac_ne, hden_ne]
    have hAinf_sum : Ainf u =
        ∑ S ∈ shell.powersetCard h,
          ((denNorm : ℝ) : ℂ)⁻¹ *
            (((scalar * own * cross : ℝ) : ℂ) *
              Complex.exp (-u * c₀) * u ^ (-(Z : ℤ)) *
              (Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
                ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))) := by
      dsimp only [Ainf, Kconst, denNorm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      push_cast; ring
    rw [hF_split, hAinf_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    let diffGS (S : Finset (Fin N)) : ℂ :=
      ((denNorm : ℝ) : ℂ)⁻¹ *
        (((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
            ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * pinWeight ν x (shapeDelta x u) (gsState ν L S) -
          ((scalar * own * cross : ℝ) : ℂ) *
            Complex.exp (-u * c₀) * u ^ (-(Z : ℤ)) *
            (Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
              ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ))))
    let termNonGS (A : Fin N → Finset ℕ) : ℂ :=
      pref * (((n.descFactorial (totCard A) : ℕ) : ℂ) *
        pinWeight ν x (shapeDelta x u) A *
        mixedInt ν x (shapeDelta x u) A (n - totCard A) (fun _ => -(L : ℝ) / 2 - 1 / 8))
    have hsum_diff : (∑ S ∈ shell.powersetCard h,
        (((denNorm : ℝ) : ℂ)⁻¹ *
            (((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
              ((Real.Gamma (1 / 2) ^ n : ℝ) : ℂ) * pinWeight ν x (shapeDelta x u) (gsState ν L S)) -
          ((denNorm : ℝ) : ℂ)⁻¹ *
            (((scalar * own * cross : ℝ) : ℂ) *
              Complex.exp (-u * c₀) * u ^ (-(Z : ℤ)) *
              (Complex.exp (-u * ∑ j ∈ S, (shapeSlope j : ℂ)) /
                ∏ i ∈ shell \ S, ∏ j ∈ S, ((shapeSlope i : ℂ) - (shapeSlope j : ℂ)))))) =
        ∑ S ∈ shell.powersetCard h, diffGS S :=
      Finset.sum_congr rfl fun S _ => by dsimp only [diffGS]; ring
    rw [hsum_diff]
    have h1_le : ‖∑ S ∈ shell.powersetCard h, diffGS S‖ ≤ ε / 2 := by
      calc ‖∑ S ∈ shell.powersetCard h, diffGS S‖
          ≤ ∑ S ∈ shell.powersetCard h, ‖diffGS S‖ := norm_sum_le _ _
        _ ≤ ∑ _S ∈ shell.powersetCard h, (denNorm⁻¹ * η_gs) := by
            refine Finset.sum_le_sum fun S hS => ?_
            dsimp only [diffGS]
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hdenNorm_pos.le]
            exact mul_le_mul_of_nonneg_left (hGS_x S hS u hu) (inv_nonneg.mpr hdenNorm_pos.le)
        _ = ((shell.powersetCard h).card : ℝ) * (denNorm⁻¹ * η_gs) := by simp
        _ ≤ ε / 2 := by
            dsimp [η_gs]
            have hcan : denNorm⁻¹ * ((ε / 2) * denNorm / (((shell.powersetCard h).card : ℝ) + 1)) =
                (ε / 2) / (((shell.powersetCard h).card : ℝ) + 1) := by
              field_simp [hdenNorm_pos.ne']
            rw [hcan, mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have h2_le : ‖∑ A ∈ NonGS, termNonGS A‖ ≤ ε / 2 := by
      calc ‖∑ A ∈ NonGS, termNonGS A‖
          ≤ ∑ A ∈ NonGS, ‖termNonGS A‖ := norm_sum_le _ _
        _ ≤ ∑ _A ∈ NonGS, η_non := Finset.sum_le_sum fun A hA => hNonGS_x A hA u hu
        _ = (NonGS.card : ℝ) * η_non := by simp
        _ ≤ ε / 2 := by
            dsimp [η_non]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    calc ‖(∑ S ∈ shell.powersetCard h, diffGS S) + ∑ A ∈ NonGS, termNonGS A‖
        ≤ ‖∑ S ∈ shell.powersetCard h, diffGS S‖ + ‖∑ A ∈ NonGS, termNonGS A‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1_le h2_le
      _ = ε := add_halves ε
  -- Step 4: Transfer the uniform limit on `sphere 0 1` to the center `u = 0` via `constant_coefficient_error`!
  have hF0_tendsto : Tendsto (fun x : ℝ => F x 0) atTop (𝓝 ((D * Kconst : ℝ) : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop (Real.exp (64 * ((N : ℝ) + 1))), hF_unif (ε / 2) (half_pos hε)]
      with x hx hbound
    rw [dist_eq_norm, ← havg_Ainf]
    have hF_diff : DiffContOnCl ℂ (F x) (Metric.ball 0 1) := by
      have hM := diffContOnCl_mixedInt ν n hx
      exact ⟨hM.1.const_mul _, hM.2.const_mul _⟩
    have hcc := constant_coefficient_error zero_lt_one (F x) Ainf hF_diff hAinf_int hbound
    linarith
  -- Step 5: Take `.re` and match `(F x 0).re` with `x^a / (log x)^Z * B x`!
  have hRe := (Complex.continuous_re.continuousAt.tendsto.comp hF0_tendsto)
  simp only [Complex.ofReal_re] at hRe
  refine hRe.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  -- Check `(F x 0).re = x ^ a / (Real.log x) ^ Z * B x`!
  have ha_split : (a : ℝ) - (n : ℝ) * ((n : ℝ) + 1) / 4 = (Emin : ℝ) / 2 := by
    have hdvd : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    have hC_eq : (C : ℝ) = ((n : ℝ) * ((n : ℝ) + 1)) / 2 + (Emin : ℝ) := by
      dsimp only [C, occupationCost, Emin]
      rw [Nat.cast_add, Nat.cast_div hdvd (by norm_num)]
      push_cast; rfl
    dsimp [a]; rw [hC_eq]; ring
  have hx_pow_eq : x ^ a * x ^ (-((n : ℝ) * ((n : ℝ) + 1) / 4)) = x ^ ((Emin : ℝ) / 2) := by
    rw [← Real.rpow_add hx0, ← sub_eq_add_neg, ha_split]
  -- Simplify `F x 0`: at `u = 0`, `shapeDelta x 0 = 0`, `P_ladder ∅ w = Gamma w`.
  have hM0_eq : mixedInt ν x (shapeDelta x 0) (fun _ => ∅) n (fun _ => (1 : ℝ) / 8) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
      ∫ w : Fin n → ℝ,
        (∏ i : Fin n, (x : ℂ) ^ ((1 / 8 : ℂ) + I * (w i : ℂ)) *
            Complex.Gamma (1 / 2 - ((1 / 8 : ℂ) + I * (w i : ℂ))) *
            ∏ j : Fin N, Complex.Gamma ((ν j : ℂ) / 2 + ((1 / 8 : ℂ) + I * (w i : ℂ)))) *
        ∏ i : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
          -(((1 / 8 : ℂ) + I * (w i : ℂ)) - ((1 / 8 : ℂ) + I * (w k : ℂ))) *
            Complex.tan ((Real.pi : ℂ) * (((1 / 8 : ℂ) + I * (w i : ℂ)) - ((1 / 8 : ℂ) + I * (w k : ℂ)))) := by
    unfold mixedInt
    have hpi : ((2 * (Real.pi : ℂ))⁻¹ ^ n) = (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ := by
      rw [inv_pow]; push_cast; rfl
    rw [hpi]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    unfold contIntegrand H2C_P_ladder OMA.P_arxiv_2611_22414_R2_H2_C.P_ladder pairWeight shapeDelta
    simp only [zero_div, zero_mul, add_zero, Finset.prod_empty, mul_one]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_comm (w i : ℂ) I]; push_cast; rfl
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
      rw [mul_comm (w i : ℂ) I, mul_comm (w k : ℂ) I]; push_cast; rfl
  change (F x 0).re = _
  dsimp only [F]
  have hreal_pref :
      ((x ^ ((Emin : ℝ) / 2) / (Real.log x) ^ Z : ℝ) : ℂ) *
        ((Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * denNorm) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ =
      (((x ^ a / (Real.log x) ^ Z *
        (Real.Gamma (1 / 2) ^ n / ((n.factorial : ℝ) * gammaSuperfactorial n) *
          x ^ (-((n : ℝ) * ((n : ℝ) + 1) / 4)) / (Q * (2 * Real.pi) ^ n))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [← hx_pow_eq]
    dsimp [denNorm]
    ring
  rw [hM0_eq, ← mul_assoc _ (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹, hreal_pref, Complex.re_ofReal_mul, mul_assoc]

end OMA.P_arxiv_2611_22414_R2_H2_D2

theorem OMA.solution : OMA.R_arxiv_2611_22414_R2.H2 :=
  OMA.P_arxiv_2611_22414_R2_H2_D2.H2_proof
