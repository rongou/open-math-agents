import OMAStatements.S_mo_157966
import Mathlib

namespace MO157966

-- === FubiniAndIBP.lean ===
section
open MeasureTheory Set Filter Topology Real
open scoped BigOperators

noncomputable section

abbrev Point := OMA.S_mo_157966.Point
abbrev Poly := OMA.S_mo_157966.Poly

-- ============================================================================
-- 1. Geometry of gFun c y = y + 1/2 - c * exp (2 * y)
-- ============================================================================

def gFun (c y : ℝ) : ℝ := y + 1 / 2 - c * Real.exp (2 * y)

def yStar (c : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (2 * c)

lemma gFun_hasDerivAt (c y : ℝ) :
    HasDerivAt (gFun c) (1 - 2 * c * Real.exp (2 * y)) y := by
  have h1 : HasDerivAt (fun y : ℝ => y + 1 / 2) 1 y := (hasDerivAt_id y).add_const _
  have h2 : HasDerivAt (fun y : ℝ => c * Real.exp (2 * y)) (c * (Real.exp (2 * y) * 2)) y := by
    have he : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    exact (he.exp).const_mul c
  exact (h1.sub h2).congr_deriv (by ring)

lemma gFun_continuous (c : ℝ) : Continuous (gFun c) :=
  (continuous_id.add continuous_const).sub (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

lemma gFun_deriv_eq (c y : ℝ) :
    1 - 2 * c * Real.exp (2 * y) = 2 * gFun c y - 2 * y := by
  unfold gFun; ring

lemma exp_two_yStar {c : ℝ} (hc : 0 < c) :
    Real.exp (2 * yStar c) = 1 / (2 * c) := by
  unfold yStar
  have h2c : 0 < 2 * c := by linarith
  have harg : 2 * (-(1 / 2 : ℝ) * Real.log (2 * c)) = -Real.log (2 * c) := by ring
  rw [harg, Real.exp_neg, Real.exp_log h2c, one_div]

lemma yStar_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) : 0 < yStar c := by
  unfold yStar
  have hlog : Real.log (2 * c) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

lemma gFun_yStar {c : ℝ} (hc0 : 0 < c) : gFun c (yStar c) = yStar c := by
  unfold gFun
  rw [exp_two_yStar hc0]
  have hc_ne : c ≠ 0 := ne_of_gt hc0
  field_simp [hc_ne]; ring

lemma gFun_strictMonoOn_left {c : ℝ} (hc0 : 0 < c) :
    StrictMonoOn (gFun c) (Iic (yStar c)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (gFun_continuous c).continuousOn (fun y hy => ?_)
  rw [interior_Iic] at hy
  rw [(gFun_hasDerivAt c y).deriv]
  have h1 : Real.exp (2 * y) < Real.exp (2 * yStar c) :=
    Real.exp_lt_exp.mpr (by linarith [Set.mem_Iio.mp hy])
  rw [exp_two_yStar hc0] at h1
  have h2 : 2 * c * Real.exp (2 * y) < 2 * c * (1 / (2 * c)) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  have h3 : 2 * c * (1 / (2 * c)) = 1 := by field_simp [ne_of_gt hc0]
  linarith

lemma gFun_strictAntiOn_right {c : ℝ} (hc0 : 0 < c) :
    StrictAntiOn (gFun c) (Ici (yStar c)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (gFun_continuous c).continuousOn (fun y hy => ?_)
  rw [interior_Ici] at hy
  rw [(gFun_hasDerivAt c y).deriv]
  have h1 : Real.exp (2 * yStar c) < Real.exp (2 * y) :=
    Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hy])
  rw [exp_two_yStar hc0] at h1
  have h2 : 2 * c * (1 / (2 * c)) < 2 * c * Real.exp (2 * y) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  have h3 : 2 * c * (1 / (2 * c)) = 1 := by field_simp [ne_of_gt hc0]
  linarith

lemma exists_yMinus {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ y ∈ Ioo (-(1 / 2 : ℝ)) (yStar c), gFun c y = 0 := by
  have hys : 0 < yStar c := yStar_pos hc0 hc1
  have hlo : gFun c (-(1 / 2 : ℝ)) < 0 := by
    unfold gFun; have : 0 < c * Real.exp (2 * (-(1 / 2 : ℝ))) := mul_pos hc0 (Real.exp_pos _)
    linarith
  have hhi : 0 < gFun c (yStar c) := by rw [gFun_yStar hc0]; exact hys
  have h0_mem : (0 : ℝ) ∈ Icc (gFun c (-(1 / 2 : ℝ))) (gFun c (yStar c)) := ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (by linarith : -(1 / 2 : ℝ) ≤ yStar c)
    (gFun_continuous c).continuousOn h0_mem
  refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 (fun h => by rw [← h] at hy_eq; linarith),
    lt_of_le_of_ne hy_mem.2 (fun h => by rw [h] at hy_eq; linarith)⟩, hy_eq⟩

lemma exists_yPlus {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ y : ℝ, yStar c < y ∧ gFun c y = 0 := by
  have hys : 0 < yStar c := yStar_pos hc0 hc1
  have hhi : 0 < gFun c (yStar c) := by rw [gFun_yStar hc0]; exact hys
  -- Pick B large enough that gFun c B < 0: since exp(2y) ≥ 1 + 2y + 2y^2 for y ≥ 0
  let B : ℝ := max (yStar c + 1) (2 / c + 1)
  have hB_gt : yStar c < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB_pos : 0 < B := lt_trans hys hB_gt
  have hB_ge : 2 / c + 1 ≤ B := le_max_right _ _
  have hB_neg : gFun c B < 0 := by
    unfold gFun
    have hexp : 1 + 2 * B + (2 * B) ^ 2 / 2 ≤ Real.exp (2 * B) := by
      have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * B) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hcB : 2 + c ≤ c * B := by
      have h1 : c * (2 / c + 1) ≤ c * B := mul_le_mul_of_nonneg_left hB_ge (le_of_lt hc0)
      have h2 : c * (2 / c + 1) = 2 + c := by field_simp [ne_of_gt hc0]
      linarith
    have hmul : c * (1 + 2 * B + 2 * B ^ 2) ≤ c * Real.exp (2 * B) := by
      have : 1 + 2 * B + 2 * B ^ 2 = 1 + 2 * B + (2 * B) ^ 2 / 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hexp (le_of_lt hc0)
    have hquad : B + 1 / 2 < c * (1 + 2 * B + 2 * B ^ 2) := by
      have : 2 * B ^ 2 * c ≥ 4 * B := by nlinarith [hcB, hB_pos]
      nlinarith [hc0, hB_pos]
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc (gFun c B) (gFun c (yStar c)) := ⟨le_of_lt hB_neg, le_of_lt hhi⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' (le_of_lt hB_gt)
    (gFun_continuous c).continuousOn h0_mem
  exact ⟨y, lt_of_le_of_ne hy_mem.1 (fun h => by rw [← h] at hy_eq; linarith), hy_eq⟩

def yMinus (c : ℝ) : ℝ :=
  if h : 0 < c ∧ c < 1 / 2 then Classical.choose (exists_yMinus h.1 h.2) else 0

def yPlus (c : ℝ) : ℝ :=
  if h : 0 < c ∧ c < 1 / 2 then Classical.choose (exists_yPlus h.1 h.2) else 0

lemma yMinus_spec {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    yMinus c ∈ Ioo (-(1 / 2 : ℝ)) (yStar c) ∧ gFun c (yMinus c) = 0 := by
  unfold yMinus; rw [dif_pos ⟨hc0, hc1⟩]; exact Classical.choose_spec (exists_yMinus hc0 hc1)

lemma yPlus_spec {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    yStar c < yPlus c ∧ gFun c (yPlus c) = 0 := by
  unfold yPlus; rw [dif_pos ⟨hc0, hc1⟩]; exact Classical.choose_spec (exists_yPlus hc0 hc1)

lemma yMinus_lt_yPlus {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) : yMinus c < yPlus c :=
  lt_trans (yMinus_spec hc0 hc1).1.2 (yPlus_spec hc0 hc1).1

lemma gFun_nonneg_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) (y : ℝ) :
    0 ≤ gFun c y ↔ y ∈ Icc (yMinus c) (yPlus c) := by
  have hm := yMinus_spec hc0 hc1
  have hp := yPlus_spec hc0 hc1
  constructor
  · intro hy
    constructor
    · by_contra hlt; push Not at hlt
      have h1 : gFun c y < gFun c (yMinus c) :=
        gFun_strictMonoOn_left hc0 (le_of_lt (lt_trans hlt hm.1.2)) (le_of_lt hm.1.2) hlt
      linarith [hm.2]
    · by_contra hgt; push Not at hgt
      have h1 : gFun c y < gFun c (yPlus c) :=
        gFun_strictAntiOn_right hc0 (le_of_lt hp.1) (le_of_lt (lt_trans hp.1 hgt)) hgt
      linarith [hp.2]
  · rintro ⟨hy1, hy2⟩
    rcases le_or_gt y (yStar c) with hle | hgt
    · rw [← hm.2]
      exact (gFun_strictMonoOn_left hc0).monotoneOn (le_of_lt hm.1.2) hle hy1
    · rw [← hp.2]
      exact (gFun_strictAntiOn_right hc0).antitoneOn (le_of_lt hgt) (le_of_lt hp.1) hy2

lemma gFun_pos_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) (y : ℝ) :
    0 < gFun c y ↔ y ∈ Ioo (yMinus c) (yPlus c) := by
  have hm := yMinus_spec hc0 hc1
  have hp := yPlus_spec hc0 hc1
  constructor
  · intro hy
    have hcc := (gFun_nonneg_iff hc0 hc1 y).mp (le_of_lt hy)
    exact ⟨lt_of_le_of_ne hcc.1 (fun h => by rw [← h, hm.2] at hy; exact lt_irrefl 0 hy),
      lt_of_le_of_ne hcc.2 (fun h => by rw [h, hp.2] at hy; exact lt_irrefl 0 hy)⟩
  · rintro ⟨hy1, hy2⟩
    rcases le_or_gt y (yStar c) with hle | hgt
    · rw [← hm.2]
      exact gFun_strictMonoOn_left hc0 (le_of_lt hm.1.2) hle hy1
    · rw [← hp.2]
      exact gFun_strictAntiOn_right hc0 (le_of_lt hgt) (le_of_lt hp.1) hy2

-- ============================================================================
-- 2. Integrability on enclosedRegion 0, vanishing at 1/2, DCT at 0
-- ============================================================================

lemma mem_enclosedRegion_iff (c : ℝ) (z : Point) :
    z ∈ OMA.S_mo_157966.enclosedRegion c ↔ z 0 ^ 2 ≤ gFun c (z 1) := by
  unfold OMA.S_mo_157966.enclosedRegion OMA.S_mo_157966.hamiltonian gFun
  simp only [Set.mem_ofPred_eq]
  have hexp : 0 < Real.exp (2 * z 1) := Real.exp_pos _
  have hinv : Real.exp (-2 * z 1) = (Real.exp (2 * z 1))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv, inv_mul_eq_div, le_div_iff₀ hexp]
  constructor <;> intro h <;> linarith

lemma enclosedRegion_subset_zero {c : ℝ} (hc : 0 ≤ c) :
    OMA.S_mo_157966.enclosedRegion c ⊆ OMA.S_mo_157966.enclosedRegion 0 := by
  intro z hz
  rw [mem_enclosedRegion_iff] at hz ⊢
  unfold gFun at hz ⊢
  have : 0 ≤ c * Real.exp (2 * z 1) := mul_nonneg hc (le_of_lt (Real.exp_pos _))
  linarith

lemma enclosedRegion_half_subset :
    OMA.S_mo_157966.enclosedRegion (1 / 2) ⊆ {0} := by
  intro z hz
  rw [mem_enclosedRegion_iff] at hz
  unfold gFun at hz
  have hexp : 1 + 2 * z 1 ≤ Real.exp (2 * z 1) := by linarith [Real.add_one_le_exp (2 * z 1)]
  have hle : z 0 ^ 2 ≤ 0 := by linarith
  have hz0 : z 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have heq_exp : Real.exp (2 * z 1) = 1 + 2 * z 1 := by nlinarith [sq_nonneg (z 0)]
  have hz1 : z 1 = 0 := by
    by_contra hne
    have hlt := Real.add_one_lt_exp (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne)
    linarith
  ext i; fin_cases i
  · exact hz0
  · exact hz1

lemma abelianIntegral_half (P Q : Poly) :
    OMA.S_mo_157966.abelianIntegral P Q (1 / 2) = 0 := by
  unfold OMA.S_mo_157966.abelianIntegral
  have hmeas : volume (OMA.S_mo_157966.enclosedRegion (1 / 2)) = 0 :=
    measure_mono_null enclosedRegion_half_subset (by simp)
  rw [Measure.restrict_eq_zero.mpr hmeas, integral_zero_measure]

-- Elementary exponential-polynomial integrability bounds
lemma pow_le_factorial_mul_exp (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k ≤ (k.factorial : ℝ) * Real.exp t := by
  have h1 : t ^ k / (k.factorial : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t ht k
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  linarith [(div_le_iff₀ hfac).mp h1]

lemma integrable_exp_neg_sq_mul_abs_pow (a : ℕ) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2)) * |x| ^ a) volume := by
  have hint : Integrable (fun x : ℝ => ((a.factorial : ℝ) * 2 ^ a) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hint.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (abs_nonneg _) _))]
  have h1 : (|x| / 2) ^ a ≤ (a.factorial : ℝ) * Real.exp (|x| / 2) :=
    pow_le_factorial_mul_exp a (by positivity)
  have h2 : |x| ^ a ≤ (a.factorial : ℝ) * 2 ^ a * Real.exp (|x| / 2) := by
    rw [div_pow] at h1
    have h2a : (0 : ℝ) < 2 ^ a := by positivity
    have := (div_le_iff₀ h2a).mp h1
    linarith [show (a.factorial : ℝ) * Real.exp (|x| / 2) * 2 ^ a = (a.factorial : ℝ) * 2 ^ a * Real.exp (|x| / 2) by ring]
  -- Wait: use (x^2 / 2)^a instead of |x|/2? Even cleaner: |x| ≤ 1 + x^2/2 => |x|^a ≤ (1 + x^2/2)^a?
  -- Actually (1/2) * x^2 ≥ |x| / 2 - 1/8! Check: (|x| - 1/2)^2 ≥ 0 => x^2/2 ≥ |x|/2 - 1/8!
  have hsq : |x| / 2 - x ^ 2 ≤ -(1 / 2 : ℝ) * x ^ 2 + 1 / 8 := by
    have : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg _
    have hxa : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hexp_mul : Real.exp (-(x ^ 2)) * Real.exp (|x| / 2) ≤ Real.exp (1 / 8) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Oh! That has an extra Real.exp (1/8) factor — let's adjust hint!
  -- Wait: bound |x|^a directly with (x^2 / 2):
  -- For |x| ≤ 1: |x|^a ≤ 1 ≤ (a.factorial) * 2^a * exp(x^2/2).
  -- For |x| ≥ 1: |x|^a ≤ (x^2)^a = 2^a * (x^2 / 2)^a ≤ 2^a * a! * exp(x^2 / 2)!!
  have h3 : |x| ^ a ≤ (a.factorial : ℝ) * 2 ^ a * Real.exp (x ^ 2 / 2) := by
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have hp : |x| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
      have hfac : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
      have h2a : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
      have he : (1 : ℝ) ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
      nlinarith [mul_le_mul hfac h2a (by norm_num) (by positivity)]
    · have hx_sq : |x| ≤ x ^ 2 := by
        have : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith [hx1]
      have hp1 : |x| ^ a ≤ (x ^ 2) ^ a := pow_le_pow_left₀ (abs_nonneg _) hx_sq a
      have hp2 : (x ^ 2 / 2) ^ a ≤ (a.factorial : ℝ) * Real.exp (x ^ 2 / 2) :=
        pow_le_factorial_mul_exp a (by positivity)
      rw [div_pow] at hp2
      have h2a : (0 : ℝ) < 2 ^ a := by positivity
      have hp3 := (div_le_iff₀ h2a).mp hp2
      linarith [hp1, hp3, show (a.factorial : ℝ) * Real.exp (x ^ 2 / 2) * 2 ^ a =
        (a.factorial : ℝ) * 2 ^ a * Real.exp (x ^ 2 / 2) by ring]
  calc Real.exp (-(x ^ 2)) * |x| ^ a
      ≤ Real.exp (-(x ^ 2)) * ((a.factorial : ℝ) * 2 ^ a * Real.exp (x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos _))
    _ = ((a.factorial : ℝ) * 2 ^ a) * (Real.exp (-(x ^ 2)) * Real.exp (x ^ 2 / 2)) := by ring
    _ = ((a.factorial : ℝ) * 2 ^ a) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

lemma integrableOn_exp_neg_mul_abs_pow_Ici (b : ℕ) :
    IntegrableOn (fun y : ℝ => Real.exp (-y) * |y| ^ b) (Ici (-(1 / 2 : ℝ))) volume := by
  have hint_Ioi : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y)) (Ioi (-(1 / 2 : ℝ))) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) (-(1 / 2 : ℝ))
  have hint_Ici : IntegrableOn (fun y : ℝ => ((b.factorial : ℝ) * 2 ^ b * Real.exp (1 / 2)) * Real.exp (-(1 / 2 : ℝ) * y))
      (Ici (-(1 / 2 : ℝ))) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hint_Ioi.const_mul _
  refine hint_Ici.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (abs_nonneg _) _))]
  have hy_abs : |y| ≤ y + 1 := by
    rw [abs_le]; constructor <;> linarith [Set.mem_Ici.mp hy]
  have hy1_nn : 0 ≤ (y + 1) / 2 := by linarith [Set.mem_Ici.mp hy]
  have hp1 : |y| ^ b ≤ (y + 1) ^ b := pow_le_pow_left₀ (abs_nonneg _) hy_abs b
  have hp2 : ((y + 1) / 2) ^ b ≤ (b.factorial : ℝ) * Real.exp ((y + 1) / 2) :=
    pow_le_factorial_mul_exp b hy1_nn
  rw [div_pow] at hp2
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hp3 : (y + 1) ^ b ≤ (b.factorial : ℝ) * 2 ^ b * Real.exp ((y + 1) / 2) := by
    have := (div_le_iff₀ h2b).mp hp2
    linarith [show (b.factorial : ℝ) * Real.exp ((y + 1) / 2) * 2 ^ b =
      (b.factorial : ℝ) * 2 ^ b * Real.exp ((y + 1) / 2) by ring]
  calc Real.exp (-y) * |y| ^ b
      ≤ Real.exp (-y) * ((b.factorial : ℝ) * 2 ^ b * Real.exp ((y + 1) / 2)) :=
        mul_le_mul_of_nonneg_left (le_trans hp1 hp3) (le_of_lt (Real.exp_pos _))
    _ = ((b.factorial : ℝ) * 2 ^ b * Real.exp (1 / 2)) * Real.exp (-(1 / 2 : ℝ) * y) := by
        have hmul_exp : Real.exp (-y) * Real.exp ((y + 1) / 2) = Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * y) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (-y) * ((b.factorial : ℝ) * 2 ^ b * Real.exp ((y + 1) / 2))
            = (b.factorial : ℝ) * 2 ^ b * (Real.exp (-y) * Real.exp ((y + 1) / 2)) := by ring
          _ = (b.factorial : ℝ) * 2 ^ b * (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * y)) := by rw [hmul_exp]
          _ = ((b.factorial : ℝ) * 2 ^ b * Real.exp (1 / 2)) * Real.exp (-(1 / 2 : ℝ) * y) := by ring

def pairRegion (c : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 ≤ gFun c p.2}

lemma pairRegion_eq_preimage (c : ℝ) :
    OMA.S_mo_157966.enclosedRegion c = (MeasurableEquiv.finTwoArrow) ⁻¹' (pairRegion c) := by
  ext z; simp [pairRegion, mem_enclosedRegion_iff, MeasurableEquiv.finTwoArrow]

lemma measurableSet_pairRegion (c : ℝ) : MeasurableSet (pairRegion c) := by
  unfold pairRegion
  exact measurableSet_le (measurable_fst.pow_const 2) ((gFun_continuous c).measurable.comp measurable_snd)

lemma measurableSet_enclosedRegion (c : ℝ) : MeasurableSet (OMA.S_mo_157966.enclosedRegion c) := by
  rw [pairRegion_eq_preimage]; exact (measurableSet_pairRegion c).preimage (MeasurableEquiv.finTwoArrow).measurable

lemma integrableOn_monomial_pairRegion_zero (a b : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * p.1 ^ a * p.2 ^ b) (pairRegion 0) volume := by
  have hprod : Integrable (fun p : ℝ × ℝ =>
      (Real.exp (1 / 2) * (Real.exp (-(p.1 ^ 2)) * |p.1| ^ a)) *
      ((Ici (-(1 / 2 : ℝ))).indicator (fun y => Real.exp (-y) * |y| ^ b) p.2)) volume := by
    have hf : Integrable (fun x : ℝ => Real.exp (1 / 2) * (Real.exp (-(x ^ 2)) * |x| ^ a)) volume :=
      (integrable_exp_neg_sq_mul_abs_pow a).const_mul _
    have hg : Integrable ((Ici (-(1 / 2 : ℝ))).indicator (fun y : ℝ => Real.exp (-y) * |y| ^ b)) volume :=
      (integrableOn_exp_neg_mul_abs_pow_Ici b).integrable_indicator measurableSet_Ici
    exact hf.mul_prod hg
  refine (hprod.integrableOn).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_pairRegion 0)] with p hp
  have hp_ineq : p.1 ^ 2 ≤ p.2 + 1 / 2 := by
    simpa [pairRegion, gFun] using hp
  have hy_mem : p.2 ∈ Ici (-(1 / 2 : ℝ)) := by
    rw [Set.mem_Ici]; nlinarith [sq_nonneg p.1]
  rw [Set.indicator_of_mem hy_mem]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, abs_pow]
  have hexp : Real.exp (-2 * p.2) ≤ Real.exp (1 / 2) * Real.exp (-(p.1 ^ 2)) * Real.exp (-p.2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnn : 0 ≤ |p.1| ^ a * |p.2| ^ b := by positivity
  calc Real.exp (-2 * p.2) * |p.1| ^ a * |p.2| ^ b
      = Real.exp (-2 * p.2) * (|p.1| ^ a * |p.2| ^ b) := by ring
    _ ≤ (Real.exp (1 / 2) * Real.exp (-(p.1 ^ 2)) * Real.exp (-p.2)) * (|p.1| ^ a * |p.2| ^ b) :=
        mul_le_mul_of_nonneg_right hexp hnn
    _ = (Real.exp (1 / 2) * (Real.exp (-(p.1 ^ 2)) * |p.1| ^ a)) * (Real.exp (-p.2) * |p.2| ^ b) := by ring

def divPoly (P Q : Poly) : Poly :=
  MvPolynomial.pderiv 0 P + MvPolynomial.pderiv 1 Q - MvPolynomial.C (2 : ℝ) * Q

lemma divPoly_eval (P Q : Poly) (z : Point) :
    MvPolynomial.eval z (divPoly P Q) =
      MvPolynomial.eval z (MvPolynomial.pderiv 0 P) +
      MvPolynomial.eval z (MvPolynomial.pderiv 1 Q) -
      2 * MvPolynomial.eval z Q := by
  unfold divPoly
  simp [map_sub, map_add]

lemma totalDegree_pderiv_le (i : Fin 2) (P : Poly) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le (fun d hd => ?_)
  have hne : MvPolynomial.coeff d (MvPolynomial.pderiv i P) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hne
  have hmem : d + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

lemma divPoly_totalDegree_le {n : ℕ} {P Q : Poly}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) :
    (divPoly P Q).totalDegree ≤ n := by
  unfold divPoly
  have h1 : (MvPolynomial.pderiv 0 P).totalDegree ≤ n :=
    le_trans (totalDegree_pderiv_le 0 P) hP
  have h2 : (MvPolynomial.pderiv 1 Q).totalDegree ≤ n :=
    le_trans (totalDegree_pderiv_le 1 Q) hQ
  have h3 : (MvPolynomial.C (2 : ℝ) * Q).totalDegree ≤ n :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hQ)
  exact le_trans (MvPolynomial.totalDegree_sub _ _)
    (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)) h3)

lemma eval_poly_fin2 (F : Poly) (x y : ℝ) :
    MvPolynomial.eval ![x, y] F =
      ∑ d ∈ F.support, F.coeff d * x ^ (d 0) * y ^ (d 1) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Fin.prod_univ_two]; simp [mul_assoc]

lemma abelianIntegral_eq_pairRegion (P Q : Poly) (c : ℝ) :
    OMA.S_mo_157966.abelianIntegral P Q c =
      ∫ p in pairRegion c, Real.exp (-2 * p.2) * MvPolynomial.eval ![p.1, p.2] (divPoly P Q) := by
  unfold OMA.S_mo_157966.abelianIntegral
  have heq : ∀ z : Point,
      Real.exp (-2 * z 1) * (MvPolynomial.eval z (MvPolynomial.pderiv 0 P) +
        MvPolynomial.eval z (MvPolynomial.pderiv 1 Q) - 2 * MvPolynomial.eval z Q) =
      (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * MvPolynomial.eval ![p.1, p.2] (divPoly P Q))
        (MeasurableEquiv.finTwoArrow z) := by
    intro z
    rw [← divPoly_eval]
    have hvec : ![z 0, z 1] = z := by
      ext i; fin_cases i <;> rfl
    simp [MeasurableEquiv.finTwoArrow, hvec]
  simp_rw [heq]
  rw [pairRegion_eq_preimage]
  have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact hmp.setIntegral_preimage_emb (MeasurableEquiv.finTwoArrow).measurableEmbedding
    (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * MvPolynomial.eval ![p.1, p.2] (divPoly P Q)) (pairRegion c)

lemma integrableOn_divPoly_pairRegion_zero (P Q : Poly) :
    IntegrableOn (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * MvPolynomial.eval ![p.1, p.2] (divPoly P Q))
      (pairRegion 0) volume := by
  have heq : (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * MvPolynomial.eval ![p.1, p.2] (divPoly P Q)) =
      fun p : ℝ × ℝ => ∑ d ∈ (divPoly P Q).support,
        (divPoly P Q).coeff d * (Real.exp (-2 * p.2) * p.1 ^ (d 0) * p.2 ^ (d 1)) := by
    ext p; rw [eval_poly_fin2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  rw [heq]
  exact integrable_finsetSum _ (fun d _ => (integrableOn_monomial_pairRegion_zero (d 0) (d 1)).const_mul _)

lemma measure_parabola_eq_zero :
    volume {p : ℝ × ℝ | p.1 ^ 2 = p.2 + 1 / 2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 = p.2 + 1 / 2} :=
    measurableSet_eq_fun (measurable_fst.pow_const 2) (measurable_snd.add measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hfun : (fun x : ℝ => volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 = p.2 + 1 / 2})) = fun _ => 0 := by
    ext x
    have hslice : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 = p.2 + 1 / 2} = {x ^ 2 - 1 / 2} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hslice, Real.volume_singleton]
  rw [hfun, lintegral_zero]

lemma abelianIntegral_zero_of_eq_zero_Ioo (P Q : Poly)
    (h : ∀ c ∈ Ioo (0 : ℝ) (1 / 2), OMA.S_mo_157966.abelianIntegral P Q c = 0) :
    OMA.S_mo_157966.abelianIntegral P Q 0 = 0 := by
  let f : ℝ × ℝ → ℝ := fun p => Real.exp (-2 * p.2) * MvPolynomial.eval ![p.1, p.2] (divPoly P Q)
  let cSeq : ℕ → ℝ := fun m => 1 / (2 * (m + 2 : ℝ))
  have hc_mem : ∀ m : ℕ, cSeq m ∈ Ioo (0 : ℝ) (1 / 2) := fun m => by
    dsimp [cSeq]; constructor
    · positivity
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [show (0 : ℝ) ≤ m by positivity]
  have hval : ∀ m : ℕ, ∫ p in pairRegion 0, (pairRegion (cSeq m)).indicator f p = 0 := by
    intro m
    rw [setIntegral_indicator (measurableSet_pairRegion (cSeq m))]
    have hsub : pairRegion (cSeq m) ⊆ pairRegion 0 := fun p hp => by
      simp only [pairRegion, gFun, Set.mem_ofPred_eq] at hp ⊢
      have : 0 ≤ cSeq m * Real.exp (2 * p.2) := mul_nonneg (le_of_lt (hc_mem m).1) (le_of_lt (Real.exp_pos _))
      linarith
    rw [inter_eq_right.mpr hsub, ← abelianIntegral_eq_pairRegion]
    exact h (cSeq m) (hc_mem m)
  have hint_f : IntegrableOn f (pairRegion 0) volume := integrableOn_divPoly_pairRegion_zero P Q
  have htend : Tendsto (fun m => ∫ p in pairRegion 0, (pairRegion (cSeq m)).indicator f p)
      atTop (𝓝 (∫ p in pairRegion 0, f p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖f p‖) ?_ hint_f.norm ?_ ?_
    · intro m; exact (hint_f.aestronglyMeasurable).indicator (measurableSet_pairRegion (cSeq m))
    · intro m; filter_upwards with p
      by_cases hp : p ∈ pairRegion (cSeq m)
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
    · have hnot_par : ∀ᵐ p ∂(volume.restrict (pairRegion 0)), p.1 ^ 2 ≠ p.2 + 1 / 2 := by
        rw [ae_restrict_iff' (measurableSet_pairRegion 0)]
        have hzero : volume {p : ℝ × ℝ | p.1 ^ 2 = p.2 + 1 / 2} = 0 := measure_parabola_eq_zero
        filter_upwards [compl_mem_ae_iff.mpr hzero] with p hp _
        exact hp
      filter_upwards [ae_restrict_mem (measurableSet_pairRegion 0), hnot_par] with p hp0 hne
      have hlt : p.1 ^ 2 < p.2 + 1 / 2 := lt_of_le_of_ne (by simpa [pairRegion, gFun] using hp0) hne
      have hgap : 0 < (p.2 + 1 / 2 - p.1 ^ 2) / Real.exp (2 * p.2) :=
        div_pos (by linarith) (Real.exp_pos _)
      have hc_tend : Tendsto cSeq atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => (2 * (m + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [cSeq, one_div] using h1
      have hev : ∀ᶠ m in atTop, p ∈ pairRegion (cSeq m) := by
        filter_upwards [hc_tend.eventually (gt_mem_nhds hgap)] with m hm
        simp only [pairRegion, gFun, Set.mem_ofPred_eq]
        have hmul := (lt_div_iff₀ (Real.exp_pos (2 * p.2))).mp hm
        linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with m hm
      exact (Set.indicator_of_mem hm f).symm
  rw [abelianIntegral_eq_pairRegion]
  exact tendsto_nhds_unique htend (by simp [hval])

-- ============================================================================
-- 3. Fubini reduction on c ∈ (0, 1/2) to Iab a b c
-- ============================================================================

def Iab (a b : ℕ) (c : ℝ) : ℝ :=
  ∫ y in yMinus c..yPlus c,
    Real.exp (-2 * y) * y ^ a * (gFun c y ^ b * Real.sqrt (gFun c y))

def J (k : ℕ) (c : ℝ) : ℝ := Iab 0 k c

lemma integral_pow_symm (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-Real.sqrt t)..(Real.sqrt t), x ^ m =
      if Even m then (2 / (m + 1 : ℝ)) * (t ^ (m / 2) * Real.sqrt t) else 0 := by
  rw [integral_pow]
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  by_cases hm : Even m
  · rw [if_pos hm]
    obtain ⟨k, rfl⟩ := hm
    have hodd : (-Real.sqrt t) ^ (k + k + 1) = -(Real.sqrt t ^ (k + k + 1)) := by
      rw [neg_pow, show (-1 : ℝ) ^ (k + k + 1) = -1 by
        rw [pow_succ, show k + k = 2 * k by ring, pow_mul]; norm_num]; ring
    rw [hodd, sub_neg_eq_add]
    have hpow : Real.sqrt t ^ (k + k + 1) = t ^ k * Real.sqrt t := by
      rw [pow_succ, show k + k = 2 * k by ring, pow_mul, hsq]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hpow, hdiv]; ring
  · rw [if_neg hm]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hm
    have heven : (-Real.sqrt t) ^ (2 * k + 1 + 1) = Real.sqrt t ^ (2 * k + 1 + 1) := by
      rw [neg_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    rw [heven, sub_self, zero_div]

lemma monomial_integral_pairRegion (a b : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∫ p in pairRegion c, Real.exp (-2 * p.2) * p.1 ^ a * p.2 ^ b =
      if Even a then (2 / (a + 1 : ℝ)) * Iab b (a / 2) c else 0 := by
  have hint_c : Integrable ((pairRegion c).indicator (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * p.1 ^ a * p.2 ^ b)) volume := by
    have hsub : pairRegion c ⊆ pairRegion 0 := fun p hp => by
      simp only [pairRegion, gFun, Set.mem_ofPred_eq] at hp ⊢
      have : 0 ≤ c * Real.exp (2 * p.2) := mul_nonneg (le_of_lt hc0) (le_of_lt (Real.exp_pos _))
      linarith
    exact ((integrableOn_monomial_pairRegion_zero a b).mono_set hsub).integrable_indicator
      (measurableSet_pairRegion c)
  rw [← integral_indicator (measurableSet_pairRegion c)]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_c]
  -- Evaluate inner x-integral for each y
  have hinner : ∀ y : ℝ,
      ∫ x : ℝ, (pairRegion c).indicator (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * p.1 ^ a * p.2 ^ b) (x, y) =
      (Icc (yMinus c) (yPlus c)).indicator
        (fun y => Real.exp (-2 * y) * y ^ b *
          (if Even a then (2 / (a + 1 : ℝ)) * (gFun c y ^ (a / 2) * Real.sqrt (gFun c y)) else 0)) y := by
    intro y
    by_cases hy : y ∈ Icc (yMinus c) (yPlus c)
    · rw [Set.indicator_of_mem hy]
      have hg : 0 ≤ gFun c y := (gFun_nonneg_iff hc0 hc1 y).mpr hy
      have hset : ∀ x : ℝ, (x, y) ∈ pairRegion c ↔ x ∈ Icc (-Real.sqrt (gFun c y)) (Real.sqrt (gFun c y)) := by
        intro x
        simp only [pairRegion, Set.mem_ofPred_eq, Set.mem_Icc]
        rw [← abs_le, ← Real.sqrt_sq_eq_abs]
        constructor
        · intro h; exact Real.sqrt_le_sqrt h
        · intro h; have := mul_self_le_mul_self (Real.sqrt_nonneg _) h
          rwa [Real.mul_self_sqrt (sq_nonneg x), Real.mul_self_sqrt hg] at this
      have hfun : (fun x : ℝ => (pairRegion c).indicator
            (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * p.1 ^ a * p.2 ^ b) (x, y)) =
          (Icc (-Real.sqrt (gFun c y)) (Real.sqrt (gFun c y))).indicator
            (fun x => (Real.exp (-2 * y) * y ^ b) * x ^ a) := by
        ext x; by_cases hx : (x, y) ∈ pairRegion c
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hset x).mp hx)]; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hset x).mpr hx)]
      rw [hfun, integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (gFun c y)]),
        intervalIntegral.integral_const_mul, integral_pow_symm a hg]
    · rw [Set.indicator_of_notMem hy]
      have hg : gFun c y < 0 := by
        by_contra hge; push Not at hge
        exact hy ((gFun_nonneg_iff hc0 hc1 y).mp hge)
      have hzero : (fun x : ℝ => (pairRegion c).indicator
          (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * p.1 ^ a * p.2 ^ b) (x, y)) = fun _ => 0 := by
        ext x; apply Set.indicator_of_notMem
        simp only [pairRegion, Set.mem_ofPred_eq]; linarith [sq_nonneg x]
      rw [hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt (yMinus_lt_yPlus hc0 hc1))]
  by_cases ha : Even a
  · rw [if_pos ha]; simp only [if_pos ha]
    unfold Iab
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y _ => by ring)
  · rw [if_neg ha]; simp [ha]

-- ============================================================================
-- 4. IBP reduction of Iab a b c into span {J 0 c, ..., J (a + b) c}
-- ============================================================================

lemma continuous_integrand_Iab (a b : ℕ) (c : ℝ) :
    Continuous (fun y : ℝ => Real.exp (-2 * y) * y ^ a * (gFun c y ^ b * Real.sqrt (gFun c y))) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_id.pow a)).mul
    (((gFun_continuous c).pow b).mul (Real.continuous_sqrt.comp (gFun_continuous c)))

lemma hasDerivAt_gFun_pow_sqrt {c y : ℝ} (b : ℕ) (hy : 0 ≤ gFun c y) :
    HasDerivAt (fun t => gFun c t ^ (b + 1) * Real.sqrt (gFun c t))
      (((b + 3 / 2 : ℝ) * (gFun c y ^ b * Real.sqrt (gFun c y))) * (1 - 2 * c * Real.exp (2 * y))) y := by
  rcases eq_or_lt_of_le hy with h0 | hpos
  · have h0' : gFun c y = 0 := h0.symm
    have hrhs : ((b + 3 / 2 : ℝ) * (gFun c y ^ b * Real.sqrt (gFun c y))) * (1 - 2 * c * Real.exp (2 * y)) = 0 := by
      rw [h0', Real.sqrt_zero, mul_zero, mul_zero, zero_mul]
    rw [hrhs, hasDerivAt_iff_tendsto_slope_zero]
    have hslope : Tendsto (fun t : ℝ => t⁻¹ * (gFun c (y + t) - gFun c y)) (𝓝[≠] 0)
        (𝓝 (1 - 2 * c * Real.exp (2 * y))) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (gFun_hasDerivAt c y)
    have hadd : Tendsto (fun t : ℝ => y + t) (𝓝 (0 : ℝ)) (𝓝 y) := by
      simpa [add_zero] using (tendsto_const_nhds (x := y)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    have hg_cont : Tendsto (fun t : ℝ => gFun c (y + t)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 := ((gFun_continuous c).tendsto y).comp hadd
      rw [h0'] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hfac : Tendsto (fun t : ℝ => gFun c (y + t) ^ b * Real.sqrt (gFun c (y + t))) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => gFun c (y + t) ^ b) (𝓝[≠] 0) (𝓝 ((0 : ℝ) ^ b)) := hg_cont.pow b
      have h2 : Tendsto (fun t : ℝ => Real.sqrt (gFun c (y + t))) (𝓝[≠] 0) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hg_cont
      simpa [Real.sqrt_zero] using h1.mul h2
    have hmul := hslope.mul hfac
    rw [mul_zero] at hmul
    refine hmul.congr (fun t => ?_)
    rw [h0', zero_pow (Nat.succ_ne_zero b), zero_mul, sub_zero, sub_zero, smul_eq_mul]
    ring
  · have hg := gFun_hasDerivAt c y
    have hpow : HasDerivAt (fun t => gFun c t ^ (b + 1))
        (((b + 1 : ℕ) : ℝ) * gFun c y ^ b * (1 - 2 * c * Real.exp (2 * y))) y :=
      hg.pow (b + 1)
    have hsq : HasDerivAt (fun t => Real.sqrt (gFun c t))
        ((1 - 2 * c * Real.exp (2 * y)) / (2 * Real.sqrt (gFun c y))) y :=
      hg.sqrt (ne_of_gt hpos)
    refine (hpow.mul hsq).congr_deriv ?_
    have hrt_pos : 0 < Real.sqrt (gFun c y) := Real.sqrt_pos.mpr hpos
    have hrt_sq : Real.sqrt (gFun c y) * Real.sqrt (gFun c y) = gFun c y := Real.mul_self_sqrt (le_of_lt hpos)
    have hterm : gFun c y ^ (b + 1) * ((1 - 2 * c * Real.exp (2 * y)) / (2 * Real.sqrt (gFun c y))) =
        (1 / 2 : ℝ) * (gFun c y ^ b * Real.sqrt (gFun c y)) * (1 - 2 * c * Real.exp (2 * y)) := by
      rw [mul_div_assoc', div_eq_iff (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hrt_pos))]
      rw [pow_succ]
      linear_combination -(gFun c y ^ b * (1 - 2 * c * Real.exp (2 * y))) * hrt_sq
    rw [hterm]; push_cast; ring

lemma Iab_recurrence_zero (b : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (2 * b + 3 : ℝ) * Iab 1 b c = (2 * b + 1 : ℝ) * Iab 0 (b + 1) c := by
  have hm := yMinus_spec hc0 hc1
  have hp := yPlus_spec hc0 hc1
  have hlt := yMinus_lt_yPlus hc0 hc1
  let Φ : ℝ → ℝ := fun y => Real.exp (-2 * y) * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y))
  let Φ' : ℝ → ℝ := fun y =>
    (2 * b + 1 : ℝ) * (Real.exp (-2 * y) * y ^ 0 * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y))) -
    (2 * b + 3 : ℝ) * (Real.exp (-2 * y) * y ^ 1 * (gFun c y ^ b * Real.sqrt (gFun c y)))
  have hderiv : ∀ y ∈ Set.uIcc (yMinus c) (yPlus c), HasDerivAt Φ (Φ' y) y := by
    intro y hy
    rw [Set.uIcc_of_le (le_of_lt hlt)] at hy
    have hgnn : 0 ≤ gFun c y := (gFun_nonneg_iff hc0 hc1 y).mpr hy
    have he : HasDerivAt (fun t => Real.exp (-2 * t)) (Real.exp (-2 * y) * (-2)) y := by
      have := (hasDerivAt_id y).const_mul (-2 : ℝ)
      simpa using this.exp
    have hgs := hasDerivAt_gFun_pow_sqrt b hgnn
    refine (he.mul hgs).congr_deriv ?_
    dsimp [Φ']
    rw [gFun_deriv_eq]; ring
  have hcont1 : Continuous (fun y => (2 * b + 1 : ℝ) * (Real.exp (-2 * y) * y ^ 0 * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y)))) :=
    continuous_const.mul (continuous_integrand_Iab 0 (b + 1) c)
  have hcont2 : Continuous (fun y => (2 * b + 3 : ℝ) * (Real.exp (-2 * y) * y ^ 1 * (gFun c y ^ b * Real.sqrt (gFun c y)))) :=
    continuous_const.mul (continuous_integrand_Iab 1 b c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hcont1.sub hcont2).intervalIntegrable _ _)
  have hΦm : Φ (yMinus c) = 0 := by dsimp [Φ]; rw [hm.2, Real.sqrt_zero, mul_zero, mul_zero]
  have hΦp : Φ (yPlus c) = 0 := by dsimp [Φ]; rw [hp.2, Real.sqrt_zero, mul_zero, mul_zero]
  rw [hΦp, hΦm, sub_self] at hftc
  dsimp [Φ'] at hftc
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  unfold Iab; linarith

lemma Iab_recurrence_succ (a b : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (2 * b + 3 : ℝ) * Iab (a + 2) b c =
      (2 * b + 1 : ℝ) * Iab (a + 1) (b + 1) c + (a + 1 : ℝ) * Iab a (b + 1) c := by
  have hm := yMinus_spec hc0 hc1
  have hp := yPlus_spec hc0 hc1
  have hlt := yMinus_lt_yPlus hc0 hc1
  let Φ : ℝ → ℝ := fun y => Real.exp (-2 * y) * y ^ (a + 1) * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y))
  let Φ' : ℝ → ℝ := fun y =>
    ((2 * b + 1 : ℝ) * (Real.exp (-2 * y) * y ^ (a + 1) * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y))) +
     (a + 1 : ℝ) * (Real.exp (-2 * y) * y ^ a * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y)))) -
    (2 * b + 3 : ℝ) * (Real.exp (-2 * y) * y ^ (a + 2) * (gFun c y ^ b * Real.sqrt (gFun c y)))
  have hderiv : ∀ y ∈ Set.uIcc (yMinus c) (yPlus c), HasDerivAt Φ (Φ' y) y := by
    intro y hy
    rw [Set.uIcc_of_le (le_of_lt hlt)] at hy
    have hgnn : 0 ≤ gFun c y := (gFun_nonneg_iff hc0 hc1 y).mpr hy
    have he : HasDerivAt (fun t => Real.exp (-2 * t)) (Real.exp (-2 * y) * (-2)) y := by
      have := (hasDerivAt_id y).const_mul (-2 : ℝ)
      simpa using this.exp
    have hy_pow : HasDerivAt (fun t : ℝ => t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * y ^ a) y :=
      hasDerivAt_pow (a + 1) y
    have hgs := hasDerivAt_gFun_pow_sqrt b hgnn
    refine ((he.mul hy_pow).mul hgs).congr_deriv ?_
    dsimp [Φ']
    rw [gFun_deriv_eq]; push_cast; ring
  have hcont1 : Continuous (fun y => (2 * b + 1 : ℝ) * (Real.exp (-2 * y) * y ^ (a + 1) * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y)))) :=
    continuous_const.mul (continuous_integrand_Iab (a + 1) (b + 1) c)
  have hcont2 : Continuous (fun y => (a + 1 : ℝ) * (Real.exp (-2 * y) * y ^ a * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y)))) :=
    continuous_const.mul (continuous_integrand_Iab a (b + 1) c)
  have hcont3 : Continuous (fun y => (2 * b + 3 : ℝ) * (Real.exp (-2 * y) * y ^ (a + 2) * (gFun c y ^ b * Real.sqrt (gFun c y)))) :=
    continuous_const.mul (continuous_integrand_Iab (a + 2) b c)
  have hint1 : IntervalIntegrable (fun y => (2 * b + 1 : ℝ) * (Real.exp (-2 * y) * y ^ (a + 1) * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y)))) volume (yMinus c) (yPlus c) :=
    hcont1.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y => (a + 1 : ℝ) * (Real.exp (-2 * y) * y ^ a * (gFun c y ^ (b + 1) * Real.sqrt (gFun c y)))) volume (yMinus c) (yPlus c) :=
    hcont2.intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun y => (2 * b + 3 : ℝ) * (Real.exp (-2 * y) * y ^ (a + 2) * (gFun c y ^ b * Real.sqrt (gFun c y)))) volume (yMinus c) (yPlus c) :=
    hcont3.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hint1.add hint2).sub hint3)
  have hΦm : Φ (yMinus c) = 0 := by dsimp [Φ]; rw [hm.2, Real.sqrt_zero, mul_zero, mul_zero]
  have hΦp : Φ (yPlus c) = 0 := by dsimp [Φ]; rw [hp.2, Real.sqrt_zero, mul_zero, mul_zero]
  rw [hΦp, hΦm, sub_self] at hftc
  dsimp [Φ'] at hftc
  rw [intervalIntegral.integral_sub (hint1.add hint2) hint3, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  unfold Iab; linarith

lemma Iab_in_span_J (n : ℕ) :
    ∀ a b : ℕ, a + b ≤ n →
      ∃ α : Fin (n + 1) → ℝ, ∀ c ∈ Ioo (0 : ℝ) (1 / 2),
        Iab a b c = ∑ k : Fin (n + 1), α k * J k c := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    match a with
    | 0 =>
      refine ⟨fun k => if k.val = b then 1 else 0, fun c _ => ?_⟩
      have hb_lt : b < n + 1 := by omega
      rw [Finset.sum_eq_single ⟨b, hb_lt⟩]
      · simp [J]
      · intro k _ hne; have : k.val ≠ b := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    | 1 =>
      obtain ⟨α, hα⟩ := ih 0 (by omega) (b + 1) (by omega)
      refine ⟨fun k => ((2 * b + 1 : ℝ) / (2 * b + 3 : ℝ)) * α k, fun c hc => ?_⟩
      have hrec := Iab_recurrence_zero b hc.1 hc.2
      have hpos : (0 : ℝ) < 2 * b + 3 := by positivity
      have h1 : Iab 1 b c = ((2 * b + 1 : ℝ) / (2 * b + 3 : ℝ)) * Iab 0 (b + 1) c := by
        rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpos)]; linarith
      rw [h1, hα c hc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    | a' + 2 =>
      obtain ⟨α1, hα1⟩ := ih (a' + 1) (by omega) (b + 1) (by omega)
      obtain ⟨α2, hα2⟩ := ih a' (by omega) (b + 1) (by omega)
      refine ⟨fun k => ((2 * b + 1 : ℝ) / (2 * b + 3 : ℝ)) * α1 k +
          ((a' + 1 : ℝ) / (2 * b + 3 : ℝ)) * α2 k, fun c hc => ?_⟩
      have hrec := Iab_recurrence_succ a' b hc.1 hc.2
      have hpos : (0 : ℝ) < 2 * b + 3 := by positivity
      have h1 : Iab (a' + 2) b c =
          ((2 * b + 1 : ℝ) / (2 * b + 3 : ℝ)) * Iab (a' + 1) (b + 1) c +
          ((a' + 1 : ℝ) / (2 * b + 3 : ℝ)) * Iab a' (b + 1) c := by
        have : ((2 * b + 1 : ℝ) / (2 * b + 3 : ℝ)) * Iab (a' + 1) (b + 1) c +
            ((a' + 1 : ℝ) / (2 * b + 3 : ℝ)) * Iab a' (b + 1) c =
            ((2 * b + 1 : ℝ) * Iab (a' + 1) (b + 1) c + (a' + 1 : ℝ) * Iab a' (b + 1) c) / (2 * b + 3 : ℝ) := by ring
        rw [this, eq_div_iff (ne_of_gt hpos)]; linarith
      rw [h1, hα1 c hc, hα2 c hc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)

theorem abelianIntegral_eq_sum_J {n : ℕ} {P Q : Poly}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) :
    ∃ α : Fin (n + 1) → ℝ, ∀ c ∈ Ioo (0 : ℝ) (1 / 2),
      OMA.S_mo_157966.abelianIntegral P Q c = ∑ k : Fin (n + 1), α k * J k c := by
  let F := divPoly P Q
  have hF_deg : F.totalDegree ≤ n := divPoly_totalDegree_le hP hQ
  have hterm : ∀ d ∈ F.support,
      ∃ α : Fin (n + 1) → ℝ, ∀ c ∈ Ioo (0 : ℝ) (1 / 2),
        F.coeff d * (∫ p in pairRegion c, Real.exp (-2 * p.2) * p.1 ^ (d 0) * p.2 ^ (d 1)) =
          ∑ k : Fin (n + 1), α k * J k c := by
    intro d hd
    have hdeg_d : d 0 + d 1 ≤ n := by
      have h1 : d.sum (fun _ e => e) ≤ F.totalDegree := MvPolynomial.le_totalDegree hd
      have h2 : d.sum (fun _ e => e) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    by_cases hev : Even (d 0)
    · obtain ⟨α, hα⟩ := Iab_in_span_J n (d 1) (d 0 / 2) (by omega)
      refine ⟨fun k => F.coeff d * (2 / (d 0 + 1 : ℝ)) * α k, fun c hc => ?_⟩
      rw [monomial_integral_pairRegion (d 0) (d 1) hc.1 hc.2, if_pos hev, hα c hc,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    · refine ⟨0, fun c hc => ?_⟩
      rw [monomial_integral_pairRegion (d 0) (d 1) hc.1 hc.2, if_neg hev, mul_zero]; simp
  choose αd hαd using hterm
  refine ⟨fun k => ∑ d ∈ F.support.attach, αd d.1 d.2 k, fun c hc => ?_⟩
  rw [abelianIntegral_eq_pairRegion]
  have hsub : pairRegion c ⊆ pairRegion 0 := fun p hp => by
    simp only [pairRegion, gFun, Set.mem_ofPred_eq] at hp ⊢
    have : 0 ≤ c * Real.exp (2 * p.2) := mul_nonneg (le_of_lt hc.1) (le_of_lt (Real.exp_pos _))
    linarith
  have hfun : (fun p : ℝ × ℝ => Real.exp (-2 * p.2) * MvPolynomial.eval ![p.1, p.2] F) =
      fun p : ℝ × ℝ => ∑ d ∈ F.support, F.coeff d * (Real.exp (-2 * p.2) * p.1 ^ (d 0) * p.2 ^ (d 1)) := by
    ext p; rw [eval_poly_fin2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  rw [hfun, integral_finsetSum _ (fun d _ => ((integrableOn_monomial_pairRegion_zero (d 0) (d 1)).mono_set hsub).const_mul _)]
  calc ∑ d ∈ F.support, ∫ p in pairRegion c, F.coeff d * (Real.exp (-2 * p.2) * p.1 ^ (d 0) * p.2 ^ (d 1))
      = ∑ d ∈ F.support.attach, F.coeff d.1 * (∫ p in pairRegion c, Real.exp (-2 * p.2) * p.1 ^ (d.1 0) * p.2 ^ (d.1 1)) := by
        rw [← Finset.sum_attach F.support]
        refine Finset.sum_congr rfl (fun d _ => integral_const_mul _ _)
    _ = ∑ d ∈ F.support.attach, ∑ k : Fin (n + 1), αd d.1 d.2 k * J k c :=
        Finset.sum_congr rfl (fun d _ => hαd d.1 d.2 c hc)
    _ = ∑ k : Fin (n + 1), (∑ d ∈ F.support.attach, αd d.1 d.2 k) * J k c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm)

end
end

-- === ShiftAndODE.lean ===
section
open MeasureTheory Set Filter Topology Real
open scoped BigOperators

noncomputable section

-- ============================================================================
-- 1. Shifted exponent hFun w = exp w - 1 - w and its two inverse branches
-- ============================================================================

def hFun (w : ℝ) : ℝ := Real.exp w - 1 - w

lemma hFun_hasDerivAt (w : ℝ) : HasDerivAt hFun (Real.exp w - 1) w := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp w) w :=
    (Real.hasDerivAt_exp w).sub_const 1
  exact h1.sub (hasDerivAt_id w)

lemma hFun_continuous : Continuous hFun :=
  (Real.continuous_exp.sub continuous_const).sub continuous_id

lemma hFun_nonneg (w : ℝ) : 0 ≤ hFun w := by
  unfold hFun; linarith [Real.add_one_le_exp w]

lemma hFun_zero : hFun 0 = 0 := by unfold hFun; simp

lemma hFun_pos_of_ne_zero {w : ℝ} (hw : w ≠ 0) : 0 < hFun w := by
  unfold hFun; linarith [Real.add_one_lt_exp hw]

lemma hFun_strictAntiOn_Iic : StrictAntiOn hFun (Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) hFun_continuous.continuousOn (fun w hw => ?_)
  rw [interior_Iic] at hw
  rw [(hFun_hasDerivAt w).deriv]
  have : Real.exp w < Real.exp 0 := Real.exp_lt_exp.mpr hw
  rw [Real.exp_zero] at this; linarith

lemma hFun_strictMonoOn_Ici : StrictMonoOn hFun (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hFun_continuous.continuousOn (fun w hw => ?_)
  rw [interior_Ici] at hw
  rw [(hFun_hasDerivAt w).deriv]
  have : Real.exp 0 < Real.exp w := Real.exp_lt_exp.mpr hw
  rw [Real.exp_zero] at this; linarith

lemma hFun_ge_half_sq {w : ℝ} (hw : 0 ≤ w) : w ^ 2 / 2 ≤ hFun w := by
  unfold hFun
  have := Real.sum_le_exp_of_nonneg hw 3
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

def cOfU (u : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-u)

lemma cOfU_mem {u : ℝ} (hu : 0 < u) : cOfU u ∈ Ioo (0 : ℝ) (1 / 2) := by
  unfold cOfU
  have h1 : 0 < Real.exp (-u) := Real.exp_pos _
  have h2 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  constructor <;> linarith

lemma yStar_cOfU (u : ℝ) : yStar (cOfU u) = u / 2 := by
  unfold yStar cOfU
  have h1 : 2 * ((1 / 2 : ℝ) * Real.exp (-u)) = Real.exp (-u) := by ring
  rw [h1, Real.log_exp]; ring

lemma two_mul_gFun_cOfU (u w : ℝ) :
    2 * gFun (cOfU u) ((w + u) / 2) = u - hFun w := by
  unfold gFun cOfU hFun
  have hexp : Real.exp (-u) * Real.exp (2 * ((w + u) / 2)) = Real.exp w := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * ((w + u) / 2 + 1 / 2 - (1 / 2) * Real.exp (-u) * Real.exp (2 * ((w + u) / 2)))
      = w + u + 1 - Real.exp (-u) * Real.exp (2 * ((w + u) / 2)) := by ring
    _ = w + u + 1 - Real.exp w := by rw [hexp]
    _ = u - (Real.exp w - 1 - w) := by ring

def wMinus (u : ℝ) : ℝ := 2 * yMinus (cOfU u) - u
def wPlus (u : ℝ) : ℝ := 2 * yPlus (cOfU u) - u

lemma wMinus_lt_zero {u : ℝ} (hu : 0 < u) : wMinus u < 0 := by
  have hc := cOfU_mem hu
  have hm := (yMinus_spec hc.1 hc.2).1.2
  rw [yStar_cOfU] at hm
  unfold wMinus; linarith

lemma wPlus_pos {u : ℝ} (hu : 0 < u) : 0 < wPlus u := by
  have hc := cOfU_mem hu
  have hp := (yPlus_spec hc.1 hc.2).1
  rw [yStar_cOfU] at hp
  unfold wPlus; linarith

lemma hFun_wMinus {u : ℝ} (hu : 0 < u) : hFun (wMinus u) = u := by
  have hc := cOfU_mem hu
  have hm := (yMinus_spec hc.1 hc.2).2
  have heq := two_mul_gFun_cOfU u (wMinus u)
  have harg : (wMinus u + u) / 2 = yMinus (cOfU u) := by unfold wMinus; ring
  rw [harg, hm] at heq; linarith

lemma hFun_wPlus {u : ℝ} (hu : 0 < u) : hFun (wPlus u) = u := by
  have hc := cOfU_mem hu
  have hp := (yPlus_spec hc.1 hc.2).2
  have heq := two_mul_gFun_cOfU u (wPlus u)
  have harg : (wPlus u + u) / 2 = yPlus (cOfU u) := by unfold wPlus; ring
  rw [harg, hp] at heq; linarith

lemma hFun_le_iff {u : ℝ} (hu : 0 < u) (w : ℝ) :
    hFun w ≤ u ↔ w ∈ Icc (wMinus u) (wPlus u) := by
  have hc := cOfU_mem hu
  have h1 : hFun w ≤ u ↔ 0 ≤ gFun (cOfU u) ((w + u) / 2) := by
    have := two_mul_gFun_cOfU u w; constructor <;> intro h <;> linarith
  rw [h1, gFun_nonneg_iff hc.1 hc.2]
  unfold wMinus wPlus
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

lemma hFun_lt_iff {u : ℝ} (hu : 0 < u) (w : ℝ) :
    hFun w < u ↔ w ∈ Ioo (wMinus u) (wPlus u) := by
  have hc := cOfU_mem hu
  have h1 : hFun w < u ↔ 0 < gFun (cOfU u) ((w + u) / 2) := by
    have := two_mul_gFun_cOfU u w; constructor <;> intro h <;> linarith
  rw [h1, gFun_pos_iff hc.1 hc.2]
  unfold wMinus wPlus
  simp only [Set.mem_Ioo]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

lemma wMinus_bounds {u : ℝ} (hu : 0 < u) : -u - 1 < wMinus u ∧ wMinus u < -u := by
  have hwm := hFun_wMinus hu
  have hwm_neg := wMinus_lt_zero hu
  unfold hFun at hwm
  have he_pos : 0 < Real.exp (wMinus u) := Real.exp_pos _
  have he_lt1 : Real.exp (wMinus u) < 1 := Real.exp_lt_one_iff.mpr hwm_neg
  constructor <;> linarith

lemma wPlus_le_sqrt {u : ℝ} (hu : 0 < u) : wPlus u ≤ Real.sqrt (2 * u) := by
  have hwp := wPlus_pos hu
  have h1 : wPlus u ^ 2 / 2 ≤ u := by
    have heq := hFun_wPlus hu
    linarith [hFun_ge_half_sq (le_of_lt hwp)]
  have h2 : wPlus u ^ 2 ≤ 2 * u := by linarith
  rw [← Real.sqrt_sq (le_of_lt hwp)]
  exact Real.sqrt_le_sqrt h2

lemma exp_wPlus_sub_one_gt {u : ℝ} (hu : 0 < u) : u < Real.exp (wPlus u) - 1 := by
  have hwp := wPlus_pos hu
  have heq := hFun_wPlus hu
  unfold hFun at heq; linarith

lemma wMinus_strictAntiOn : StrictAntiOn wMinus (Ioi 0) := by
  intro u1 hu1 u2 hu2 hlt
  by_contra hge; push Not at hge
  have h1 : hFun (wMinus u2) ≤ hFun (wMinus u1) :=
    hFun_strictAntiOn_Iic.antitoneOn (le_of_lt (wMinus_lt_zero hu1)) (le_of_lt (wMinus_lt_zero hu2)) hge
  rw [hFun_wMinus hu1, hFun_wMinus hu2] at h1
  linarith

lemma wPlus_strictMonoOn : StrictMonoOn wPlus (Ioi 0) := by
  intro u1 hu1 u2 hu2 hlt
  by_contra hge; push Not at hge
  have h1 : hFun (wPlus u2) ≤ hFun (wPlus u1) :=
    hFun_strictMonoOn_Ici.monotoneOn (le_of_lt (wPlus_pos hu2)) (le_of_lt (wPlus_pos hu1)) hge
  rw [hFun_wPlus hu1, hFun_wPlus hu2] at h1
  linarith

lemma wMinus_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt wMinus (1 / (Real.exp (wMinus u) - 1)) u := by
  have hneg := wMinus_lt_zero hu
  have hd_ne : Real.exp (wMinus u) - 1 ≠ 0 := by
    have : Real.exp (wMinus u) < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have hcont : ContinuousAt wMinus u := by
    -- Strict antitone left-inverse of continuous strict antitone hFun on (-∞, 0)!
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ1 : ℝ := min (ε / 2) (-wMinus u / 2)
    have hδ1_pos : 0 < δ1 := lt_min (by positivity) (by linarith)
    have hlt_l : wMinus u - δ1 < wMinus u := by linarith
    have hlt_r : wMinus u < wMinus u + δ1 := by linarith
    have hr_neg : wMinus u + δ1 < 0 := by have : δ1 ≤ -wMinus u / 2 := min_le_right _ _; linarith
    have hl_le : wMinus u - δ1 ≤ 0 := by linarith
    have hu_hi : u < hFun (wMinus u - δ1) := by
      have h1 := hFun_strictAntiOn_Iic hl_le (le_of_lt hneg) hlt_l
      rwa [hFun_wMinus hu] at h1
    have hu_lo : hFun (wMinus u + δ1) < u := by
      have h1 := hFun_strictAntiOn_Iic (le_of_lt hneg) (le_of_lt hr_neg) hlt_r
      rwa [hFun_wMinus hu] at h1
    let δ : ℝ := min (min (u / 2) (hFun (wMinus u - δ1) - u)) (u - hFun (wMinus u + δ1))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have ht_pos : 0 < t := by
      have : δ ≤ u / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [(abs_lt.mp ht).1]
    have ht_hi : t < hFun (wMinus u - δ1) := by
      have : δ ≤ hFun (wMinus u - δ1) - u := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [(abs_lt.mp ht).2]
    have ht_lo : hFun (wMinus u + δ1) < t := by
      have : δ ≤ u - hFun (wMinus u + δ1) := min_le_right _ _
      linarith [(abs_lt.mp ht).1]
    have hw_gt : wMinus u - δ1 < wMinus t := by
      by_contra hle; push Not at hle
      have := hFun_strictAntiOn_Iic.antitoneOn (le_of_lt (wMinus_lt_zero ht_pos)) hl_le hle
      rw [hFun_wMinus ht_pos] at this; linarith
    have hw_lt : wMinus t < wMinus u + δ1 := by
      by_contra hge; push Not at hge
      have := hFun_strictAntiOn_Iic.antitoneOn (le_of_lt hr_neg) (le_of_lt (wMinus_lt_zero ht_pos)) hge
      rw [hFun_wMinus ht_pos] at this; linarith
    have hδ1_le : δ1 ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith
  have hstrict : HasStrictDerivAt hFun (Real.exp (wMinus u) - 1) (wMinus u) :=
    ((Real.hasStrictDerivAt_exp (wMinus u)).sub_const 1).sub (hasStrictDerivAt_id (wMinus u))
  have hev : ∀ᶠ t in 𝓝 u, hFun (wMinus t) = t := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact hFun_wMinus ht
  simpa [one_div] using (hstrict.of_local_left_inverse hcont hd_ne hev).hasDerivAt

lemma wPlus_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt wPlus (1 / (Real.exp (wPlus u) - 1)) u := by
  have hpos := wPlus_pos hu
  have hd_ne : Real.exp (wPlus u) - 1 ≠ 0 := by
    have : 1 < Real.exp (wPlus u) := Real.one_lt_exp_iff.mpr hpos
    linarith
  have hcont : ContinuousAt wPlus u := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ1 : ℝ := min (ε / 2) (wPlus u / 2)
    have hδ1_pos : 0 < δ1 := lt_min (by positivity) (by linarith)
    have hl_pos : 0 < wPlus u - δ1 := by have : δ1 ≤ wPlus u / 2 := min_le_right _ _; linarith
    have hr_pos : 0 ≤ wPlus u + δ1 := by linarith
    have hu_lo : hFun (wPlus u - δ1) < u := by
      have h1 := hFun_strictMonoOn_Ici (le_of_lt hl_pos) (le_of_lt hpos) (by linarith)
      rwa [hFun_wPlus hu] at h1
    have hu_hi : u < hFun (wPlus u + δ1) := by
      have h1 := hFun_strictMonoOn_Ici (le_of_lt hpos) hr_pos (by linarith)
      rwa [hFun_wPlus hu] at h1
    let δ : ℝ := min (min (u / 2) (u - hFun (wPlus u - δ1))) (hFun (wPlus u + δ1) - u)
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have ht_pos : 0 < t := by
      have : δ ≤ u / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [(abs_lt.mp ht).1]
    have ht_lo : hFun (wPlus u - δ1) < t := by
      have : δ ≤ u - hFun (wPlus u - δ1) := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [(abs_lt.mp ht).1]
    have ht_hi : t < hFun (wPlus u + δ1) := by
      have : δ ≤ hFun (wPlus u + δ1) - u := min_le_right _ _
      linarith [(abs_lt.mp ht).2]
    have hw_gt : wPlus u - δ1 < wPlus t := by
      by_contra hle; push Not at hle
      have := hFun_strictMonoOn_Ici.monotoneOn (le_of_lt (wPlus_pos ht_pos)) (le_of_lt hl_pos) hle
      rw [hFun_wPlus ht_pos] at this; linarith
    have hw_lt : wPlus t < wPlus u + δ1 := by
      by_contra hge; push Not at hge
      have := hFun_strictMonoOn_Ici.monotoneOn hr_pos (le_of_lt (wPlus_pos ht_pos)) hge
      rw [hFun_wPlus ht_pos] at this; linarith
    have hδ1_le : δ1 ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith
  have hstrict : HasStrictDerivAt hFun (Real.exp (wPlus u) - 1) (wPlus u) :=
    ((Real.hasStrictDerivAt_exp (wPlus u)).sub_const 1).sub (hasStrictDerivAt_id (wPlus u))
  have hev : ∀ᶠ t in 𝓝 u, hFun (wPlus t) = t := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact hFun_wPlus ht
  simpa [one_div] using (hstrict.of_local_left_inverse hcont hd_ne hev).hasDerivAt

lemma wMinus_continuousOn : ContinuousOn wMinus (Ioi 0) :=
  fun _ hu => (wMinus_hasDerivAt hu).continuousAt.continuousWithinAt

lemma wPlus_continuousOn : ContinuousOn wPlus (Ioi 0) :=
  fun _ hu => (wPlus_hasDerivAt hu).continuousAt.continuousWithinAt

-- ============================================================================
-- 2. Definition of K k u and H u, and exact change of variables J -> K
-- ============================================================================

def K (k : ℕ) (u : ℝ) : ℝ :=
  (1 / (2 ^ (k + 1) * Real.sqrt 2)) *
    ∫ w in wMinus u..wPlus u, Real.exp (-w) * ((u - hFun w) ^ k * Real.sqrt (u - hFun w))

def H (u : ℝ) : ℝ :=
  (1 / (4 * Real.sqrt 2)) *
    ∫ w in wMinus u..wPlus u, (Real.sqrt (u - hFun w))⁻¹

def K0Deriv (u : ℝ) : ℝ :=
  (1 / (4 * Real.sqrt 2)) *
    ∫ w in wMinus u..wPlus u, Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹

lemma J_eq_exp_neg_mul_K (k : ℕ) {u : ℝ} (_hu : 0 < u) :
    J k (cOfU u) = Real.exp (-u) * K k u := by
  unfold J Iab K
  have hsub : ∫ w in wMinus u..wPlus u,
      Real.exp (-2 * ((w + u) / 2)) * ((w + u) / 2) ^ 0 *
        (gFun (cOfU u) ((w + u) / 2) ^ k * Real.sqrt (gFun (cOfU u) ((w + u) / 2))) =
      2 * ∫ y in yMinus (cOfU u)..yPlus (cOfU u),
        Real.exp (-2 * y) * y ^ 0 * (gFun (cOfU u) y ^ k * Real.sqrt (gFun (cOfU u) y)) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun y => Real.exp (-2 * y) * y ^ 0 * (gFun (cOfU u) y ^ k * Real.sqrt (gFun (cOfU u) y)))
      (a := wMinus u) (b := wPlus u) (c := (1 / 2 : ℝ)) (d := u / 2) (by norm_num)
    have hlo : (1 / 2 : ℝ) * wMinus u + u / 2 = yMinus (cOfU u) := by unfold wMinus; ring
    have hhi : (1 / 2 : ℝ) * wPlus u + u / 2 = yPlus (cOfU u) := by unfold wPlus; ring
    rw [hlo, hhi] at hcomp
    have hfun : (fun w : ℝ => Real.exp (-2 * ((w + u) / 2)) * ((w + u) / 2) ^ 0 *
        (gFun (cOfU u) ((w + u) / 2) ^ k * Real.sqrt (gFun (cOfU u) ((w + u) / 2)))) =
        fun w : ℝ => Real.exp (-2 * ((1 / 2 : ℝ) * w + u / 2)) * ((1 / 2 : ℝ) * w + u / 2) ^ 0 *
        (gFun (cOfU u) ((1 / 2 : ℝ) * w + u / 2) ^ k * Real.sqrt (gFun (cOfU u) ((1 / 2 : ℝ) * w + u / 2))) := by
      ext w; congr 2 <;> ring
    rw [hfun, hcomp]; simp [smul_eq_mul]
  have hsimp : ∫ w in wMinus u..wPlus u,
      Real.exp (-2 * ((w + u) / 2)) * ((w + u) / 2) ^ 0 *
        (gFun (cOfU u) ((w + u) / 2) ^ k * Real.sqrt (gFun (cOfU u) ((w + u) / 2))) =
      (Real.exp (-u) / (2 ^ k * Real.sqrt 2)) *
        ∫ w in wMinus u..wPlus u, Real.exp (-w) * ((u - hFun w) ^ k * Real.sqrt (u - hFun w)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    have hg : gFun (cOfU u) ((w + u) / 2) = (u - hFun w) / 2 := by
      have := two_mul_gFun_cOfU u w; linarith
    have hexp : Real.exp (-2 * ((w + u) / 2)) = Real.exp (-u) * Real.exp (-w) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hg, hexp, pow_zero, mul_one, div_pow, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsimp] at hsub
  have h2k : (2 ^ (k + 1) : ℝ) = 2 * 2 ^ k := by ring
  rw [h2k]
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  have hne2 : (2 ^ k * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  linarith [show Real.exp (-u) * (1 / (2 * 2 ^ k * Real.sqrt 2) *
      ∫ w in wMinus u..wPlus u, Real.exp (-w) * ((u - hFun w) ^ k * Real.sqrt (u - hFun w))) =
      (1 / 2) * ((Real.exp (-u) / (2 ^ k * Real.sqrt 2)) *
      ∫ w in wMinus u..wPlus u, Real.exp (-w) * ((u - hFun w) ^ k * Real.sqrt (u - hFun w))) by ring]

-- ============================================================================
-- 3. Exact derivative ladder: K (k + 1)' u = ((2k + 3) / 4) * K k u
-- ============================================================================

def posPowSqrt (k : ℕ) (x : ℝ) : ℝ := max 0 x ^ k * Real.sqrt (max 0 x)

lemma posPowSqrt_continuous (k : ℕ) : Continuous (posPowSqrt k) :=
  ((continuous_const.max continuous_id).pow k).mul
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id))

lemma posPowSqrt_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (posPowSqrt (k + 1)) ((k + 3 / 2 : ℝ) * posPowSqrt k x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hzero : posPowSqrt (k + 1) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      simp [posPowSqrt, max_eq_left (le_of_lt (Set.mem_Iio.mp ht))]
    have hval : (k + 3 / 2 : ℝ) * posPowSqrt k x = 0 := by
      simp [posPowSqrt, max_eq_left (le_of_lt hneg)]
    rw [hval]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero
  · have hval : (k + 3 / 2 : ℝ) * posPowSqrt k 0 = 0 := by
      simp [posPowSqrt]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun t : ℝ => max 0 t ^ k * Real.sqrt (max 0 t)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => max 0 t ^ k * Real.sqrt (max 0 t)) (𝓝 0) (𝓝 (max 0 0 ^ k * Real.sqrt (max 0 0))) :=
        (posPowSqrt_continuous k).tendsto 0
      simp only [max_self, Real.sqrt_zero, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t _ht
    simp only [posPowSqrt, zero_add, max_self, zero_pow (Nat.succ_ne_zero k), Real.sqrt_zero,
      mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rcases le_or_gt t 0 with htle | htpos
    · simp [max_eq_left htle]
    · rw [max_eq_right (le_of_lt htpos), abs_of_pos htpos,
        abs_of_pos (pow_pos htpos _), abs_of_nonneg (Real.sqrt_nonneg _), pow_succ]
      have hsimp : t⁻¹ * (t ^ k * t * Real.sqrt t) = t ^ k * Real.sqrt t := by
        field_simp [ne_of_gt htpos]
      rw [hsimp]
  · have hev : posPowSqrt (k + 1) =ᶠ[𝓝 x] fun t => t ^ (k + 1) * Real.sqrt t := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      simp [posPowSqrt, max_eq_right (le_of_lt (Set.mem_Ioi.mp ht))]
    have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
      simpa using (hasDerivAt_id x).sqrt (ne_of_gt hpos)
    refine ((hpow.mul hsq).congr_deriv ?_).congr_of_eventuallyEq hev
    simp only [posPowSqrt, max_eq_right (le_of_lt hpos)]
    have hrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
    have hrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hpos)
    have hterm : x ^ (k + 1) * (1 / (2 * Real.sqrt x)) = (1 / 2 : ℝ) * (x ^ k * Real.sqrt x) := by
      rw [mul_one_div, div_eq_iff (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hrt_pos)), pow_succ]
      linear_combination -(x ^ k) * hrt_sq
    rw [hterm]; push_cast; ring

lemma K_eq_box_integral (k : ℕ) {u M : ℝ} (hu : 0 < u)
    (hMl : -M ≤ wMinus u) (hMr : wPlus u ≤ M) :
    K k u = (1 / (2 ^ (k + 1) * Real.sqrt 2)) *
      ∫ w in Icc (-M) M, Real.exp (-w) * posPowSqrt k (u - hFun w) := by
  unfold K
  congr 1
  have hlt : wMinus u < wPlus u := lt_trans (wMinus_lt_zero hu) (wPlus_pos hu)
  have hsub : Icc (wMinus u) (wPlus u) ⊆ Icc (-M) M := fun w hw => ⟨le_trans hMl hw.1, le_trans hw.2 hMr⟩
  have hfun : ∀ w ∈ Icc (-M) M,
      Real.exp (-w) * posPowSqrt k (u - hFun w) =
      (Icc (wMinus u) (wPlus u)).indicator
        (fun w => Real.exp (-w) * ((u - hFun w) ^ k * Real.sqrt (u - hFun w))) w := by
    intro w _
    by_cases hw : w ∈ Icc (wMinus u) (wPlus u)
    · rw [Set.indicator_of_mem hw]
      have hnn : 0 ≤ u - hFun w := by linarith [(hFun_le_iff hu w).mpr hw]
      simp [posPowSqrt, max_eq_right hnn]
    · rw [Set.indicator_of_notMem hw]
      have hneg : u - hFun w < 0 := by
        by_contra hge; push Not at hge
        exact hw ((hFun_le_iff hu w).mp (by linarith))
      simp [posPowSqrt, max_eq_left (le_of_lt hneg)]
  rw [setIntegral_congr_fun measurableSet_Icc hfun,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt hlt)]

lemma K_hasDerivAt_succ (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (K (k + 1)) (((2 * (k + 1 : ℕ) + 1 : ℝ) / 4) * K k u) u := by
  let M : ℝ := u + 3
  have hbox : ∀ t ∈ Ioo (u / 2) (u + 1), -M ≤ wMinus t ∧ wPlus t ≤ M := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hwm := (wMinus_bounds ht_pos).1
    have hwp := wPlus_le_sqrt ht_pos
    have hrt : Real.sqrt (2 * t) ≤ t + 1 := by
      have hsq : 2 * t ≤ (t + 1) ^ 2 := by nlinarith
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ t + 1)]
      exact Real.sqrt_le_sqrt hsq
    dsimp [M]; constructor <;> linarith [ht.2]
  let F : ℝ → ℝ → ℝ := fun t w => Real.exp (-w) * posPowSqrt (k + 1) (t - hFun w)
  let F' : ℝ → ℝ → ℝ := fun t w => Real.exp (-w) * ((k + 3 / 2 : ℝ) * posPowSqrt k (t - hFun w))
  have hs_nhds : Ioo (u / 2) (u + 1) ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by linarith)
  -- Uniform bound on F' t w for t ∈ (u/2, u+1) and w ∈ [-M, M]
  let B : ℝ := Real.exp M * ((k + 3 / 2 : ℝ) * ((u + 1) ^ k * Real.sqrt (u + 1)))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (-M) M))
    (F := F) (F' := F') (x₀ := u) (s := Ioo (u / 2) (u + 1)) (bound := fun _ => B)
    hs_nhds
    (Filter.Eventually.of_forall fun t =>
      ((Real.continuous_exp.comp continuous_neg).mul
        ((posPowSqrt_continuous (k + 1)).comp (continuous_const.sub hFun_continuous))).aestronglyMeasurable)
    (((Real.continuous_exp.comp continuous_neg).mul
      ((posPowSqrt_continuous (k + 1)).comp (continuous_const.sub hFun_continuous))).continuousOn.integrableOn_compact isCompact_Icc)
    (((Real.continuous_exp.comp continuous_neg).mul
      (continuous_const.mul ((posPowSqrt_continuous k).comp (continuous_const.sub hFun_continuous)))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw t ht
      dsimp [F', B, posPowSqrt]
      have hnn : 0 ≤ Real.exp (-w) * ((k + 3 / 2 : ℝ) * (max 0 (t - hFun w) ^ k * Real.sqrt (max 0 (t - hFun w)))) := by
        positivity
      rw [abs_of_nonneg hnn]
      have he : Real.exp (-w) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith [hw.1])
      have hmax : max 0 (t - hFun w) ≤ u + 1 := max_le (by linarith) (by linarith [ht.2, hFun_nonneg w])
      have hp : max 0 (t - hFun w) ^ k ≤ (u + 1) ^ k := pow_le_pow_left₀ (le_max_left _ _) hmax k
      have hr : Real.sqrt (max 0 (t - hFun w)) ≤ Real.sqrt (u + 1) := Real.sqrt_le_sqrt hmax
      have hmul1 : max 0 (t - hFun w) ^ k * Real.sqrt (max 0 (t - hFun w)) ≤ (u + 1) ^ k * Real.sqrt (u + 1) :=
        mul_le_mul hp hr (Real.sqrt_nonneg _) (by positivity)
      have hmul2 : (k + 3 / 2 : ℝ) * (max 0 (t - hFun w) ^ k * Real.sqrt (max 0 (t - hFun w))) ≤
          (k + 3 / 2 : ℝ) * ((u + 1) ^ k * Real.sqrt (u + 1)) :=
        mul_le_mul_of_nonneg_left hmul1 (by positivity)
      exact mul_le_mul he hmul2 (by positivity) (le_of_lt (Real.exp_pos _)))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Filter.Eventually.of_forall fun w t _ => by
      dsimp [F, F']
      have hd1 : HasDerivAt (fun s : ℝ => s - hFun w) 1 t := (hasDerivAt_id t).sub_const _
      have hd2 := (posPowSqrt_hasDerivAt k (t - hFun w)).comp t hd1
      rw [mul_one] at hd2
      exact hd2.const_mul (Real.exp (-w)))
  have hscaled := hdiff.2.const_mul (1 / (2 ^ (k + 1 + 1) * Real.sqrt 2))
  have hev : K (k + 1) =ᶠ[𝓝 u] fun t => (1 / (2 ^ (k + 1 + 1) * Real.sqrt 2)) * ∫ w in Icc (-M) M, F t w := by
    filter_upwards [hs_nhds] with t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact K_eq_box_integral (k + 1) ht_pos (hbox t ht).1 (hbox t ht).2
  refine (hscaled.congr_of_eventuallyEq hev).congr_deriv ?_
  have hKu := K_eq_box_integral k hu (hbox u ⟨by linarith, by linarith⟩).1 (hbox u ⟨by linarith, by linarith⟩).2
  rw [hKu]
  have hint_pull : ∫ w in Icc (-M) M, F' u w =
      (k + 3 / 2 : ℝ) * ∫ w in Icc (-M) M, Real.exp (-w) * posPowSqrt k (u - hFun w) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc (fun w _ => by dsimp [F']; ring)
  rw [hint_pull]
  push_cast
  have h2pow : (2 ^ (k + 1 + 1) : ℝ) = 2 * 2 ^ (k + 1) := by ring
  rw [h2pow]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
    ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1))]
  ring

-- ============================================================================
-- 4. Integrability of 1/√(u - hFun w), change of variables for H, and K 0' = K 0 + H
-- ============================================================================

def sigmaMinus (t : ℝ) : ℝ := 1 / (1 - Real.exp (wMinus t))
def sigmaPlus (t : ℝ) : ℝ := 1 / (Real.exp (wPlus t) - 1)
def sigma (t : ℝ) : ℝ := sigmaMinus t + sigmaPlus t

lemma sigmaMinus_pos {t : ℝ} (ht : 0 < t) : 0 < sigmaMinus t := by
  unfold sigmaMinus
  have : Real.exp (wMinus t) < 1 := Real.exp_lt_one_iff.mpr (wMinus_lt_zero ht)
  positivity

lemma sigmaPlus_pos {t : ℝ} (ht : 0 < t) : 0 < sigmaPlus t := by
  unfold sigmaPlus
  have : 1 < Real.exp (wPlus t) := Real.one_lt_exp_iff.mpr (wPlus_pos ht)
  positivity

lemma sigmaMinus_bound {t : ℝ} (ht : 0 < t) :
    sigmaMinus t ≤ 1 + 1 / Real.sqrt (2 * t) := by
  -- For w < 0: h(w) = e^w - 1 - w <= w^2 / 2? Check: e^w <= 1 + w + w^2 / 2 for w <= 0!!
  -- Wait: for w <= 0, let q(w) = 1 + w + w^2/2 - e^w: q(0) = 0, q'(w) = 1 + w - e^w <= 0, so q(w) >= 0 for w <= 0!!
  -- Hence t = h(w_-) <= w_-^2 / 2 => -w_- >= sqrt(2t)!
  -- And 1 - e^w = (1 - e^{-(-w)}) >= (-w)/(1 + (-w)) => 1/(1 - e^w) <= 1 + 1/(-w) <= 1 + 1/sqrt(2t)!!
  have hw := wMinus_lt_zero ht
  have h1 : hFun (wMinus t) ≤ wMinus t ^ 2 / 2 := by
    have hq : ∀ w ≤ (0 : ℝ), 0 ≤ 1 + w + w ^ 2 / 2 - Real.exp w := by
      intro w hw0
      have hd_all : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 - Real.exp t) (1 + x - Real.exp x) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x := by
          have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
          have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
            have := (hasDerivAt_pow 2 x).div_const 2; simpa using this
          exact ha.add hb
        exact h1.sub (Real.hasDerivAt_exp x)
      have hmono : AntitoneOn (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x) (Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ => (hd_all x).continuousAt.continuousWithinAt)
          (fun x _ => (hd_all x).differentiableAt.differentiableWithinAt) (fun x _ => ?_)
        rw [(hd_all x).deriv]; linarith [Real.add_one_le_exp x]
      have := hmono hw0 (Set.mem_Iic.mpr le_rfl) hw0
      simpa using this
    unfold hFun; linarith [hq (wMinus t) (le_of_lt hw)]
  rw [hFun_wMinus ht] at h1
  have hneg_w : Real.sqrt (2 * t) ≤ -wMinus t := by
    have hsq : 2 * t ≤ (-wMinus t) ^ 2 := by linarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -wMinus t)]
    exact Real.sqrt_le_sqrt hsq
  -- 1/(1 - e^w) = 1 + e^w / (1 - e^w) = 1 + 1/(e^{-w} - 1) <= 1 + 1/(-w) <= 1 + 1/sqrt(2t)!
  unfold sigmaMinus
  have he_lt1 : Real.exp (wMinus t) < 1 := Real.exp_lt_one_iff.mpr hw
  have h1me : 0 < 1 - Real.exp (wMinus t) := by linarith
  have hexp_neg : 1 + (-wMinus t) ≤ Real.exp (-wMinus t) := by linarith [Real.add_one_le_exp (-wMinus t)]
  have hinv_id : 1 / (1 - Real.exp (wMinus t)) = 1 + 1 / (Real.exp (-wMinus t) - 1) := by
    rw [Real.exp_neg]
    have he_pos : 0 < Real.exp (wMinus t) := Real.exp_pos _
    have hne1 : (Real.exp (wMinus t))⁻¹ - 1 ≠ 0 := by
      have : 1 < (Real.exp (wMinus t))⁻¹ := one_lt_inv₀ he_pos |>.mpr he_lt1
      linarith
    field_simp [ne_of_gt h1me, ne_of_gt he_pos, hne1]; ring
  rw [hinv_id]
  have hle1 : 1 / (Real.exp (-wMinus t) - 1) ≤ 1 / (-wMinus t) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have hle2 : 1 / (-wMinus t) ≤ 1 / Real.sqrt (2 * t) :=
    div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hneg_w
  linarith

lemma sigmaPlus_bound {t : ℝ} (ht : 0 < t) :
    sigmaPlus t ≤ 1 / Real.sqrt (2 * t) := by
  -- For w > 0: e^w - 1 = t + w, wait: (e^w - 1)^2 = e^{2w} - 2e^w + 1 >= 2(e^w - 1 - w) = 2t!!
  -- Check: q(w) = (e^w - 1)^2 - 2(e^w - 1 - w): q(0) = 0, q'(w) = 2(e^w - 1)e^w - 2(e^w - 1) = 2(e^w - 1)^2 >= 0!!
  -- OH MY GOD THAT'S A 3-LINE PROOF THAT e^{w_+(t)} - 1 >= sqrt(2t)!!
  have hw := wPlus_pos ht
  have hq : ∀ w ≥ (0 : ℝ), 0 ≤ (Real.exp w - 1) ^ 2 - 2 * hFun w := by
    intro w hw0
    have hd_all : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (Real.exp t - 1) ^ 2 - 2 * hFun t)
        (2 * (Real.exp x - 1) ^ 2) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => (Real.exp t - 1) ^ 2) (2 * (Real.exp x - 1) * Real.exp x) x := by
        have hmul := ((Real.hasDerivAt_exp x).sub_const 1).mul ((Real.hasDerivAt_exp x).sub_const 1)
        have hfun : (fun t : ℝ => (Real.exp t - 1) ^ 2) = fun t => (Real.exp t - 1) * (Real.exp t - 1) := by
          ext t; ring
        rw [hfun]
        exact hmul.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => 2 * hFun t) (2 * (Real.exp x - 1)) x :=
        (hFun_hasDerivAt x).const_mul 2
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn (fun x : ℝ => (Real.exp x - 1) ^ 2 - 2 * hFun x) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd_all x).continuousAt.continuousWithinAt)
        (fun x _ => (hd_all x).differentiableAt.differentiableWithinAt) (fun x _ => ?_)
      rw [(hd_all x).deriv]; positivity
    have := hmono (Set.mem_Ici.mpr le_rfl) hw0 hw0
    simpa [hFun_zero] using this
  have hsq : 2 * t ≤ (Real.exp (wPlus t) - 1) ^ 2 := by
    have := hq (wPlus t) (le_of_lt hw); rw [hFun_wPlus ht] at this; linarith
  have he_pos : 0 < Real.exp (wPlus t) - 1 := by linarith [Real.one_lt_exp_iff.mpr hw]
  have hge : Real.sqrt (2 * t) ≤ Real.exp (wPlus t) - 1 := by
    rw [← Real.sqrt_sq (le_of_lt he_pos)]
    exact Real.sqrt_le_sqrt hsq
  unfold sigmaPlus
  exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hge

lemma hFun_convexOn : ConvexOn ℝ univ hFun := by
  refine convexOn_of_deriv2_nonneg convex_univ hFun_continuous.continuousOn
    (fun x _ => (hFun_hasDerivAt x).differentiableAt.differentiableWithinAt)
    (fun x _ => ?_) (fun x _ => ?_)
  · have : deriv hFun = fun t => Real.exp t - 1 := funext (fun t => (hFun_hasDerivAt t).deriv)
    rw [this]; exact ((Real.hasDerivAt_exp x).sub_const 1).differentiableAt.differentiableWithinAt
  · have h1 : deriv hFun = fun t => Real.exp t - 1 := funext (fun t => (hFun_hasDerivAt t).deriv)
    change 0 ≤ deriv (deriv hFun) x
    rw [h1]
    have h2 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp x) x := (Real.hasDerivAt_exp x).sub_const 1
    rw [h2.deriv]; exact le_of_lt (Real.exp_pos x)

-- Integrability of 1 / sqrt(u - hFun w) on [wMinus u, wPlus u] via concavity of u - hFun w!
lemma u_sub_hFun_ge_linear_left {u w : ℝ} (hu : 0 < u) (hw : w ∈ Icc (wMinus u) 0) :
    (u / (-wMinus u)) * (w - wMinus u) ≤ u - hFun w := by
  have hwm := wMinus_lt_zero hu
  let t : ℝ := (w - wMinus u) / (-wMinus u)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hw.1]) (by linarith)
  have ht1 : 0 ≤ 1 - t := by
    dsimp [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith [hw.2]
  have hcomb : (1 - t) * wMinus u + t * 0 = w := by
    dsimp [t]; rw [mul_zero, add_zero]
    have hne : wMinus u ≠ 0 := ne_of_lt hwm
    field_simp [hne]; ring
  have hcv := hFun_convexOn.2 (mem_univ (wMinus u)) (mem_univ 0) ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hcv
  rw [hcomb, hFun_wMinus hu, hFun_zero, mul_zero, add_zero] at hcv
  have hmul : (1 - t) * u = u - (u / (-wMinus u)) * (w - wMinus u) := by
    dsimp [t]; ring
  linarith

lemma u_sub_hFun_ge_linear_right {u w : ℝ} (hu : 0 < u) (hw : w ∈ Icc 0 (wPlus u)) :
    (u / wPlus u) * (wPlus u - w) ≤ u - hFun w := by
  have hwp := wPlus_pos hu
  let t : ℝ := w / wPlus u
  have ht0 : 0 ≤ t := div_nonneg hw.1 (le_of_lt hwp)
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one hwp]; exact hw.2
  have hcomb : (1 - t) * 0 + t * wPlus u = w := by
    dsimp [t]; rw [mul_zero, zero_add]; exact div_mul_cancel₀ w (ne_of_gt hwp)
  have hcv := hFun_convexOn.2 (mem_univ 0) (mem_univ (wPlus u)) ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hcv
  rw [hcomb, hFun_zero, hFun_wPlus hu, mul_zero, zero_add] at hcv
  have hmul : t * u = u - (u / wPlus u) * (wPlus u - w) := by dsimp [t]; field_simp [ne_of_gt hwp]; ring
  linarith

lemma intervalIntegrable_inv_sqrt_u_sub_hFun {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun w => (Real.sqrt (u - hFun w))⁻¹) volume (wMinus u) (wPlus u) := by
  have hwm := wMinus_lt_zero hu
  have hwp := wPlus_pos hu
  have hmeas_inv : Measurable (fun w => (Real.sqrt (u - hFun w))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub hFun_continuous.measurable)).inv
  have hleft : IntervalIntegrable (fun w => (Real.sqrt (u - hFun w))⁻¹) volume (wMinus u) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hwm)]
    have hdom : IntegrableOn (fun w => (Real.sqrt (u / (-wMinus u)))⁻¹ * (w - wMinus u) ^ (-(1 / 2 : ℝ)))
        (Ioo (wMinus u) 0) volume := by
      have h1 : IntervalIntegrable (fun w => (w - wMinus u) ^ (-(1 / 2 : ℝ))) volume (wMinus u) 0 := by
        simpa [sub_self, zero_sub] using (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := 0 - wMinus u)).comp_sub_right (wMinus u)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hwm)] at h1
      exact h1.const_mul _
    refine hdom.mono' hmeas_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hlin := u_sub_hFun_ge_linear_left hu ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    have hpos_c : 0 < u / (-wMinus u) := div_pos hu (by linarith)
    have hpos_d : 0 < w - wMinus u := by linarith [hw.1]
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : Real.sqrt ((u / (-wMinus u)) * (w - wMinus u)) ≤ Real.sqrt (u - hFun w) :=
      Real.sqrt_le_sqrt hlin
    have hinv : (Real.sqrt (u - hFun w))⁻¹ ≤ (Real.sqrt ((u / (-wMinus u)) * (w - wMinus u)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hpos_c hpos_d)) hsq
    rw [Real.sqrt_mul (le_of_lt hpos_c), mul_inv] at hinv
    have hpow : (Real.sqrt (w - wMinus u))⁻¹ = (w - wMinus u) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hpos_d)]
    rwa [hpow] at hinv
  have hright : IntervalIntegrable (fun w => (Real.sqrt (u - hFun w))⁻¹) volume 0 (wPlus u) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hwp)]
    have hdom : IntegrableOn (fun w => (Real.sqrt (u / wPlus u))⁻¹ * (wPlus u - w) ^ (-(1 / 2 : ℝ)))
        (Ioo 0 (wPlus u)) volume := by
      have h1 : IntervalIntegrable (fun w => (wPlus u - w) ^ (-(1 / 2 : ℝ))) volume 0 (wPlus u) := by
        have hbase := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := wPlus u)
        exact (by simpa [sub_zero, sub_self] using hbase.comp_sub_left (wPlus u) :
          IntervalIntegrable (fun w => (wPlus u - w) ^ (-(1 / 2 : ℝ))) volume (wPlus u) 0).symm
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hwp)] at h1
      exact h1.const_mul _
    refine hdom.mono' hmeas_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hlin := u_sub_hFun_ge_linear_right hu ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    have hpos_c : 0 < u / wPlus u := div_pos hu hwp
    have hpos_d : 0 < wPlus u - w := by linarith [hw.2]
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : Real.sqrt ((u / wPlus u) * (wPlus u - w)) ≤ Real.sqrt (u - hFun w) :=
      Real.sqrt_le_sqrt hlin
    have hinv : (Real.sqrt (u - hFun w))⁻¹ ≤ (Real.sqrt ((u / wPlus u) * (wPlus u - w)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hpos_c hpos_d)) hsq
    rw [Real.sqrt_mul (le_of_lt hpos_c), mul_inv] at hinv
    have hpow : (Real.sqrt (wPlus u - w))⁻¹ = (wPlus u - w) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hpos_d)]
    rwa [hpow] at hinv
  exact hleft.trans hright

lemma intervalIntegrable_exp_neg_inv_sqrt {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun w => Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹) volume (wMinus u) (wPlus u) := by
  have hlt : wMinus u < wPlus u := lt_trans (wMinus_lt_zero hu) (wPlus_pos hu)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hlt)]
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hlt)).mp
    (intervalIntegrable_inv_sqrt_u_sub_hFun hu)
  have hmeas : Measurable (fun w => Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹) :=
    (Real.continuous_exp.measurable.comp measurable_neg).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.sub hFun_continuous.measurable)).inv)
  refine (hint.const_mul (Real.exp (-wMinus u))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (by positivity))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hw.1])) (by positivity)

-- Exact identity: K0Deriv u = K 0 u + H u (via 1D FTC on [wMinus u + ε, wPlus u - ε] + DCT!)
lemma K0Deriv_eq_K0_add_H {u : ℝ} (hu : 0 < u) :
    K0Deriv u = K 0 u + H u := by
  have hwm := wMinus_lt_zero hu
  have hwp := wPlus_pos hu
  have hlt : wMinus u < wPlus u := lt_trans hwm hwp
  let L : ℝ := wPlus u - wMinus u
  have hL : 0 < L := by dsimp [L]; linarith
  let aSeq : ℕ → ℝ := fun m => wMinus u + L / (4 * (m + 1 : ℝ))
  let bSeq : ℕ → ℝ := fun m => wPlus u - L / (4 * (m + 1 : ℝ))
  have hab : ∀ m : ℕ, wMinus u < aSeq m ∧ aSeq m < bSeq m ∧ bSeq m < wPlus u := by
    intro m
    have hm1 : (1 : ℝ) ≤ m + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
    have hgap : 0 < L / (4 * (m + 1 : ℝ)) := by positivity
    have hgap_le : L / (4 * (m + 1 : ℝ)) ≤ L / 4 :=
      div_le_div_of_nonneg_left (le_of_lt hL) (by norm_num) (by linarith)
    dsimp [aSeq, bSeq, L] at *
    exact ⟨by linarith, by linarith, by linarith⟩
  have hftc_m : ∀ m : ℕ,
      Real.exp (-bSeq m) * Real.sqrt (u - hFun (bSeq m)) -
      Real.exp (-aSeq m) * Real.sqrt (u - hFun (aSeq m)) =
      -(∫ w in aSeq m..bSeq m, Real.exp (-w) * Real.sqrt (u - hFun w)) -
      (1 / 2 : ℝ) * (∫ w in aSeq m..bSeq m, (Real.sqrt (u - hFun w))⁻¹) +
      (1 / 2 : ℝ) * (∫ w in aSeq m..bSeq m, Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹) := by
    intro m
    have hsub_Ioo : ∀ w ∈ Set.uIcc (aSeq m) (bSeq m), w ∈ Ioo (wMinus u) (wPlus u) := by
      intro w hw
      rw [Set.uIcc_of_le (le_of_lt (hab m).2.1)] at hw
      exact ⟨lt_of_lt_of_le (hab m).1 hw.1, lt_of_le_of_lt hw.2 (hab m).2.2⟩
    have hderiv : ∀ w ∈ Set.uIcc (aSeq m) (bSeq m),
        HasDerivAt (fun t => Real.exp (-t) * Real.sqrt (u - hFun t))
          (-(Real.exp (-w) * Real.sqrt (u - hFun w)) -
           (1 / 2 : ℝ) * (Real.sqrt (u - hFun w))⁻¹ +
           (1 / 2 : ℝ) * (Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹)) w := by
      intro w hw
      have hpos : 0 < u - hFun w := by linarith [(hFun_lt_iff hu w).mpr (hsub_Ioo w hw)]
      have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-w) * (-1)) w :=
        (hasDerivAt_neg w).exp
      have hsub_d : HasDerivAt (fun t => u - hFun t) (-(Real.exp w - 1)) w :=
        (hFun_hasDerivAt w).const_sub u
      have hsq : HasDerivAt (fun t => Real.sqrt (u - hFun t))
          ((-(Real.exp w - 1)) / (2 * Real.sqrt (u - hFun w))) w :=
        hsub_d.sqrt (ne_of_gt hpos)
      refine (he.mul hsq).congr_deriv ?_
      have hexp_cancel : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hrt_ne : Real.sqrt (u - hFun w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hrt_ne]
      linear_combination -hexp_cancel
    have hcont1 : ContinuousOn (fun w => Real.exp (-w) * Real.sqrt (u - hFun w)) (Set.uIcc (aSeq m) (bSeq m)) :=
      ((Real.continuous_exp.comp continuous_neg).mul (Real.continuous_sqrt.comp (continuous_const.sub hFun_continuous))).continuousOn
    have hcont2 : ContinuousOn (fun w => (Real.sqrt (u - hFun w))⁻¹) (Set.uIcc (aSeq m) (bSeq m)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub hFun_continuous)).continuousOn.inv₀
        (fun w hw => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr ((hFun_lt_iff hu w).mpr (hsub_Ioo w hw)))))
    have hcont3 : ContinuousOn (fun w => Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹) (Set.uIcc (aSeq m) (bSeq m)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul hcont2
    have hi1 : IntervalIntegrable (fun w => Real.exp (-w) * Real.sqrt (u - hFun w)) volume (aSeq m) (bSeq m) :=
      hcont1.intervalIntegrable
    have hi2 : IntervalIntegrable (fun w => (Real.sqrt (u - hFun w))⁻¹) volume (aSeq m) (bSeq m) :=
      hcont2.intervalIntegrable
    have hi3 : IntervalIntegrable (fun w => Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹) volume (aSeq m) (bSeq m) :=
      hcont3.intervalIntegrable
    have hi1n : IntervalIntegrable (fun w => -(Real.exp (-w) * Real.sqrt (u - hFun w))) volume (aSeq m) (bSeq m) :=
      hi1.neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hi1n.sub (hi2.const_mul (1 / 2))).add (hi3.const_mul (1 / 2)))
    rw [intervalIntegral.integral_add (hi1n.sub (hi2.const_mul (1 / 2))) (hi3.const_mul (1 / 2)),
      intervalIntegral.integral_sub hi1n (hi2.const_mul (1 / 2)),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  -- Send m -> ∞!
  have hgap_zero : Tendsto (fun m : ℕ => L / (4 * (m + 1 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (4 * (m + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [div_eq_mul_inv] using h1.const_mul L
  have ha_tend : Tendsto aSeq atTop (𝓝 (wMinus u)) := by
    simpa [aSeq, add_zero] using tendsto_const_nhds.add hgap_zero
  have hb_tend : Tendsto bSeq atTop (𝓝 (wPlus u)) := by
    simpa [bSeq, sub_zero] using tendsto_const_nhds.sub hgap_zero
  have hlhs_tend : Tendsto (fun m => Real.exp (-bSeq m) * Real.sqrt (u - hFun (bSeq m)) -
      Real.exp (-aSeq m) * Real.sqrt (u - hFun (aSeq m))) atTop (𝓝 0) := by
    have hcont : Continuous (fun w => Real.exp (-w) * Real.sqrt (u - hFun w)) :=
      (Real.continuous_exp.comp continuous_neg).mul (Real.continuous_sqrt.comp (continuous_const.sub hFun_continuous))
    have h1 := (hcont.tendsto (wPlus u)).comp hb_tend
    have h2 := (hcont.tendsto (wMinus u)).comp ha_tend
    have hsub := h1.sub h2
    simpa [hFun_wPlus hu, hFun_wMinus hu, sub_self, Real.sqrt_zero] using hsub
  have hint_tend : ∀ f : ℝ → ℝ, IntervalIntegrable f volume (wMinus u) (wPlus u) →
      Tendsto (fun m => ∫ w in aSeq m..bSeq m, f w) atTop (𝓝 (∫ w in wMinus u..wPlus u, f w)) := by
    intro f hf
    have hfi : IntegrableOn f (Icc (wMinus u) (wPlus u)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hlt)).mp hf
    have hrewrite : ∀ m, ∫ w in aSeq m..bSeq m, f w =
        ∫ w in Icc (wMinus u) (wPlus u), (Icc (aSeq m) (bSeq m)).indicator f w := by
      intro m
      have hsub : Icc (aSeq m) (bSeq m) ⊆ Icc (wMinus u) (wPlus u) := fun w hw =>
        ⟨le_trans (le_of_lt (hab m).1) hw.1, le_trans hw.2 (le_of_lt (hab m).2.2)⟩
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt (hab m).2.1)]
    simp_rw [hrewrite]
    rw [intervalIntegral.integral_of_le (le_of_lt hlt), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine tendsto_integral_of_dominated_convergence (fun w => ‖f w‖)
      (fun m => hfi.aestronglyMeasurable.indicator measurableSet_Icc) hfi.norm
      (fun m => Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ Icc (aSeq m) (bSeq m)
        · rw [Set.indicator_of_mem hw]
        · rw [Set.indicator_of_notMem hw, norm_zero]; exact norm_nonneg _) ?_
    have hIoo_ae : ∀ᵐ w ∂(volume.restrict (Icc (wMinus u) (wPlus u))), w ∈ Ioo (wMinus u) (wPlus u) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hzero : volume ({wMinus u, wPlus u} : Set ℝ) = 0 :=
        Set.Finite.measure_zero (Set.toFinite _) volume
      filter_upwards [compl_mem_ae_iff.mpr hzero] with w hw hw_cc
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      push Not at hw
      exact ⟨lt_of_le_of_ne hw_cc.1 (Ne.symm hw.1), lt_of_le_of_ne hw_cc.2 hw.2⟩
    filter_upwards [hIoo_ae] with w hw
    have hev : ∀ᶠ m in atTop, w ∈ Icc (aSeq m) (bSeq m) := by
      filter_upwards [ha_tend.eventually (gt_mem_nhds hw.1), hb_tend.eventually (lt_mem_nhds hw.2)] with m hma hmb
      exact ⟨le_of_lt hma, le_of_lt hmb⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with m hm
    exact (Set.indicator_of_mem hm f).symm
  have hi1 : IntervalIntegrable (fun w => Real.exp (-w) * Real.sqrt (u - hFun w)) volume (wMinus u) (wPlus u) :=
    ((Real.continuous_exp.comp continuous_neg).mul
      (Real.continuous_sqrt.comp (continuous_const.sub hFun_continuous))).intervalIntegrable _ _
  have hrhs_tend := (((hint_tend _ hi1).neg).sub
      ((hint_tend _ (intervalIntegrable_inv_sqrt_u_sub_hFun hu)).const_mul (1 / 2))).add
      ((hint_tend _ (intervalIntegrable_exp_neg_inv_sqrt hu)).const_mul (1 / 2))
  have heq0 : -(∫ w in wMinus u..wPlus u, Real.exp (-w) * Real.sqrt (u - hFun w)) -
      (1 / 2 : ℝ) * (∫ w in wMinus u..wPlus u, (Real.sqrt (u - hFun w))⁻¹) +
      (1 / 2 : ℝ) * (∫ w in wMinus u..wPlus u, Real.exp (-w) * (Real.sqrt (u - hFun w))⁻¹) = 0 :=
    tendsto_nhds_unique hrhs_tend (hlhs_tend.congr hftc_m)
  unfold K0Deriv K H
  simp only [pow_zero, one_mul, zero_add, pow_one]
  linear_combination (1 / (2 * Real.sqrt 2)) * heq0

-- Change of variables H(u) = (1 / (4 * √2)) * ∫_0^u σ(t) / √(u - t) dt
lemma H_eq_sigma_integral {u : ℝ} (hu : 0 < u) :
    H u = (1 / (4 * Real.sqrt 2)) * ∫ t in (0 : ℝ)..u, sigma t * (Real.sqrt (u - t))⁻¹ := by
  have hwm := wMinus_lt_zero hu
  have hwp := wPlus_pos hu
  -- Split H integral at 0 and apply integral_comp_mul_deriv / substitution on each half!
  -- Actually prove on [ε, u - ε] via intervalIntegral.integral_comp_mul_deriv and let ε → 0+!
  -- Wait: EVEN SIMPLER! Use `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` on `Ioo 0 u`!
  -- Because wMinus : Ioo 0 u → Ioo (wMinus u) 0 is a C^1 diffeomorphism, and wPlus : Ioo 0 u → Ioo 0 (wPlus u) is a C^1 diffeomorphism!!
  have hleft_eq : ∫ w in wMinus u..0, (Real.sqrt (u - hFun w))⁻¹ =
      ∫ t in (0 : ℝ)..u, sigmaMinus t * (Real.sqrt (u - t))⁻¹ := by
    rw [intervalIntegral.integral_of_le (le_of_lt hwm), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (le_of_lt hu), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have himg : wMinus '' Ioo 0 u = Ioo (wMinus u) 0 := by
      ext w; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨wMinus_strictAntiOn ht.1 hu ht.2, wMinus_lt_zero ht.1⟩
      · intro hw
        have hpos : 0 < hFun w := hFun_pos_of_ne_zero (ne_of_lt hw.2)
        have hlt : hFun w < u := (hFun_lt_iff hu w).mpr ⟨hw.1, lt_trans hw.2 hwp⟩
        refine ⟨hFun w, ⟨hpos, hlt⟩, ?_⟩
        -- wMinus (hFun w) = w since both < 0 and hFun agrees!
        have heq := hFun_wMinus hpos
        exact hFun_strictAntiOn_Iic.injOn (le_of_lt (wMinus_lt_zero hpos)) (le_of_lt hw.2) heq
    rw [← himg]
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioo 0 u) (f := wMinus) (f' := fun t => 1 / (Real.exp (wMinus t) - 1))
      (g := fun w => (Real.sqrt (u - hFun w))⁻¹)
      measurableSet_Ioo
      (fun t ht => (wMinus_hasDerivAt ht.1).hasDerivWithinAt)
      (wMinus_strictAntiOn.injOn.mono (fun _ ht => ht.1))
    rw [hch]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have he_lt1 : Real.exp (wMinus t) < 1 := Real.exp_lt_one_iff.mpr (wMinus_lt_zero ht.1)
    rw [smul_eq_mul, hFun_wMinus ht.1, abs_of_neg (div_neg_of_pos_of_neg zero_lt_one (by linarith))]
    unfold sigmaMinus
    have : -(1 / (Real.exp (wMinus t) - 1)) = 1 / (1 - Real.exp (wMinus t)) := by
      field_simp [ne_of_lt (sub_neg.mpr he_lt1), ne_of_gt (sub_pos.mpr he_lt1)]; ring
    rw [this]
  have hright_eq : ∫ w in (0 : ℝ)..wPlus u, (Real.sqrt (u - hFun w))⁻¹ =
      ∫ t in (0 : ℝ)..u, sigmaPlus t * (Real.sqrt (u - t))⁻¹ := by
    rw [intervalIntegral.integral_of_le (le_of_lt hwp), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (le_of_lt hu), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have himg : wPlus '' Ioo 0 u = Ioo 0 (wPlus u) := by
      ext w; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨wPlus_pos ht.1, wPlus_strictMonoOn ht.1 hu ht.2⟩
      · intro hw
        have hpos : 0 < hFun w := hFun_pos_of_ne_zero (ne_of_gt hw.1)
        have hlt : hFun w < u := (hFun_lt_iff hu w).mpr ⟨lt_trans hwm hw.1, hw.2⟩
        refine ⟨hFun w, ⟨hpos, hlt⟩, ?_⟩
        exact hFun_strictMonoOn_Ici.injOn (le_of_lt (wPlus_pos hpos)) (le_of_lt hw.1) (hFun_wPlus hpos)
    rw [← himg]
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioo 0 u) (f := wPlus) (f' := fun t => 1 / (Real.exp (wPlus t) - 1))
      (g := fun w => (Real.sqrt (u - hFun w))⁻¹)
      measurableSet_Ioo
      (fun t ht => (wPlus_hasDerivAt ht.1).hasDerivWithinAt)
      (wPlus_strictMonoOn.injOn.mono (fun _ ht => ht.1))
    rw [hch]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have he_gt1 : 1 < Real.exp (wPlus t) := Real.one_lt_exp_iff.mpr (wPlus_pos ht.1)
    rw [smul_eq_mul, hFun_wPlus ht.1, abs_of_pos (div_pos zero_lt_one (by linarith))]
    rfl
  -- Prove integrability of sigmaMinus/sigmaPlus * (sqrt(u-t))⁻¹ on (0, u)
  have hint_all := intervalIntegrable_inv_sqrt_u_sub_hFun hu
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (wMinus u) (wPlus u) := by
    rw [Set.uIcc_of_le (le_of_lt (lt_trans hwm hwp))]
    exact ⟨le_of_lt hwm, le_of_lt hwp⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc h0_mem))
    (hint_all.mono_set (Set.uIcc_subset_uIcc h0_mem right_mem_uIcc))
  -- Also need IntervalIntegrable for sigmaMinus * (sqrt(u - t))⁻¹ and sigmaPlus * (sqrt(u - t))⁻¹!
  have hint_sp : ∀ (f : ℝ → ℝ), ContinuousOn f (Ioo 0 u) →
      (∀ t ∈ Ioo 0 u, 0 ≤ f t ∧ f t ≤ 1 + 2 / Real.sqrt (2 * t)) →
      IntervalIntegrable (fun t => f t * (Real.sqrt (u - t))⁻¹) volume 0 u := by
    intro f hf hfb
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hu)]
    -- Split (0, u) into (0, u/2] and [u/2, u)!
    have hdom1 : IntegrableOn (fun t : ℝ => (1 + 2 / Real.sqrt 2 * t ^ (-(1 / 2 : ℝ))) * (Real.sqrt (u / 2))⁻¹) (Ioo 0 (u / 2)) volume := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : (0 : ℝ) ≤ u / 2)).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := u / 2))
      exact ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add (hi.const_mul _)).mul_const _
    have hdom2 : IntegrableOn (fun t : ℝ => (1 + 2 / Real.sqrt u) * (u - t) ^ (-(1 / 2 : ℝ))) (Ico (u / 2) u) volume := by
      have h1 : IntervalIntegrable (fun t => (u - t) ^ (-(1 / 2 : ℝ))) volume (u / 2) u := by
        have hbase := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := u - u / 2)
        exact (by simpa [sub_self] using hbase.comp_sub_left u :
          IntervalIntegrable (fun t => (u - t) ^ (-(1 / 2 : ℝ))) volume u (u / 2)).symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : u / 2 ≤ u)] at h1
      have h2 : IntegrableOn (fun t => (u - t) ^ (-(1 / 2 : ℝ))) (Ico (u / 2) u) volume := by
        rw [integrableOn_Ico_iff_integrableOn_Ioo]; rw [integrableOn_Ioc_iff_integrableOn_Ioo] at h1; exact h1
      exact h2.const_mul _
    have hunion : Ioo 0 u = Ioo 0 (u / 2) ∪ Ico (u / 2) u := (Ioo_union_Ico_eq_Ioo (by linarith) (by linarith)).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine hdom1.mono' (((hf.mono (fun _ ht => ⟨ht.1, by linarith [ht.2]⟩)).mul
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
          (fun t ht => ne_of_gt (Real.sqrt_pos.mpr (by dsimp; linarith [ht.2]))))).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hb := hfb t ⟨ht.1, by linarith [ht.2]⟩
      rw [Real.norm_of_nonneg (mul_nonneg hb.1 (by positivity))]
      have h1 : 2 / Real.sqrt (2 * t) = 2 / Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow t, Real.rpow_neg (le_of_lt ht.1),
          div_mul_eq_div_div, div_eq_mul_inv]
      have h2 : (Real.sqrt (u - t))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith [ht.2]))
      have hnn1 : 0 ≤ 1 + 2 / Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) := by
        have := Real.rpow_nonneg (le_of_lt ht.1) (-(1 / 2 : ℝ)); positivity
      exact mul_le_mul (by linarith [hb.2, h1]) h2 (by positivity) hnn1
    · refine hdom2.mono' (((hf.mono (fun _ ht => ⟨by linarith [ht.1], ht.2⟩)).mul
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
          (fun t ht => ne_of_gt (Real.sqrt_pos.mpr (by dsimp; linarith [ht.2]))))).aestronglyMeasurable measurableSet_Ico) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      have hb := hfb t ⟨by linarith [ht.1], ht.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg hb.1 (by positivity))]
      have h1 : 2 / Real.sqrt (2 * t) ≤ 2 / Real.sqrt u :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt (by linarith [ht.1]))
      have h2 : (Real.sqrt (u - t))⁻¹ = (u - t) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith [ht.2])]
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith [hb.2, h1]) (Real.rpow_nonneg (by linarith [ht.2]) _)
  have hint_m : IntervalIntegrable (fun t => sigmaMinus t * (Real.sqrt (u - t))⁻¹) volume 0 u := by
    refine hint_sp sigmaMinus ?_ (fun t ht => ⟨le_of_lt (sigmaMinus_pos ht.1), ?_⟩)
    · unfold sigmaMinus
      exact continuousOn_const.div (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        (wMinus_continuousOn.mono (fun _ ht => ht.1))))
        (fun t ht => by dsimp; have := Real.exp_lt_one_iff.mpr (wMinus_lt_zero ht.1); linarith)
    · have h1 := sigmaMinus_bound ht.1
      have h2 : 1 / Real.sqrt (2 * t) ≤ 2 / Real.sqrt (2 * t) :=
        div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
      linarith
  have hint_p : IntervalIntegrable (fun t => sigmaPlus t * (Real.sqrt (u - t))⁻¹) volume 0 u := by
    refine hint_sp sigmaPlus ?_ (fun t ht => ⟨le_of_lt (sigmaPlus_pos ht.1), ?_⟩)
    · unfold sigmaPlus
      exact continuousOn_const.div ((Real.continuous_exp.comp_continuousOn
        (wPlus_continuousOn.mono (fun _ ht => ht.1))).sub continuousOn_const)
        (fun t ht => by dsimp; have := Real.one_lt_exp_iff.mpr (wPlus_pos ht.1); linarith)
    · have h1 := sigmaPlus_bound ht.1
      have h2 : 1 / Real.sqrt (2 * t) ≤ 2 / Real.sqrt (2 * t) :=
        div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
      linarith
  unfold H
  rw [← hsplit, hleft_eq, hright_eq, ← intervalIntegral.integral_add hint_m hint_p]
  congr 1
  refine intervalIntegral.integral_congr (fun t _ => by unfold sigma; ring)

lemma H_continuousOn : ContinuousOn H (Ioi 0) := by
  intro u0 hu0
  have hu0_pos : 0 < u0 := hu0
  -- Rewrite H u = (1/(4√2)) * √u * ∫_0^1 sigma(u * s) / √(1 - s) ds and apply DCT!
  have hscale : ∀ u > (0 : ℝ),
      H u = (1 / (4 * Real.sqrt 2)) * Real.sqrt u *
        ∫ s in Ioo (0 : ℝ) 1, sigma (u * s) * (Real.sqrt (1 - s))⁻¹ := by
    intro u hu
    rw [H_eq_sigma_integral hu]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t => sigma t * (Real.sqrt (u - t))⁻¹) (a := (0 : ℝ)) (b := 1) (c := u) (ne_of_gt hu)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hcomp2 : ∫ t in (0 : ℝ)..u, sigma t * (Real.sqrt (u - t))⁻¹ =
        u * ∫ s in (0 : ℝ)..1, sigma (u * s) * (Real.sqrt (u - u * s))⁻¹ := by
      rw [hcomp, mul_inv_cancel_left₀ (ne_of_gt hu)]
    have heq : ∫ s in (0 : ℝ)..1, sigma (u * s) * (Real.sqrt (u - u * s))⁻¹ =
        (Real.sqrt u)⁻¹ * ∫ s in Ioo (0 : ℝ) 1, sigma (u * s) * (Real.sqrt (1 - s))⁻¹ := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _hs => ?_)
      have hfac : u - u * s = u * (1 - s) := by ring
      rw [hfac, Real.sqrt_mul (le_of_lt hu), mul_inv]; ring
    rw [hcomp2, heq]
    have hrt : u * (Real.sqrt u)⁻¹ = Real.sqrt u := by
      have hpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
      rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt hpos), Real.mul_self_sqrt (le_of_lt hu)]
    rw [← mul_assoc u, hrt, mul_assoc]
  -- Continuity of the s-integral at u0 by dominated convergence (continuous_of_dominated)!
  have hint_dom : IntegrableOn (fun s : ℝ => (1 + 2 / Real.sqrt (u0 * s)) * (Real.sqrt (1 - s))⁻¹) (Ioo 0 1) volume := by
    have hunion : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    rw [hunion]
    have hmeas_dom : Measurable (fun s : ℝ => (1 + 2 / Real.sqrt (u0 * s)) * (Real.sqrt (1 - s))⁻¹) :=
      (measurable_const.add (measurable_const.div (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)))).mul
        ((Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)).inv)
    refine IntegrableOn.union ?_ ?_
    · have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := 1 / 2))
      have hdom : IntegrableOn (fun s : ℝ => (1 + 2 / Real.sqrt u0 * s ^ (-(1 / 2 : ℝ))) * (Real.sqrt (1 / 2))⁻¹) (Ioo 0 (1 / 2)) volume :=
        ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).add (hi.const_mul (2 / Real.sqrt u0))).mul_const (Real.sqrt (1 / 2))⁻¹
      refine hdom.mono' hmeas_dom.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : 2 / Real.sqrt (u0 * s) = 2 / Real.sqrt u0 * s ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (le_of_lt hu0_pos), Real.sqrt_eq_rpow s, Real.rpow_neg (le_of_lt hs.1),
          div_mul_eq_div_div, div_eq_mul_inv]
      have h2 : (Real.sqrt (1 - s))⁻¹ ≤ (Real.sqrt (1 / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by linarith [hs.2]))
      have hnn_lhs : 0 ≤ 1 + 2 / Real.sqrt u0 * s ^ (-(1 / 2 : ℝ)) := by
        have : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hs.1) _
        positivity
      exact mul_le_mul (by linarith [h1]) h2 (by positivity) hnn_lhs
    · have h1 : IntervalIntegrable (fun s => (1 - s) ^ (-(1 / 2 : ℝ))) volume (1 / 2) 1 := by
        have hbase := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := 1 - 1 / 2)
        exact (by simpa [sub_self] using hbase.comp_sub_left 1 :
          IntervalIntegrable (fun s => (1 - s) ^ (-(1 / 2 : ℝ))) volume 1 (1 / 2)).symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        integrableOn_Ioc_iff_integrableOn_Ioo, ← integrableOn_Ico_iff_integrableOn_Ioo] at h1
      refine (h1.const_mul (1 + 2 / Real.sqrt (u0 / 2))).mono' hmeas_dom.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : 2 / Real.sqrt (u0 * s) ≤ 2 / Real.sqrt (u0 / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by nlinarith [hs.1]))
      have h3 : (Real.sqrt (1 - s))⁻¹ = (1 - s) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith [hs.2])]
      rw [h3]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hsigma_cont : ContinuousOn sigma (Ioi 0) := by
    unfold sigma sigmaMinus sigmaPlus
    exact (continuousOn_const.div (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn wMinus_continuousOn))
        (fun t ht => by dsimp; have := Real.exp_lt_one_iff.mpr (wMinus_lt_zero (Set.mem_Ioi.mp ht)); linarith)).add
      (continuousOn_const.div ((Real.continuous_exp.comp_continuousOn wPlus_continuousOn).sub continuousOn_const)
        (fun t ht => by dsimp; have := Real.one_lt_exp_iff.mpr (wPlus_pos (Set.mem_Ioi.mp ht)); linarith))
  have hint_cont : ContinuousAt (fun u => ∫ s in Ioo (0 : ℝ) 1, sigma (u * s) * (Real.sqrt (1 - s))⁻¹) u0 := by
    refine continuousAt_of_dominated
      (bound := fun s => (1 + 2 / Real.sqrt (u0 * s)) * (Real.sqrt (1 - s))⁻¹) ?_ ?_ hint_dom ?_
    · filter_upwards [Ioi_mem_nhds hu0_pos] with u hu
      exact ((hsigma_cont.comp (continuous_const.mul continuous_id).continuousOn
        (fun s hs => mul_pos (Set.mem_Ioi.mp hu) hs.1)).mul
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
          (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))))).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioi_mem_nhds (show u0 / 2 < u0 by linarith)] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hu' : u0 / 2 < u := Set.mem_Ioi.mp hu
      have hus : 0 < u * s := mul_pos (by linarith) hs.1
      have hsig_nn : 0 ≤ sigma (u * s) := le_of_lt (add_pos (sigmaMinus_pos hus) (sigmaPlus_pos hus))
      have hsig_ub : sigma (u * s) ≤ 1 + 2 / Real.sqrt (u0 * s) := by
        have h1 := sigmaMinus_bound hus
        have h2 := sigmaPlus_bound hus
        have h3 : 2 / Real.sqrt (2 * (u * s)) ≤ 2 / Real.sqrt (u0 * s) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hu0_pos hs.1))
            (Real.sqrt_le_sqrt (by nlinarith [hu', hs.1]))
        have hsum : 1 / Real.sqrt (2 * (u * s)) + 1 / Real.sqrt (2 * (u * s)) = 2 / Real.sqrt (2 * (u * s)) := by ring
        unfold sigma; linarith
      rw [Real.norm_of_nonneg (mul_nonneg hsig_nn (by positivity))]
      exact mul_le_mul_of_nonneg_right hsig_ub (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1 : ContinuousAt sigma (u0 * s) := hsigma_cont.continuousAt (Ioi_mem_nhds (mul_pos hu0_pos hs.1))
      have hmul : ContinuousAt (fun u : ℝ => u * s) u0 := (continuousAt_id (x := u0)).mul continuousAt_const
      exact (ContinuousAt.comp (g := sigma) (f := fun u : ℝ => u * s) h1 hmul).mul continuousAt_const
  have hprod_cont : ContinuousAt (fun u => (1 / (4 * Real.sqrt 2)) * Real.sqrt u *
      ∫ s in Ioo (0 : ℝ) 1, sigma (u * s) * (Real.sqrt (1 - s))⁻¹) u0 :=
    ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).mul hint_cont)
  have hev : H =ᶠ[𝓝 u0] fun u => (1 / (4 * Real.sqrt 2)) * Real.sqrt u *
      ∫ s in Ioo (0 : ℝ) 1, sigma (u * s) * (Real.sqrt (1 - s))⁻¹ := by
    filter_upwards [Ioi_mem_nhds hu0_pos] with u hu
    exact hscale u (Set.mem_Ioi.mp hu)
  exact (hprod_cont.congr hev.symm).continuousWithinAt

lemma K0_continuousOn : ContinuousOn (K 0) (Ioi 0) := by
  intro u0 hu0
  have hu0_pos : 0 < u0 := Set.mem_Ioi.mp hu0
  let M : ℝ := u0 + 3
  have hbox : ∀ t ∈ Ioo (u0 / 2) (u0 + 1), -M ≤ wMinus t ∧ wPlus t ≤ M := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hwm := (wMinus_bounds ht_pos).1
    have hwp := wPlus_le_sqrt ht_pos
    have hrt : Real.sqrt (2 * t) ≤ t + 1 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ t + 1)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    dsimp [M]; constructor <;> linarith [ht.2]
  have hcont : ContinuousAt (fun t => (1 / (2 ^ (0 + 1) * Real.sqrt 2)) *
      ∫ w in Icc (-M) M, Real.exp (-w) * posPowSqrt 0 (t - hFun w)) u0 := by
    refine continuousAt_const.mul (continuousAt_of_dominated
      (bound := fun _ => Real.exp M * Real.sqrt (u0 + 1)) ?_ ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_)
    · exact Filter.Eventually.of_forall fun t =>
        ((Real.continuous_exp.comp continuous_neg).mul
          ((posPowSqrt_continuous 0).comp (continuous_const.sub hFun_continuous))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (show u0 / 2 < u0 by linarith) (show u0 < u0 + 1 by linarith)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
      dsimp [posPowSqrt]; rw [pow_zero, one_mul, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.sqrt_nonneg _))]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hw.1]))
        (Real.sqrt_le_sqrt (max_le (by linarith) (by linarith [ht.2, hFun_nonneg w])))
        (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _))
    · exact Filter.Eventually.of_forall fun w =>
        continuousAt_const.mul ((posPowSqrt_continuous 0).continuousAt.comp (continuousAt_id.sub continuousAt_const))
  have hev : K 0 =ᶠ[𝓝 u0] fun t => (1 / (2 ^ (0 + 1) * Real.sqrt 2)) *
      ∫ w in Icc (-M) M, Real.exp (-w) * posPowSqrt 0 (t - hFun w) := by
    filter_upwards [Ioo_mem_nhds (show u0 / 2 < u0 by linarith) (show u0 < u0 + 1 by linarith)] with t ht
    exact K_eq_box_integral 0 (by linarith [ht.1]) (hbox t ht).1 (hbox t ht).2
  exact (hcont.congr hev.symm).continuousWithinAt

lemma K0Deriv_continuousOn : ContinuousOn K0Deriv (Ioi 0) := by
  have heq : Set.EqOn K0Deriv (fun u => K 0 u + H u) (Ioi 0) := fun u hu => K0Deriv_eq_K0_add_H hu
  exact (K0_continuousOn.add H_continuousOn).congr heq

-- Helper: ∫ x in c..d, (Real.sqrt x)⁻¹ = 2 * (Real.sqrt d - Real.sqrt c) for 0 ≤ c ≤ d
lemma integral_inv_sqrt_Icc {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    ∫ x in c..d, (Real.sqrt x)⁻¹ = 2 * (Real.sqrt d - Real.sqrt c) := by
  have hint : IntervalIntegrable (fun x => (Real.sqrt x)⁻¹) volume c d := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := c) (b := d)
    refine hr.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Set.uIoc_of_le hcd] at hx
    have hx0 : 0 ≤ x := le_trans hc (le_of_lt hx.1)
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx0]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
    (f := fun x => 2 * Real.sqrt x)
    (continuous_const.mul Real.continuous_sqrt).continuousOn
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_le_of_lt hc hx.1
      have hd : HasDerivAt (fun t => 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt x))) x :=
        ((hasDerivAt_id x).sqrt (ne_of_gt hx_pos)).const_mul 2
      refine hd.congr_deriv ?_
      have hrt : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx_pos)
      field_simp [hrt])
    hint
  linarith

-- Fundamental Fubini identity: ∫ t in a..u, K0Deriv t = K 0 u - K 0 a for 0 < a ≤ u!
lemma integral_K0Deriv_eq_sub {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) :
    ∫ t in a..u, K0Deriv t = K 0 u - K 0 a := by
  rcases eq_or_lt_of_le hau with rfl | hau
  · simp
  have hu : 0 < u := lt_trans ha hau
  have hwm_u := wMinus_lt_zero hu
  have hwp_u := wPlus_pos hu
  have hlt_u : wMinus u < wPlus u := lt_trans hwm_u hwp_u
  have hwm_a := wMinus_lt_zero ha
  have hwp_a := wPlus_pos ha
  have hlt_a : wMinus a < wPlus a := lt_trans hwm_a hwp_a
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a u ∧ p.2 ∈ Ioo (wMinus u) (wPlus u) ∧ hFun p.2 < p.1}
  let g : ℝ × ℝ → ℝ := S.indicator (fun p => Real.exp (-p.2) * (Real.sqrt (p.1 - hFun p.2))⁻¹)
  have hS_meas : MeasurableSet S := by
    unfold S
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd).inter
        (measurableSet_lt (hFun_continuous.measurable.comp measurable_snd) measurable_fst))
  have hg_nonneg : ∀ p, 0 ≤ g p := by
    intro p
    by_cases hp : p ∈ S
    · simp only [g, Set.indicator_of_mem hp]
      positivity
    · simp only [g, Set.indicator_of_notMem hp, le_rfl]
  have hg_meas : AEStronglyMeasurable g (volume.prod volume) := by
    unfold g
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.indicator ?_ hS_meas
    exact (Real.continuous_exp.measurable.comp (measurable_neg.comp measurable_snd)).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_fst.sub (hFun_continuous.measurable.comp measurable_snd))).inv)
  -- For each w, t ↦ g (t, w) is integrable and its integral is known explicitly!
  have hinner_t_int_eq : ∀ w : ℝ,
      Integrable (fun t => g (t, w)) volume ∧
      ∫ t : ℝ, g (t, w) =
        (Ioo (wMinus u) (wPlus u)).indicator
          (fun w => 2 * Real.exp (-w) * (Real.sqrt (u - hFun w) - Real.sqrt (max 0 (a - hFun w)))) w := by
    intro w
    by_cases hw : w ∈ Ioo (wMinus u) (wPlus u)
    · rw [Set.indicator_of_mem hw]
      let lo : ℝ := max a (hFun w)
      have hlo_lt : lo < u := max_lt hau ((hFun_lt_iff hu w).mpr hw)
      have hslice : (fun t => g (t, w)) =
          (Ioo lo u).indicator (fun t => Real.exp (-w) * (Real.sqrt (t - hFun w))⁻¹) := by
        ext t
        by_cases ht : t ∈ Ioo lo u
        · have htS : (t, w) ∈ S := ⟨⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩, hw,
            lt_of_le_of_lt (le_max_right _ _) ht.1⟩
          dsimp only [g]
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem htS]
        · have htS : (t, w) ∉ S := by
            intro hmem
            exact ht ⟨max_lt hmem.1.1 hmem.2.2, hmem.1.2⟩
          dsimp only [g]
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem htS]
      have hint_base : IntervalIntegrable (fun t => (Real.sqrt (t - hFun w))⁻¹) volume lo u := by
        have hr : IntervalIntegrable (fun t => (t - hFun w) ^ (-(1 / 2 : ℝ))) volume lo u := by
          simpa [sub_add_cancel] using (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
            (a := lo - hFun w) (b := u - hFun w)).comp_sub_right (hFun w)
        refine hr.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le (le_of_lt hlo_lt)] at ht
        have hpos : 0 ≤ t - hFun w := by linarith [le_max_right a (hFun w), ht.1]
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hpos]
      have hint_Ioo : IntegrableOn (fun t => Real.exp (-w) * (Real.sqrt (t - hFun w))⁻¹) (Ioo lo u) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hlo_lt)).mp hint_base).const_mul _
      constructor
      · rw [hslice]
        exact hint_Ioo.integrable_indicator measurableSet_Ioo
      · rw [hslice, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (le_of_lt hlo_lt), intervalIntegral.integral_const_mul]
        have hshift := intervalIntegral.integral_comp_sub_right
          (f := fun x => (Real.sqrt x)⁻¹) (a := lo) (b := u) (d := hFun w)
        rw [hshift]
        have hlo_sub : lo - hFun w = max 0 (a - hFun w) := by
          dsimp [lo]; rw [← max_sub_sub_right, sub_self, max_comm]
        rw [hlo_sub, integral_inv_sqrt_Icc (le_max_left _ _) (max_le (by linarith [(hFun_lt_iff hu w).mpr hw]) (by linarith))]
        ring
    · rw [Set.indicator_of_notMem hw]
      have hzero : (fun t => g (t, w)) = 0 := by
        ext t
        have htS : (t, w) ∉ S := fun h => hw h.2.1
        simp [g, Set.indicator_of_notMem htS]
      rw [hzero]
      exact ⟨integrable_zero _ _ _, by simp⟩
  have houter_w_int : Integrable (fun w => ∫ t : ℝ, ‖g (t, w)‖) volume := by
    have heq : (fun w => ∫ t : ℝ, ‖g (t, w)‖) =
        (Ioo (wMinus u) (wPlus u)).indicator
          (fun w => 2 * Real.exp (-w) * (Real.sqrt (u - hFun w) - Real.sqrt (max 0 (a - hFun w)))) := by
      ext w
      have hnn : (fun t => ‖g (t, w)‖) = fun t => g (t, w) :=
        funext fun t => Real.norm_of_nonneg (hg_nonneg (t, w))
      rw [hnn, (hinner_t_int_eq w).2]
    rw [heq]
    have hcont : Continuous (fun w => 2 * Real.exp (-w) *
        (Real.sqrt (u - hFun w) - Real.sqrt (max 0 (a - hFun w)))) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
        ((Real.continuous_sqrt.comp (continuous_const.sub hFun_continuous)).sub
          (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub hFun_continuous))))
    exact (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hg_int : Integrable (Function.uncurry (fun t w => g (t, w))) (volume.prod volume) := by
    have hfun_eq : Function.uncurry (fun t w => g (t, w)) = g := rfl
    rw [hfun_eq, ← MeasureTheory.integrable_swap_iff]
    rw [MeasureTheory.integrable_prod_iff (hg_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.measurePreserving_swap.quasiMeasurePreserving)]
    refine ⟨Filter.Eventually.of_forall (fun w => (hinner_t_int_eq w).1), houter_w_int⟩
  have hswap := MeasureTheory.integral_integral_swap hg_int
  -- Compute LHS = ∫ t, ∫ w, g (t, w) = 4 * √2 * ∫ t in a..u, K0Deriv t
  have hlhs : ∫ t : ℝ, ∫ w : ℝ, g (t, w) = (4 * Real.sqrt 2) * ∫ t in a..u, K0Deriv t := by
    have hinner_w : ∀ t : ℝ, ∫ w : ℝ, g (t, w) =
        (Ioo a u).indicator (fun t => (4 * Real.sqrt 2) * K0Deriv t) t := by
      intro t
      by_cases ht : t ∈ Ioo a u
      · rw [Set.indicator_of_mem ht]
        have ht_pos : 0 < t := lt_trans ha ht.1
        have hslice : (fun w => g (t, w)) =
            (Ioo (wMinus t) (wPlus t)).indicator (fun w => Real.exp (-w) * (Real.sqrt (t - hFun w))⁻¹) := by
          ext w
          by_cases hw : w ∈ Ioo (wMinus t) (wPlus t)
          · have hwm_lt : wMinus u < wMinus t := wMinus_strictAntiOn ht_pos hu ht.2
            have hwp_lt : wPlus t < wPlus u := wPlus_strictMonoOn ht_pos hu ht.2
            have htS : (t, w) ∈ S := ⟨ht, ⟨lt_trans hwm_lt hw.1, lt_trans hw.2 hwp_lt⟩,
              (hFun_lt_iff ht_pos w).mpr hw⟩
            dsimp only [g]
            rw [Set.indicator_of_mem hw, Set.indicator_of_mem htS]
          · have htS : (t, w) ∉ S := fun hmem => hw ((hFun_lt_iff ht_pos w).mp hmem.2.2)
            dsimp only [g]
            rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem htS]
        rw [hslice, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (le_of_lt (lt_trans (wMinus_lt_zero ht_pos) (wPlus_pos ht_pos)))]
        unfold K0Deriv
        have h4 : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        field_simp [h4]
      · rw [Set.indicator_of_notMem ht]
        have hzero : (fun w => g (t, w)) = 0 := by
          ext w
          have htS : (t, w) ∉ S := fun h => ht h.1
          simp [g, Set.indicator_of_notMem htS]
        rw [hzero]; simp
    simp_rw [hinner_w]
    rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hau), intervalIntegral.integral_const_mul]
  -- Compute RHS = ∫ w, ∫ t, g (t, w) = 4 * √2 * (K 0 u - K 0 a)
  have hrhs : ∫ w : ℝ, ∫ t : ℝ, g (t, w) = (4 * Real.sqrt 2) * (K 0 u - K 0 a) := by
    simp_rw [(hinner_t_int_eq _).2]
    rw [integral_indicator measurableSet_Ioo]
    have hcont1 : Continuous (fun w => 2 * Real.exp (-w) * Real.sqrt (u - hFun w)) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
        (Real.continuous_sqrt.comp (continuous_const.sub hFun_continuous))
    have hcont2 : Continuous (fun w => 2 * Real.exp (-w) * Real.sqrt (max 0 (a - hFun w))) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
        (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub hFun_continuous)))
    have hi1 : IntegrableOn (fun w => 2 * Real.exp (-w) * Real.sqrt (u - hFun w)) (Ioo (wMinus u) (wPlus u)) volume :=
      hcont1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun w => 2 * Real.exp (-w) * Real.sqrt (max 0 (a - hFun w))) (Ioo (wMinus u) (wPlus u)) volume :=
      hcont2.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsub_eq : ∫ w in Ioo (wMinus u) (wPlus u),
          2 * Real.exp (-w) * (Real.sqrt (u - hFun w) - Real.sqrt (max 0 (a - hFun w))) =
        (∫ w in Ioo (wMinus u) (wPlus u), 2 * Real.exp (-w) * Real.sqrt (u - hFun w)) -
        (∫ w in Ioo (wMinus u) (wPlus u), 2 * Real.exp (-w) * Real.sqrt (max 0 (a - hFun w))) := by
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioo (fun w _ => by ring)
    rw [hsub_eq]
    have hterm1 : ∫ w in Ioo (wMinus u) (wPlus u), 2 * Real.exp (-w) * Real.sqrt (u - hFun w) =
        (4 * Real.sqrt 2) * K 0 u := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hlt_u)]
      have hpull : ∫ w in wMinus u..wPlus u, 2 * Real.exp (-w) * Real.sqrt (u - hFun w) =
          2 * ∫ w in wMinus u..wPlus u, Real.exp (-w) * Real.sqrt (u - hFun w) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun w _ => by ring)
      rw [hpull]
      unfold K; simp only [pow_zero, one_mul, zero_add, pow_one]
      have h2 : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp [h2]; ring
    have hterm2 : ∫ w in Ioo (wMinus u) (wPlus u), 2 * Real.exp (-w) * Real.sqrt (max 0 (a - hFun w)) =
        (4 * Real.sqrt 2) * K 0 a := by
      have hsub_int : Ioo (wMinus a) (wPlus a) ⊆ Ioo (wMinus u) (wPlus u) := fun w hw =>
        ⟨lt_trans (wMinus_strictAntiOn ha hu hau) hw.1, lt_trans hw.2 (wPlus_strictMonoOn ha hu hau)⟩
      have hzero_out : ∀ w ∈ Ioo (wMinus u) (wPlus u) \ Ioo (wMinus a) (wPlus a),
          2 * Real.exp (-w) * Real.sqrt (max 0 (a - hFun w)) = 0 := by
        intro w hw
        have hge : a ≤ hFun w := by
          by_contra hlt
          push Not at hlt
          exact hw.2 ((hFun_lt_iff ha w).mp hlt)
        rw [max_eq_left (by linarith), Real.sqrt_zero, mul_zero]
      have hrestrict2 : ∫ w in Ioo (wMinus u) (wPlus u), 2 * Real.exp (-w) * Real.sqrt (max 0 (a - hFun w)) =
          ∫ w in Ioo (wMinus a) (wPlus a), 2 * Real.exp (-w) * Real.sqrt (a - hFun w) := by
        have hind : ∫ w in Ioo (wMinus u) (wPlus u), 2 * Real.exp (-w) * Real.sqrt (max 0 (a - hFun w)) =
            ∫ w in Ioo (wMinus u) (wPlus u), (Ioo (wMinus a) (wPlus a)).indicator
              (fun w => 2 * Real.exp (-w) * Real.sqrt (a - hFun w)) w := by
          refine setIntegral_congr_fun measurableSet_Ioo (fun w hw => ?_)
          by_cases hwa : w ∈ Ioo (wMinus a) (wPlus a)
          · rw [Set.indicator_of_mem hwa, max_eq_right (le_of_lt (by linarith [(hFun_lt_iff ha w).mpr hwa]))]
          · rw [Set.indicator_of_notMem hwa]
            exact hzero_out w ⟨hw, hwa⟩
        rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_int]
      rw [hrestrict2, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hlt_a)]
      have hpull : ∫ w in wMinus a..wPlus a, 2 * Real.exp (-w) * Real.sqrt (a - hFun w) =
          2 * ∫ w in wMinus a..wPlus a, Real.exp (-w) * Real.sqrt (a - hFun w) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun w _ => by ring)
      rw [hpull]
      unfold K; simp only [pow_zero, one_mul, zero_add, pow_one]
      have h2 : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp [h2]; ring
    rw [hterm1, hterm2]; ring
  have heq : (4 * Real.sqrt 2) * ∫ t in a..u, K0Deriv t = (4 * Real.sqrt 2) * (K 0 u - K 0 a) := by
    rw [← hlhs, hswap, hrhs]
  exact mul_left_cancel₀ (by positivity : (4 * Real.sqrt 2 : ℝ) ≠ 0) heq

lemma K0_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (K 0) (K 0 u + H u) u := by
  let a : ℝ := u / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hint : IntervalIntegrable K0Deriv volume a u :=
    (K0Deriv_continuousOn.mono (by
      intro t ht; rw [Set.uIcc_of_le (by dsimp [a]; linarith)] at ht
      exact lt_of_lt_of_le ha ht.1)).intervalIntegrable
  have hder := intervalIntegral.integral_hasDerivAt_right hint
    (K0Deriv_continuousOn.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (K0Deriv_continuousOn.continuousAt (Ioi_mem_nhds hu))
  have hev : (fun t => ∫ s in a..t, K0Deriv s) =ᶠ[𝓝 u] fun t => K 0 t - K 0 a := by
    filter_upwards [Ioi_mem_nhds (show a < u by dsimp [a]; linarith)] with t ht
    exact integral_K0Deriv_eq_sub ha (le_of_lt (Set.mem_Ioi.mp ht))
  have hder2 := (hder.congr_of_eventuallyEq hev.symm).add_const (K 0 a)
  rw [K0Deriv_eq_K0_add_H hu] at hder2
  simpa [sub_add_cancel] using hder2

-- ============================================================================
-- 5. Exact differential ladder: iteratedDeriv n (F' - F) = ∑ β_m H^{(m)}
-- ============================================================================

def gammaProd : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((2 * (k + 1) + 1 : ℝ) / 4) * gammaProd k

lemma gammaProd_pos (k : ℕ) : 0 < gammaProd k := by
  induction k with
  | zero => norm_num [gammaProd]
  | succ k ih => unfold gammaProd; positivity

def G (k : ℕ) (u : ℝ) : ℝ := deriv (K k) u - K k u

lemma G_zero_eq_H {u : ℝ} (hu : 0 < u) : G 0 u = H u := by
  unfold G
  rw [(K0_hasDerivAt hu).deriv]
  ring

lemma G_succ_hasDerivAt (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G (k + 1)) (((2 * (k + 1) + 1 : ℝ) / 4) * G k u) u := by
  have hev : G (k + 1) =ᶠ[𝓝 u] fun t => ((2 * (k + 1) + 1 : ℝ) / 4) * K k t - K (k + 1) t := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    unfold G
    rw [(K_hasDerivAt_succ k (Set.mem_Ioi.mp ht)).deriv]
    push_cast; ring
  have hKk : HasDerivAt (K k) (deriv (K k) u) u := by
    cases k with
    | zero => rw [(K0_hasDerivAt hu).deriv]; exact K0_hasDerivAt hu
    | succ j => rw [(K_hasDerivAt_succ j hu).deriv]; exact K_hasDerivAt_succ j hu
  have hhd := (hKk.const_mul ((2 * (k + 1) + 1 : ℝ) / 4)).sub (K_hasDerivAt_succ k hu)
  refine (hhd.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold G; push_cast; ring

lemma iteratedDeriv_G (k m : ℕ) (hkm : k ≤ m) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv m (G k) u = gammaProd k * iteratedDeriv (m - k) H u := by
  induction k generalizing m with
  | zero =>
    simp only [gammaProd, one_mul, Nat.sub_zero]
    have hev : G 0 =ᶠ[𝓝 u] H := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      exact G_zero_eq_H (Set.mem_Ioi.mp ht)
    exact hev.iteratedDeriv_eq m
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have hkm' : k ≤ m' := by omega
      rw [iteratedDeriv_succ']
      have hev : deriv (G (k + 1)) =ᶠ[𝓝 u] fun t => ((2 * (k + 1) + 1 : ℝ) / 4) * G k t := by
        filter_upwards [Ioi_mem_nhds hu] with t ht
        exact (G_succ_hasDerivAt k (Set.mem_Ioi.mp ht)).deriv
      rw [hev.iteratedDeriv_eq m', iteratedDeriv_const_mul_field, ih m' hkm']
      have hsub : m' + 1 - (k + 1) = m' - k := by omega
      rw [hsub]
      change ((2 * (k + 1) + 1 : ℝ) / 4) * (gammaProd k * iteratedDeriv (m' - k) H u) =
        (((2 * (k + 1) + 1 : ℝ) / 4) * gammaProd k) * iteratedDeriv (m' - k) H u
      ring

lemma K_contDiffOn_of_H (hH : ∀ m : ℕ, ContDiffOn ℝ m H (Ioi 0)) :
    ∀ k m : ℕ, ContDiffOn ℝ m (K k) (Ioi 0) := by
  intro k
  induction k with
  | zero =>
    intro m
    induction m with
    | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact K0_continuousOn
    | succ m ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun u hu => (K0_hasDerivAt (Set.mem_Ioi.mp hu)).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have heq : Set.EqOn (deriv (K 0)) (fun u => K 0 u + H u) (Ioi 0) :=
        fun u hu => (K0_hasDerivAt (Set.mem_Ioi.mp hu)).deriv
      exact (ih.add (hH m)).congr heq
  | succ k ihk =>
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun u hu => (K_hasDerivAt_succ k (Set.mem_Ioi.mp hu)).continuousAt.continuousWithinAt
    | succ m _ =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun u hu => (K_hasDerivAt_succ k (Set.mem_Ioi.mp hu)).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have heq : Set.EqOn (deriv (K (k + 1))) (fun u => ((2 * (k + 1 : ℕ) + 1 : ℝ) / 4) * K k u) (Ioi 0) :=
        fun u hu => (K_hasDerivAt_succ k (Set.mem_Ioi.mp hu)).deriv
      exact (contDiffOn_const.mul (ihk m)).congr heq

lemma G_contDiffOn_of_H (hH : ∀ m : ℕ, ContDiffOn ℝ m H (Ioi 0)) (k m : ℕ) :
    ContDiffOn ℝ m (G k) (Ioi 0) := by
  have hK := K_contDiffOn_of_H hH k (m + 1)
  rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hK
  exact hK.2.2.sub (K_contDiffOn_of_H hH k m)

lemma ladder_iteratedDeriv (hH : ∀ m : ℕ, ContDiffOn ℝ m H (Ioi 0))
    (n : ℕ) (α : Fin (n + 1) → ℝ) {u : ℝ} (hu : 0 < u) :
    let F : ℝ → ℝ := fun t => ∑ k : Fin (n + 1), α k * K k.val t
    iteratedDeriv n (fun t => deriv F t - F t) u =
      ∑ m : Fin (n + 1),
        (α ⟨n - m.val, by omega⟩ * gammaProd (n - m.val)) * iteratedDeriv m.val H u := by
  intro F
  have hev : (fun t => deriv F t - F t) =ᶠ[𝓝 u] fun t => ∑ k : Fin (n + 1), α k * G k.val t := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hF_deriv : HasDerivAt F (∑ k : Fin (n + 1), α k * deriv (K k.val) t) t := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
          HasDerivAt (fun s => α k * K k.val s) (α k * deriv (K k.val) t) t := by
        intro k _
        have hKk : HasDerivAt (K k.val) (deriv (K k.val) t) t := by
          cases hkv : k.val with
          | zero => rw [(K0_hasDerivAt ht_pos).deriv]; exact K0_hasDerivAt ht_pos
          | succ j => rw [(K_hasDerivAt_succ j ht_pos).deriv]; exact K_hasDerivAt_succ j ht_pos
        exact hKk.const_mul (α k)
      simpa [F] using HasDerivAt.fun_sum hterm
    rw [hF_deriv.deriv]
    dsimp [F, G]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hev.iteratedDeriv_eq n]
  have hsum : iteratedDeriv n (fun t => ∑ k : Fin (n + 1), α k * G k.val t) u =
      ∑ k : Fin (n + 1), iteratedDeriv n (fun t => α k * G k.val t) u := by
    refine iteratedDeriv_fun_sum (I := Finset.univ) (fun k _ => ?_)
    exact (contDiffOn_const.mul (G_contDiffOn_of_H hH k.val n)).contDiffAt (Ioi_mem_nhds hu)
  rw [hsum]
  have hrewrite : ∀ k : Fin (n + 1),
      iteratedDeriv n (fun t => α k * G k.val t) u =
        (α k * gammaProd k.val) * iteratedDeriv (n - k.val) H u := by
    intro k
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_G k.val n (Nat.le_of_lt_succ k.isLt) hu]
    ring
  simp_rw [hrewrite]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun k => ?_)
  have hval : (Fin.revPerm k).val = n - k.val := by
    change (Fin.rev k).val = n - k.val
    rw [Fin.val_rev]; omega
  have hsub : n - (Fin.revPerm k).val = k.val := by rw [hval]; omega
  have hfin : (⟨n - (Fin.revPerm k).val, by omega⟩ : Fin (n + 1)) = k := Fin.ext hsub
  rw [hfin, hsub, hval]

end
end

-- === AsymptoticsAndPolya.lean ===
section
open MeasureTheory Set Filter Topology Real
open scoped BigOperators

noncomputable section

-- ============================================================================
-- 1. Falling factorial descPoch, Chu-Vandermonde, and rpow iterated derivatives
-- ============================================================================

def descPoch (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => descPoch α k * (α - k)

lemma descPoch_zero_right (α : ℝ) : descPoch α 0 = 1 := rfl

lemma descPoch_succ_left (α : ℝ) (k : ℕ) :
    descPoch α (k + 1) = α * descPoch (α - 1) k := by
  induction k with
  | zero => simp [descPoch]
  | succ k ih =>
    rw [descPoch, ih, descPoch]
    push_cast; ring

lemma descPoch_zero_left {k : ℕ} (hk : 0 < k) : descPoch 0 k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [descPoch_succ_left, zero_mul]

lemma descPoch_half_ne_zero (k : ℕ) : descPoch (1 / 2 : ℝ) k ≠ 0 := by
  induction k with
  | zero => norm_num [descPoch]
  | succ k ih =>
    rw [descPoch]
    refine mul_ne_zero ih ?_
    intro h
    have h2 : (2 * k : ℕ) = 1 := by
      have : (2 * k : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega

lemma descPoch_chu_vandermonde (α β : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * descPoch α j * descPoch β (k - j) =
      descPoch (α + β) k := by
  induction k with
  | zero => simp [descPoch]
  | succ k ih =>
    rw [descPoch, ← ih, Finset.sum_mul]
    have hsplit : ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * descPoch α j * descPoch β (k - j) * (α + β - (k : ℝ)) =
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * descPoch α (j + 1) * descPoch β (k - j)) +
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * descPoch α j * descPoch β (k - j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjle
      rw [descPoch, descPoch, hcast]; ring
    rw [hsplit]
    -- Rewrite LHS (k + 2 range) into the same two sums using Pascal's identity!
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, descPoch_zero_right, Nat.sub_zero]
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, descPoch_zero_right]
    have h1 : ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) * descPoch α (j + 1) * descPoch β (k + 1 - (j + 1)) =
        (∑ j ∈ Finset.range k, (k.choose j : ℝ) * descPoch α (j + 1) * descPoch β (k - j)) +
        (∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * descPoch α (j + 1) * descPoch β (k - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [h1]
    have hs1 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * descPoch α (j + 1) * descPoch β (k - j) =
        (∑ j ∈ Finset.range k, (k.choose j : ℝ) * descPoch α (j + 1) * descPoch β (k - j)) +
        descPoch α (k + 1) := by
      rw [Finset.sum_range_succ]
      simp [descPoch_zero_right]
    have hs2 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * descPoch α j * descPoch β (k - j + 1) =
        descPoch β (k + 1) +
        ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * descPoch α (j + 1) * descPoch β (k - j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, descPoch_zero_right, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hlt : j < k := Finset.mem_range.mp hj
      have hsub : k - (j + 1) + 1 = k - j := by omega
      rw [hsub]
    rw [hs1, hs2]; ring

lemma contDiffOn_rpow_sub (a α : ℝ) (m : ℕ) :
    ContDiffOn ℝ m (fun u : ℝ => (u - a) ^ α) (Ioi a) := by
  have h1 : ContDiffOn ℝ m (fun u : ℝ => u - a) (Ioi a) :=
    contDiffOn_id.sub contDiffOn_const
  exact h1.rpow_const_of_ne (fun u hu => ne_of_gt (sub_pos.mpr (Set.mem_Ioi.mp hu)))

lemma iteratedDeriv_rpow_sub (a α : ℝ) (m : ℕ) {u : ℝ} (hu : a < u) :
    iteratedDeriv m (fun t : ℝ => (t - a) ^ α) u = descPoch α m * (u - a) ^ (α - m) := by
  induction m generalizing α with
  | zero => simp [descPoch]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hder : deriv (fun t : ℝ => (t - a) ^ α) =ᶠ[𝓝 u] fun t : ℝ => α * (t - a) ^ (α - 1) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      have ht_pos : 0 < t - a := sub_pos.mpr (Set.mem_Ioi.mp ht)
      have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 := h1.rpow_const (p := α) (Or.inl (ne_of_gt ht_pos))
      simpa [mul_one] using h2.deriv
    rw [hder.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (α - 1), descPoch_succ_left]
    have hexp : α - 1 - (m : ℝ) = α - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]; ring

-- ============================================================================
-- 2. Autonomous polynomial ODEs for rFun = sigmaPlus and yFun = sigmaMinus - 1
-- ============================================================================

def rFun (t : ℝ) : ℝ := sigmaPlus t
def yFun (t : ℝ) : ℝ := sigmaMinus t - 1
def tauFun (t : ℝ) : ℝ := yFun t + rFun t

lemma sigma_eq_one_add_tau (t : ℝ) : sigma t = 1 + tauFun t := by
  unfold sigma tauFun yFun rFun; ring

lemma rFun_pos {t : ℝ} (ht : 0 < t) : 0 < rFun t := sigmaPlus_pos ht

lemma rFun_lt_inv {t : ℝ} (ht : 0 < t) : rFun t < t⁻¹ := by
  unfold rFun sigmaPlus
  rw [one_div]
  exact inv_strictAnti₀ ht (exp_wPlus_sub_one_gt ht)

lemma yFun_eq {t : ℝ} (ht : 0 < t) :
    yFun t = Real.exp (wMinus t) / (1 - Real.exp (wMinus t)) := by
  unfold yFun sigmaMinus
  have h1 : Real.exp (wMinus t) < 1 := Real.exp_lt_one_iff.mpr (wMinus_lt_zero ht)
  field_simp [ne_of_gt (sub_pos.mpr h1)]; ring

lemma yFun_pos {t : ℝ} (ht : 0 < t) : 0 < yFun t := by
  rw [yFun_eq ht]
  have h1 : Real.exp (wMinus t) < 1 := Real.exp_lt_one_iff.mpr (wMinus_lt_zero ht)
  exact div_pos (Real.exp_pos _) (sub_pos.mpr h1)

lemma yFun_le_two_exp_neg {t : ℝ} (ht : 1 ≤ t) : yFun t ≤ 2 * Real.exp (-t) := by
  have ht_pos : 0 < t := by linarith
  rw [yFun_eq ht_pos]
  have hwm : wMinus t < -t := (wMinus_bounds ht_pos).2
  have he1 : Real.exp (wMinus t) < Real.exp (-t) := Real.exp_lt_exp.mpr hwm
  have he_half : Real.exp (-t) ≤ 1 / 2 := by
    have h1 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  have hden : 1 / 2 ≤ 1 - Real.exp (wMinus t) := by linarith
  calc Real.exp (wMinus t) / (1 - Real.exp (wMinus t))
      ≤ Real.exp (-t) / (1 / 2) :=
        div_le_div₀ (le_of_lt (Real.exp_pos _)) (le_of_lt he1) (by norm_num) hden
    _ = 2 * Real.exp (-t) := by ring

lemma rFun_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt rFun (-rFun t ^ 2 - rFun t ^ 3) t := by
  have hwp := wPlus_pos ht
  have he_gt1 : 1 < Real.exp (wPlus t) := Real.one_lt_exp_iff.mpr hwp
  have hden_ne : Real.exp (wPlus t) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr he_gt1)
  have h1 : HasDerivAt (fun s => Real.exp (wPlus s) - 1)
      (Real.exp (wPlus t) * (1 / (Real.exp (wPlus t) - 1))) t :=
    ((wPlus_hasDerivAt ht).exp).sub_const 1
  have h2 : HasDerivAt (fun s => (Real.exp (wPlus s) - 1)⁻¹)
      (-(Real.exp (wPlus t) * (1 / (Real.exp (wPlus t) - 1))) / (Real.exp (wPlus t) - 1) ^ 2) t :=
    h1.inv hden_ne
  have heq_fun : rFun = fun s => (Real.exp (wPlus s) - 1)⁻¹ := by
    ext s; simp [rFun, sigmaPlus, one_div]
  rw [heq_fun]
  refine h2.congr_deriv ?_
  dsimp only
  field_simp [hden_ne]; ring

lemma yFun_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt yFun (-yFun t * (1 + yFun t) ^ 2) t := by
  have hwm := wMinus_lt_zero ht
  have he_lt1 : Real.exp (wMinus t) < 1 := Real.exp_lt_one_iff.mpr hwm
  have hden_ne : 1 - Real.exp (wMinus t) ≠ 0 := ne_of_gt (sub_pos.mpr he_lt1)
  have hden_ne2 : Real.exp (wMinus t) - 1 ≠ 0 := ne_of_lt (sub_neg.mpr he_lt1)
  have h1 : HasDerivAt (fun s => 1 - Real.exp (wMinus s))
      (-(Real.exp (wMinus t) * (1 / (Real.exp (wMinus t) - 1)))) t :=
    ((wMinus_hasDerivAt ht).exp).const_sub 1
  have h2 : HasDerivAt (fun s => (1 - Real.exp (wMinus s))⁻¹ - 1)
      (-(-(Real.exp (wMinus t) * (1 / (Real.exp (wMinus t) - 1)))) / (1 - Real.exp (wMinus t)) ^ 2) t :=
    (h1.inv hden_ne).sub_const 1
  have heq_fun : yFun = fun s => (1 - Real.exp (wMinus s))⁻¹ - 1 := by
    ext s; simp [yFun, sigmaMinus, one_div]
  rw [heq_fun]
  refine h2.congr_deriv ?_
  dsimp only
  field_simp [hden_ne, hden_ne2]; ring

-- Polynomial ODE iteration: P_r (m + 1) = (P_r m)' * (-X^2 - X^3), P_y (m + 1) = (P_y m)' * (-X * (1 + X)^2)
def rPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | m + 1 => (rPoly m).derivative * (-Polynomial.X ^ 2 - Polynomial.X ^ 3)

def yPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | m + 1 => (yPoly m).derivative * (-Polynomial.X * (1 + Polynomial.X) ^ 2)

lemma rPoly_dvd (m : ℕ) : Polynomial.X ^ (m + 1) ∣ rPoly m := by
  induction m with
  | zero => simp [rPoly]
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    rw [rPoly, hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    have hfac1 : (Polynomial.X : Polynomial ℝ) ^ m ∣
        (Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ (m + 1 - 1) * q + Polynomial.X ^ (m + 1) * q.derivative) := by
      refine dvd_add ?_ ?_
      · exact ⟨Polynomial.C ((m + 1 : ℕ) : ℝ) * q, by simp; ring⟩
      · exact ⟨Polynomial.X * q.derivative, by rw [pow_succ]; ring⟩
    have hfac2 : (Polynomial.X : Polynomial ℝ) ^ 2 ∣ (-Polynomial.X ^ 2 - Polynomial.X ^ 3) :=
      ⟨(-1 - Polynomial.X : Polynomial ℝ), by ring⟩
    rcases hfac1 with ⟨a, ha⟩
    rcases hfac2 with ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [ha, hb]
    have hpow : (Polynomial.X : Polynomial ℝ) ^ (m + 1 + 1) = Polynomial.X ^ m * Polynomial.X ^ 2 := by
      rw [← pow_add]
    rw [hpow]; ring

lemma yPoly_dvd (m : ℕ) : Polynomial.X ∣ yPoly m := by
  cases m with
  | zero => exact dvd_rfl
  | succ m =>
    rw [yPoly]
    exact ⟨-(yPoly m).derivative * (1 + Polynomial.X) ^ 2, by ring⟩

lemma rFun_contDiff_iteratedDeriv (m : ℕ) :
    ContDiffOn ℝ m rFun (Ioi 0) ∧
    ∀ {t : ℝ}, 0 < t → iteratedDeriv m rFun t = (rPoly m).eval (rFun t) := by
  induction m with
  | zero =>
    refine ⟨?_, fun _ => by simp [rPoly]⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ ht => (rFun_hasDerivAt (Set.mem_Ioi.mp ht)).continuousAt.continuousWithinAt
  | succ m ih =>
    have hcd : ContDiffOn ℝ (m + 1 : ℕ) rFun (Ioi 0) := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun _ ht => (rFun_hasDerivAt (Set.mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have heq : Set.EqOn (deriv rFun) (fun t => -rFun t ^ 2 - rFun t ^ 3) (Ioi 0) :=
        fun _ ht => (rFun_hasDerivAt (Set.mem_Ioi.mp ht)).deriv
      exact ((ih.1.pow 2).neg.sub (ih.1.pow 3)).congr heq
    refine ⟨hcd, fun {t} ht => ?_⟩
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m rFun =ᶠ[𝓝 t] fun s => (rPoly m).eval (rFun s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ih.2 (Set.mem_Ioi.mp hs)
    have hder : HasDerivAt (fun s => (rPoly m).eval (rFun s))
        ((rPoly m).derivative.eval (rFun t) * (-rFun t ^ 2 - rFun t ^ 3)) t := by
      have hp := (rPoly m).hasDerivAt (rFun t)
      exact hp.comp t (rFun_hasDerivAt ht)
    rw [hev.deriv_eq, hder.deriv, rPoly]
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_pow]

lemma yFun_contDiff_iteratedDeriv (m : ℕ) :
    ContDiffOn ℝ m yFun (Ioi 0) ∧
    ∀ {t : ℝ}, 0 < t → iteratedDeriv m yFun t = (yPoly m).eval (yFun t) := by
  induction m with
  | zero =>
    refine ⟨?_, fun _ => by simp [yPoly]⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ ht => (yFun_hasDerivAt (Set.mem_Ioi.mp ht)).continuousAt.continuousWithinAt
  | succ m ih =>
    have hcd : ContDiffOn ℝ (m + 1 : ℕ) yFun (Ioi 0) := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun _ ht => (yFun_hasDerivAt (Set.mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have heq : Set.EqOn (deriv yFun) (fun t => -yFun t * (1 + yFun t) ^ 2) (Ioi 0) :=
        fun _ ht => (yFun_hasDerivAt (Set.mem_Ioi.mp ht)).deriv
      exact ((ih.1.neg).mul ((contDiffOn_const.add ih.1).pow 2)).congr heq
    refine ⟨hcd, fun {t} ht => ?_⟩
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m yFun =ᶠ[𝓝 t] fun s => (yPoly m).eval (yFun s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ih.2 (Set.mem_Ioi.mp hs)
    have hder : HasDerivAt (fun s => (yPoly m).eval (yFun s))
        ((yPoly m).derivative.eval (yFun t) * (-yFun t * (1 + yFun t) ^ 2)) t := by
      have hp := (yPoly m).hasDerivAt (yFun t)
      exact hp.comp t (yFun_hasDerivAt ht)
    rw [hev.deriv_eq, hder.deriv, yPoly]
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow]

lemma tauFun_contDiffOn (m : ℕ) : ContDiffOn ℝ m tauFun (Ioi 0) :=
  (yFun_contDiff_iteratedDeriv m).1.add (rFun_contDiff_iteratedDeriv m).1

lemma sigma_contDiffOn (m : ℕ) : ContDiffOn ℝ m sigma (Ioi 0) := by
  have heq : sigma = fun t => 1 + tauFun t := funext sigma_eq_one_add_tau
  rw [heq]; exact contDiffOn_const.add (tauFun_contDiffOn m)

lemma tauFun_deriv_bound (m : ℕ) :
    ∃ C > 0, ∀ t ≥ (1 : ℝ), |iteratedDeriv m tauFun t| ≤ C * t ^ (-(m + 1 : ℝ)) := by
  rcases rPoly_dvd m with ⟨qr, hqr⟩
  rcases yPoly_dvd m with ⟨qy, hqy⟩
  obtain ⟨Mr, hMr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    qr.continuous.continuousOn
  obtain ⟨My, hMy⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    qy.continuous.continuousOn
  let C : ℝ := max Mr 0 + max My 0 * (2 * ((m + 1).factorial : ℝ)) + 1
  refine ⟨C, by dsimp [C]; positivity, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hadd : iteratedDeriv m tauFun t = iteratedDeriv m yFun t + iteratedDeriv m rFun t := by
    unfold tauFun
    exact iteratedDeriv_fun_add
      ((yFun_contDiff_iteratedDeriv m).1.contDiffAt (Ioi_mem_nhds ht_pos))
      ((rFun_contDiff_iteratedDeriv m).1.contDiffAt (Ioi_mem_nhds ht_pos))
  rw [hadd, (yFun_contDiff_iteratedDeriv m).2 ht_pos, (rFun_contDiff_iteratedDeriv m).2 ht_pos,
    hqr, hqy]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  -- Bound rFun term
  have hr_pos := rFun_pos ht_pos
  have hr_lt := rFun_lt_inv ht_pos
  have hr_le2 : rFun t ≤ 2 := by
    have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    linarith
  have hqr_b : |qr.eval (rFun t)| ≤ max Mr 0 := by
    have := hMr (rFun t) ⟨le_of_lt hr_pos, hr_le2⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)
  have hr_pow : |rFun t ^ (m + 1)| ≤ t ^ (-(m + 1 : ℝ)) := by
    rw [abs_of_pos (pow_pos hr_pos _)]
    calc rFun t ^ (m + 1) ≤ (t⁻¹) ^ (m + 1) := pow_le_pow_left₀ (le_of_lt hr_pos) (le_of_lt hr_lt) _
      _ = t ^ (-(m + 1 : ℝ)) := by
        rw [inv_pow, Real.rpow_neg (le_of_lt ht_pos), ← Real.rpow_natCast]; push_cast; rfl
  have hr_term : |rFun t ^ (m + 1) * qr.eval (rFun t)| ≤ max Mr 0 * t ^ (-(m + 1 : ℝ)) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hqr_b hr_pow (abs_nonneg _) (le_max_right _ _)
  -- Bound yFun term
  have hy_pos := yFun_pos ht_pos
  have hy_ub := yFun_le_two_exp_neg ht
  have hy_le2 : yFun t ≤ 2 := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hqy_b : |qy.eval (yFun t)| ≤ max My 0 := by
    have := hMy (yFun t) ⟨le_of_lt hy_pos, hy_le2⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)
  have hexp_b : Real.exp (-t) ≤ ((m + 1).factorial : ℝ) * t ^ (-(m + 1 : ℝ)) := by
    have hpow_le : t ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp t (le_of_lt ht_pos) (m + 1)
    have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Real.exp_neg, Real.rpow_neg (le_of_lt ht_pos), hcast, Real.rpow_natCast]
    have hfact_pos : (0 : ℝ) < (m + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have ht_pow_pos : 0 < t ^ (m + 1) := pow_pos ht_pos _
    rw [div_le_iff₀ hfact_pos] at hpow_le
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos t), mul_assoc, mul_comm (t ^ (m + 1))⁻¹, ← mul_assoc]
    rw [← div_eq_mul_inv, le_div_iff₀ ht_pow_pos, one_mul]
    linarith
  have hy_term : |yFun t * qy.eval (yFun t)| ≤
      (max My 0 * (2 * ((m + 1).factorial : ℝ))) * t ^ (-(m + 1 : ℝ)) := by
    rw [abs_mul, abs_of_pos hy_pos]
    calc yFun t * |qy.eval (yFun t)|
        ≤ (2 * (((m + 1).factorial : ℝ) * t ^ (-(m + 1 : ℝ)))) * max My 0 := by
          exact mul_le_mul (by linarith) hqy_b (abs_nonneg _) (by positivity)
      _ = (max My 0 * (2 * ((m + 1).factorial : ℝ))) * t ^ (-(m + 1 : ℝ)) := by ring
  have htri : |yFun t * qy.eval (yFun t) + rFun t ^ (m + 1) * qr.eval (rFun t)| ≤
      |yFun t * qy.eval (yFun t)| + |rFun t ^ (m + 1) * qr.eval (rFun t)| := abs_add_le _ _
  have hpos_pow : 0 < t ^ (-(m + 1 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  dsimp [C]; nlinarith

-- ============================================================================
-- 3. Parametric integral differentiation lemmas, H ∈ C^∞(Ioi 0), and H asymptotics
-- ============================================================================

lemma integrableOn_inv_sqrt_one_sub :
    IntegrableOn (fun s : ℝ => (Real.sqrt (1 - s))⁻¹) (Ioo 0 1) volume := by
  have h1 : IntervalIntegrable (fun s => (1 - s) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have hbase := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := 1)
    exact (by simpa [sub_zero, sub_self] using hbase.comp_sub_left 1 :
      IntervalIntegrable (fun s => (1 - s) ^ (-(1 / 2 : ℝ))) volume 1 0).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
  refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioo
  dsimp only
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hs.2])]

lemma integrableOn_inv_sqrt_mul_inv_sqrt :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹ * (Real.sqrt (1 - s))⁻¹) (Ioo 0 1) volume := by
  have hunion : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
    (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
  rw [hunion]
  have hmeas : Measurable (fun s : ℝ => (Real.sqrt s)⁻¹ * (Real.sqrt (1 - s))⁻¹) :=
    (Real.continuous_sqrt.measurable.inv).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)).inv)
  refine IntegrableOn.union ?_ ?_
  · have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := 1 / 2))
    refine (hi.mul_const (Real.sqrt (1 / 2))⁻¹).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow s, Real.rpow_neg (le_of_lt hs.1)]
    have h2 : (Real.sqrt (1 - s))⁻¹ ≤ (Real.sqrt (1 / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by linarith [hs.2]))
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.rpow_nonneg (le_of_lt hs.1) _))
  · have h1 := integrableOn_inv_sqrt_one_sub.mono_set (show Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 from
      fun _ hs => ⟨by linarith [hs.1], hs.2⟩)
    rw [← integrableOn_Ico_iff_integrableOn_Ioo] at h1
    refine (h1.const_mul (Real.sqrt (1 / 2))⁻¹).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : (Real.sqrt s)⁻¹ ≤ (Real.sqrt (1 / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hs.1)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

lemma integrableOn_sigma_Ioo {a : ℝ} (ha : 0 < a) :
    IntegrableOn sigma (Ioo 0 a) volume := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt ha)).mp
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := a))
  have hdom : IntegrableOn (fun t : ℝ => 1 + 2 / Real.sqrt 2 * t ^ (-(1 / 2 : ℝ))) (Ioo 0 a) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).add (hi.const_mul _)
  refine hdom.mono' ((sigma_contDiffOn 0).continuousOn.mono (fun _ ht => ht.1) |>.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hpos : 0 < sigma t := add_pos (sigmaMinus_pos ht.1) (sigmaPlus_pos ht.1)
  rw [Real.norm_of_nonneg (le_of_lt hpos)]
  have h1 := sigmaMinus_bound ht.1
  have h2 := sigmaPlus_bound ht.1
  have h3 : 1 / Real.sqrt (2 * t) + 1 / Real.sqrt (2 * t) = 2 / Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow t, Real.rpow_neg (le_of_lt ht.1),
      div_mul_eq_div_div, div_eq_mul_inv]; ring
  unfold sigma; linarith

-- Part 1 of split: A_a(u) = ∫ t in Ioo 0 a, sigma t * (u - t)^(-1/2)
def APart (a u : ℝ) : ℝ := ∫ t in Ioo 0 a, sigma t * (u - t) ^ (-(1 / 2 : ℝ))

lemma APart_contDiff_iteratedDeriv {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ContDiffOn ℝ m (APart a) (Ioi a) ∧
    ∀ {u : ℝ}, a < u →
      iteratedDeriv m (APart a) u =
        descPoch (-(1 / 2 : ℝ)) m * ∫ t in Ioo 0 a, sigma t * (u - t) ^ (-(1 / 2 : ℝ) - m) := by
  -- Prove stronger claim for general exponent α : ℝ!
  have hgen : ∀ (m : ℕ) (α : ℝ),
      ContDiffOn ℝ m (fun u => ∫ t in Ioo 0 a, sigma t * (u - t) ^ α) (Ioi a) ∧
      ∀ {u : ℝ}, a < u →
        iteratedDeriv m (fun v => ∫ t in Ioo 0 a, sigma t * (v - t) ^ α) u =
          descPoch α m * ∫ t in Ioo 0 a, sigma t * (u - t) ^ (α - m) := by
    intro m
    induction m with
    | zero =>
      intro α
      refine ⟨?_, fun _ => by simp [descPoch]⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      intro u0 hu0
      have hu0_gt : a < u0 := Set.mem_Ioi.mp hu0
      let lo : ℝ := (a + u0) / 2
      let hi : ℝ := u0 + 1
      have hnhds : Ioo lo hi ∈ 𝓝 u0 := Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
      let M : ℝ := max ((lo - a) ^ α) (hi ^ α)
      have hcont : ContinuousAt (fun u => ∫ t in Ioo 0 a, sigma t * (u - t) ^ α) u0 := by
        refine continuousAt_of_dominated (bound := fun t => sigma t * M) ?_ ?_
          ((integrableOn_sigma_Ioo ha).mul_const M) ?_
        · filter_upwards [Ioi_mem_nhds hu0_gt] with u hu
          have hsc : ContinuousOn (fun t => sigma t * (u - t) ^ α) (Ioo 0 a) :=
            ((sigma_contDiffOn 0).continuousOn.mono (fun _ ht => ht.1)).mul
              ((continuousOn_const.sub continuousOn_id).rpow_const
                (fun t ht => Or.inl (ne_of_gt (by dsimp; linarith [Set.mem_Ioi.mp hu, ht.2]))))
          exact hsc.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [hnhds] with u hu
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hut_pos : 0 < u - t := by dsimp [lo] at hu; linarith [hu.1, ht.2]
          have hsig_pos : 0 < sigma t := add_pos (sigmaMinus_pos ht.1) (sigmaPlus_pos ht.1)
          rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hsig_pos) (le_of_lt (Real.rpow_pos_of_pos hut_pos _)))]
          have hub : (u - t) ^ α ≤ M := by
            rcases le_or_gt 0 α with hα | hα
            · exact le_trans (Real.rpow_le_rpow (le_of_lt hut_pos) (by linarith [hu.2, ht.1]) hα) (le_max_right _ _)
            · exact le_trans (Real.rpow_le_rpow_of_nonpos (by dsimp [lo]; linarith) (by linarith [hu.1, ht.2]) (le_of_lt hα))
                (le_max_left _ _)
          exact mul_le_mul_of_nonneg_left hub (le_of_lt hsig_pos)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hut_pos : 0 < u0 - t := by linarith [ht.2]
          exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inl (ne_of_gt hut_pos)))
      exact hcont.continuousWithinAt
    | succ m ih =>
      intro α
      -- First prove HasDerivAt at every u > a!
      have hderiv_all : ∀ {u0 : ℝ}, a < u0 →
          HasDerivAt (fun u => ∫ t in Ioo 0 a, sigma t * (u - t) ^ α)
            (α * ∫ t in Ioo 0 a, sigma t * (u0 - t) ^ (α - 1)) u0 := by
        intro u0 hu0
        let lo : ℝ := (a + u0) / 2
        let hi : ℝ := u0 + 1
        have hnhds : Ioo lo hi ∈ 𝓝 u0 := Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
        let M : ℝ := |α| * max ((lo - a) ^ (α - 1)) (hi ^ (α - 1))
        have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume.restrict (Ioo 0 a))
          (F := fun u t => sigma t * (u - t) ^ α)
          (F' := fun u t => sigma t * (α * (u - t) ^ (α - 1)))
          (x₀ := u0) (s := Ioo lo hi) (bound := fun t => sigma t * M)
          hnhds
          (by
            filter_upwards [Ioi_mem_nhds hu0] with u hu
            exact (((sigma_contDiffOn 0).continuousOn.mono (fun _ ht => ht.1)).mul
              ((continuousOn_const.sub continuousOn_id).rpow_const
                (fun t ht => Or.inl (ne_of_gt (by dsimp; linarith [Set.mem_Ioi.mp hu, ht.2]))))).aestronglyMeasurable measurableSet_Ioo)
          (by
            let M0 : ℝ := max ((lo - a) ^ α) (hi ^ α)
            refine ((integrableOn_sigma_Ioo ha).mul_const M0).mono'
              ((((sigma_contDiffOn 0).continuousOn.mono (fun _ ht => ht.1)).mul
                ((continuousOn_const.sub continuousOn_id).rpow_const
                  (fun t ht => Or.inl (ne_of_gt (by dsimp; linarith [ht.2]))))).aestronglyMeasurable measurableSet_Ioo) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hut : 0 < u0 - t := by linarith [ht.2]
            have hsig : 0 < sigma t := add_pos (sigmaMinus_pos ht.1) (sigmaPlus_pos ht.1)
            rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hsig) (le_of_lt (Real.rpow_pos_of_pos hut _)))]
            have hub : (u0 - t) ^ α ≤ M0 := by
              rcases le_or_gt 0 α with hα | hα
              · exact le_trans (Real.rpow_le_rpow (le_of_lt hut) (by dsimp [hi]; linarith [ht.1]) hα) (le_max_right _ _)
              · exact le_trans (Real.rpow_le_rpow_of_nonpos (by dsimp [lo]; linarith) (by dsimp [lo]; linarith [ht.2]) (le_of_lt hα))
                  (le_max_left _ _)
            exact mul_le_mul_of_nonneg_left hub (le_of_lt hsig))
          ((((sigma_contDiffOn 0).continuousOn.mono (fun _ ht => ht.1)).mul
            (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
              (fun t ht => Or.inl (ne_of_gt (by dsimp; linarith [ht.2])))))).aestronglyMeasurable measurableSet_Ioo)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht u hu
            have hut : 0 < u - t := by dsimp [lo] at hu; linarith [hu.1, ht.2]
            have hsig : 0 < sigma t := add_pos (sigmaMinus_pos ht.1) (sigmaPlus_pos ht.1)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hsig,
              abs_of_pos (Real.rpow_pos_of_pos hut _)]
            have hub : (u - t) ^ (α - 1) ≤ max ((lo - a) ^ (α - 1)) (hi ^ (α - 1)) := by
              rcases le_or_gt 0 (α - 1) with hα | hα
              · exact le_trans (Real.rpow_le_rpow (le_of_lt hut) (by linarith [hu.2, ht.1]) hα) (le_max_right _ _)
              · exact le_trans (Real.rpow_le_rpow_of_nonpos (by dsimp [lo]; linarith) (by linarith [hu.1, ht.2]) (le_of_lt hα))
                  (le_max_left _ _)
            dsimp [M]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub (abs_nonneg α)) (le_of_lt hsig))
          ((integrableOn_sigma_Ioo ha).mul_const M)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht u hu
            have hut : 0 < u - t := by dsimp [lo] at hu; linarith [hu.1, ht.2]
            have h1 : HasDerivAt (fun v : ℝ => v - t) 1 u := (hasDerivAt_id u).sub_const t
            have h2 := h1.rpow_const (p := α) (Or.inl (ne_of_gt hut))
            rw [one_mul] at h2
            exact h2.const_mul (sigma t))
        refine hdiff.2.congr_deriv ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo (fun t _ => by ring)
      have hcd : ContDiffOn ℝ (m + 1 : ℕ) (fun u => ∫ t in Ioo 0 a, sigma t * (u - t) ^ α) (Ioi a) := by
        rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun _ hu => (hderiv_all (Set.mem_Ioi.mp hu)).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        have heq : Set.EqOn (deriv (fun u => ∫ t in Ioo 0 a, sigma t * (u - t) ^ α))
            (fun u => α * ∫ t in Ioo 0 a, sigma t * (u - t) ^ (α - 1)) (Ioi a) :=
          fun _ hu => (hderiv_all (Set.mem_Ioi.mp hu)).deriv
        exact (contDiffOn_const.mul (ih (α - 1)).1).congr heq
      refine ⟨hcd, fun {u} hu => ?_⟩
      rw [iteratedDeriv_succ']
      have hev : deriv (fun v => ∫ t in Ioo 0 a, sigma t * (v - t) ^ α) =ᶠ[𝓝 u]
          fun v => α * ∫ t in Ioo 0 a, sigma t * (v - t) ^ (α - 1) := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        exact (hderiv_all (Set.mem_Ioi.mp hv)).deriv
      rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, (ih (α - 1)).2 hu, descPoch_succ_left]
      have hexp : α - 1 - (m : ℝ) = α - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp]; ring
  exact hgen m (-(1 / 2 : ℝ))

-- Part 2 of split: parametric integral I(u) = ∫ s in Ioo 0 1, f (a + (u - a) * s) * (√(1 - s))⁻¹
-- for any smooth f on Ioi 0!
lemma paramIntegral_contDiff_iteratedDeriv {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiffOn ℝ m f (Ioi 0))
    {a : ℝ} (ha : 0 < a) :
    ∀ (m : ℕ),
      ContDiffOn ℝ m (fun u => ∫ s in Ioo (0 : ℝ) 1, f (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) (Ioi a) ∧
      ∀ {u : ℝ}, a < u →
        iteratedDeriv m (fun v => ∫ s in Ioo (0 : ℝ) 1, f (a + (v - a) * s) * (Real.sqrt (1 - s))⁻¹) u =
          ∫ s in Ioo (0 : ℝ) 1, s ^ m * iteratedDeriv m f (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹ := by
  -- Prove for general j : ℕ weight s^j * g(a + (u - a) * s) * (√(1 - s))⁻¹
  have hgen : ∀ (m : ℕ) (j : ℕ) (g : ℝ → ℝ), (∀ r : ℕ, ContDiffOn ℝ r g (Ioi 0)) →
      ContDiffOn ℝ m (fun u => ∫ s in Ioo (0 : ℝ) 1, s ^ j * g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) (Ioi a) ∧
      ∀ {u : ℝ}, a < u →
        iteratedDeriv m (fun v => ∫ s in Ioo (0 : ℝ) 1, s ^ j * g (a + (v - a) * s) * (Real.sqrt (1 - s))⁻¹) u =
          ∫ s in Ioo (0 : ℝ) 1, s ^ (j + m) * iteratedDeriv m g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹ := by
    intro m
    induction m with
    | zero =>
      intro j g hg
      refine ⟨?_, fun _ => by simp⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      intro u0 hu0
      have hu0_gt : a < u0 := Set.mem_Ioi.mp hu0
      let lo : ℝ := (a + u0) / 2
      let hi : ℝ := u0 + 1
      have hnhds : Ioo lo hi ∈ 𝓝 u0 := Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := hi)).exists_bound_of_continuousOn
        ((hg 0).continuousOn.mono (fun x hx => lt_of_lt_of_le ha hx.1))
      have hM_nn : 0 ≤ max M 0 := le_max_right _ _
      have hcont : ContinuousAt (fun u => ∫ s in Ioo (0 : ℝ) 1, s ^ j * g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) u0 := by
        refine continuousAt_of_dominated (bound := fun s => max M 0 * (Real.sqrt (1 - s))⁻¹) ?_ ?_
          (integrableOn_inv_sqrt_one_sub.const_mul _) ?_
        · filter_upwards [Ioi_mem_nhds hu0_gt] with u hu
          have hsc : ContinuousOn (fun s => s ^ j * g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) (Ioo 0 1) := by
            have hc1 : ContinuousOn (fun s : ℝ => a + (u - a) * s) (Ioo 0 1) :=
              continuousOn_const.add (continuousOn_const.mul continuousOn_id)
            have hc2 : ContinuousOn (fun s => g (a + (u - a) * s)) (Ioo 0 1) :=
              (hg 0).continuousOn.comp hc1 (fun s hs => Set.mem_Ioi.mpr (by
                show 0 < a + (u - a) * s; nlinarith [Set.mem_Ioi.mp hu, hs.1]))
            exact ((continuousOn_pow j).mul hc2).mul
              ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
                (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))))
          exact hsc.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [hnhds] with u hu
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hu_gt : a < u := by dsimp [lo] at hu; linarith [hu.1]
          have harg : a + (u - a) * s ∈ Icc a hi :=
            ⟨by nlinarith [hs.1], by dsimp [hi] at hu ⊢; nlinarith [hu.2, hs.1, hs.2]⟩
          have hgb : |g (a + (u - a) * s)| ≤ max M 0 := by
            have := hM _ harg; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
          have hsj : |s ^ j| ≤ 1 := by
            rw [abs_of_pos (pow_pos hs.1 _)]; exact pow_le_one₀ (le_of_lt hs.1) (le_of_lt hs.2)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)))]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [abs_nonneg (g (a + (u - a) * s)), abs_nonneg (s ^ j)]) (by positivity)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have harg_pos : 0 < a + (u0 - a) * s := by nlinarith [hs.1]
          have hg_cont : ContinuousAt g (a + (u0 - a) * s) :=
            (hg 0).continuousOn.continuousAt (Ioi_mem_nhds harg_pos)
          have hlin : ContinuousAt (fun u : ℝ => a + (u - a) * s) u0 :=
            continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
          exact (continuousAt_const.mul (ContinuousAt.comp (g := g) (f := fun u : ℝ => a + (u - a) * s) hg_cont hlin)).mul continuousAt_const
      exact hcont.continuousWithinAt
    | succ m ih =>
      intro j g hg
      have hdg_cd : ∀ r : ℕ, ContDiffOn ℝ r (deriv g) (Ioi 0) := by
        intro r
        have h := hg (r + 1)
        rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at h
        exact h.2.2
      have hderiv_all : ∀ {u0 : ℝ}, a < u0 →
          HasDerivAt (fun u => ∫ s in Ioo (0 : ℝ) 1, s ^ j * g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹)
            (∫ s in Ioo (0 : ℝ) 1, s ^ (j + 1) * deriv g (a + (u0 - a) * s) * (Real.sqrt (1 - s))⁻¹) u0 := by
        intro u0 hu0
        let lo : ℝ := (a + u0) / 2
        let hi : ℝ := u0 + 1
        have hnhds : Ioo lo hi ∈ 𝓝 u0 := Ioo_mem_nhds (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := hi)).exists_bound_of_continuousOn
          ((hdg_cd 0).continuousOn.mono (fun x hx => lt_of_lt_of_le ha hx.1))
        obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := a) (b := hi)).exists_bound_of_continuousOn
          ((hg 0).continuousOn.mono (fun x hx => lt_of_lt_of_le ha hx.1))
        have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume.restrict (Ioo (0 : ℝ) 1))
          (F := fun u s => s ^ j * g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹)
          (F' := fun u s => s ^ (j + 1) * deriv g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹)
          (x₀ := u0) (s := Ioo lo hi) (bound := fun s => max M 0 * (Real.sqrt (1 - s))⁻¹)
          hnhds
          (by
            filter_upwards [Ioi_mem_nhds hu0] with u hu
            have hc1 : ContinuousOn (fun s : ℝ => a + (u - a) * s) (Ioo 0 1) :=
              continuousOn_const.add (continuousOn_const.mul continuousOn_id)
            have hc2 : ContinuousOn (fun s => g (a + (u - a) * s)) (Ioo 0 1) :=
              (hg 0).continuousOn.comp hc1 (fun s hs => Set.mem_Ioi.mpr (by
                show 0 < a + (u - a) * s; nlinarith [Set.mem_Ioi.mp hu, hs.1]))
            exact (((continuousOn_pow j).mul hc2).mul
              ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
                (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))))).aestronglyMeasurable measurableSet_Ioo)
          (by
            refine (integrableOn_inv_sqrt_one_sub.const_mul (max M0 0)).mono' ?_ ?_
            · have hc1 : ContinuousOn (fun s : ℝ => a + (u0 - a) * s) (Ioo 0 1) :=
                continuousOn_const.add (continuousOn_const.mul continuousOn_id)
              have hc2 : ContinuousOn (fun s => g (a + (u0 - a) * s)) (Ioo 0 1) :=
                (hg 0).continuousOn.comp hc1 (fun s hs => Set.mem_Ioi.mpr (by
                  show 0 < a + (u0 - a) * s; nlinarith [hs.1]))
              exact (((continuousOn_pow j).mul hc2).mul
                ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
                  (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))))).aestronglyMeasurable measurableSet_Ioo
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              have harg : a + (u0 - a) * s ∈ Icc a hi := ⟨by nlinarith [hs.1], by dsimp [hi]; nlinarith [hs.1, hs.2]⟩
              have hgb : |g (a + (u0 - a) * s)| ≤ max M0 0 := by
                have := hM0 _ harg; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
              have hsj : |s ^ j| ≤ 1 := by
                rw [abs_of_pos (pow_pos hs.1 _)]; exact pow_le_one₀ (le_of_lt hs.1) (le_of_lt hs.2)
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)))]
              exact mul_le_mul_of_nonneg_right
                (by nlinarith [abs_nonneg (g (a + (u0 - a) * s)), abs_nonneg (s ^ j)]) (by positivity))
          (by
            have hc1 : ContinuousOn (fun s : ℝ => a + (u0 - a) * s) (Ioo 0 1) :=
              continuousOn_const.add (continuousOn_const.mul continuousOn_id)
            have hc2 : ContinuousOn (fun s => deriv g (a + (u0 - a) * s)) (Ioo 0 1) :=
              (hdg_cd 0).continuousOn.comp hc1 (fun s hs => Set.mem_Ioi.mpr (by
                show 0 < a + (u0 - a) * s; nlinarith [hs.1]))
            exact (((continuousOn_pow (j + 1)).mul hc2).mul
              ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
                (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))))).aestronglyMeasurable measurableSet_Ioo)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs u hu
            have hu_gt : a < u := by dsimp [lo] at hu; linarith [hu.1]
            have harg : a + (u - a) * s ∈ Icc a hi :=
              ⟨by nlinarith [hs.1], by dsimp [hi] at hu ⊢; nlinarith [hu.2, hs.1, hs.2]⟩
            have hgb : |deriv g (a + (u - a) * s)| ≤ max M 0 := by
              have := hM _ harg; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
            have hsj : |s ^ (j + 1)| ≤ 1 := by
              rw [abs_of_pos (pow_pos hs.1 _)]; exact pow_le_one₀ (le_of_lt hs.1) (le_of_lt hs.2)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)))]
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [abs_nonneg (deriv g (a + (u - a) * s)), abs_nonneg (s ^ (j + 1))]) (by positivity))
          (integrableOn_inv_sqrt_one_sub.const_mul _)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs u hu
            have hu_gt : a < u := by dsimp [lo] at hu; linarith [hu.1]
            have harg_pos : 0 < a + (u - a) * s := by nlinarith [hs.1]
            have hg1 : DifferentiableAt ℝ g (a + (u - a) * s) :=
              ((hg 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds harg_pos)
            have hlin : HasDerivAt (fun v : ℝ => a + (v - a) * s) s u := by
              have := ((hasDerivAt_id u).sub_const a).mul_const s
              simpa [one_mul] using this.const_add a
            have hcomp := (hg1.hasDerivAt.comp u hlin).const_mul (s ^ j) |>.mul_const (Real.sqrt (1 - s))⁻¹
            refine hcomp.congr_deriv ?_
            rw [pow_succ]; ring)
        exact hdiff.2
      have hcd : ContDiffOn ℝ (m + 1 : ℕ)
          (fun u => ∫ s in Ioo (0 : ℝ) 1, s ^ j * g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) (Ioi a) := by
        rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun _ hu => (hderiv_all (Set.mem_Ioi.mp hu)).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        have heq : Set.EqOn
            (deriv (fun u => ∫ s in Ioo (0 : ℝ) 1, s ^ j * g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹))
            (fun u => ∫ s in Ioo (0 : ℝ) 1, s ^ (j + 1) * deriv g (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) (Ioi a) :=
          fun _ hu => (hderiv_all (Set.mem_Ioi.mp hu)).deriv
        exact (ih (j + 1) (deriv g) hdg_cd).1.congr heq
      refine ⟨hcd, fun {u} hu => ?_⟩
      rw [iteratedDeriv_succ']
      have hev : deriv (fun v => ∫ s in Ioo (0 : ℝ) 1, s ^ j * g (a + (v - a) * s) * (Real.sqrt (1 - s))⁻¹) =ᶠ[𝓝 u]
          fun v => ∫ s in Ioo (0 : ℝ) 1, s ^ (j + 1) * deriv g (a + (v - a) * s) * (Real.sqrt (1 - s))⁻¹ := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        exact (hderiv_all (Set.mem_Ioi.mp hv)).deriv
      rw [hev.iteratedDeriv_eq m, (ih (j + 1) (deriv g) hdg_cd).2 hu]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
      have hpow : j + 1 + m = j + (m + 1) := by omega
      rw [hpow, ← iteratedDeriv_succ']
  intro m
  have h := hgen m 0 f hf
  simpa [pow_zero, one_mul, zero_add] using h

-- Exact split of H(u) at any a ∈ (0, u)
lemma H_split_at {a u : ℝ} (ha : 0 < a) (hau : a < u) :
    H u = (1 / (4 * Real.sqrt 2)) *
      (APart a u + Real.sqrt (u - a) * ∫ s in Ioo (0 : ℝ) 1, sigma (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) := by
  have hu : 0 < u := lt_trans ha hau
  rw [H_eq_sigma_integral hu]
  congr 1
  -- Split ∫_0^u = ∫_0^a + ∫_a^u
  have hint_all : IntervalIntegrable (fun t => sigma t * (Real.sqrt (u - t))⁻¹) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hu)]
    have hunion : Ioo 0 u = Ioo 0 (u / 2) ∪ Ico (u / 2) u := (Ioo_union_Ico_eq_Ioo (by linarith) (by linarith)).symm
    rw [hunion]
    have hmeas : AEStronglyMeasurable (fun t => sigma t * (Real.sqrt (u - t))⁻¹) (volume.restrict (Ioo 0 (u / 2))) :=
      (((sigma_contDiffOn 0).continuousOn.mono (fun _ ht => ht.1)).mul
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
          (fun t ht => ne_of_gt (Real.sqrt_pos.mpr (by dsimp; linarith [ht.2]))))).aestronglyMeasurable measurableSet_Ioo
    have hmeas2 : AEStronglyMeasurable (fun t => sigma t * (Real.sqrt (u - t))⁻¹) (volume.restrict (Ico (u / 2) u)) :=
      (((sigma_contDiffOn 0).continuousOn.mono (fun t ht => Set.mem_Ioi.mpr (by
        show 0 < t; linarith [ht.1]))).mul
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
          (fun t ht => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr ht.2))))).aestronglyMeasurable measurableSet_Ico
    refine IntegrableOn.union ?_ ?_
    · refine ((integrableOn_sigma_Ioo (by linarith : 0 < u / 2)).mul_const (Real.sqrt (u / 2))⁻¹).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hs : 0 < sigma t := add_pos (sigmaMinus_pos ht.1) (sigmaPlus_pos ht.1)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hs) (by positivity))]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith [ht.2]))) (le_of_lt hs)
    · have h1 : IntervalIntegrable (fun t => (u - t) ^ (-(1 / 2 : ℝ))) volume (u / 2) u := by
        have hbase := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num) (a := 0) (b := u - u / 2)
        exact (by simpa [sub_self] using hbase.comp_sub_left u :
          IntervalIntegrable (fun t => (u - t) ^ (-(1 / 2 : ℝ))) volume u (u / 2)).symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : u / 2 ≤ u),
        integrableOn_Ioc_iff_integrableOn_Ioo, ← integrableOn_Ico_iff_integrableOn_Ioo] at h1
      refine (h1.const_mul (1 + 2 / Real.sqrt u)).mono' hmeas2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hs : 0 < sigma t := add_pos (sigmaMinus_pos ht_pos) (sigmaPlus_pos ht_pos)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hs) (by positivity))]
      have hsig_ub : sigma t ≤ 1 + 2 / Real.sqrt u := by
        have h1' := sigmaMinus_bound ht_pos
        have h2' := sigmaPlus_bound ht_pos
        have h3' : 2 / Real.sqrt (2 * t) ≤ 2 / Real.sqrt u :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt (by linarith [ht.1]))
        have hsum : 1 / Real.sqrt (2 * t) + 1 / Real.sqrt (2 * t) = 2 / Real.sqrt (2 * t) := by ring
        unfold sigma; linarith
      have hrp : (Real.sqrt (u - t))⁻¹ = (u - t) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith [ht.2])]
      rw [hrp]
      exact mul_le_mul_of_nonneg_right hsig_ub (Real.rpow_nonneg (by linarith [ht.2]) _)
  have ha_mem : a ∈ Set.uIcc (0 : ℝ) u := by
    rw [Set.uIcc_of_le (le_of_lt hu)]; exact ⟨le_of_lt ha, le_of_lt hau⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ha_mem))
    (hint_all.mono_set (Set.uIcc_subset_uIcc ha_mem right_mem_uIcc))]
  congr 1
  · rw [intervalIntegral.integral_of_le (le_of_lt ha), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    unfold APart
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith [ht.2])]
  · have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t => sigma t * (Real.sqrt (u - t))⁻¹) (a := (0 : ℝ)) (b := 1)
      (c := u - a) (d := a) (ne_of_gt (sub_pos.mpr hau))
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
    have hcomp2 : ∫ t in a..u, sigma t * (Real.sqrt (u - t))⁻¹ =
        (u - a) * ∫ s in (0 : ℝ)..1, sigma ((u - a) * s + a) * (Real.sqrt (u - ((u - a) * s + a)))⁻¹ := by
      rw [hcomp, mul_inv_cancel_left₀ (ne_of_gt (sub_pos.mpr hau))]
    rw [hcomp2, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have heq : ∫ s in Ioo (0 : ℝ) 1, sigma ((u - a) * s + a) * (Real.sqrt (u - ((u - a) * s + a)))⁻¹ =
        (Real.sqrt (u - a))⁻¹ * ∫ s in Ioo (0 : ℝ) 1, sigma (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
      have h1 : (u - a) * s + a = a + (u - a) * s := by ring
      have h2 : u - (a + (u - a) * s) = (u - a) * (1 - s) := by ring
      rw [h1, h2, Real.sqrt_mul (le_of_lt (sub_pos.mpr hau)), mul_inv]; ring
    rw [heq, ← mul_assoc]
    have hrt : (u - a) * (Real.sqrt (u - a))⁻¹ = Real.sqrt (u - a) := by
      have hpos := sub_pos.mpr hau
      rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), Real.mul_self_sqrt (le_of_lt hpos)]
    rw [hrt]

theorem H_contDiffOn (m : ℕ) : ContDiffOn ℝ m H (Ioi 0) := by
  intro u0 hu0
  have hu0_pos : 0 < u0 := Set.mem_Ioi.mp hu0
  let a : ℝ := u0 / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hau0 : a < u0 := by dsimp [a]; linarith
  have hA := (APart_contDiff_iteratedDeriv ha_pos m).1
  have hI := (paramIntegral_contDiff_iteratedDeriv sigma_contDiffOn ha_pos m).1
  have hrt : ContDiffOn ℝ m (fun u => Real.sqrt (u - a)) (Ioi a) := by
    have heq : Set.EqOn (fun u => Real.sqrt (u - a)) (fun u => (u - a) ^ (1 / 2 : ℝ)) (Ioi a) :=
      fun u _ => Real.sqrt_eq_rpow (u - a)
    exact (contDiffOn_rpow_sub a (1 / 2) m).congr heq
  have hcomb : ContDiffOn ℝ m
      (fun u => (1 / (4 * Real.sqrt 2)) * (APart a u + Real.sqrt (u - a) *
        ∫ s in Ioo (0 : ℝ) 1, sigma (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹)) (Ioi a) :=
    contDiffOn_const.mul (hA.add (hrt.mul hI))
  have hev : H =ᶠ[𝓝 u0] fun u => (1 / (4 * Real.sqrt 2)) * (APart a u + Real.sqrt (u - a) *
      ∫ s in Ioo (0 : ℝ) 1, sigma (a + (u - a) * s) * (Real.sqrt (1 - s))⁻¹) := by
    filter_upwards [Ioi_mem_nhds hau0] with u hu
    exact H_split_at ha_pos (Set.mem_Ioi.mp hu)
  exact ((hcomb.contDiffAt (Ioi_mem_nhds hau0)).congr_of_eventuallyEq hev).contDiffWithinAt

-- ============================================================================
-- 4. Asymptotic power functions AsympPower, algebraic closure, and H ∈ AsympPower
-- ============================================================================

def AsympPower (M : ℕ) (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∃ R ≥ (2 : ℝ),
    ContDiffOn ℝ M f (Ioi (R / 2)) ∧
    ∀ k ≤ M, ∃ C ≥ (0 : ℝ), ∀ u ≥ R,
      |iteratedDeriv k f u - c * descPoch α k * u ^ (α - k)| ≤ C * u ^ (α - k - 1 / 2)

lemma asympPower_of_mono {M₁ M₂ : ℕ} {α : ℝ} {f : ℝ → ℝ} (hM : M₁ ≤ M₂)
    (hf : AsympPower M₂ α f) : AsympPower M₁ α f := by
  rcases hf with ⟨c, hc, R, hR, hcd, hbd⟩
  exact ⟨c, hc, R, hR, hcd.of_le (Nat.cast_le.mpr hM), fun k hk => hbd k (le_trans hk hM)⟩

-- Split H at a = 1 to prove AsympPower M (1 / 2) H for all M!
def EPart (u : ℝ) : ℝ :=
  Real.sqrt (u - 1) * ∫ s in Ioo (0 : ℝ) 1, tauFun (1 + (u - 1) * s) * (Real.sqrt (1 - s))⁻¹

lemma H_eq_split_one {u : ℝ} (hu : 1 < u) :
    H u = (1 / (4 * Real.sqrt 2)) * (APart 1 u + 2 * (u - 1) ^ (1 / 2 : ℝ) + EPart u) := by
  rw [H_split_at zero_lt_one hu]
  congr 1
  have h1 : ∫ s in Ioo (0 : ℝ) 1, sigma (1 + (u - 1) * s) * (Real.sqrt (1 - s))⁻¹ =
      (∫ s in Ioo (0 : ℝ) 1, (Real.sqrt (1 - s))⁻¹) +
      (∫ s in Ioo (0 : ℝ) 1, tauFun (1 + (u - 1) * s) * (Real.sqrt (1 - s))⁻¹) := by
    have htau_int : IntegrableOn (fun s => tauFun (1 + (u - 1) * s) * (Real.sqrt (1 - s))⁻¹) (Ioo 0 1) volume := by
      obtain ⟨C, hC, hbd⟩ := tauFun_deriv_bound 0
      refine (integrableOn_inv_sqrt_one_sub.const_mul C).mono' ?_ ?_
      · have hc1 : ContinuousOn (fun s : ℝ => 1 + (u - 1) * s) (Ioo 0 1) :=
          continuousOn_const.add (continuousOn_const.mul continuousOn_id)
        have hc2 : ContinuousOn (fun s => tauFun (1 + (u - 1) * s)) (Ioo 0 1) :=
          (tauFun_contDiffOn 0).continuousOn.comp hc1 (fun s hs => Set.mem_Ioi.mpr (by
            show 0 < 1 + (u - 1) * s; nlinarith [hs.1]))
        exact (hc2.mul ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
          (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have harg : 1 ≤ 1 + (u - 1) * s := by nlinarith [hs.1]
        have hb := hbd (1 + (u - 1) * s) harg
        simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add] at hb
        have hle1 : (1 + (u - 1) * s) ^ (-(1 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by linarith), Real.rpow_one]
          exact inv_le_one_of_one_le₀ harg
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)))]
        exact mul_le_mul_of_nonneg_right (le_trans hb (by nlinarith)) (by positivity)
    rw [← integral_add integrableOn_inv_sqrt_one_sub htau_int]
    refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
    rw [sigma_eq_one_add_tau]; ring
  have hint_const : ∫ s in Ioo (0 : ℝ) 1, (Real.sqrt (1 - s))⁻¹ = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left (f := fun x => (Real.sqrt x)⁻¹) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_inv_sqrt_Icc le_rfl zero_le_one]
    simp
  rw [h1, hint_const, Real.sqrt_eq_rpow]
  unfold EPart
  rw [Real.sqrt_eq_rpow]; ring

lemma EPart_deriv_bound (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u ≥ (2 : ℝ), |iteratedDeriv m EPart u| ≤ C * u ^ (-(m : ℝ)) := by
  let I : ℝ → ℝ := fun u => ∫ s in Ioo (0 : ℝ) 1, tauFun (1 + (u - 1) * s) * (Real.sqrt (1 - s))⁻¹
  have hI_cd : ∀ r : ℕ, ContDiffOn ℝ r I (Ioi 1) :=
    fun r => (paramIntegral_contDiff_iteratedDeriv tauFun_contDiffOn zero_lt_one r).1
  have hI_der : ∀ (r : ℕ) {u : ℝ}, 1 < u →
      iteratedDeriv r I u = ∫ s in Ioo (0 : ℝ) 1, s ^ r * iteratedDeriv r tauFun (1 + (u - 1) * s) * (Real.sqrt (1 - s))⁻¹ :=
    fun r {_} hu => (paramIntegral_contDiff_iteratedDeriv tauFun_contDiffOn zero_lt_one r).2 hu
  -- Bound |iteratedDeriv j I u| ≤ D_j * (u - 1)^(-j - 1/2) for u ≥ 2!
  have hI_bound : ∀ j : ℕ, ∃ D ≥ (0 : ℝ), ∀ u ≥ (2 : ℝ),
      |iteratedDeriv j I u| ≤ D * (u - 1) ^ (-(j : ℝ) - 1 / 2) := by
    intro j
    obtain ⟨Cj, hCj, hbd_j⟩ := tauFun_deriv_bound j
    let J0 : ℝ := ∫ s in Ioo (0 : ℝ) 1, (Real.sqrt s)⁻¹ * (Real.sqrt (1 - s))⁻¹
    have hJ0_nn : 0 ≤ J0 := integral_nonneg (fun s => by positivity)
    refine ⟨Cj * J0, mul_nonneg (le_of_lt hCj) hJ0_nn, fun u hu => ?_⟩
    have hu1 : 1 < u := by linarith
    have hv_pos : 0 < u - 1 := by linarith
    rw [hI_der j hu1]
    have hle_int : |∫ s in Ioo (0 : ℝ) 1, s ^ j * iteratedDeriv j tauFun (1 + (u - 1) * s) * (Real.sqrt (1 - s))⁻¹| ≤
        ∫ s in Ioo (0 : ℝ) 1, (Cj * (u - 1) ^ (-(j : ℝ) - 1 / 2)) * ((Real.sqrt s)⁻¹ * (Real.sqrt (1 - s))⁻¹) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (integrableOn_inv_sqrt_mul_inv_sqrt.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have harg_ge1 : 1 ≤ 1 + (u - 1) * s := by nlinarith [hs.1]
      have harg_pos : 0 < 1 + (u - 1) * s := by linarith
      have hb := hbd_j (1 + (u - 1) * s) harg_ge1
      -- Bound s^j / (1 + (u-1) s)^(j + 1) ≤ (u - 1)^(-j - 1/2) * s^(-1/2)
      have hpow_le : s ^ j * (1 + (u - 1) * s) ^ (-(j + 1 : ℝ)) ≤
          (u - 1) ^ (-(j : ℝ) - 1 / 2) * (Real.sqrt s)⁻¹ := by
        have hfac : (1 + (u - 1) * s) ^ (-(j + 1 : ℝ)) =
            ((1 + (u - 1) * s) ^ j)⁻¹ * (1 + (u - 1) * s)⁻¹ := by
          rw [Real.rpow_neg (le_of_lt harg_pos), Real.rpow_add harg_pos, Real.rpow_natCast,
            Real.rpow_one, mul_inv]
        rw [hfac, ← mul_assoc]
        have h1 : s ^ j * ((1 + (u - 1) * s) ^ j)⁻¹ ≤ ((u - 1) ^ j)⁻¹ := by
          rw [← div_eq_mul_inv, ← div_pow]
          have hstep : s / (1 + (u - 1) * s) ≤ (u - 1)⁻¹ := by
            rw [div_le_iff₀ harg_pos]
            have : (u - 1)⁻¹ * (1 + (u - 1) * s) = (u - 1)⁻¹ + s := by
              rw [mul_add, mul_one, inv_mul_cancel_left₀ (ne_of_gt hv_pos)]
            rw [this]; linarith [inv_pos.mpr hv_pos]
          calc (s / (1 + (u - 1) * s)) ^ j ≤ ((u - 1)⁻¹) ^ j :=
                pow_le_pow_left₀ (div_nonneg (le_of_lt hs.1) (le_of_lt harg_pos)) hstep j
            _ = ((u - 1) ^ j)⁻¹ := inv_pow _ _
        have h2 : (1 + (u - 1) * s)⁻¹ ≤ (Real.sqrt (u - 1))⁻¹ * (Real.sqrt s)⁻¹ := by
          have hsq : Real.sqrt ((u - 1) * s) ≤ 1 + (u - 1) * s := by
            rw [← Real.sqrt_sq (le_of_lt harg_pos)]
            exact Real.sqrt_le_sqrt (by nlinarith [mul_pos hv_pos hs.1])
          rw [← mul_inv, ← Real.sqrt_mul (le_of_lt hv_pos)]
          exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hv_pos hs.1)) hsq
        have h3 : ((u - 1) ^ j)⁻¹ * (Real.sqrt (u - 1))⁻¹ = (u - 1) ^ (-(j : ℝ) - 1 / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (u - 1) j, ← Real.rpow_neg (le_of_lt hv_pos),
            ← Real.rpow_neg (le_of_lt hv_pos), ← Real.rpow_add hv_pos]; ring_nf
        calc s ^ j * ((1 + (u - 1) * s) ^ j)⁻¹ * (1 + (u - 1) * s)⁻¹
            ≤ ((u - 1) ^ j)⁻¹ * ((Real.sqrt (u - 1))⁻¹ * (Real.sqrt s)⁻¹) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (u - 1) ^ (-(j : ℝ) - 1 / 2) * (Real.sqrt s)⁻¹ := by rw [← mul_assoc, h3]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hs.1 _),
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)))]
      have hsj_nn : 0 ≤ s ^ j := pow_nonneg (le_of_lt hs.1) j
      calc s ^ j * |iteratedDeriv j tauFun (1 + (u - 1) * s)| * (Real.sqrt (1 - s))⁻¹
          ≤ s ^ j * (Cj * (1 + (u - 1) * s) ^ (-(j + 1 : ℝ))) * (Real.sqrt (1 - s))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hsj_nn) (by positivity)
        _ = Cj * (s ^ j * (1 + (u - 1) * s) ^ (-(j + 1 : ℝ))) * (Real.sqrt (1 - s))⁻¹ := by ring
        _ ≤ Cj * ((u - 1) ^ (-(j : ℝ) - 1 / 2) * (Real.sqrt s)⁻¹) * (Real.sqrt (1 - s))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCj)) (by positivity)
        _ = Cj * (u - 1) ^ (-(j : ℝ) - 1 / 2) * ((Real.sqrt s)⁻¹ * (Real.sqrt (1 - s))⁻¹) := by ring
    rw [integral_const_mul] at hle_int
    linarith [show Cj * (u - 1) ^ (-(j : ℝ) - 1 / 2) * J0 = Cj * J0 * (u - 1) ^ (-(j : ℝ) - 1 / 2) by ring]
  -- Choose uniform D_j for j ≤ m and apply Leibniz rule to EPart(u) = (u - 1)^(1/2) * I(u)!
  choose D hD_nn hD_bd using hI_bound
  let Csum : ℝ := ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * |descPoch (1 / 2 : ℝ) (m - j)| * D j
  refine ⟨Csum * 2 ^ m, by
    have hnn : 0 ≤ Csum := Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hD_nn j))
    positivity, fun u hu => ?_⟩
  have hu1 : 1 < u := by linarith
  have hv_pos : 0 < u - 1 := by linarith
  have hev : EPart =ᶠ[𝓝 u] fun v => (v - 1) ^ (1 / 2 : ℝ) * I v := by
    filter_upwards [Ioi_mem_nhds hu1] with v _
    simp [EPart, I, Real.sqrt_eq_rpow]
  rw [hev.iteratedDeriv_eq m]
  rw [iteratedDeriv_fun_mul
    ((contDiffOn_rpow_sub 1 (1 / 2) m).contDiffAt (Ioi_mem_nhds hu1))
    ((hI_cd m).contDiffAt (Ioi_mem_nhds hu1))]
  have hle_sum : |∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * iteratedDeriv j (fun v => (v - 1) ^ (1 / 2 : ℝ)) u * iteratedDeriv (m - j) I u| ≤
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * |iteratedDeriv j (fun v => (v - 1) ^ (1 / 2 : ℝ)) u| * |iteratedDeriv (m - j) I u| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * |iteratedDeriv j (fun v => (v - 1) ^ (1 / 2 : ℝ)) u| * |iteratedDeriv (m - j) I u| ≤
      ((m.choose (m - j) : ℝ) * |descPoch (1 / 2 : ℝ) j| * D (m - j)) * (u - 1) ^ (-(m : ℝ)) := by
    intro j hj
    have hjle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [iteratedDeriv_rpow_sub 1 (1 / 2) j hu1, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hv_pos _)]
    have hDj := hD_bd (m - j) u hu
    have hexp : (u - 1) ^ ((1 / 2 : ℝ) - j) * (u - 1) ^ (-((m - j : ℕ) : ℝ) - 1 / 2) = (u - 1) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_add hv_pos, Nat.cast_sub hjle]; congr 1; ring
    rw [← Nat.choose_symm hjle]
    calc (m.choose (m - j) : ℝ) * (|descPoch (1 / 2 : ℝ) j| * (u - 1) ^ ((1 / 2 : ℝ) - j)) * |iteratedDeriv (m - j) I u|
        ≤ (m.choose (m - j) : ℝ) * (|descPoch (1 / 2 : ℝ) j| * (u - 1) ^ ((1 / 2 : ℝ) - j)) *
            (D (m - j) * (u - 1) ^ (-((m - j : ℕ) : ℝ) - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hDj (by positivity)
      _ = (m.choose (m - j) : ℝ) * |descPoch (1 / 2 : ℝ) j| * D (m - j) *
            ((u - 1) ^ ((1 / 2 : ℝ) - j) * (u - 1) ^ (-((m - j : ℕ) : ℝ) - 1 / 2)) := by ring
      _ = (m.choose (m - j) : ℝ) * |descPoch (1 / 2 : ℝ) j| * D (m - j) * (u - 1) ^ (-(m : ℝ)) := by rw [hexp]
  have hsum_rev : ∑ j ∈ Finset.range (m + 1),
      ((m.choose (m - j) : ℝ) * |descPoch (1 / 2 : ℝ) j| * D (m - j)) = Csum := by
    dsimp [Csum]
    rw [← Finset.sum_range_reflect (fun j => (m.choose j : ℝ) * |descPoch (1 / 2 : ℝ) (m - j)| * D j) (m + 1)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 : m + 1 - 1 - j = m - j := by omega
    have h2 : m - (m - j) = j := by omega
    rw [h1, h2]
  have hu_ratio : (u - 1) ^ (-(m : ℝ)) ≤ 2 ^ m * u ^ (-(m : ℝ)) := by
    have hhalf : u / 2 ≤ u - 1 := by linarith
    have hle := Real.rpow_le_rpow_of_nonpos (by linarith) hhalf (by linarith [show (0 : ℝ) ≤ m by positivity] : -(m : ℝ) ≤ 0)
    have hdiv : (u / 2) ^ (-(m : ℝ)) = 2 ^ m * u ^ (-(m : ℝ)) := by
      rw [Real.div_rpow (by linarith) (by norm_num)]
      have h2m : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [h2m, div_inv_eq_mul, mul_comm]
    linarith
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hD_nn j))
  calc |∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * iteratedDeriv j (fun v => (v - 1) ^ (1 / 2 : ℝ)) u * iteratedDeriv (m - j) I u|
      ≤ ∑ j ∈ Finset.range (m + 1),
          ((m.choose (m - j) : ℝ) * |descPoch (1 / 2 : ℝ) j| * D (m - j)) * (u - 1) ^ (-(m : ℝ)) :=
        le_trans hle_sum (Finset.sum_le_sum hterm)
    _ = Csum * (u - 1) ^ (-(m : ℝ)) := by rw [← Finset.sum_mul, hsum_rev]
    _ ≤ Csum * (2 ^ m * u ^ (-(m : ℝ))) := mul_le_mul_of_nonneg_left hu_ratio hCsum_nn
    _ = Csum * 2 ^ m * u ^ (-(m : ℝ)) := by ring

theorem H_asympPower (M : ℕ) : AsympPower M (1 / 2 : ℝ) H := by
  refine ⟨1 / (2 * Real.sqrt 2), by positivity, 2, le_rfl,
    (H_contDiffOn M).mono (fun _ hu => lt_trans (by norm_num : (0 : ℝ) < 2 / 2) (Set.mem_Ioi.mp hu)),
    fun m _ => ?_⟩
  obtain ⟨CE, hCE, hE_bd⟩ := EPart_deriv_bound m
  let S0 : ℝ := ∫ t in Ioo (0 : ℝ) 1, sigma t
  have hS0_nn' : 0 ≤ S0 := setIntegral_nonneg measurableSet_Ioo (fun t ht =>
    le_of_lt (add_pos (sigmaMinus_pos ht.1) (sigmaPlus_pos ht.1)))
  let c0 : ℝ := 1 / (4 * Real.sqrt 2)
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  let CA : ℝ := |descPoch (-(1 / 2 : ℝ)) m| * S0 * (2 : ℝ) ^ ((1 / 2 : ℝ) + m)
  let CM : ℝ := 2 * |descPoch (1 / 2 : ℝ) m| * |((1 / 2 : ℝ) - m)| * (2 : ℝ) ^ ((1 / 2 : ℝ) + m)
  refine ⟨c0 * (CA + CM + CE), by dsimp [CA, CM]; positivity, fun u hu => ?_⟩
  have hu1 : 1 < u := by linarith
  have hu_pos : 0 < u := by linarith
  have hev : H =ᶠ[𝓝 u] fun v => c0 * (APart 1 v + 2 * (v - 1) ^ (1 / 2 : ℝ) + EPart v) := by
    filter_upwards [Ioi_mem_nhds hu1] with v hv
    exact H_eq_split_one (Set.mem_Ioi.mp hv)
  have hA_cd := (APart_contDiff_iteratedDeriv zero_lt_one m).1.contDiffAt (Ioi_mem_nhds hu1)
  have hM_cd : ContDiffAt ℝ m (fun v => 2 * (v - 1) ^ (1 / 2 : ℝ)) u :=
    (contDiffOn_const (c := (2 : ℝ)).mul (contDiffOn_rpow_sub 1 (1 / 2) m)).contDiffAt (Ioi_mem_nhds hu1)
  have hE_cd : ContDiffAt ℝ m EPart u := by
    have hE_on : ContDiffOn ℝ m EPart (Ioi 1) := by
      have hrt : ContDiffOn ℝ m (fun v => Real.sqrt (v - 1)) (Ioi 1) :=
        (contDiffOn_rpow_sub 1 (1 / 2) m).congr (fun v _ => Real.sqrt_eq_rpow (v - 1))
      exact hrt.mul (paramIntegral_contDiff_iteratedDeriv tauFun_contDiffOn zero_lt_one m).1
    exact hE_on.contDiffAt (Ioi_mem_nhds hu1)
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (hA_cd.add hM_cd) hE_cd,
    iteratedDeriv_fun_add hA_cd hM_cd,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_rpow_sub 1 (1 / 2) m hu1]
  -- Bound 1: |iteratedDeriv m (APart 1) u| ≤ CA * u^(-m)
  have hA_bd : |iteratedDeriv m (APart 1) u| ≤ CA * u ^ (-(m : ℝ)) := by
    rw [(APart_contDiff_iteratedDeriv zero_lt_one m).2 hu1, abs_mul]
    have hI_le : |∫ t in Ioo (0 : ℝ) 1, sigma t * (u - t) ^ (-(1 / 2 : ℝ) - m)| ≤
        S0 * (u / 2) ^ (-(1 / 2 : ℝ) - m) := by
      rw [← Real.norm_eq_abs]
      have hle := norm_integral_le_of_norm_le
        (f := fun t => sigma t * (u - t) ^ (-(1 / 2 : ℝ) - m))
        ((integrableOn_sigma_Ioo zero_lt_one).mul_const ((u / 2) ^ (-(1 / 2 : ℝ) - m))) ?_
      · rw [integral_mul_const] at hle; exact hle
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hs : 0 < sigma t := add_pos (sigmaMinus_pos ht.1) (sigmaPlus_pos ht.1)
        have hut : u / 2 ≤ u - t := by linarith [ht.2]
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hs) (le_of_lt (Real.rpow_pos_of_pos (by linarith) _)))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hut (by linarith [show (0 : ℝ) ≤ m by positivity]))
          (le_of_lt hs)
    have hpow : (u / 2) ^ (-(1 / 2 : ℝ) - m) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) + m) * u ^ (-(m : ℝ)) := by
      have hdiv : (u / 2) ^ (-(1 / 2 : ℝ) - m) = (2 : ℝ) ^ ((1 / 2 : ℝ) + m) * u ^ (-(1 / 2 : ℝ) - m) := by
        rw [Real.div_rpow (le_of_lt hu_pos) (by norm_num)]
        have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ) - m) = ((2 : ℝ) ^ ((1 / 2 : ℝ) + m))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
        rw [h2, div_inv_eq_mul, mul_comm]
      rw [hdiv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc |descPoch (-(1 / 2 : ℝ)) m| * |∫ t in Ioo (0 : ℝ) 1, sigma t * (u - t) ^ (-(1 / 2 : ℝ) - m)|
        ≤ |descPoch (-(1 / 2 : ℝ)) m| * (S0 * ((2 : ℝ) ^ ((1 / 2 : ℝ) + m) * u ^ (-(m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (le_trans hI_le (mul_le_mul_of_nonneg_left hpow hS0_nn')) (abs_nonneg _)
      _ = CA * u ^ (-(m : ℝ)) := by dsimp [CA]; ring
  -- Bound 2: |2 * descPoch (1/2) m * ((u - 1)^(1/2 - m) - u^(1/2 - m))| ≤ CM * u^(-m) by MVT!
  have hM_bd : |2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) -
      2 * (descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m))| ≤ CM * u ^ (-(m : ℝ)) := by
    have hfac : 2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) -
        2 * (descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m)) =
        2 * descPoch (1 / 2 : ℝ) m * ((u - 1) ^ ((1 / 2 : ℝ) - m) - u ^ ((1 / 2 : ℝ) - m)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    -- Apply MVT on [u - 1, u] to x ↦ x^(1/2 - m)!
    let α : ℝ := (1 / 2 : ℝ) - m
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => x ^ α) (f' := fun x : ℝ => α * x ^ (α - 1))
      (s := Icc (u - 1) u) (C := |α| * (u / 2) ^ (α - 1))
      (fun x hx => by
        have hx_pos : 0 < x := by linarith [hx.1]
        have hd := (hasDerivAt_id x).rpow_const (p := α) (Or.inl (ne_of_gt hx_pos))
        simpa [mul_one] using hd.hasDerivWithinAt)
      (fun x hx => by
        have hx_pos : 0 < x := by linarith [hx.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hx.1])
          (by dsimp [α]; linarith [show (0 : ℝ) ≤ m by positivity]))
      (convex_Icc (u - 1) u) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hsub1 : |(u - 1) - u| = 1 := by norm_num
    rw [hsub1, mul_one] at hmv
    have hpow : (u / 2) ^ (α - 1) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) + m) * u ^ (-(m : ℝ)) := by
      have hα1 : α - 1 = -(1 / 2 : ℝ) - m := by dsimp [α]; ring
      rw [hα1, Real.div_rpow (le_of_lt hu_pos) (by norm_num)]
      have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ) - m) = ((2 : ℝ) ^ ((1 / 2 : ℝ) + m))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
      rw [h2, div_inv_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
    calc 2 * |descPoch (1 / 2 : ℝ) m| * |(u - 1) ^ ((1 / 2 : ℝ) - m) - u ^ ((1 / 2 : ℝ) - m)|
        ≤ 2 * |descPoch (1 / 2 : ℝ) m| * (|α| * ((2 : ℝ) ^ ((1 / 2 : ℝ) + m) * u ^ (-(m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (le_trans hmv (mul_le_mul_of_nonneg_left hpow (abs_nonneg α))) (by positivity)
      _ = CM * u ^ (-(m : ℝ)) := by dsimp [CM, α]; ring
  have hmain_eq : c0 * (iteratedDeriv m (APart 1) u +
        2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) + iteratedDeriv m EPart u) -
        1 / (2 * Real.sqrt 2) * descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m) =
      c0 * (iteratedDeriv m (APart 1) u +
        (2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) -
         2 * (descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m))) +
        iteratedDeriv m EPart u) := by
    dsimp [c0]; ring
  rw [hmain_eq, abs_mul, abs_of_pos hc0_pos]
  have htri : |iteratedDeriv m (APart 1) u +
      (2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) -
       2 * (descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m))) +
      iteratedDeriv m EPart u| ≤
      |iteratedDeriv m (APart 1) u| +
      |2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) -
       2 * (descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m))| +
      |iteratedDeriv m EPart u| := by
    linarith [abs_add_le (iteratedDeriv m (APart 1) u +
      (2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) -
       2 * (descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m)))) (iteratedDeriv m EPart u),
      abs_add_le (iteratedDeriv m (APart 1) u)
      (2 * (descPoch (1 / 2 : ℝ) m * (u - 1) ^ ((1 / 2 : ℝ) - m)) -
       2 * (descPoch (1 / 2 : ℝ) m * u ^ ((1 / 2 : ℝ) - m)))]
  have hexp_eq : (1 / 2 : ℝ) - (m : ℝ) - 1 / 2 = -(m : ℝ) := by ring
  rw [hexp_eq]
  have hEb := hE_bd u hu
  nlinarith

-- ============================================================================
-- 5. Closure of AsympPower under derivative, product, reciprocal, and quotient
-- ============================================================================

lemma asympPower_deriv {M : ℕ} {α : ℝ} {f : ℝ → ℝ} (hα : α ≠ 0)
    (hf : AsympPower (M + 1) α f) : AsympPower M (α - 1) (deriv f) := by
  rcases hf with ⟨c, hc, R, hR, hcd, hbd⟩
  have hcd' : ContDiffOn ℝ M (deriv f) (Ioi (R / 2)) := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hcd
    exact hcd.2.2
  refine ⟨c * α, mul_ne_zero hc hα, R, hR, hcd', fun k hk => ?_⟩
  obtain ⟨C, hC, hC_bd⟩ := hbd (k + 1) (Nat.succ_le_succ hk)
  refine ⟨C, hC, fun u hu => ?_⟩
  rw [← iteratedDeriv_succ', mul_assoc c α, ← descPoch_succ_left]
  have he1 : α - 1 - (k : ℝ) = α - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [he1]
  exact hC_bd u hu

lemma asympPower_eventually_ne_zero {M : ℕ} {α : ℝ} {f : ℝ → ℝ}
    (hf : AsympPower M α f) :
    ∃ c ≠ (0 : ℝ), ∃ R ≥ (2 : ℝ),
      ContDiffOn ℝ M f (Ioi (R / 2)) ∧
      ∀ u ≥ R, (|c| / 2) * u ^ α ≤ |f u| ∧ f u ≠ 0 := by
  rcases hf with ⟨c, hc, R, hR, hcd, hbd⟩
  obtain ⟨C, hC, h0⟩ := hbd 0 (Nat.zero_le M)
  let R' : ℝ := max R (max ((2 * C / |c| + 1) ^ 2) 2)
  have hR'_ge_R : R ≤ R' := le_max_left _ _
  have hR'_ge_2 : 2 ≤ R' := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨c, hc, R', hR'_ge_2, hcd.mono (fun _ hu => lt_of_le_of_lt (by linarith) (Set.mem_Ioi.mp hu)), fun u hu => ?_⟩
  have hu_pos : 0 < u := by linarith
  have hb := h0 u (le_trans hR'_ge_R hu)
  simp only [iteratedDeriv_zero, descPoch_zero_right, mul_one, Nat.cast_zero, sub_zero] at hb
  have hrt : 2 * C / |c| + 1 ≤ Real.sqrt u := by
    have hsq : (2 * C / |c| + 1) ^ 2 ≤ u :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C / |c| + 1)]
    exact Real.sqrt_le_sqrt hsq
  have hC_small : C * u ^ (α - 1 / 2) ≤ (|c| / 2) * u ^ α := by
    have h1 : u ^ (α - 1 / 2) = u ^ α * (Real.sqrt u)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_neg (le_of_lt hu_pos), Real.sqrt_eq_rpow]
    rw [h1]
    have h2 : C * (Real.sqrt u)⁻¹ ≤ |c| / 2 := by
      have hpos_rt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← div_eq_mul_inv, div_le_iff₀ hpos_rt]
      have : 2 * C / |c| ≤ Real.sqrt u := by linarith
      rw [div_le_iff₀ hc_pos] at this
      linarith
    have hu_pow_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos _
    nlinarith
  have hrev : |c| * u ^ α - |f u| ≤ |f u - c * u ^ α| := by
    have h1 := abs_sub_abs_le_abs_sub (c * u ^ α) (f u)
    rw [abs_sub_comm, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at h1
    exact h1
  have hlb : (|c| / 2) * u ^ α ≤ |f u| := by linarith
  have hne : f u ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hlb
    have : 0 < (|c| / 2) * u ^ α := mul_pos (div_pos (abs_pos.mpr hc) (by norm_num)) (Real.rpow_pos_of_pos hu_pos _)
    linarith
  exact ⟨hlb, hne⟩

-- Elementary product error helper: if |x - a u^p| ≤ A u^(p - 1/2) and |y - b u^q| ≤ B u^(q - 1/2) (u ≥ 1),
-- then |x * y - (a * b) u^(p + q)| ≤ (|a| B + |b| A + A B) u^(p + q - 1/2)!
lemma abs_mul_asymp_err {u x y a b p q A B : ℝ} (hu : 1 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : |x - a * u ^ p| ≤ A * u ^ (p - 1 / 2))
    (hy : |y - b * u ^ q| ≤ B * u ^ (q - 1 / 2)) :
    |x * y - (a * b) * u ^ (p + q)| ≤ (|a| * B + |b| * A + A * B) * u ^ (p + q - 1 / 2) := by
  have hu_pos : 0 < u := by linarith
  have hid : x * y - (a * b) * u ^ (p + q) =
      (a * u ^ p) * (y - b * u ^ q) + (b * u ^ q) * (x - a * u ^ p) + (x - a * u ^ p) * (y - b * u ^ q) := by
    rw [Real.rpow_add hu_pos]; ring
  rw [hid]
  have htri : |(a * u ^ p) * (y - b * u ^ q) + (b * u ^ q) * (x - a * u ^ p) + (x - a * u ^ p) * (y - b * u ^ q)| ≤
      |a| * u ^ p * |y - b * u ^ q| + |b| * u ^ q * |x - a * u ^ p| + |x - a * u ^ p| * |y - b * u ^ q| := by
    have h1 := abs_add_le ((a * u ^ p) * (y - b * u ^ q) + (b * u ^ q) * (x - a * u ^ p)) ((x - a * u ^ p) * (y - b * u ^ q))
    have h2 := abs_add_le ((a * u ^ p) * (y - b * u ^ q)) ((b * u ^ q) * (x - a * u ^ p))
    simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at h1 h2
    linarith
  have hp1 : u ^ p * u ^ (q - 1 / 2) = u ^ (p + q - 1 / 2) := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  have hp2 : u ^ q * u ^ (p - 1 / 2) = u ^ (p + q - 1 / 2) := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  have hp3 : u ^ (p - 1 / 2) * u ^ (q - 1 / 2) ≤ u ^ (p + q - 1 / 2) := by
    rw [← Real.rpow_add hu_pos]
    exact Real.rpow_le_rpow_of_exponent_le hu (by ring_nf; linarith)
  have ht1 : |a| * u ^ p * |y - b * u ^ q| ≤ (|a| * B) * u ^ (p + q - 1 / 2) := by
    calc |a| * u ^ p * |y - b * u ^ q|
        ≤ |a| * u ^ p * (B * u ^ (q - 1 / 2)) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = (|a| * B) * (u ^ p * u ^ (q - 1 / 2)) := by ring
      _ = (|a| * B) * u ^ (p + q - 1 / 2) := by rw [hp1]
  have ht2 : |b| * u ^ q * |x - a * u ^ p| ≤ (|b| * A) * u ^ (p + q - 1 / 2) := by
    calc |b| * u ^ q * |x - a * u ^ p|
        ≤ |b| * u ^ q * (A * u ^ (p - 1 / 2)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (|b| * A) * (u ^ q * u ^ (p - 1 / 2)) := by ring
      _ = (|b| * A) * u ^ (p + q - 1 / 2) := by rw [hp2]
  have ht3 : |x - a * u ^ p| * |y - b * u ^ q| ≤ (A * B) * u ^ (p + q - 1 / 2) := by
    calc |x - a * u ^ p| * |y - b * u ^ q|
        ≤ (A * u ^ (p - 1 / 2)) * (B * u ^ (q - 1 / 2)) := mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = (A * B) * (u ^ (p - 1 / 2) * u ^ (q - 1 / 2)) := by ring
      _ ≤ (A * B) * u ^ (p + q - 1 / 2) := mul_le_mul_of_nonneg_left hp3 (mul_nonneg hA hB)
  linarith

lemma asympPower_mul {M : ℕ} {α β : ℝ} {f g : ℝ → ℝ}
    (hf : AsympPower M α f) (hg : AsympPower M β g) :
    AsympPower M (α + β) (fun u => f u * g u) := by
  rcases hf with ⟨cf, hcf, Rf, hRf, hcdf, hbdf⟩
  rcases hg with ⟨cg, hcg, Rg, hRg, hcdg, hbdg⟩
  let R : ℝ := max Rf Rg
  have hR2 : 2 ≤ R := le_trans hRf (le_max_left _ _)
  have hcdf' : ContDiffOn ℝ M f (Ioi (R / 2)) :=
    hcdf.mono (fun _ hu => lt_of_le_of_lt (by dsimp [R]; linarith [le_max_left Rf Rg]) (Set.mem_Ioi.mp hu))
  have hcdg' : ContDiffOn ℝ M g (Ioi (R / 2)) :=
    hcdg.mono (fun _ hu => lt_of_le_of_lt (by dsimp [R]; linarith [le_max_right Rf Rg]) (Set.mem_Ioi.mp hu))
  refine ⟨cf * cg, mul_ne_zero hcf hcg, R, hR2, hcdf'.mul hcdg', fun k hk => ?_⟩
  have hterm_bd : ∀ j ∈ Finset.range (k + 1),
      ∃ Cj ≥ (0 : ℝ), ∀ u ≥ R,
        |(k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) g u -
         (k.choose j : ℝ) * ((cf * descPoch α j) * (cg * descPoch β (k - j))) * u ^ (α + β - k)| ≤
        Cj * u ^ (α + β - k - 1 / 2) := by
    intro j hj
    have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨Af, hAf, hAf_bd⟩ := hbdf j (le_trans hjle hk)
    obtain ⟨Ag, hAg, hAg_bd⟩ := hbdg (k - j) (le_trans (Nat.sub_le k j) hk)
    let Cj : ℝ := (k.choose j : ℝ) * (|cf * descPoch α j| * Ag + |cg * descPoch β (k - j)| * Af + Af * Ag)
    refine ⟨Cj, by dsimp [Cj]; positivity, fun u hu => ?_⟩
    have hmul := abs_mul_asymp_err (by linarith : (1 : ℝ) ≤ u) hAf hAg
      (hAf_bd u (le_trans (le_max_left _ _) hu))
      (hAg_bd u (le_trans (le_max_right _ _) hu))
    have hexp1 : (α - (j : ℝ)) + (β - ((k - j : ℕ) : ℝ)) = α + β - (k : ℝ) := by
      rw [Nat.cast_sub hjle]; ring
    rw [hexp1] at hmul
    have hfac : (k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) g u -
        (k.choose j : ℝ) * ((cf * descPoch α j) * (cg * descPoch β (k - j))) * u ^ (α + β - k) =
        (k.choose j : ℝ) * (iteratedDeriv j f u * iteratedDeriv (k - j) g u -
          ((cf * descPoch α j) * (cg * descPoch β (k - j))) * u ^ (α + β - k)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (k.choose j : ℝ) * |iteratedDeriv j f u * iteratedDeriv (k - j) g u -
            (cf * descPoch α j) * (cg * descPoch β (k - j)) * u ^ (α + β - k)|
        ≤ (k.choose j : ℝ) * ((|cf * descPoch α j| * Ag + |cg * descPoch β (k - j)| * Af + Af * Ag) *
            u ^ (α + β - k - 1 / 2)) := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = Cj * u ^ (α + β - k - 1 / 2) := by dsimp [Cj]; ring
  choose Cfun hCfun_nn hCfun_bd using hterm_bd
  let Ctot : ℝ := ∑ j ∈ Finset.range (k + 1), if hj : j ∈ Finset.range (k + 1) then Cfun j hj else 0
  refine ⟨Ctot, Finset.sum_nonneg (fun j hj => by rw [dif_pos hj]; exact hCfun_nn j hj), fun u hu => ?_⟩
  have hu_gt : R / 2 < u := by linarith
  rw [iteratedDeriv_fun_mul
    ((hcdf'.of_le (Nat.cast_le.mpr hk)).contDiffAt (Ioi_mem_nhds hu_gt))
    ((hcdg'.of_le (Nat.cast_le.mpr hk)).contDiffAt (Ioi_mem_nhds hu_gt))]
  have hcv : cf * cg * descPoch (α + β) k * u ^ (α + β - k) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((cf * descPoch α j) * (cg * descPoch β (k - j))) * u ^ (α + β - k) := by
    rw [← descPoch_chu_vandermonde α β k, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hcv, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ j ∈ Finset.range (k + 1),
        |(k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) g u -
         (k.choose j : ℝ) * ((cf * descPoch α j) * (cg * descPoch β (k - j))) * u ^ (α + β - k)|
      ≤ ∑ j ∈ Finset.range (k + 1), (if hj : j ∈ Finset.range (k + 1) then Cfun j hj else 0) * u ^ (α + β - k - 1 / 2) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [dif_pos hj]
        exact hCfun_bd j hj u hu
    _ = Ctot * u ^ (α + β - k - 1 / 2) := by rw [← Finset.sum_mul]

lemma asympPower_inv {M : ℕ} {α : ℝ} {f : ℝ → ℝ}
    (hf : AsympPower M α f) : AsympPower M (-α) (fun u => (f u)⁻¹) := by
  obtain ⟨c0, hc0, R0, hR0, hcd0, hne0⟩ := asympPower_eventually_ne_zero hf
  rcases hf with ⟨c, hc, R1, hR1, hcd1, hbd1⟩
  -- Note: c and c0 must be equal, or even simpler we just extract R2 from hbd1 directly!
  let R : ℝ := max (2 * R0) R1
  have hR2 : 2 ≤ R := le_trans hR1 (le_max_right _ _)
  have hR_half_ge : R0 ≤ R / 2 := by dsimp [R]; linarith [le_max_left (2 * R0) R1]
  have hcd_f : ContDiffOn ℝ M f (Ioi (R / 2)) :=
    hcd1.mono (fun _ hu => lt_of_le_of_lt (by dsimp [R]; linarith [le_max_right (2 * R0) R1]) (Set.mem_Ioi.mp hu))
  have hne_half : ∀ u ∈ Ioi (R / 2), f u ≠ 0 :=
    fun u hu => (hne0 u (le_of_lt (lt_of_le_of_lt hR_half_ge (Set.mem_Ioi.mp hu)))).2
  have hcd_inv : ContDiffOn ℝ M (fun u => (f u)⁻¹) (Ioi (R / 2)) :=
    hcd_f.inv hne_half
  -- Also note |c0| = |c| — wait, avoid needing c0 = c by deriving lower bound directly for c!
  obtain ⟨C0, hC0, h0_bd⟩ := hbd1 0 (Nat.zero_le M)
  let R' : ℝ := max R ((2 * C0 / |c| + 1) ^ 2)
  have hR'2 : 2 ≤ R' := le_trans hR2 (le_max_left _ _)
  have hcd_f' : ContDiffOn ℝ M f (Ioi (R' / 2)) :=
    hcd_f.mono (fun _ hu => lt_of_le_of_lt (by dsimp [R']; linarith [le_max_left R ((2 * C0 / |c| + 1) ^ 2)]) (Set.mem_Ioi.mp hu))
  have hcd_inv' : ContDiffOn ℝ M (fun u => (f u)⁻¹) (Ioi (R' / 2)) :=
    hcd_inv.mono (fun _ hu => lt_of_le_of_lt (by dsimp [R']; linarith [le_max_left R ((2 * C0 / |c| + 1) ^ 2)]) (Set.mem_Ioi.mp hu))
  have hne_R' : ∀ u ≥ R', (|c| / 2) * u ^ α ≤ |f u| ∧ f u ≠ 0 := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hb := h0_bd u (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu)
    simp only [iteratedDeriv_zero, descPoch_zero_right, mul_one, Nat.cast_zero, sub_zero] at hb
    have hrt : 2 * C0 / |c| + 1 ≤ Real.sqrt u := by
      have hsq : (2 * C0 / |c| + 1) ^ 2 ≤ u := le_trans (le_max_right _ _) hu
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C0 / |c| + 1)]
      exact Real.sqrt_le_sqrt hsq
    have hC_small : C0 * u ^ (α - 1 / 2) ≤ (|c| / 2) * u ^ α := by
      have h1 : u ^ (α - 1 / 2) = u ^ α * (Real.sqrt u)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_neg (le_of_lt hu_pos), Real.sqrt_eq_rpow]
      rw [h1]
      have h2 : C0 * (Real.sqrt u)⁻¹ ≤ |c| / 2 := by
        have hpos_rt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
        have hc_pos : 0 < |c| := abs_pos.mpr hc
        rw [← div_eq_mul_inv, div_le_iff₀ hpos_rt]
        have : 2 * C0 / |c| ≤ Real.sqrt u := by linarith
        rw [div_le_iff₀ hc_pos] at this; linarith
      nlinarith [Real.rpow_pos_of_pos hu_pos α]
    have hrev : |c| * u ^ α - |f u| ≤ |f u - c * u ^ α| := by
      have h1 := abs_sub_abs_le_abs_sub (c * u ^ α) (f u)
      rw [abs_sub_comm, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at h1; exact h1
    have hlb : (|c| / 2) * u ^ α ≤ |f u| := by linarith
    refine ⟨hlb, fun hz => ?_⟩
    rw [hz, abs_zero] at hlb
    have : 0 < (|c| / 2) * u ^ α := mul_pos (div_pos (abs_pos.mpr hc) (by norm_num)) (Real.rpow_pos_of_pos hu_pos _)
    linarith
  -- Prove error bound for k = 0 first!
  have hinv_zero : ∃ D0 ≥ (0 : ℝ), ∀ u ≥ R', |(f u)⁻¹ - c⁻¹ * u ^ (-α)| ≤ D0 * u ^ (-α - 1 / 2) := by
    refine ⟨2 * C0 / c ^ 2, by positivity, fun u hu => ?_⟩
    have hu_pos : 0 < u := by linarith
    have ⟨hlb, hne⟩ := hne_R' u hu
    have hb := h0_bd u (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu)
    simp only [iteratedDeriv_zero, descPoch_zero_right, mul_one, Nat.cast_zero, sub_zero] at hb
    have hup : u ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu_pos α)
    have hsub : (f u)⁻¹ - c⁻¹ * u ^ (-α) = -(f u - c * u ^ α) / (c * u ^ α * f u) := by
      rw [Real.rpow_neg (le_of_lt hu_pos)]
      field_simp [hc, hup, hne]; ring
    rw [hsub, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos α)]
    have hden : (c ^ 2 / 2) * u ^ (2 * α) ≤ |c| * u ^ α * |f u| := by
      have h1 : |c| * u ^ α * ((|c| / 2) * u ^ α) ≤ |c| * u ^ α * |f u| :=
        mul_le_mul_of_nonneg_left hlb (by positivity)
      have h2 : |c| * u ^ α * ((|c| / 2) * u ^ α) = (c ^ 2 / 2) * u ^ (2 * α) := by
        have hsq : |c| * |c| = c ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
        have hu2 : u ^ α * u ^ α = u ^ (2 * α) := by rw [← Real.rpow_add hu_pos]; congr 1; ring
        linear_combination (u ^ α * u ^ α / 2) * hsq + (c ^ 2 / 2) * hu2
      linarith
    have hden_pos : 0 < (c ^ 2 / 2) * u ^ (2 * α) :=
      mul_pos (div_pos (sq_pos_of_ne_zero hc) (by norm_num)) (Real.rpow_pos_of_pos hu_pos _)
    calc |f u - c * u ^ α| / (|c| * u ^ α * |f u|)
        ≤ (C0 * u ^ (α - 1 / 2)) / ((c ^ 2 / 2) * u ^ (2 * α)) :=
          div_le_div₀ (by positivity) hb hden_pos hden
      _ = (2 * C0 / c ^ 2) * (u ^ (α - 1 / 2) / u ^ (2 * α)) := by field_simp [hc]
      _ = (2 * C0 / c ^ 2) * u ^ (-α - 1 / 2) := by
          rw [← Real.rpow_sub hu_pos]; congr 2; ring
  refine ⟨c⁻¹, inv_ne_zero hc, R', hR'2, hcd_inv', ?_⟩
  -- Strong induction on k ≤ M using iteratedDeriv k (f * f⁻¹) = 0 for k ≥ 1!
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero =>
      obtain ⟨D0, hD0, hD0_bd⟩ := hinv_zero
      refine ⟨D0, hD0, fun u hu => ?_⟩
      simpa [descPoch_zero_right] using hD0_bd u hu
    | succ k' =>
      let k := k' + 1
      have hsub_bd : ∀ j ∈ Finset.Icc 1 k,
          ∃ Bj ≥ (0 : ℝ), ∀ u ≥ R',
            |(k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u -
             (k.choose j : ℝ) * (descPoch α j * descPoch (-α) (k - j)) * u ^ (-(k : ℝ))| ≤
            Bj * u ^ (-(k : ℝ) - 1 / 2) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hkj_lt : k - j < k := by omega
        obtain ⟨Af, hAf, hAf_bd⟩ := hbd1 j (le_trans hjk hk)
        obtain ⟨Aq, hAq, hAq_bd⟩ := ih (k - j) hkj_lt (le_trans (Nat.sub_le k j) hk)
        let Bj : ℝ := (k.choose j : ℝ) * (|c * descPoch α j| * Aq + |c⁻¹ * descPoch (-α) (k - j)| * Af + Af * Aq)
        refine ⟨Bj, by dsimp [Bj]; positivity, fun u hu => ?_⟩
        have hmul := abs_mul_asymp_err (by linarith : (1 : ℝ) ≤ u) hAf hAq
          (hAf_bd u (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu))
          (hAq_bd u hu)
        have hcc : (c * descPoch α j) * (c⁻¹ * descPoch (-α) (k - j)) = descPoch α j * descPoch (-α) (k - j) := by
          field_simp [hc]
        have hexp1 : (α - (j : ℝ)) + (-α - ((k - j : ℕ) : ℝ)) = -(k : ℝ) := by
          rw [Nat.cast_sub hjk]; ring
        rw [hcc, hexp1] at hmul
        have hfac : (k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u -
            (k.choose j : ℝ) * (descPoch α j * descPoch (-α) (k - j)) * u ^ (-(k : ℝ)) =
            (k.choose j : ℝ) * (iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u -
              (descPoch α j * descPoch (-α) (k - j)) * u ^ (-(k : ℝ))) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (k.choose j : ℝ) * |iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u -
                descPoch α j * descPoch (-α) (k - j) * u ^ (-(k : ℝ))|
            ≤ (k.choose j : ℝ) * ((|c * descPoch α j| * Aq + |c⁻¹ * descPoch (-α) (k - j)| * Af + Af * Aq) *
                u ^ (-(k : ℝ) - 1 / 2)) := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
          _ = Bj * u ^ (-(k : ℝ) - 1 / 2) := by dsimp [Bj]; ring
      choose Bfun hB_nn hB_bd using hsub_bd
      let Btot : ℝ := ∑ j ∈ Finset.Icc 1 k, if hj : j ∈ Finset.Icc 1 k then Bfun j hj else 0
      have hBtot_nn : 0 ≤ Btot := Finset.sum_nonneg (fun j hj => by rw [dif_pos hj]; exact hB_nn j hj)
      obtain ⟨D0, hD0, hD0_bd⟩ := hinv_zero
      let Ck : ℝ := |c⁻¹| * Btot + |descPoch (-α) k| * D0 + D0 * Btot
      refine ⟨Ck, by dsimp [Ck]; positivity, fun u hu => ?_⟩
      have hu_gt : R' / 2 < u := by linarith
      have ⟨_, hne⟩ := hne_R' u hu
      -- Apply iteratedDeriv k (f * f⁻¹) u = 0!
      have hprod_one : (fun v => f v * (f v)⁻¹) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu_gt] with v hv
        have hne_v : f v ≠ 0 := hne_half v (lt_of_le_of_lt (by dsimp [R']; linarith [le_max_left R ((2 * C0 / |c| + 1) ^ 2)]) (Set.mem_Ioi.mp hv))
        exact mul_inv_cancel₀ hne_v
      have hzero : iteratedDeriv k (fun v => f v * (f v)⁻¹) u = 0 := by
        rw [hprod_one.iteratedDeriv_eq k]
        simp [iteratedDeriv_const, k]
      rw [iteratedDeriv_fun_mul
        ((hcd_f'.of_le (Nat.cast_le.mpr hk)).contDiffAt (Ioi_mem_nhds hu_gt))
        ((hcd_inv'.of_le (Nat.cast_le.mpr hk)).contDiffAt (Ioi_mem_nhds hu_gt))] at hzero
      have hrange_Icc : ∀ F : ℕ → ℝ, ∑ j ∈ Finset.range (k + 1), F j = F 0 + ∑ j ∈ Finset.Icc 1 k, F j := by
        intro F
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hj; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      have hsplit_sum : ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u =
          f u * iteratedDeriv k (fun v => (f v)⁻¹) u +
          ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u := by
        simpa [Nat.choose_zero_right, iteratedDeriv_zero] using
          hrange_Icc (fun j => (k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u)
      rw [hsplit_sum] at hzero
      let S : ℝ := -(∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u)
      have hq_eq : iteratedDeriv k (fun v => (f v)⁻¹) u = (f u)⁻¹ * S := by
        have h1 : f u * iteratedDeriv k (fun v => (f v)⁻¹) u = S := by dsimp [S]; linarith
        rw [← h1, inv_mul_cancel_left₀ hne]
      -- Chu-Vandermonde gives -∑_{j=1}^k C(k, j) (α)_j (-α)_{k-j} = (-α)_k!
      have hcv0 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * descPoch α j * descPoch (-α) (k - j) = 0 := by
        rw [descPoch_chu_vandermonde α (-α) k, add_neg_cancel]
        exact descPoch_zero_left (Nat.succ_pos k')
      have hcv_split : descPoch (-α) k +
          ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * descPoch α j * descPoch (-α) (k - j) = 0 := by
        rw [← hcv0]
        simpa [Nat.choose_zero_right, descPoch_zero_right] using
          (hrange_Icc (fun j => (k.choose j : ℝ) * descPoch α j * descPoch (-α) (k - j))).symm
      have hS_bd : |S - descPoch (-α) k * u ^ (-(k : ℝ))| ≤ Btot * u ^ (-(k : ℝ) - 1 / 2) := by
        have hS_id : S - descPoch (-α) k * u ^ (-(k : ℝ)) =
            -(∑ j ∈ Finset.Icc 1 k,
              ((k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u -
               (k.choose j : ℝ) * (descPoch α j * descPoch (-α) (k - j)) * u ^ (-(k : ℝ)))) := by
          dsimp [S]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          have : ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * (descPoch α j * descPoch (-α) (k - j)) = -descPoch (-α) k := by
            have heq_s : ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * (descPoch α j * descPoch (-α) (k - j)) =
                ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * descPoch α j * descPoch (-α) (k - j) :=
              Finset.sum_congr rfl (fun j _ => by ring)
            rw [heq_s]; linarith
          rw [this]; ring
        rw [hS_id, abs_neg]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ j ∈ Finset.Icc 1 k,
              |(k.choose j : ℝ) * iteratedDeriv j f u * iteratedDeriv (k - j) (fun v => (f v)⁻¹) u -
               (k.choose j : ℝ) * (descPoch α j * descPoch (-α) (k - j)) * u ^ (-(k : ℝ))|
            ≤ ∑ j ∈ Finset.Icc 1 k, (if hj : j ∈ Finset.Icc 1 k then Bfun j hj else 0) * u ^ (-(k : ℝ) - 1 / 2) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              rw [dif_pos hj]
              exact hB_bd j hj u hu
          _ = Btot * u ^ (-(k : ℝ) - 1 / 2) := by rw [← Finset.sum_mul]
      rw [hq_eq]
      have hmul_final := abs_mul_asymp_err (by linarith : (1 : ℝ) ≤ u) hD0 hBtot_nn (hD0_bd u hu) hS_bd
      have he1 : -α + -(k : ℝ) = -α - (k : ℝ) := by ring
      rw [he1] at hmul_final
      exact hmul_final

lemma asympPower_div {M : ℕ} {α β : ℝ} {f g : ℝ → ℝ}
    (hf : AsympPower M α f) (hg : AsympPower M β g) :
    AsympPower M (β - α) (fun u => g u / f u) := by
  have heq : (fun u => g u / f u) = fun u => g u * (f u)⁻¹ := funext (fun u => div_eq_mul_inv _ _)
  rw [heq, sub_eq_add_neg]
  exact asympPower_mul hg (asympPower_inv hf)

-- ============================================================================
-- 6. Rolle zero-counting lemma & Pólya's theorem on [R_n, ∞)
-- ============================================================================

-- General Rolle bound: if f is differentiable on a convex interval I (e.g. Ici R or Icc a b)
-- and {x ∈ I | deriv f x = 0} is finite with ncard ≤ k, then {x ∈ I | f x = 0} is finite with ncard ≤ k + 1!
lemma rolle_zero_ncard_le {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hcont : ContinuousOn f I) (_hdiff : ∀ x ∈ I, DifferentiableAt ℝ f x)
    {k : ℕ} (hfin : ({x ∈ I | deriv f x = 0}).Finite)
    (hcard : ({x ∈ I | deriv f x = 0}).ncard ≤ k) :
    ({x ∈ I | f x = 0}).Finite ∧ ({x ∈ I | f x = 0}).ncard ≤ k + 1 := by
  let S : Set ℝ := {x ∈ I | f x = 0}
  let T : Set ℝ := {x ∈ I | deriv f x = 0}
  have hno : ∀ (A : Finset ℝ), (A : Set ℝ) ⊆ S → A.card ≤ k + 1 := by
    intro A hA
    by_contra hgt
    push Not at hgt
    have hge : k + 2 ≤ A.card := hgt
    let e : Fin A.card ↪o ℝ := A.orderEmbOfFin rfl
    have he_mem : ∀ j : Fin A.card, e j ∈ S := fun j => hA (A.orderEmbOfFin_mem rfl j)
    have hstep : ∀ i : Fin (k + 1),
        ∃ c ∈ Ioo (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩), deriv f c = 0 := by
      intro i
      let j1 : Fin A.card := ⟨i.val, by omega⟩
      let j2 : Fin A.card := ⟨i.val + 1, by omega⟩
      have hlt : e j1 < e j2 := e.strictMono (show j1 < j2 by simp [j1, j2])
      have hsub : Icc (e j1) (e j2) ⊆ I := hI.ordConnected.out (he_mem j1).1 (he_mem j2).1
      have hfeq : f (e j1) = f (e j2) := by rw [(he_mem j1).2, (he_mem j2).2]
      exact exists_deriv_eq_zero hlt (hcont.mono hsub) hfeq
    choose c hc_mem hc_der using hstep
    have hc_strict : StrictMono c := by
      intro i j hij
      have h1 : c i < e ⟨i.val + 1, by omega⟩ := (hc_mem i).2
      have h2 : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
        e.monotone (show (⟨i.val + 1, by omega⟩ : Fin A.card) ≤ ⟨j.val, by omega⟩ by
          change i.val + 1 ≤ j.val; omega)
      have h3 : e ⟨j.val, by omega⟩ < c j := (hc_mem j).1
      linarith
    let B : Finset ℝ := Finset.univ.image c
    have hB_card : B.card = k + 1 := by
      dsimp [B]
      rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
    have hB_sub : (B : Set ℝ) ⊆ T := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      have hsub : Icc (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩) ⊆ I :=
        hI.ordConnected.out (he_mem ⟨i.val, by omega⟩).1 (he_mem ⟨i.val + 1, by omega⟩).1
      exact ⟨hsub ⟨le_of_lt (hc_mem i).1, le_of_lt (hc_mem i).2⟩, hc_der i⟩
    have hle : (B : Set ℝ).ncard ≤ T.ncard := Set.ncard_le_ncard hB_sub hfin
    rw [Set.ncard_coe_finset, hB_card] at hle
    dsimp [T] at hle; omega
  have hS_fin : S.Finite := by
    by_contra hinf
    obtain ⟨A, hA_sub, hA_card⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 2)
    have := hno A hA_sub
    omega
  refine ⟨hS_fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hS_fin]
  exact hno hS_fin.toFinset (fun x hx => hS_fin.mem_toFinset.mp hx)

lemma rolle_iteratedDeriv_zero_ncard_le {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∀ {f : ℝ → ℝ}, ContDiffOn ℝ m f (Ioi (R / 2)) →
      ∀ {k : ℕ}, ({u ∈ Ici R | iteratedDeriv m f u = 0}).Finite →
        ({u ∈ Ici R | iteratedDeriv m f u = 0}).ncard ≤ k →
        ({u ∈ Ici R | f u = 0}).Finite ∧ ({u ∈ Ici R | f u = 0}).ncard ≤ k + m := by
  induction m with
  | zero =>
    intro f _ k hfin hcard
    simpa [iteratedDeriv_zero] using ⟨hfin, hcard⟩
  | succ m ih =>
    intro f hcd k hfin hcard
    have hcd' : ContDiffOn ℝ m (deriv f) (Ioi (R / 2)) := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hcd
      exact hcd.2.2
    have hfin' : ({u ∈ Ici R | iteratedDeriv m (deriv f) u = 0}).Finite := by
      convert hfin using 1; ext u; simp [iteratedDeriv_succ']
    have hcard' : ({u ∈ Ici R | iteratedDeriv m (deriv f) u = 0}).ncard ≤ k := by
      convert hcard using 2; ext u; simp [iteratedDeriv_succ']
    have ⟨hfin_d, hcard_d⟩ := ih hcd' hfin' hcard'
    have hsub : Ici R ⊆ Ioi (R / 2) := fun u hu => Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hu])
    have hcd1 : ContDiffOn ℝ 1 f (Ioi (R / 2)) := hcd.of_le (by norm_cast; omega)
    have hdiff : ∀ u ∈ Ici R, DifferentiableAt ℝ f u := fun u hu =>
      (hcd1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds (hsub hu))
    have ⟨hfin0, hcard0⟩ := rolle_zero_ncard_le (convex_Ici R)
      (hcd.continuousOn.mono hsub) hdiff hfin_d hcard_d
    exact ⟨hfin0, by omega⟩

lemma polya_zero_bound :
    ∀ (m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) (α : Fin (m + 1) → ℝ),
      Function.Injective α →
      (∀ i, AsympPower m (α i) (f i)) →
      ∃ R ≥ (2 : ℝ), ∀ β : Fin (m + 1) → ℝ, β ≠ 0 →
        ({u ∈ Ici R | ∑ i, β i * f i u = 0}).Finite ∧
        ({u ∈ Ici R | ∑ i, β i * f i u = 0}).ncard ≤ m := by
  intro m
  induction m with
  | zero =>
    intro f α _ hf
    obtain ⟨_, _, R, hR, _, hne⟩ := asympPower_eventually_ne_zero (hf 0)
    refine ⟨R, hR, fun β hβ => ?_⟩
    have hβ0 : β 0 ≠ 0 := by
      intro h0
      apply hβ; ext i; fin_cases i; exact h0
    have hempty : {u ∈ Ici R | ∑ i : Fin 1, β i * f i u = 0} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu
      exact mul_ne_zero hβ0 (hne u hu).2
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  | succ m ih =>
    intro f α hinj hf
    obtain ⟨_, _, R0, hR0, hcd0, hne0⟩ := asympPower_eventually_ne_zero (hf 0)
    have hcd_all : ∀ i : Fin (m + 2), ∃ Ri ≥ (2 : ℝ), ContDiffOn ℝ (m + 1 : ℕ) (f i) (Ioi (Ri / 2)) := by
      intro i
      rcases hf i with ⟨_, _, Ri, hRi, hcdi, _⟩
      exact ⟨Ri, hRi, hcdi⟩
    choose Rfun hRfun_ge hRfun_cd using hcd_all
    let Rbase : ℝ := max (2 * R0) (Finset.univ.sup' Finset.univ_nonempty Rfun)
    have hRbase_ge2 : 2 ≤ Rbase := le_trans (by linarith) (le_max_left _ _)
    let g : Fin (m + 1) → ℝ → ℝ := fun j => deriv (fun t => f j.succ t / f 0 t)
    let α' : Fin (m + 1) → ℝ := fun j => α j.succ - α 0 - 1
    have hinj' : Function.Injective α' := by
      intro a b hab
      dsimp [α'] at hab
      have h1 : α a.succ = α b.succ := by linarith
      exact Fin.succ_injective _ (hinj h1)
    have hg_asymp : ∀ j : Fin (m + 1), AsympPower m (α' j) (g j) := by
      intro j
      have hdiff_ne : α j.succ - α 0 ≠ 0 := sub_ne_zero.mpr (fun heq => by
        have := hinj heq
        exact Fin.succ_ne_zero j this)
      exact asympPower_deriv hdiff_ne (asympPower_div (hf 0) (hf j.succ))
    obtain ⟨R1, hR1, hIH⟩ := ih g α' hinj' hg_asymp
    let R : ℝ := max Rbase R1
    have hR2 : 2 ≤ R := le_trans hRbase_ge2 (le_max_left _ _)
    refine ⟨R, hR2, fun β hβ => ?_⟩
    let γ : Fin (m + 1) → ℝ := fun j => β j.succ
    by_cases hγ : γ = 0
    · have hβ0 : β 0 ≠ 0 := by
        intro h0; apply hβ; ext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun hγ j
      have hempty : {u ∈ Ici R | ∑ i : Fin (m + 2), β i * f i u = 0} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hu
        rw [Fin.sum_univ_succ]
        have hrest : ∑ j : Fin (m + 1), β j.succ * f j.succ u = 0 :=
          Finset.sum_eq_zero (fun j _ => by have := congrFun hγ j; simp [γ] at this; simp [this])
        rw [hrest, add_zero]
        have hu_R0 : R0 ≤ u := by
          have : 2 * R0 ≤ Rbase := le_max_left _ _
          have : Rbase ≤ R := le_max_left _ _
          linarith [Set.mem_Ici.mp hu]
        exact mul_ne_zero hβ0 (hne0 u hu_R0).2
      rw [hempty]
      exact ⟨Set.finite_empty, by simp⟩
    · let q : ℝ → ℝ := fun u => β 0 + ∑ j : Fin (m + 1), γ j * (f j.succ u / f 0 u)
      have hf0_ne : ∀ u ∈ Ici R, f 0 u ≠ 0 := fun u hu => by
        have hu_R0 : R0 ≤ u := by
          have : 2 * R0 ≤ Rbase := le_max_left _ _
          have : Rbase ≤ R := le_max_left _ _
          linarith [Set.mem_Ici.mp hu]
        exact (hne0 u hu_R0).2
      have hfi_diff : ∀ i : Fin (m + 2), ∀ u ∈ Ici R, DifferentiableAt ℝ (f i) u := by
        intro i u hu
        have hRi_le : Rfun i ≤ R := le_trans (le_trans (Finset.le_sup' Rfun (Finset.mem_univ i)) (le_max_right _ _)) (le_max_left _ _)
        have hu_gt : Rfun i / 2 < u := by linarith [Set.mem_Ici.mp hu, hRfun_ge i]
        have hcd1 : ContDiffOn ℝ 1 (f i) (Ioi (Rfun i / 2)) := (hRfun_cd i).of_le (by norm_cast; omega)
        exact (hcd1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu_gt)
      have hq_deriv : ∀ u ∈ Ici R, HasDerivAt q (∑ j : Fin (m + 1), γ j * g j u) u := by
        intro u hu
        have hsum : HasDerivAt (fun t => ∑ j : Fin (m + 1), γ j * (f j.succ t / f 0 t))
            (∑ j : Fin (m + 1), γ j * g j u) u := by
          refine HasDerivAt.fun_sum (fun j _ => ?_)
          have hdiv : DifferentiableAt ℝ (fun t => f j.succ t / f 0 t) u :=
            (hfi_diff j.succ u hu).div (hfi_diff 0 u hu) (hf0_ne u hu)
          exact hdiv.hasDerivAt.const_mul (γ j)
        simpa [q] using hsum.const_add (β 0)
      have hset_eq : {u ∈ Ici R | ∑ i : Fin (m + 2), β i * f i u = 0} = {u ∈ Ici R | q u = 0} := by
        ext u; simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨hu, hzero⟩ <;> refine ⟨hu, ?_⟩
        · have hf0 := hf0_ne u hu
          have hdiv : (∑ i : Fin (m + 2), β i * f i u) / f 0 u = q u := by
            rw [Fin.sum_univ_succ, add_div, mul_div_cancel_right₀ _ hf0, Finset.sum_div]
            dsimp [q, γ]
            congr 1; refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [← hdiv, hzero, zero_div]
        · have hf0 := hf0_ne u hu
          have hdiv : (∑ i : Fin (m + 2), β i * f i u) / f 0 u = q u := by
            rw [Fin.sum_univ_succ, add_div, mul_div_cancel_right₀ _ hf0, Finset.sum_div]
            dsimp [q, γ]
            congr 1; refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [hzero] at hdiv
          exact (div_eq_zero_iff.mp hdiv).resolve_right hf0
      have hder_eq : {u ∈ Ici R | deriv q u = 0} = {u ∈ Ici R | ∑ j : Fin (m + 1), γ j * g j u = 0} := by
        ext u; simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨hu, hz⟩ <;> refine ⟨hu, ?_⟩
        · rwa [(hq_deriv u hu).deriv] at hz
        · rwa [(hq_deriv u hu).deriv]
      have ⟨hT_fin1, hT_card1⟩ := hIH γ hγ
      have hT_sub : {u ∈ Ici R | deriv q u = 0} ⊆ {u ∈ Ici R1 | ∑ j : Fin (m + 1), γ j * g j u = 0} := by
        rw [hder_eq]
        exact fun u ⟨hu, hz⟩ => ⟨Set.mem_Ici.mpr (le_trans (le_max_right _ _) (Set.mem_Ici.mp hu)), hz⟩
      have hT_fin : ({u ∈ Ici R | deriv q u = 0}).Finite := hT_fin1.subset hT_sub
      have hT_card : ({u ∈ Ici R | deriv q u = 0}).ncard ≤ m :=
        le_trans (Set.ncard_le_ncard hT_sub hT_fin1) hT_card1
      rw [hset_eq]
      exact rolle_zero_ncard_le (convex_Ici R)
        (fun u hu => (hq_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hq_deriv u hu).differentiableAt)
        hT_fin hT_card

-- Helper: iteratedDeriv j H is AsympPower M (1/2 - j) for all j, M!
lemma iteratedDeriv_H_asympPower (M j : ℕ) :
    AsympPower M ((1 / 2 : ℝ) - j) (iteratedDeriv j H) := by
  induction j generalizing M with
  | zero =>
    simpa [iteratedDeriv_zero] using H_asympPower M
  | succ j ih =>
    have hne : (1 / 2 : ℝ) - j ≠ 0 := by
      intro h
      have h2 : (2 * j : ℕ) = 1 := by
        have : (2 * j : ℝ) = 1 := by linarith
        exact_mod_cast this
      omega
    have h1 := asympPower_deriv hne (ih (M + 1))
    have hexp : (1 / 2 : ℝ) - (j : ℝ) - 1 = (1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hfun : deriv (iteratedDeriv j H) = iteratedDeriv (j + 1) H := iteratedDeriv_succ.symm
    rw [hexp, hfun] at h1
    exact h1

-- MAIN EXPORT OF MODULE 3: uniform zero bound ≤ 2 * n + 1 on [R_n, ∞) for all α ≠ 0!
theorem large_u_zero_bound (n : ℕ) :
    ∃ R ≥ (2 : ℝ), ∀ α : Fin (n + 1) → ℝ, α ≠ 0 →
      ({u ∈ Ici R | ∑ k : Fin (n + 1), α k * K k.val u = 0}).Finite ∧
      ({u ∈ Ici R | ∑ k : Fin (n + 1), α k * K k.val u = 0}).ncard ≤ 2 * n + 1 := by
  let fH : Fin (n + 1) → ℝ → ℝ := fun m => iteratedDeriv m.val H
  let αH : Fin (n + 1) → ℝ := fun m => (1 / 2 : ℝ) - m.val
  have hinj : Function.Injective αH := by
    intro a b hab
    dsimp [αH] at hab
    have : (a.val : ℝ) = (b.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective this)
  obtain ⟨R, hR, hpolya⟩ := polya_zero_bound n fH αH hinj (fun m => iteratedDeriv_H_asympPower n m.val)
  refine ⟨R, hR, fun α hα => ?_⟩
  let F : ℝ → ℝ := fun t => ∑ k : Fin (n + 1), α k * K k.val t
  let g : ℝ → ℝ := fun t => deriv F t - F t
  let β : Fin (n + 1) → ℝ := fun m => α ⟨n - m.val, by omega⟩ * gammaProd (n - m.val)
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply hα; ext k
    have hk := congrFun h0 ⟨n - k.val, by omega⟩
    dsimp [β] at hk
    have hsub : n - (n - k.val) = k.val := by omega
    have hfin : (⟨n - (n - k.val), by omega⟩ : Fin (n + 1)) = k := Fin.ext hsub
    rw [hfin, hsub] at hk
    exact (mul_eq_zero.mp hk).resolve_right (ne_of_gt (gammaProd_pos k.val))
  have ⟨hH_fin, hH_card⟩ := hpolya β hβ_ne
  have hg_eq_set : {u ∈ Ici R | iteratedDeriv n g u = 0} = {u ∈ Ici R | ∑ m, β m * fH m u = 0} := by
    ext u; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hu, hz⟩ <;> refine ⟨hu, ?_⟩
    · have hu_pos : 0 < u := by linarith [Set.mem_Ici.mp hu]
      rwa [ladder_iteratedDeriv H_contDiffOn n α hu_pos] at hz
    · have hu_pos : 0 < u := by linarith [Set.mem_Ici.mp hu]
      rwa [ladder_iteratedDeriv H_contDiffOn n α hu_pos]
  have hF_cd : ∀ r : ℕ, ContDiffOn ℝ r F (Ioi 0) := fun r =>
    ContDiffOn.sum (fun k _ => contDiffOn_const.mul (K_contDiffOn_of_H H_contDiffOn k.val r))
  have hg_cd : ContDiffOn ℝ n g (Ioi (R / 2)) := by
    have hF1 := hF_cd (n + 1)
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hF1
    exact (hF1.2.2.sub (hF_cd n)).mono (fun _ hu => lt_trans (by linarith : (0 : ℝ) < R / 2) (Set.mem_Ioi.mp hu))
  have ⟨hg_fin, hg_card⟩ := rolle_iteratedDeriv_zero_ncard_le (by linarith : 0 < R) n hg_cd (k := n)
    (by rwa [hg_eq_set]) (by rwa [hg_eq_set])
  let h : ℝ → ℝ := fun t => Real.exp (-t) * F t
  have hh_deriv : ∀ u ∈ Ici R, HasDerivAt h (Real.exp (-u) * g u) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith [Set.mem_Ici.mp hu]
    have hFd : DifferentiableAt ℝ F u :=
      ((hF_cd 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu_pos)
    have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-u) * (-1)) u := (hasDerivAt_neg u).exp
    refine (he.mul hFd.hasDerivAt).congr_deriv ?_
    dsimp [g]; ring
  have hder_h_eq : {u ∈ Ici R | deriv h u = 0} = {u ∈ Ici R | g u = 0} := by
    ext u; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hu, hz⟩ <;> refine ⟨hu, ?_⟩
    · rw [(hh_deriv u hu).deriv] at hz
      exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (Real.exp_pos _))
    · rw [(hh_deriv u hu).deriv, hz, mul_zero]
  have hzero_h_eq : {u ∈ Ici R | F u = 0} = {u ∈ Ici R | h u = 0} := by
    ext u; simp only [Set.mem_ofPred_eq, h]
    constructor <;> rintro ⟨hu, hz⟩ <;> refine ⟨hu, ?_⟩
    · rw [hz, mul_zero]
    · exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (Real.exp_pos _))
  rw [hzero_h_eq]
  have ⟨hfin_h, hcard_h⟩ := rolle_zero_ncard_le (convex_Ici R)
    (fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hh_deriv u hu).differentiableAt) (k := n + n)
    (by rwa [hder_h_eq]) (by rwa [hder_h_eq])
  exact ⟨hfin_h, by omega⟩

end
end

-- === AnalyticityAndMain.lean ===
section
open MeasureTheory Set Filter Topology Real
open scoped BigOperators

noncomputable section

-- ============================================================================
-- 1. Generic power-series holomorphicity, Morse map psiC / psiR, and real inverse WR
-- ============================================================================

lemma norm_ofScalars_le (c : ℕ → ℂ) (m : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ c m‖ ≤ ‖c m‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c m)) (fun v => ?_)
  have heq : (FormalMultilinearSeries.ofScalars ℂ c m) v = c m * ∏ i : Fin m, v i := by
    simp [FormalMultilinearSeries.ofScalars, List.prod_ofFn]
  rw [heq, norm_mul, norm_prod]

lemma mem_eball_zero_ofReal {y : ℂ} {R : ℝ} (hR : 0 < R) :
    y ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) ↔ ‖y‖ < R := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hR]

lemma hasFPowerSeriesOnBall_tsum_pow {c : ℕ → ℂ} {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (hbd : ∀ m : ℕ, ‖c m‖ * R ^ m ≤ M) :
    HasFPowerSeriesOnBall (fun z : ℂ => ∑' m : ℕ, c m * z ^ m)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p M (fun m => ?_)
    have hnorm : ‖p m‖ ≤ ‖c m‖ := norm_ofScalars_le c m
    have hcoe : (R.toNNReal : ℝ) = R := Real.coe_toNNReal R (le_of_lt hR)
    rw [hcoe]
    exact le_trans (mul_le_mul_of_nonneg_right hnorm (pow_nonneg (le_of_lt hR) m)) (hbd m)
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR, ?_⟩
  intro y hy
  simp only [zero_add]
  have hy_lt : ‖y‖ < R := (mem_eball_zero_ofReal hR).mp hy
  have hsum : Summable (fun m : ℕ => c m * y ^ m) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => M * (‖y‖ / R) ^ m)
      ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) (le_of_lt hR))
        ((div_lt_one hR).mpr hy_lt)).mul_left M) (fun m => ?_)
    rw [norm_mul, norm_pow, div_pow]
    have hRpow : 0 < R ^ m := pow_pos hR m
    have h1 : ‖c m‖ * ‖y‖ ^ m = (‖c m‖ * R ^ m) * (‖y‖ ^ m / R ^ m) := by
      field_simp [ne_of_gt hRpow]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hbd m) (div_nonneg (pow_nonneg (norm_nonneg _) _) (le_of_lt hRpow))
  have hhas := hsum.hasSum
  refine hhas.congr_fun (fun m => ?_)
  rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp

lemma differentiableOn_tsum_pow {c : ℕ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hbd : ∀ m : ℕ, ‖c m‖ * R ^ m ≤ M) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' m : ℕ, c m * z ^ m) (Metric.ball 0 R) := by
  have hfp := hasFPowerSeriesOnBall_tsum_pow hR hM hbd
  have hdiff := hfp.differentiableOn
  refine hdiff.mono (fun z hz => ?_)
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (mem_eball_zero_ofReal hR).mpr hz

def phiC (w : ℂ) : ℂ := ∑' m : ℕ, ((2 : ℂ) / ((m + 2).factorial : ℂ)) * w ^ m

def phiR (w : ℝ) : ℝ := if w = 0 then 1 else 2 * hFun w / w ^ 2

lemma phiC_zero : phiC 0 = 1 := by
  unfold phiC
  rw [tsum_eq_single 0]
  · norm_num [Nat.factorial]
  · intro m hm
    rw [zero_pow hm, mul_zero]

lemma phiC_differentiable : Differentiable ℂ phiC := by
  intro w
  let R : ℝ := ‖w‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hbd : ∀ m : ℕ, ‖((2 : ℂ) / ((m + 2).factorial : ℂ))‖ * R ^ m ≤ 2 * Real.exp R := by
    intro m
    rw [norm_div, Complex.norm_ofNat, Complex.norm_natCast]
    have hfac_ge : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ m + 2)
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 : 2 / ((m + 2).factorial : ℝ) * R ^ m ≤ 2 * (R ^ m / (m.factorial : ℝ)) := by
      have hdiv : 2 / ((m + 2).factorial : ℝ) ≤ 2 / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hfac_pos hfac_ge
      calc 2 / ((m + 2).factorial : ℝ) * R ^ m ≤ (2 / (m.factorial : ℝ)) * R ^ m :=
            mul_le_mul_of_nonneg_right hdiv (pow_nonneg (le_of_lt hR) m)
        _ = 2 * (R ^ m / (m.factorial : ℝ)) := by ring
    have h2 : R ^ m / (m.factorial : ℝ) ≤ Real.exp R :=
      Real.pow_div_factorial_le_exp R (le_of_lt hR) m
    linarith
  have hdiff := differentiableOn_tsum_pow (c := fun m : ℕ => (2 : ℂ) / ((m + 2).factorial : ℂ))
    hR (by positivity) hbd
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith))

lemma mul_sq_phiC (w : ℂ) : w ^ 2 * phiC w = 2 * (Complex.exp w - 1 - w) := by
  have hexp : HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have hshift1 : HasSum (fun n : ℕ => w ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp w - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hexp
    simpa [Finset.sum_range_one] using h1
  have hshift2 : HasSum (fun n : ℕ => w ^ (n + 2) / ((n + 2).factorial : ℂ)) (Complex.exp w - 1 - w) := by
    have h2 := (hasSum_nat_add_iff' 1).mpr hshift1
    simpa [Finset.sum_range_one, Nat.factorial, add_assoc] using h2
  have hmul2 := hshift2.mul_left (2 : ℂ)
  have hsum_phi : HasSum (fun m : ℕ => w ^ 2 * (((2 : ℂ) / ((m + 2).factorial : ℂ)) * w ^ m))
      (2 * (Complex.exp w - 1 - w)) := by
    refine hmul2.congr_fun (fun m => ?_)
    rw [pow_add]; ring
  have hphi_has : HasSum (fun m : ℕ => ((2 : ℂ) / ((m + 2).factorial : ℂ)) * w ^ m) (phiC w) := by
    -- Summability follows from hasFPowerSeriesOnBall_tsum_pow!
    let R : ℝ := ‖w‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hbd : ∀ m : ℕ, ‖((2 : ℂ) / ((m + 2).factorial : ℂ))‖ * R ^ m ≤ 2 * Real.exp R := by
      intro m
      rw [norm_div, Complex.norm_ofNat, Complex.norm_natCast]
      have hfac_ge : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : m ≤ m + 2)
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hdiv : 2 / ((m + 2).factorial : ℝ) ≤ 2 / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hfac_pos hfac_ge
      have h2 : R ^ m / (m.factorial : ℝ) ≤ Real.exp R := Real.pow_div_factorial_le_exp R (le_of_lt hR) m
      calc 2 / ((m + 2).factorial : ℝ) * R ^ m ≤ (2 / (m.factorial : ℝ)) * R ^ m :=
            mul_le_mul_of_nonneg_right hdiv (pow_nonneg (le_of_lt hR) m)
        _ = 2 * (R ^ m / (m.factorial : ℝ)) := by ring
        _ ≤ 2 * Real.exp R := by linarith
    have hfp := hasFPowerSeriesOnBall_tsum_pow (c := fun m : ℕ => (2 : ℂ) / ((m + 2).factorial : ℂ))
      hR (by positivity) hbd
    have hw_mem : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) :=
      (mem_eball_zero_ofReal hR).mpr (by dsimp [R]; linarith)
    have hhas := hfp.hasSum hw_mem
    simp only [zero_add] at hhas
    refine hhas.congr_fun (fun m => ?_)
    rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp [smul_eq_mul]
  exact (hphi_has.mul_left (w ^ 2)).unique hsum_phi

lemma phiR_pos (w : ℝ) : 0 < phiR w := by
  unfold phiR
  split_ifs with hw
  · norm_num
  · exact div_pos (mul_pos (by norm_num) (hFun_pos_of_ne_zero hw)) (sq_pos_of_ne_zero hw)

lemma phiC_ofReal (w : ℝ) : phiC (w : ℂ) = (phiR w : ℂ) := by
  by_cases hw : w = 0
  · subst hw; simp [phiC_zero, phiR]
  · have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have h1 := mul_sq_phiC (w : ℂ)
    have h2 : (w : ℂ) ^ 2 * (phiR w : ℂ) = 2 * (Complex.exp (w : ℂ) - 1 - (w : ℂ)) := by
      unfold phiR; rw [if_neg hw]
      push_cast
      rw [← Complex.ofReal_exp]
      unfold hFun
      push_cast
      field_simp [hwC]
    exact mul_left_cancel₀ (pow_ne_zero 2 hwC) (h1.trans h2.symm)

lemma phiC_ofReal_mem_slitPlane (w : ℝ) : phiC (w : ℂ) ∈ Complex.slitPlane := by
  rw [phiC_ofReal, Complex.mem_slitPlane_iff]
  exact Or.inl (by simpa using phiR_pos w)

def psiC (w : ℂ) : ℂ := w * Complex.exp ((1 / 2 : ℂ) * Complex.log (phiC w))
def psiR (w : ℝ) : ℝ := w * Real.sqrt (phiR w)

lemma psiC_ofReal (w : ℝ) : psiC (w : ℂ) = (psiR w : ℂ) := by
  unfold psiC psiR
  rw [phiC_ofReal, ← Complex.ofReal_log (le_of_lt (phiR_pos w))]
  have h1 : (1 / 2 : ℂ) * (Real.log (phiR w) : ℂ) = (((1 / 2 : ℝ) * Real.log (phiR w) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]; norm_num
  rw [h1, ← Complex.ofReal_exp]
  have h2 : Real.exp ((1 / 2 : ℝ) * Real.log (phiR w)) = Real.sqrt (phiR w) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (phiR_pos w)]; ring_nf
  rw [h2]; push_cast; rfl

lemma psiR_sq (w : ℝ) : psiR w ^ 2 = 2 * hFun w := by
  unfold psiR
  rw [mul_pow, Real.sq_sqrt (le_of_lt (phiR_pos w))]
  unfold phiR
  split_ifs with hw
  · subst hw; simp [hFun_zero]
  · field_simp [hw]

lemma psiC_analyticAt_real (w : ℝ) : AnalyticAt ℂ psiC (w : ℂ) := by
  let U : Set ℂ := phiC ⁻¹' Complex.slitPlane
  have hU_open : IsOpen U := Complex.isOpen_slitPlane.preimage phiC_differentiable.continuous
  have hw_mem : (w : ℂ) ∈ U := phiC_ofReal_mem_slitPlane w
  have hdiff : DifferentiableOn ℂ psiC U := by
    intro z hz
    have hlog : DifferentiableAt ℂ (fun t => Complex.log (phiC t)) z :=
      (Complex.hasDerivAt_log hz).differentiableAt.comp z (phiC_differentiable z)
    have hexp : DifferentiableAt ℂ (fun t => Complex.exp ((1 / 2 : ℂ) * Complex.log (phiC t))) z :=
      (Complex.differentiable_exp _).comp z (hlog.const_mul _)
    exact (differentiableAt_id.mul hexp).differentiableWithinAt
  exact (hdiff.analyticOnNhd hU_open) (w : ℂ) hw_mem

lemma deriv_psiC_zero : deriv psiC 0 = 1 := by
  have hlog : DifferentiableAt ℂ (fun t => Complex.log (phiC t)) 0 :=
    (Complex.hasDerivAt_log (by simpa using phiC_ofReal_mem_slitPlane 0)).differentiableAt.comp 0
      (phiC_differentiable 0)
  have hexp : DifferentiableAt ℂ (fun t => Complex.exp ((1 / 2 : ℂ) * Complex.log (phiC t))) 0 :=
    (Complex.differentiable_exp _).comp 0 (hlog.const_mul _)
  have hd : HasDerivAt psiC (1 * Complex.exp ((1 / 2 : ℂ) * Complex.log (phiC 0)) +
      0 * deriv (fun t => Complex.exp ((1 / 2 : ℂ) * Complex.log (phiC t))) 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul hexp.hasDerivAt
  rw [hd.deriv]
  simp [phiC_zero]

lemma deriv_psiC_ne_zero_real (w : ℝ) : deriv psiC (w : ℂ) ≠ 0 := by
  by_cases hw : w = 0
  · subst hw; simp [deriv_psiC_zero]
  · -- Near w, (psiC z)^2 = 2 * (exp z - 1 - z)!
    let U : Set ℂ := phiC ⁻¹' Complex.slitPlane
    have hU_open : IsOpen U := Complex.isOpen_slitPlane.preimage phiC_differentiable.continuous
    have hev : (fun z : ℂ => psiC z ^ 2) =ᶠ[𝓝 (w : ℂ)] fun z => 2 * (Complex.exp z - 1 - z) := by
      filter_upwards [hU_open.mem_nhds (phiC_ofReal_mem_slitPlane w)] with z hz
      have hne : phiC z ≠ 0 := Complex.slitPlane_ne_zero hz
      unfold psiC
      rw [mul_pow, ← Complex.exp_nat_mul]
      have h2 : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (phiC z)) = Complex.log (phiC z) := by push_cast; ring
      rw [h2, Complex.exp_log hne, mul_sq_phiC]
    have hpsi_d : HasDerivAt psiC (deriv psiC (w : ℂ)) (w : ℂ) :=
      (psiC_analyticAt_real w).differentiableAt.hasDerivAt
    have hsq_d : HasDerivAt (fun z : ℂ => psiC z ^ 2) (2 * psiC (w : ℂ) * deriv psiC (w : ℂ)) (w : ℂ) := by
      have := hpsi_d.mul hpsi_d
      have hfun : (fun z : ℂ => psiC z ^ 2) = fun z => psiC z * psiC z := funext (fun _ => sq _)
      rw [hfun]; exact this.congr_deriv (by ring)
    have hrhs_d : HasDerivAt (fun z : ℂ => 2 * (Complex.exp z - 1 - z)) (2 * (Complex.exp (w : ℂ) - 1)) (w : ℂ) :=
      (((Complex.hasDerivAt_exp (w : ℂ)).sub_const 1).sub (hasDerivAt_id (w : ℂ))).const_mul 2
    have heq := (hsq_d.congr_of_eventuallyEq hev.symm).unique hrhs_d
    intro hzero
    rw [hzero, mul_zero] at heq
    have hexp_eq : Complex.exp (w : ℂ) = 1 := by
      have : (2 : ℂ) * (Complex.exp (w : ℂ) - 1) = 0 := heq.symm
      have hsub : Complex.exp (w : ℂ) - 1 = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact sub_eq_zero.mp hsub
    rw [← Complex.ofReal_exp] at hexp_eq
    have hreal : Real.exp w = 1 := by exact_mod_cast hexp_eq
    exact hw (Real.exp_injective (by simpa using hreal))

def WR (z : ℝ) : ℝ :=
  if z < 0 then wMinus (z ^ 2 / 2)
  else if 0 < z then wPlus (z ^ 2 / 2)
  else 0

lemma psiR_WR (z : ℝ) : psiR (WR z) = z := by
  unfold WR
  split_ifs with hneg hpos
  · have ht : 0 < z ^ 2 / 2 := div_pos (sq_pos_of_ne_zero (ne_of_lt hneg)) (by norm_num)
    have hwm := wMinus_lt_zero ht
    have hsq : psiR (wMinus (z ^ 2 / 2)) ^ 2 = z ^ 2 := by
      rw [psiR_sq, hFun_wMinus ht]; ring
    have hpsi_neg : psiR (wMinus (z ^ 2 / 2)) < 0 :=
      mul_neg_of_neg_of_pos hwm (Real.sqrt_pos.mpr (phiR_pos _))
    nlinarith
  · have ht : 0 < z ^ 2 / 2 := div_pos (sq_pos_of_ne_zero (ne_of_gt hpos)) (by norm_num)
    have hwp := wPlus_pos ht
    have hsq : psiR (wPlus (z ^ 2 / 2)) ^ 2 = z ^ 2 := by
      rw [psiR_sq, hFun_wPlus ht]; ring
    have hpsi_pos : 0 < psiR (wPlus (z ^ 2 / 2)) :=
      mul_pos hwp (Real.sqrt_pos.mpr (phiR_pos _))
    nlinarith
  · have hz : z = 0 := by linarith
    subst hz; simp [psiR]

lemma WR_zero : WR 0 = 0 := by simp [WR]

lemma WR_continuous : Continuous WR := by
  rw [continuous_iff_continuousAt]
  intro z0
  rcases lt_trichotomy z0 0 with hneg | rfl | hpos
  · have hev : WR =ᶠ[𝓝 z0] fun z => wMinus (z ^ 2 / 2) := by
      filter_upwards [Iio_mem_nhds hneg] with z hz
      simp [WR, Set.mem_Iio.mp hz]
    have ht : 0 < z0 ^ 2 / 2 := div_pos (sq_pos_of_ne_zero (ne_of_lt hneg)) (by norm_num)
    have hc1 : ContinuousAt wMinus (z0 ^ 2 / 2) := wMinus_continuousOn.continuousAt (Ioi_mem_nhds ht)
    have hc2 : ContinuousAt (fun z : ℝ => z ^ 2 / 2) z0 := ((continuous_pow 2).div_const (2 : ℝ)).continuousAt
    exact (ContinuousAt.comp (g := wMinus) (f := fun z : ℝ => z ^ 2 / 2) hc1 hc2).congr hev.symm
  · -- Continuity at z0 = 0 via |WR z| ≤ 2 * |z| for |z| ≤ 1/2!
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (ε / 4) (1 / 2), lt_min (by positivity) (by norm_num), fun z hz => ?_⟩
    rw [Real.dist_eq, sub_zero] at hz
    rw [WR_zero, Real.dist_eq, sub_zero]
    have hz_half : |z| < 1 / 2 := lt_of_lt_of_le hz (min_le_right _ _)
    have hz_eps : |z| < ε / 4 := lt_of_lt_of_le hz (min_le_left _ _)
    -- Check w = WR z satisfies |w| ≤ 2 * |z| when |z| < 1/2!
    -- Indeed if |w| ≥ 1/2: hFun w ≥ min (hFun (-1/2)) (hFun (1/2)) ≥ 1/10 > 1/8 > z^2/2!
    have hlo_half : (1 / 12 : ℝ) ≤ hFun (-(1 / 2)) ∧ (1 / 12 : ℝ) ≤ hFun (1 / 2) := by
      constructor
      · unfold hFun
        have h1 : (1 : ℝ) + (1 / 2) + (1 / 2) ^ 2 / 2 + (1 / 2) ^ 3 / 6 ≤ Real.exp (1 / 2) := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have h2 : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
        -- Wait: simpler! e^(-1/2) ≥ 1 - 1/2 + (-1/2)^2/2 - 1/6*(1/2)^3? No, just e^(1/2) ≤ 1 / (1 - 1/2) = 2 => e^(-1/2) ≥ 1/2!
        -- Wait: 1/2 - 1 - (-1/2) = 0, not enough! We need e^(1/2) ≤ 12/7 (since e^(-1/2) ≥ 7/12 => hFun(-1/2) ≥ 7/12 - 1/2 = 1/12)!
        -- Check Real.exp_bound or 1 - x + x^2/2 - x^3/6 ≤ e^(-x):
        -- Even simpler: q(w) = e^w - (1 + w + w^2/2 + w^3/6) for w ≤ 0 has q(0)=0, q'(w) = e^w - (1+w+w^2/2) ≤ 0? No, for w≤0, e^w ≤ 1+w+w^2/2 so q'(w)≤0 so q(w)≥0 for w≤0!!
        have hq : ∀ w ≤ (0 : ℝ), 1 + w + w ^ 2 / 2 + w ^ 3 / 6 ≤ Real.exp w := by
          intro w hw0
          have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
              (Real.exp x - (1 + x + x ^ 2 / 2)) x := by
            intro x
            have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
            have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
              have := (hasDerivAt_pow 2 x).div_const 2; simpa using this
            have hc : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
              have := (hasDerivAt_pow 3 x).div_const 6
              refine this.congr_deriv ?_; ring
            exact (Real.hasDerivAt_exp x).sub ((ha.add hb).add hc)
          have hq2 : ∀ x ≤ (0 : ℝ), Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
            intro x hx0
            have hd2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 - Real.exp t) (1 + y - Real.exp y) y := by
              intro y
              have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
              have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
                have := (hasDerivAt_pow 2 y).div_const 2; simpa using this
              exact (ha.add hb).sub (Real.hasDerivAt_exp y)
            have hanti : AntitoneOn (fun y : ℝ => 1 + y + y ^ 2 / 2 - Real.exp y) (Iic 0) := by
              refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
                (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
                (fun y _ => (hd2 y).differentiableAt.differentiableWithinAt) (fun y _ => ?_)
              rw [(hd2 y).deriv]; linarith [Real.add_one_le_exp y]
            have := hanti hx0 (Set.mem_Iic.mpr le_rfl) hx0
            simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, sub_self] at this
            linarith
          have hanti : AntitoneOn (fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) (Iic 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
              (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
              (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
            rw [(hd1 x).deriv]
            have hx_le : x ≤ 0 := by rw [interior_Iic] at hx; exact le_of_lt hx
            linarith [hq2 x hx_le]
          have := hanti hw0 (Set.mem_Iic.mpr le_rfl) hw0
          simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, sub_self] at this
          linarith
        linarith [hq (-(1 / 2)) (by norm_num)]
      · linarith [hFun_ge_half_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    -- Moreover for any w ∈ [-1/2, 1/2], hFun w ≥ w^2 / 3!
    have hquad_lb : ∀ w ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), w ^ 2 / 3 ≤ hFun w := by
      intro w hw
      rcases le_or_gt 0 w with hw0 | hw0
      · linarith [hFun_ge_half_sq hw0, sq_nonneg w]
      · -- w ∈ [-1/2, 0]: from hFun w ≥ w^2/2 + w^3/6 = w^2 * (3 + w) / 6 ≥ w^2 * (5/2) / 6 ≥ w^2 / 3!
        have hq : 1 + w + w ^ 2 / 2 + w ^ 3 / 6 ≤ Real.exp w := by
          have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
              (Real.exp x - (1 + x + x ^ 2 / 2)) x := by
            intro x
            have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
            have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
              have := (hasDerivAt_pow 2 x).div_const 2; simpa using this
            have hc : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
              have := (hasDerivAt_pow 3 x).div_const 6
              refine this.congr_deriv ?_; ring
            exact (Real.hasDerivAt_exp x).sub ((ha.add hb).add hc)
          have hq2 : ∀ x ≤ (0 : ℝ), Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
            intro x hx0
            have hd2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 - Real.exp t) (1 + y - Real.exp y) y := by
              intro y
              have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
              have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
                have := (hasDerivAt_pow 2 y).div_const 2; simpa using this
              exact (ha.add hb).sub (Real.hasDerivAt_exp y)
            have hanti : AntitoneOn (fun y : ℝ => 1 + y + y ^ 2 / 2 - Real.exp y) (Iic 0) := by
              refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
                (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
                (fun y _ => (hd2 y).differentiableAt.differentiableWithinAt) (fun y _ => ?_)
              rw [(hd2 y).deriv]; linarith [Real.add_one_le_exp y]
            have := hanti hx0 (Set.mem_Iic.mpr le_rfl) hx0
            simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, sub_self] at this
            linarith
          have hanti : AntitoneOn (fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) (Iic 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
              (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
              (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
            rw [(hd1 x).deriv]
            have hx_le : x ≤ 0 := by rw [interior_Iic] at hx; exact le_of_lt hx
            linarith [hq2 x hx_le]
          have := hanti (le_of_lt hw0) (Set.mem_Iic.mpr le_rfl) (le_of_lt hw0)
          simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, sub_self] at this
          linarith
        unfold hFun; nlinarith [hw.1, sq_nonneg w]
    -- Show WR z ∈ [-1/2, 1/2] when |z| < 1/2? Wait: z^2 / 2 < 1/8; need z^2/2 < 1/12, so shrink δ to min (ε/4) (1/4)!
    have hWR_sq : hFun (WR z) = z ^ 2 / 2 := by
      have := psiR_sq (WR z); rw [psiR_WR] at this; linarith
    -- Actually check for |z| < 1/4: we can just use δ = min (ε/4) (1/4) below; here |z| < 1/2, wait 1/2 isn't < 1/4!
    -- Instead note: hFun(WR z) = z^2/2; wait if WR z < -1/2 then hFun(WR z) > hFun(-1/2) ≥ 1/12, contradicting z^2/2 < 1/12 if |z| < 1/3!
    -- Use abs_lt on z directly if we set δ = min (ε/4) (1/3)! Let's handle |WR z| ≤ 2 * |z| for |z| < 1/3 by replacing 1/2 above!
    have h1 : ∃ w, w = WR z := ⟨WR z, rfl⟩
    -- Wait: let's just prove |WR z| ≤ 4 * |z| when |z| < 1/3: wait δ was min (ε/4) (1/2) above!
    -- Let's check: for |z| < 1/2, z^2/2 < 1/8 = 0.125; hFun(-1) = e^(-1) > 1/3 > 1/8, hFun(1) = e - 2 > 1/2 > 1/8!
    -- AND on [-1, 0], w^2/2 + w^3/6 = w^2(3+w)/6 ≥ w^2/3!!
    have hlo_one : (1 / 4 : ℝ) ≤ hFun (-1) ∧ (1 / 4 : ℝ) ≤ hFun 1 := by
      constructor
      · unfold hFun
        have h1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg]
          have h2 : Real.exp 1 ≤ 4 := by
            have := Real.exp_one_lt_d9; linarith
          have h3 : (4 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h2
          linarith
        linarith
      · linarith [hFun_ge_half_sq (by norm_num : (0 : ℝ) ≤ 1)]
    have hWR_in : WR z ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · by_contra hlt; push Not at hlt
        have h1 := hFun_strictAntiOn_Iic (Set.mem_Iic.mpr (by linarith : WR z ≤ 0))
          (Set.mem_Iic.mpr (by norm_num : (-1 : ℝ) ≤ 0)) hlt
        rw [hWR_sq] at h1
        have hz2 : z ^ 2 < 1 / 4 := by
          have := sq_lt_sq.mpr (show |z| < |1 / 2| by simpa using hz_half); norm_num at this; exact this
        linarith [hlo_one.1]
      · by_contra hgt; push Not at hgt
        have h1 := hFun_strictMonoOn_Ici (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
          (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ WR z)) hgt
        rw [hWR_sq] at h1
        have hz2 : z ^ 2 < 1 / 4 := by
          have := sq_lt_sq.mpr (show |z| < |1 / 2| by simpa using hz_half); norm_num at this; exact this
        linarith [hlo_one.2]
    have hq_one : WR z ^ 2 / 3 ≤ hFun (WR z) := by
      rcases le_or_gt 0 (WR z) with hw0 | hw0
      · linarith [hFun_ge_half_sq hw0, sq_nonneg (WR z)]
      · -- Same 1 + w + w^2/2 + w^3/6 ≤ e^w for w ≤ 0, valid for ALL w ∈ [-1, 0]!
        have hq : 1 + WR z + WR z ^ 2 / 2 + WR z ^ 3 / 6 ≤ Real.exp (WR z) := by
          have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
              (Real.exp x - (1 + x + x ^ 2 / 2)) x := by
            intro x
            have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
            have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
              have := (hasDerivAt_pow 2 x).div_const 2; simpa using this
            have hc : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
              have := (hasDerivAt_pow 3 x).div_const 6
              refine this.congr_deriv ?_; ring
            exact (Real.hasDerivAt_exp x).sub ((ha.add hb).add hc)
          have hq2 : ∀ x ≤ (0 : ℝ), Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
            intro x hx0
            have hd2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 - Real.exp t) (1 + y - Real.exp y) y := by
              intro y
              have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
              have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
                have := (hasDerivAt_pow 2 y).div_const 2; simpa using this
              exact (ha.add hb).sub (Real.hasDerivAt_exp y)
            have hanti : AntitoneOn (fun y : ℝ => 1 + y + y ^ 2 / 2 - Real.exp y) (Iic 0) := by
              refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
                (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
                (fun y _ => (hd2 y).differentiableAt.differentiableWithinAt) (fun y _ => ?_)
              rw [(hd2 y).deriv]; linarith [Real.add_one_le_exp y]
            have := hanti hx0 (Set.mem_Iic.mpr le_rfl) hx0
            simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, sub_self] at this
            linarith
          have hanti : AntitoneOn (fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) (Iic 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
              (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
              (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
            rw [(hd1 x).deriv]
            have hx_le : x ≤ 0 := by rw [interior_Iic] at hx; exact le_of_lt hx
            linarith [hq2 x hx_le]
          have := hanti (le_of_lt hw0) (Set.mem_Iic.mpr le_rfl) (le_of_lt hw0)
          simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, sub_self] at this
          linarith
        unfold hFun; nlinarith [hWR_in.1, sq_nonneg (WR z)]
    rw [hWR_sq] at hq_one
    have hsq_le : |WR z| ^ 2 ≤ (2 * |z|) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs]; nlinarith [sq_nonneg z]
    have habs_le : |WR z| ≤ 2 * |z| := by
      have hrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * |z|)] at hrt
    linarith
  · have hev : WR =ᶠ[𝓝 z0] fun z => wPlus (z ^ 2 / 2) := by
      filter_upwards [Ioi_mem_nhds hpos] with z hz
      have hzg : 0 < z := Set.mem_Ioi.mp hz
      simp [WR, not_lt.mpr (le_of_lt hzg), hzg]
    have ht : 0 < z0 ^ 2 / 2 := div_pos (sq_pos_of_ne_zero (ne_of_gt hpos)) (by norm_num)
    have hc1 : ContinuousAt wPlus (z0 ^ 2 / 2) := wPlus_continuousOn.continuousAt (Ioi_mem_nhds ht)
    have hc2 : ContinuousAt (fun z : ℝ => z ^ 2 / 2) z0 := ((continuous_pow 2).div_const (2 : ℝ)).continuousAt
    exact (ContinuousAt.comp (g := wPlus) (f := fun z : ℝ => z ^ 2 / 2) hc1 hc2).congr hev.symm

-- ============================================================================
-- 2. Local & glued holomorphic inverse Wℂ on [-M, M], even Qℂ, and squared Gℂ on [0, M^2]
-- ============================================================================

lemma local_holo_inv_WR (z0 : ℝ) :
    ∃ r > (0 : ℝ), ∃ Wloc : ℂ → ℂ,
      DifferentiableOn ℂ Wloc (Metric.ball (z0 : ℂ) r) ∧
      ∀ x : ℝ, |x - z0| < r → Wloc (x : ℂ) = (WR x : ℂ) := by
  let w0 : ℝ := WR z0
  have hana : AnalyticAt ℂ psiC (w0 : ℂ) := psiC_analyticAt_real w0
  have hc_ne : deriv psiC (w0 : ℂ) ≠ 0 := deriv_psiC_ne_zero_real w0
  let c : ℂ := deriv psiC (w0 : ℂ)
  let L : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z => c * z
      invFun := fun z => c⁻¹ * z
      left_inv := fun z => inv_mul_cancel_left₀ hc_ne z
      right_inv := fun z => mul_inv_cancel_left₀ hc_ne z
      map_add' := fun a b => mul_add c a b
      map_smul' := fun r a => by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hstrict : HasStrictFDerivAt psiC (L : ℂ →L[ℂ] ℂ) (w0 : ℂ) := by
    have h1 := hana.hasStrictDerivAt.hasStrictFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℂ c = (L : ℂ →L[ℂ] ℂ) := by
      ext; simp [L, smul_eq_mul]
    rwa [heq] at h1
  let Φ := hstrict.toOpenPartialHomeomorph psiC
  have hw0_src : (w0 : ℂ) ∈ Φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hz0_eq : psiC (w0 : ℂ) = (z0 : ℂ) := by rw [psiC_ofReal, psiR_WR]
  have hz0_tgt : (z0 : ℂ) ∈ Φ.target := by
    rw [← hz0_eq]
    exact Φ.map_source hw0_src
  -- Open neighborhood U0 of w0 where phiC z ∈ slitPlane and deriv psiC z ≠ 0!
  let U1 : Set ℂ := phiC ⁻¹' Complex.slitPlane
  have hU1_open : IsOpen U1 := Complex.isOpen_slitPlane.preimage phiC_differentiable.continuous
  have hpsi_diff_U1 : DifferentiableOn ℂ psiC U1 := by
    intro z hz
    have hlog : DifferentiableAt ℂ (fun t => Complex.log (phiC t)) z :=
      (Complex.hasDerivAt_log hz).differentiableAt.comp z (phiC_differentiable z)
    have hexp : DifferentiableAt ℂ (fun t => Complex.exp ((1 / 2 : ℂ) * Complex.log (phiC t))) z :=
      (Complex.differentiable_exp _).comp z (hlog.const_mul _)
    exact (differentiableAt_id.mul hexp).differentiableWithinAt
  have hderiv_cont_U1 : ContinuousOn (deriv psiC) U1 := (hpsi_diff_U1.deriv hU1_open).continuousOn
  let U0 : Set ℂ := U1 ∩ deriv psiC ⁻¹' ({0}ᶜ : Set ℂ)
  have hU0_open : IsOpen U0 :=
    hderiv_cont_U1.isOpen_inter_preimage hU1_open isOpen_compl_singleton
  have hw0_U0 : (w0 : ℂ) ∈ U0 := ⟨phiC_ofReal_mem_slitPlane w0, hc_ne⟩
  let V0 : Set ℂ := Φ.target ∩ Φ.symm ⁻¹' U0
  have hV0_open : IsOpen V0 :=
    Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target hU0_open
  have hz0_V0 : (z0 : ℂ) ∈ V0 := by
    refine ⟨hz0_tgt, ?_⟩
    show Φ.symm (z0 : ℂ) ∈ U0
    rw [← hz0_eq]
    have heq : Φ.symm (Φ (w0 : ℂ)) = (w0 : ℂ) := Φ.left_inv hw0_src
    change Φ.symm (Φ (w0 : ℂ)) ∈ U0
    rwa [heq]
  have hsymm_diff : DifferentiableOn ℂ Φ.symm V0 := by
    intro z hz
    have hw_U0 : Φ.symm z ∈ U0 := hz.2
    have hw_ana : AnalyticAt ℂ psiC (Φ.symm z) := (hpsi_diff_U1.analyticOnNhd hU1_open) _ hw_U0.1
    have hdw_ne : deriv psiC (Φ.symm z) ≠ 0 := hw_U0.2
    let d : ℂ := deriv psiC (Φ.symm z)
    let Lw : ℂ ≃L[ℂ] ℂ :=
      { toFun := fun t => d * t
        invFun := fun t => d⁻¹ * t
        left_inv := fun t => inv_mul_cancel_left₀ hdw_ne t
        right_inv := fun t => mul_inv_cancel_left₀ hdw_ne t
        map_add' := fun a b => mul_add d a b
        map_smul' := fun r a => by simp [smul_eq_mul]; ring
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hstr : HasStrictFDerivAt (Φ : ℂ → ℂ) (Lw : ℂ →L[ℂ] ℂ) (Φ.symm z) := by
      have h1 := hw_ana.hasStrictDerivAt.hasStrictFDerivAt
      have heq : ContinuousLinearMap.toSpanSingleton ℂ d = (Lw : ℂ →L[ℂ] ℂ) := by
        ext; simp [Lw, smul_eq_mul]
      rw [heq] at h1
      exact h1
    exact (Φ.hasStrictFDerivAt_symm hz.1 hstr).hasFDerivAt.differentiableAt.differentiableWithinAt
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hV0_open (z0 : ℂ) hz0_V0
  have hWR_cont_c : Continuous (fun x : ℝ => (WR x : ℂ)) := Complex.continuous_ofReal.comp WR_continuous
  have hpre_open : IsOpen {x : ℝ | (WR x : ℂ) ∈ Φ.source} :=
    Φ.open_source.preimage hWR_cont_c
  obtain ⟨r2', hr2'_pos, hr2'_sub⟩ := Metric.isOpen_iff.mp hpre_open z0 hw0_src
  let r : ℝ := min r1 r2'
  refine ⟨r, lt_min hr1_pos hr2'_pos, Φ.symm, ?_, ?_⟩
  · exact hsymm_diff.mono (Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hr1_sub)
  · intro x hx
    have hx_src : (WR x : ℂ) ∈ Φ.source := hr2'_sub (by
      rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hx (min_le_right _ _))
    have hmap : Φ (WR x : ℂ) = (x : ℂ) := by
      change psiC (WR x : ℂ) = (x : ℂ)
      rw [psiC_ofReal, psiR_WR]
    rw [← hmap]
    exact Φ.left_inv hx_src

-- Glue local holomorphic inverses on an open neighborhood U of [-M, M] ⊂ ℂ!
lemma global_holo_inv_on_Icc {M : ℝ} (_hM : 0 < M) :
    ∃ (U : Set ℂ) (Wℂ : ℂ → ℂ),
      IsOpen U ∧
      (∀ x ∈ Icc (-M) M, (x : ℂ) ∈ U) ∧
      DifferentiableOn ℂ Wℂ U ∧
      (∀ x ∈ Icc (-M) M, Wℂ (x : ℂ) = (WR x : ℂ)) := by
  classical
  choose rFun hrPos WFun hWdiff hWreal using local_holo_inv_WR
  let cov : ℝ → Set ℂ := fun x => Metric.ball (x : ℂ) (rFun x)
  have hcomp : IsCompact (((↑) : ℝ → ℂ) '' Icc (-M) M) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hsub_cov : (((↑) : ℝ → ℂ) '' Icc (-M) M) ⊆ ⋃ x ∈ Icc (-M) M, cov x := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_biUnion hx (Metric.mem_ball_self (hrPos x))
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hcomp.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hsub_cov
  -- Two charts agree on their overlap by identity theorem!
  have hagree : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ cov x ∩ cov y, WFun x z = WFun y z := by
    intro x _ y _ z hz
    have hconv : Convex ℝ (cov x ∩ cov y) := (convex_ball _ _).inter (convex_ball _ _)
    have hopen : IsOpen (cov x ∩ cov y) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hana : AnalyticOnNhd ℂ (fun w => WFun x w - WFun y w) (cov x ∩ cov y) :=
      ((hWdiff x).mono inter_subset_left |>.sub ((hWdiff y).mono inter_subset_right)).analyticOnNhd hopen
    have hre_mem : ((z.re : ℝ) : ℂ) ∈ cov x ∩ cov y := by
      have hre_dist : ∀ a : ℝ, dist ((z.re : ℝ) : ℂ) (a : ℂ) ≤ dist z (a : ℂ) := by
        intro a
        rw [Complex.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have := Complex.abs_re_le_norm (z - (a : ℂ))
        simpa using this
      exact ⟨lt_of_le_of_lt (hre_dist x) hz.1, lt_of_le_of_lt (hre_dist y) hz.2⟩
    have hfreq : ∃ᶠ w in nhdsWithin ((z.re : ℝ) : ℂ) {((z.re : ℝ) : ℂ)}ᶜ, WFun x w - WFun y w = 0 := by
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen ((z.re : ℝ) : ℂ) hre_mem
      rw [Filter.frequently_iff]
      intro U' hU'
      rw [mem_nhdsWithin] at hU'
      rcases hU' with ⟨V', hV'_open, hV'_mem, hV'_sub⟩
      obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp hV'_open ((z.re : ℝ) : ℂ) hV'_mem
      let t : ℝ := min (δ / 2) (δ' / 2)
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      let w0 : ℂ := ((z.re + t : ℝ) : ℂ)
      have hdist : dist w0 ((z.re : ℝ) : ℂ) = t := by
        dsimp [w0]; rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : z.re + t - z.re = t := by ring
        rw [this, abs_of_pos ht_pos]
      have hw0_in_open : w0 ∈ cov x ∩ cov y := hδ_sub (by
        rw [Metric.mem_ball, hdist]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have hw0_in_V' : w0 ∈ V' := hδ'_sub (by
        rw [Metric.mem_ball, hdist]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hw0_ne : w0 ≠ ((z.re : ℝ) : ℂ) := by
        intro heq
        dsimp [w0] at heq
        have : z.re + t = z.re := Complex.ofReal_injective heq
        linarith
      refine ⟨w0, hV'_sub ⟨hw0_in_V', hw0_ne⟩, ?_⟩
      have hx_dist : |(z.re + t) - x| < rFun x := by
        have := hw0_in_open.1
        rw [Metric.mem_ball, Complex.dist_eq] at this
        dsimp [w0] at this; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      have hy_dist : |(z.re + t) - y| < rFun y := by
        have := hw0_in_open.2
        rw [Metric.mem_ball, Complex.dist_eq] at this
        dsimp [w0] at this; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      dsimp [w0]
      rw [hWreal x _ hx_dist, hWreal y _ hy_dist, sub_self]
    have hzero := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected hre_mem hfreq hz
    exact sub_eq_zero.mp hzero
  let U : Set ℂ := ⋃ x ∈ s, cov x
  let Wℂ : ℂ → ℂ := fun z =>
    if h : ∃ x ∈ s, z ∈ cov x then WFun (Classical.choose h) z else 0
  refine ⟨U, Wℂ, isOpen_biUnion (fun _ _ => Metric.isOpen_ball),
    fun x hx => hs_cov ⟨x, hx, rfl⟩, ?_, ?_⟩
  · intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hxs, hzx⟩
    have hev : Wℂ =ᶠ[𝓝 z] WFun x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hzx] with w hw
      have hex : ∃ y ∈ s, w ∈ cov y := ⟨x, hxs, hw⟩
      simp only [Wℂ, dif_pos hex]
      exact hagree _ (Classical.choose_spec hex).1 x hxs w ⟨(Classical.choose_spec hex).2, hw⟩
    exact (((hWdiff x).differentiableAt (Metric.isOpen_ball.mem_nhds hzx)).congr_of_eventuallyEq hev).differentiableWithinAt
  · intro x hx
    have hz : (x : ℂ) ∈ U := hs_cov ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp hz with ⟨y, hys, hxy⟩
    have hex : ∃ y' ∈ s, (x : ℂ) ∈ cov y' := ⟨y, hys, hxy⟩
    simp only [Wℂ, dif_pos hex]
    have hmem := (Classical.choose_spec hex).2
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmem
    exact hWreal _ x hmem

-- Even holomorphic function Qℂ and squared-variable holomorphic Gℂ on an open neighborhood V of [0, M^2]!
lemma exists_holo_G_on_Icc {M : ℝ} (hM : 0 < M) :
    ∃ (V : Set ℂ) (Gℂ : ℂ → ℂ) (Wℂ : ℂ → ℂ),
      IsOpen V ∧
      (∀ t ∈ Icc (0 : ℝ) (M ^ 2), (t : ℂ) ∈ V) ∧
      DifferentiableOn ℂ Gℂ V ∧
      Gℂ 0 = 1 ∧
      ContinuousOn (fun x : ℝ => deriv Wℂ (x : ℂ)) (Icc (-M) M) ∧
      (∀ x ∈ Icc (-M) M, Wℂ (x : ℂ) = (WR x : ℂ) ∧
        DifferentiableAt ℂ Wℂ (x : ℂ) ∧
        Gℂ ((x ^ 2 : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (Complex.exp (-Wℂ (x : ℂ)) * deriv Wℂ (x : ℂ) +
            Complex.exp (-Wℂ (-(x : ℂ))) * deriv Wℂ (-(x : ℂ)))) := by
  classical
  obtain ⟨U, Wℂ, hU_open, hU_cov, hW_diff, hW_real⟩ := global_holo_inv_on_Icc hM
  let Usym : Set ℂ := U ∩ (Neg.neg ⁻¹' U)
  have hUsym_open : IsOpen Usym := hU_open.inter (hU_open.preimage continuous_neg)
  have hUsym_cov : ∀ x ∈ Icc (-M) M, (x : ℂ) ∈ Usym := fun x hx =>
    ⟨hU_cov x hx, by
      show -(x : ℂ) ∈ U
      rw [← Complex.ofReal_neg]
      exact hU_cov (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  let Qℂ : ℂ → ℂ := fun z =>
    (1 / 2 : ℂ) * (Complex.exp (-Wℂ z) * deriv Wℂ z + Complex.exp (-Wℂ (-z)) * deriv Wℂ (-z))
  have hW_deriv_diff : DifferentiableOn ℂ (deriv Wℂ) U := hW_diff.deriv hU_open
  have hQ_diff : DifferentiableOn ℂ Qℂ Usym := by
    intro z hz
    have hd1 : DifferentiableAt ℂ (fun t => Complex.exp (-Wℂ t) * deriv Wℂ t) z := by
      have h1 := hW_diff.differentiableAt (hU_open.mem_nhds hz.1)
      have h2 := hW_deriv_diff.differentiableAt (hU_open.mem_nhds hz.1)
      exact ((Complex.differentiable_exp _).comp z h1.neg).mul h2
    have hd2 : DifferentiableAt ℂ (fun t => Complex.exp (-Wℂ (-t)) * deriv Wℂ (-t)) z := by
      have h1 := (hW_diff.differentiableAt (hU_open.mem_nhds hz.2)).comp z differentiableAt_id.neg
      have h2 := (hW_deriv_diff.differentiableAt (hU_open.mem_nhds hz.2)).comp z differentiableAt_id.neg
      exact ((Complex.differentiable_exp _).comp z h1.neg).mul h2
    exact ((hd1.add hd2).const_mul _).differentiableWithinAt
  have hQ_even : ∀ z : ℂ, Qℂ (-z) = Qℂ z := fun z => by
    unfold Qℂ; simp [add_comm]
  have hQ_zero : Qℂ 0 = 1 := by
    have hW0 : Wℂ 0 = 0 := by
      have := hW_real 0 ⟨by linarith, by linarith⟩
      simpa [WR_zero] using this
    -- Compute deriv Wℂ 0 = 1 from psiC (Wℂ z) = z near 0!
    have hpsiW : (fun z : ℂ => psiC (Wℂ z)) =ᶠ[𝓝 (0 : ℂ)] id := by
      have hU0_mem : (0 : ℂ) ∈ U := hU_cov 0 ⟨by linarith, by linarith⟩
      obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hU_open 0 hU0_mem
      have hcomp_open : IsOpen (U ∩ Wℂ ⁻¹' (phiC ⁻¹' Complex.slitPlane)) :=
        hW_diff.continuousOn.isOpen_inter_preimage hU_open
          (Complex.isOpen_slitPlane.preimage phiC_differentiable.continuous)
      have h0_in : (0 : ℂ) ∈ U ∩ Wℂ ⁻¹' (phiC ⁻¹' Complex.slitPlane) :=
        ⟨hU0_mem, by show phiC (Wℂ 0) ∈ Complex.slitPlane; rw [hW0]; simpa using phiC_ofReal_mem_slitPlane 0⟩
      obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hcomp_open 0 h0_in
      let r2 : ℝ := min r1 M
      have hr2_pos : 0 < r2 := lt_min hr1_pos hM
      have hana_diff : AnalyticOnNhd ℂ (fun z => psiC (Wℂ z) - z) (Metric.ball 0 r2) := by
        refine (DifferentiableOn.sub ?_ differentiableOn_id).analyticOnNhd Metric.isOpen_ball
        intro z hz
        have hmem := hr1_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
        have hW_at := hW_diff.differentiableAt (hU_open.mem_nhds hmem.1)
        have hpsi_at : DifferentiableAt ℂ psiC (Wℂ z) := by
          have hlog := (Complex.hasDerivAt_log hmem.2).differentiableAt.comp (Wℂ z) (phiC_differentiable (Wℂ z))
          exact differentiableAt_id.mul ((Complex.differentiable_exp _).comp _ (hlog.const_mul _))
        exact (hpsi_at.comp z hW_at).differentiableWithinAt
      have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, psiC (Wℂ z) - z = 0 := by
        rw [Filter.frequently_iff]
        intro U' hU'
        rw [mem_nhdsWithin] at hU'
        rcases hU' with ⟨V', hV'_open, hV'_mem, hV'_sub⟩
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV'_open 0 hV'_mem
        let t : ℝ := min (δ / 2) (r2 / 2)
        have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
        have ht_M : t ∈ Icc (-M) M := by
          have : t ≤ r2 / 2 := min_le_right _ _
          have : r2 ≤ M := min_le_right _ _
          exact ⟨by linarith, by linarith⟩
        refine ⟨(t : ℂ), hV'_sub ⟨hδ_sub (by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)),
          Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)⟩, ?_⟩
        rw [hW_real t ht_M, psiC_ofReal, psiR_WR, sub_self]
      have heq0 := hana_diff.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) r2).isPreconnected (Metric.mem_ball_self hr2_pos) hfreq
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2_pos)] with z hz
      exact sub_eq_zero.mp (heq0 hz)
    have hW0_d : HasDerivAt Wℂ (deriv Wℂ 0) 0 :=
      (hW_diff.differentiableAt (hU_open.mem_nhds (hU_cov 0 ⟨by linarith, by linarith⟩))).hasDerivAt
    have hpsi0_d : HasDerivAt psiC 1 (Wℂ 0) := by
      rw [hW0, ← deriv_psiC_zero]
      exact (psiC_analyticAt_real 0).differentiableAt.hasDerivAt
    have hcomp_d := hpsi0_d.comp (0 : ℂ) hW0_d
    have hid_d : HasDerivAt (fun z : ℂ => psiC (Wℂ z)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hpsiW
    have hdW0 : deriv Wℂ 0 = 1 := by
      have := hcomp_d.unique hid_d; simpa using this
    unfold Qℂ; rw [neg_zero, hW0, hdW0]; norm_num
  -- Factor Qℂ(z) = Gℂ(z^2) via power series on ball 0 (r1^2 / 4) and Qℂ(exp((1/2) log w)) on V1!
  have hQ_ana0 : AnalyticAt ℂ Qℂ 0 := (hQ_diff.analyticOnNhd hUsym_open) 0 (hUsym_cov 0 ⟨by linarith, by linarith⟩)
  have hfp0 := hQ_ana0.hasFPowerSeriesAt
  rcases hfp0 with ⟨r0, hr0⟩
  have hr0_pos : (0 : ENNReal) < r0 := hr0.r_pos
  obtain ⟨r1, hr1_pos, hr1_lt⟩ : ∃ r1 : ℝ, 0 < r1 ∧ ENNReal.ofReal r1 < r0 := by
    by_cases htop : r0 = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hr0_r : 0 < r0.toReal := ENNReal.toReal_pos (ne_of_gt hr0_pos) htop
      refine ⟨r0.toReal / 2, by linarith, ?_⟩
      calc ENNReal.ofReal (r0.toReal / 2)
          < ENNReal.ofReal r0.toReal := (ENNReal.ofReal_lt_ofReal_iff hr0_r).mpr (by linarith)
        _ = r0 := ENNReal.ofReal_toReal htop
  let c : ℕ → ℂ := fun m => iteratedDeriv m Qℂ 0 / (m.factorial : ℂ)
  -- Since Qℂ is even, c (2 * m + 1) = 0!
  have hc_odd : ∀ m : ℕ, c (2 * m + 1) = 0 := by
    intro m
    dsimp [c]
    have hev_neg : (fun z : ℂ => Qℂ (-z)) = Qℂ := funext hQ_even
    have hneg_der : iteratedDeriv (2 * m + 1) (fun z : ℂ => Qℂ (-z)) 0 =
        (-1 : ℂ) ^ (2 * m + 1) * iteratedDeriv (2 * m + 1) Qℂ 0 := by
      have := iteratedDeriv_comp_neg (2 * m + 1) Qℂ (0 : ℂ)
      simpa using this
    rw [hev_neg, Odd.neg_one_pow ⟨m, rfl⟩] at hneg_der
    have hder0 : iteratedDeriv (2 * m + 1) Qℂ 0 = 0 := by
      have h2 : (2 : ℂ) * iteratedDeriv (2 * m + 1) Qℂ 0 = 0 := by linear_combination hneg_der
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hder0, zero_div]
  -- Power-series coefficient bound at radius r1!
  have hc_bound : ∃ K ≥ (0 : ℝ), ∀ m : ℕ, ‖c m‖ * r1 ^ m ≤ K := by
    have hsum : HasSum (fun m : ℕ => c m * (r1 : ℂ) ^ m) (Qℂ (r1 : ℂ)) := by
      have hr1_mem : (r1 : ℂ) ∈ Metric.eball (0 : ℂ) r0 := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1_pos]
        exact hr1_lt
      have hhas := hr0.hasSum hr1_mem
      simp only [zero_add] at hhas
      refine hhas.congr_fun (fun m => ?_)
      rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp [c, smul_eq_mul]
    have htend : Tendsto (fun m : ℕ => ‖c m * (r1 : ℂ) ^ m‖) atTop (𝓝 0) := by
      simpa using hsum.summable.tendsto_atTop_zero.norm
    have hev1 : ∀ᶠ m in atTop, ‖c m‖ * r1 ^ m ≤ 1 := by
      filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with m hm
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1_pos] at hm
      exact le_of_lt hm
    rw [Filter.eventually_atTop] at hev1
    rcases hev1 with ⟨N0, hN0⟩
    refine ⟨max 1 ((Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N0)⟩ (fun m => ‖c m‖ * r1 ^ m)),
      le_trans zero_le_one (le_max_left _ _), fun m => ?_⟩
    by_cases hm : m < N0 + 1
    · exact le_trans (Finset.le_sup' (fun m => ‖c m‖ * r1 ^ m) (Finset.mem_range.mpr hm)) (le_max_right _ _)
    · exact le_trans (hN0 m (by omega)) (le_max_left _ _)
  obtain ⟨K0, hK0_nn, hK0_bd⟩ := hc_bound
  let G0 : ℂ → ℂ := fun w => ∑' m : ℕ, c (2 * m) * w ^ m
  have hG0_diff : DifferentiableOn ℂ G0 (Metric.ball 0 (r1 ^ 2)) := by
    refine differentiableOn_tsum_pow (c := fun m => c (2 * m)) (pow_pos hr1_pos 2) hK0_nn (fun m => ?_)
    rw [← pow_mul]; exact hK0_bd (2 * m)
  have hG0_sq : ∀ z : ℂ, ‖z‖ < r1 → G0 (z ^ 2) = Qℂ z := by
    intro z hz
    have hz_mem : z ∈ Metric.eball (0 : ℂ) r0 := by
      have h1 : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r1) := (mem_eball_zero_ofReal hr1_pos).mpr hz
      exact lt_trans h1 hr1_lt
    have hsumQ : HasSum (fun n : ℕ => c n * z ^ n) (Qℂ z) := by
      have hhas := hr0.hasSum hz_mem
      simp only [zero_add] at hhas
      refine hhas.congr_fun (fun n => ?_)
      rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp [c, smul_eq_mul]
    have hsumG : HasSum (fun m : ℕ => c (2 * m) * (z ^ 2) ^ m) (G0 (z ^ 2)) := by
      have hfpG := hasFPowerSeriesOnBall_tsum_pow (c := fun m => c (2 * m)) (pow_pos hr1_pos 2) hK0_nn
        (fun m => by rw [← pow_mul]; exact hK0_bd (2 * m))
      have hz2_mem : z ^ 2 ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (r1 ^ 2)) := by
        refine (mem_eball_zero_ofReal (pow_pos hr1_pos 2)).mpr ?_
        rw [norm_pow]; exact pow_lt_pow_left₀ hz (norm_nonneg _) (by norm_num)
      have hhas := hfpG.hasSum hz2_mem
      simp only [zero_add] at hhas
      refine hhas.congr_fun (fun m => ?_)
      rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp [smul_eq_mul]
    have hsum_even : HasSum (fun m : ℕ => c (2 * m) * z ^ (2 * m)) (Qℂ z) := by
      have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
      refine (hinj.hasSum_iff ?_).mpr hsumQ
      intro n hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exfalso; exact hn ⟨k, by dsimp; omega⟩
      · rw [hc_odd k, zero_mul]
    have hsumG' : HasSum (fun m : ℕ => c (2 * m) * z ^ (2 * m)) (G0 (z ^ 2)) := by
      refine hsumG.congr_fun (fun m => ?_); rw [← pow_mul]
    exact hsumG'.unique hsum_even
  -- Define G1 on V1 := slitPlane ∩ {w | exp((1/2) log w) ∈ Usym}
  let sqC : ℂ → ℂ := fun w => Complex.exp ((1 / 2 : ℂ) * Complex.log w)
  have hsqC_diff : DifferentiableOn ℂ sqC Complex.slitPlane := fun w hw =>
    ((Complex.differentiable_exp _).comp w (((Complex.hasDerivAt_log hw).differentiableAt).const_mul _)).differentiableWithinAt
  have hsqC_sq : ∀ w ∈ Complex.slitPlane, sqC w ^ 2 = w := fun w hw => by
    unfold sqC
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log w) = Complex.log w := by push_cast; ring
    rw [h2, Complex.exp_log (Complex.slitPlane_ne_zero hw)]
  let V1 : Set ℂ := Complex.slitPlane ∩ sqC ⁻¹' Usym
  have hV1_open : IsOpen V1 := hsqC_diff.continuousOn.isOpen_inter_preimage Complex.isOpen_slitPlane hUsym_open
  let G1 : ℂ → ℂ := fun w => Qℂ (sqC w)
  have hG1_diff : DifferentiableOn ℂ G1 V1 := fun w hw =>
    ((hQ_diff.differentiableAt (hUsym_open.mem_nhds hw.2)).comp w
      (hsqC_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hw.1))).differentiableWithinAt
  let V : Set ℂ := Metric.ball (0 : ℂ) (r1 ^ 2) ∪ V1
  let Gℂ : ℂ → ℂ := fun w => if w ∈ Metric.ball (0 : ℂ) (r1 ^ 2) then G0 w else G1 w
  have hG_agree : ∀ w ∈ Metric.ball (0 : ℂ) (r1 ^ 2) ∩ V1, G0 w = G1 w := by
    intro w hw
    have hsq_eq : sqC w ^ 2 = w := hsqC_sq w hw.2.1
    have hnorm_sq : ‖sqC w‖ < r1 := by
      have h1 : ‖sqC w‖ ^ 2 < r1 ^ 2 := by
        rw [← norm_pow, hsq_eq]
        simpa [Metric.mem_ball, dist_zero_right] using hw.1
      have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hr1_pos)] at hrt
    calc G0 w = G0 (sqC w ^ 2) := by rw [hsq_eq]
      _ = Qℂ (sqC w) := hG0_sq (sqC w) hnorm_sq
      _ = G1 w := rfl
  have hsqC_ofReal_pos : ∀ {t : ℝ}, 0 < t → sqC (t : ℂ) = (Real.sqrt t : ℂ) := by
    intro t ht_pos
    unfold sqC
    rw [← Complex.ofReal_log (le_of_lt ht_pos)]
    have h1 : (1 / 2 : ℂ) * (Real.log t : ℂ) = (((1 / 2 : ℝ) * Real.log t : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]; norm_num
    rw [h1, ← Complex.ofReal_exp]
    have h2 : Real.exp ((1 / 2 : ℝ) * Real.log t) = Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht_pos]; ring_nf
    rw [h2]
  refine ⟨V, Gℂ, Wℂ, Metric.isOpen_ball.union hV1_open, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact Or.inl (Metric.mem_ball_self (pow_pos hr1_pos 2))
    · refine Or.inr ⟨?_, ?_⟩
      · rw [Complex.mem_slitPlane_iff]; exact Or.inl (by simpa using ht_pos)
      · show sqC (t : ℂ) ∈ Usym
        rw [hsqC_ofReal_pos ht_pos]
        have hrt_le : Real.sqrt t ≤ M := by
          rw [← Real.sqrt_sq (le_of_lt hM)]; exact Real.sqrt_le_sqrt ht.2
        exact hUsym_cov (Real.sqrt t) ⟨by linarith [Real.sqrt_nonneg t], hrt_le⟩
  · intro w hw
    rcases hw with hw0 | hw1
    · have hev : Gℂ =ᶠ[𝓝 w] G0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw0] with z hz
        dsimp [Gℂ]; rw [if_pos hz]
      exact ((hG0_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw0)).congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : Gℂ =ᶠ[𝓝 w] G1 := by
        filter_upwards [hV1_open.mem_nhds hw1] with z hz
        dsimp [Gℂ]
        split_ifs with hz0
        · exact hG_agree z ⟨hz0, hz⟩
        · rfl
      exact ((hG1_diff.differentiableAt (hV1_open.mem_nhds hw1)).congr_of_eventuallyEq hev).differentiableWithinAt
  · simp only [Gℂ, if_pos (Metric.mem_ball_self (pow_pos hr1_pos 2))]
    have h0 := hG0_sq 0 (by simpa using hr1_pos)
    simpa [hQ_zero] using h0
  · exact hW_deriv_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => hU_cov x hx)
  · intro x hx
    refine ⟨hW_real x hx, hW_diff.differentiableAt (hU_open.mem_nhds (hU_cov x hx)), ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero]
      simp only [Gℂ, if_pos (Metric.mem_ball_self (pow_pos hr1_pos 2))]
      have h0 := hG0_sq 0 (by simpa using hr1_pos)
      simpa [Qℂ] using h0
    · have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
      have hsq_real : sqC ((x ^ 2 : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) := by
        rw [hsqC_ofReal_pos hx2_pos, Real.sqrt_sq_eq_abs]
      have hmem1 : ((x ^ 2 : ℝ) : ℂ) ∈ V1 := by
        refine ⟨by rw [Complex.mem_slitPlane_iff]; exact Or.inl (by rw [Complex.ofReal_re]; exact hx2_pos), ?_⟩
        show sqC ((x ^ 2 : ℝ) : ℂ) ∈ Usym
        rw [hsq_real]
        exact hUsym_cov |x| ⟨by linarith [abs_nonneg x], abs_le.mpr hx⟩
      have hG_eq_G1 : Gℂ ((x ^ 2 : ℝ) : ℂ) = G1 ((x ^ 2 : ℝ) : ℂ) := by
        dsimp [Gℂ]; split_ifs with hb
        · exact hG_agree _ ⟨hb, hmem1⟩
        · rfl
      rw [hG_eq_G1]
      dsimp [G1]
      rw [hsq_real]
      rcases le_or_gt 0 x with hxge | hxlt
      · rw [abs_of_nonneg hxge]
      · rw [abs_of_neg hxlt, Complex.ofReal_neg, hQ_even]

-- ============================================================================
-- 3. Real-analytic extension KExt on (-δ, R + δ), exact identity KExt = K on (0, R + δ),
--    and exact vanishing order k + 1 at u = 0
-- ============================================================================

lemma integral_cos_even_pow_pos (k : ℕ) :
    0 < ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ (2 * k + 2) := by
  have hpi : -Real.pi / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le (le_of_lt hpi)]
  have hcont : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * k + 2)) :=
    Real.continuous_cos.pow _
  -- Lower bound on [-π/4, π/4] where cos θ ≥ 1/2!
  have hsub : Ioc (-Real.pi / 4) (Real.pi / 4) ⊆ Ioc (-Real.pi / 2) (Real.pi / 2) :=
    fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hle1 : ∫ θ in Ioc (-Real.pi / 4) (Real.pi / 4), (Real.cos θ) ^ (2 * k + 2) ≤
      ∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2), (Real.cos θ) ^ (2 * k + 2) := by
    refine setIntegral_mono_set (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
      (Eventually.of_forall hsub)
    refine Eventually.of_forall (fun θ => ?_)
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    exact hev.pow_nonneg _
  have hcos_lb : ∀ θ ∈ Ioc (-Real.pi / 4) (Real.pi / 4), (1 / 2 : ℝ) ^ (2 * k + 2) ≤ (Real.cos θ) ^ (2 * k + 2) := by
    intro θ hθ
    have hcos : 1 / 2 ≤ Real.cos θ := by
      have h1 : Real.cos (Real.pi / 3) ≤ Real.cos θ := by
        rcases le_or_gt 0 θ with h0 | h0
        · exact Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith [hθ.2, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.2, Real.pi_pos])
        · rw [← Real.cos_neg θ]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [hθ.1, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.1, Real.pi_pos])
      rwa [Real.cos_pi_div_three] at h1
    exact pow_le_pow_left₀ (by norm_num) hcos _
  have hle2 : (Real.pi / 2) * (1 / 2 : ℝ) ^ (2 * k + 2) ≤
      ∫ θ in Ioc (-Real.pi / 4) (Real.pi / 4), (Real.cos θ) ^ (2 * k + 2) := by
    have hconst : ∫ _ in Ioc (-Real.pi / 4) (Real.pi / 4), ((1 / 2 : ℝ) ^ (2 * k + 2)) =
        (Real.pi / 2) * (1 / 2 : ℝ) ^ (2 * k + 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]
      ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hcos_lb
  have hpos : 0 < (Real.pi / 2) * (1 / 2 : ℝ) ^ (2 * k + 2) := by positivity
  linarith

lemma iteratedDeriv_pow_at_zero (m j : ℕ) :
    iteratedDeriv j (fun u : ℝ => u ^ m) 0 = if j = m then (m.factorial : ℝ) else 0 := by
  induction j generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    cases m with
    | zero =>
      simp only [pow_zero, Nat.succ_ne_zero, ↓reduceIte]
      have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext (fun _ => deriv_const _ _)
      rw [h0]; simp
    | succ m =>
      have hder : deriv (fun u : ℝ => u ^ (m + 1)) = fun u => ((m + 1 : ℕ) : ℝ) * u ^ m :=
        funext (fun u => (hasDerivAt_pow (m + 1) u).deriv)
      rw [hder, iteratedDeriv_const_mul_field, ih m]
      by_cases hjm : j = m
      · subst hjm; simp [Nat.factorial_succ]
      · simp [hjm]

lemma exists_analytic_KExt {R : ℝ} (hR : 2 ≤ R) :
    ∃ (δ : ℝ) (KExt : ℕ → ℝ → ℝ),
      0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ k : ℕ, AnalyticOnNhd ℝ (KExt k) (Ioo (-δ) (R + δ))) ∧
      (∀ k : ℕ, ∀ u ∈ Ioo (0 : ℝ) (R + δ), KExt k u = K k u) ∧
      (∀ k j : ℕ, j ≤ k → iteratedDeriv j (KExt k) 0 = 0) ∧
      (∀ k : ℕ, 0 < iteratedDeriv (k + 1) (KExt k) 0) := by
  let M : ℝ := Real.sqrt (2 * (R + 1))
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hM_sq : M ^ 2 = 2 * (R + 1) := Real.sq_sqrt (by linarith)
  obtain ⟨V, Gℂ, Wℂ, hV_open, hV_cov, hG_diff, hG0, hW_deriv_cont, hW_prop⟩ := exists_holo_G_on_Icc hM_pos
  -- Thicken the compact real segment [0, 2R + 1] inside open V!
  let Kseg : Set ℂ := ((↑) : ℝ → ℂ) '' Icc (0 : ℝ) (2 * R + 1)
  have hKseg_comp : IsCompact Kseg := isCompact_Icc.image Complex.continuous_ofReal
  have hKseg_sub : Kseg ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact hV_cov t ⟨ht.1, by rw [hM_sq]; linarith [ht.2]⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := hKseg_comp.exists_thickening_subset_open hV_open hKseg_sub
  let δ : ℝ := min (ε / 8) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  let Ω : Set ℂ := {u : ℂ | u.re ∈ Ioo (-δ) (R + δ) ∧ |u.im| < δ}
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      ((isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im)))
  have hmap_in_thick : ∀ u ∈ Ω, ∀ θ : ℝ,
      2 * u * (Real.sin θ : ℂ) ^ 2 ∈ Metric.cthickening (ε / 2) Kseg := by
    intro u hu θ
    let s : ℝ := (Real.sin θ) ^ 2
    have hs0 : 0 ≤ s := sq_nonneg _
    have hs1 : s ≤ 1 := by
      dsimp [s]; have := Real.sin_sq_le_one θ; exact this
    let t : ℝ := max 0 (2 * u.re * s)
    have ht_mem : (t : ℂ) ∈ Kseg := by
      refine ⟨t, ⟨le_max_left _ _, max_le (by linarith) ?_⟩, rfl⟩
      have hu_re : u.re < R + δ := hu.1.2
      have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
      nlinarith
    have hnorm : dist (2 * u * (Real.sin θ : ℂ) ^ 2) (t : ℂ) ≤ ε / 2 := by
      rw [dist_eq_norm]
      have hs_c : (Real.sin θ : ℂ) ^ 2 = (s : ℂ) := by dsimp [s]; push_cast; rfl
      have hre : (2 * u * (Real.sin θ : ℂ) ^ 2 - (t : ℂ)).re = 2 * u.re * s - t := by
        rw [hs_c]; simp [Complex.mul_re]
      have him : (2 * u * (Real.sin θ : ℂ) ^ 2 - (t : ℂ)).im = 2 * u.im * s := by
        rw [hs_c]; simp [Complex.mul_im]
      have hre_abs : |2 * u.re * s - t| ≤ 2 * δ := by
        dsimp [t]
        rcases le_or_gt 0 (2 * u.re * s) with hge | hlt
        · rw [max_eq_right hge, sub_self, abs_zero]; linarith
        · rw [max_eq_left (le_of_lt hlt), sub_zero, abs_of_neg hlt]
          have : -δ < u.re := hu.1.1
          nlinarith
      have him_abs : |2 * u.im * s| ≤ 2 * δ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs0]
        have : |u.im| < δ := hu.2
        nlinarith
      have hbound := Complex.norm_le_abs_re_add_abs_im (2 * u * (Real.sin θ : ℂ) ^ 2 - (t : ℂ))
      rw [hre, him] at hbound
      have hδ8 : δ ≤ ε / 8 := min_le_left _ _
      linarith
    exact Metric.mem_cthickening_of_dist_le _ (t : ℂ) (ε / 2) Kseg ht_mem hnorm
  have hct_sub_V : Metric.cthickening (ε / 2) Kseg ⊆ V :=
    Subset.trans
      (Metric.cthickening_subset_thickening (δ₁ := ⟨ε / 2, by positivity⟩) (by show ε / 2 < ε; linarith) Kseg)
      hε_sub
  -- Bound ‖deriv Gℂ‖ on compact cthickening (ε / 2) Kseg!
  have hct_comp : IsCompact (Metric.cthickening (ε / 2) Kseg) :=
    hKseg_comp.cthickening
  obtain ⟨MG, hMG⟩ := hct_comp.exists_bound_of_continuousOn
    ((hG_diff.deriv hV_open).continuousOn.mono hct_sub_V)
  let Phiℂ : ℕ → ℂ → ℂ := fun k u =>
    (1 / (2 ^ (k + 1) : ℂ)) *
      ∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2),
        Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)
  have hPhi_diff : ∀ k : ℕ, DifferentiableOn ℂ (Phiℂ k) Ω := by
    intro k u0 hu0
    have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc (-Real.pi / 2) (Real.pi / 2)))
      (F := fun u θ => Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2))
      (F' := fun u θ => deriv Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2) * (2 * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2))
      (x₀ := u0) (s := Ω) (bound := fun _ => max MG 0 * 2)
      (hΩ_open.mem_nhds hu0)
      (by
        filter_upwards [hΩ_open.mem_nhds hu0] with u hu
        have hcont : Continuous (fun θ : ℝ => Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)) := by
          have harg : Continuous (fun θ : ℝ => 2 * u * (Real.sin θ : ℂ) ^ 2) :=
            continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2)
          have hGcomp : Continuous (fun θ : ℝ => Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2)) :=
            hG_diff.continuousOn.comp_continuous harg (fun θ => hct_sub_V (hmap_in_thick u hu θ))
          exact hGcomp.mul ((Complex.continuous_ofReal.comp Real.continuous_cos).pow _)
        exact hcont.aestronglyMeasurable)
      (by
        have hcont : Continuous (fun θ : ℝ => Gℂ (2 * u0 * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)) := by
          have harg : Continuous (fun θ : ℝ => 2 * u0 * (Real.sin θ : ℂ) ^ 2) :=
            continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2)
          have hGcomp : Continuous (fun θ : ℝ => Gℂ (2 * u0 * (Real.sin θ : ℂ) ^ 2)) :=
            hG_diff.continuousOn.comp_continuous harg (fun θ => hct_sub_V (hmap_in_thick u0 hu0 θ))
          exact hGcomp.mul ((Complex.continuous_ofReal.comp Real.continuous_cos).pow _)
        exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (by
        have hcont : Continuous (fun θ : ℝ => deriv Gℂ (2 * u0 * (Real.sin θ : ℂ) ^ 2) * (2 * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)) := by
          have harg : Continuous (fun θ : ℝ => 2 * u0 * (Real.sin θ : ℂ) ^ 2) :=
            continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2)
          have hGcomp : Continuous (fun θ : ℝ => deriv Gℂ (2 * u0 * (Real.sin θ : ℂ) ^ 2)) :=
            (hG_diff.deriv hV_open).continuousOn.comp_continuous harg (fun θ => hct_sub_V (hmap_in_thick u0 hu0 θ))
          exact (hGcomp.mul (continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2))).mul
            ((Complex.continuous_ofReal.comp Real.continuous_cos).pow _)
        exact hcont.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _ u hu
        have h1 : ‖deriv Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2)‖ ≤ max MG 0 :=
          le_trans (hMG _ (hmap_in_thick u hu θ)) (le_max_left _ _)
        have h2 : ‖2 * (Real.sin θ : ℂ) ^ 2‖ ≤ 2 := by
          rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          nlinarith [Real.sin_sq_le_one θ]
        have h3 : ‖(Real.cos θ : ℂ) ^ (2 * k + 2)‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
        rw [norm_mul, norm_mul]
        calc ‖deriv Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2)‖ * ‖2 * (Real.sin θ : ℂ) ^ 2‖ * ‖(Real.cos θ : ℂ) ^ (2 * k + 2)‖
            ≤ (max MG 0 * 2) * 1 :=
              mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)) h3 (norm_nonneg _) (by positivity)
          _ = max MG 0 * 2 := mul_one _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _ u hu
        have hGd : HasDerivAt Gℂ (deriv Gℂ (2 * u * (Real.sin θ : ℂ) ^ 2)) (2 * u * (Real.sin θ : ℂ) ^ 2) :=
          (hG_diff.differentiableAt (hV_open.mem_nhds (hct_sub_V (hmap_in_thick u hu θ)))).hasDerivAt
        have hlin : HasDerivAt (fun v : ℂ => 2 * v * (Real.sin θ : ℂ) ^ 2) (2 * (Real.sin θ : ℂ) ^ 2) u := by
          have := ((hasDerivAt_id u).const_mul (2 : ℂ)).mul_const ((Real.sin θ : ℂ) ^ 2)
          simpa [mul_one] using this
        exact (hGd.comp u hlin).mul_const ((Real.cos θ : ℂ) ^ (2 * k + 2)))
    exact (hdiff_int.2.const_mul (1 / (2 ^ (k + 1) : ℂ))).differentiableAt.differentiableWithinAt
  let PhiR : ℕ → ℝ → ℝ := fun k u => (Phiℂ k (u : ℂ)).re
  let KExt : ℕ → ℝ → ℝ := fun k u => u ^ (k + 1) * PhiR k u
  have hPhiR_ana : ∀ k : ℕ, AnalyticOnNhd ℝ (PhiR k) (Ioo (-δ) (R + δ)) := by
    intro k u hu
    have huΩ : (u : ℂ) ∈ Ω := ⟨by simpa using hu, by simpa using hδ_pos⟩
    have hC : AnalyticAt ℂ (Phiℂ k) (u : ℂ) := ((hPhi_diff k).analyticOnNhd hΩ_open) (u : ℂ) huΩ
    exact (Complex.reCLM.analyticAt _).comp ((hC.restrictScalars).comp (Complex.ofRealCLM.analyticAt u))
  have hKExt_ana : ∀ k : ℕ, AnalyticOnNhd ℝ (KExt k) (Ioo (-δ) (R + δ)) := fun k u hu =>
    (analyticAt_id.pow (k + 1)).mul (hPhiR_ana k u hu)
  -- Value of PhiR k 0 > 0!
  have hPhiR0_pos : ∀ k : ℕ, 0 < PhiR k 0 := by
    intro k
    dsimp [PhiR, Phiℂ]
    simp only [mul_zero, zero_mul, hG0, one_mul]
    have hpull : ∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2), ((Real.cos θ : ℂ) ^ (2 * k + 2)) =
        ((∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2), (Real.cos θ) ^ (2 * k + 2) : ℝ) : ℂ) := by
      have hfn : (fun θ : ℝ => (Real.cos θ : ℂ) ^ (2 * k + 2)) =
          fun θ => Complex.ofRealCLM ((Real.cos θ) ^ (2 * k + 2)) :=
        funext (fun θ => by simp [Complex.ofRealCLM_apply])
      rw [hfn]
      exact Complex.ofRealCLM.integral_comp_comm
        ((Real.continuous_cos.pow _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [hpull]
    have hreal : ((1 / (2 ^ (k + 1) : ℂ)) * ((∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2), (Real.cos θ) ^ (2 * k + 2) : ℝ) : ℂ)).re =
        (1 / (2 ^ (k + 1) : ℝ)) * ∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2), (Real.cos θ) ^ (2 * k + 2) := by
      have hcast : (1 / (2 ^ (k + 1) : ℂ)) = ((1 / (2 ^ (k + 1) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hreal, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)]
    exact mul_pos (by positivity) (integral_cos_even_pow_pos k)
  -- Agreement KExt k u = K k u for u ∈ (0, R + δ)!
  have hKExt_eq : ∀ k : ℕ, ∀ u ∈ Ioo (0 : ℝ) (R + δ), KExt k u = K k u := by
    intro k u hu
    have hu_pos : 0 < u := hu.1
    have h2u_lt : Real.sqrt (2 * u) < M := by
      dsimp [M]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith [hu.2, hδ_le_half])
    -- Step A: On Ioo (-M) M, WR has real derivative (deriv Wℂ x).re and (deriv Wℂ x).im = 0!
    have hWR_deriv : ∀ x ∈ Ioo (-M) M,
        HasDerivAt WR (deriv Wℂ (x : ℂ)).re x ∧ (deriv Wℂ (x : ℂ)).im = 0 := by
      intro x hx
      have hW_at : HasDerivAt Wℂ (deriv Wℂ (x : ℂ)) (x : ℂ) :=
        (hW_prop x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).2.1.hasDerivAt
      have hcomp_R : HasDerivAt (fun t : ℝ => Wℂ (t : ℂ)) (deriv Wℂ (x : ℂ)) x :=
        hW_at.comp_ofReal
      have hev : (fun t : ℝ => Wℂ (t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ => (WR t : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact (hW_prop t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).1
      have hWR_C : HasDerivAt (fun t : ℝ => (WR t : ℂ)) (deriv Wℂ (x : ℂ)) x :=
        hcomp_R.congr_of_eventuallyEq hev.symm
      have hre : HasDerivAt WR (deriv Wℂ (x : ℂ)).re x := by
        have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hWR_C
        simpa [Function.comp_def, Complex.reCLM_apply] using this
      have him_d : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv Wℂ (x : ℂ)).im x := by
        have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hWR_C
        simpa [Function.comp_def, Complex.imCLM_apply] using this
      have him0 : (deriv Wℂ (x : ℂ)).im = 0 := him_d.unique (hasDerivAt_const x (0 : ℝ))
      exact ⟨hre, him0⟩
    -- Step B: Change variables w = WR (√(2u) * sin θ) on [-π/2, π/2] in K k u!
    let f : ℝ → ℝ := fun θ => WR (Real.sqrt (2 * u) * Real.sin θ)
    let f' : ℝ → ℝ := fun θ => (deriv Wℂ ((Real.sqrt (2 * u) * Real.sin θ : ℝ) : ℂ)).re * (Real.sqrt (2 * u) * Real.cos θ)
    let g : ℝ → ℝ := fun w => Real.exp (-w) * ((u - hFun w) ^ k * Real.sqrt (u - hFun w))
    have hf_arg_in : ∀ θ : ℝ, Real.sqrt (2 * u) * Real.sin θ ∈ Ioo (-M) M := by
      intro θ
      have hs := Real.abs_sin_le_one θ
      have hrt_nn : 0 ≤ Real.sqrt (2 * u) := Real.sqrt_nonneg _
      have habs : |Real.sqrt (2 * u) * Real.sin θ| ≤ Real.sqrt (2 * u) := by
        rw [abs_mul, abs_of_nonneg hrt_nn]; nlinarith
      rw [abs_le] at habs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hf_deriv : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2), HasDerivAt f (f' θ) θ := by
      intro θ _
      have hsin : HasDerivAt (fun t : ℝ => Real.sqrt (2 * u) * Real.sin t) (Real.sqrt (2 * u) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul (Real.sqrt (2 * u))
      exact (hWR_deriv _ (hf_arg_in θ)).1.comp θ hsin
    have hf'_cont : ContinuousOn f' (Set.uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      have harg_cont : Continuous (fun θ : ℝ => Real.sqrt (2 * u) * Real.sin θ) :=
        continuous_const.mul Real.continuous_sin
      have hd_cont : Continuous (fun θ : ℝ => (deriv Wℂ ((Real.sqrt (2 * u) * Real.sin θ : ℝ) : ℂ)).re) :=
        Complex.continuous_re.comp (hW_deriv_cont.comp_continuous harg_cont
          (fun θ => ⟨le_of_lt (hf_arg_in θ).1, le_of_lt (hf_arg_in θ).2⟩))
      exact (hd_cont.mul (continuous_const.mul Real.continuous_cos)).continuousOn
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp continuous_neg).mul
        (((continuous_const.sub hFun_continuous).pow k).mul
          (Real.continuous_sqrt.comp (continuous_const.sub hFun_continuous)))
    have hch := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont.continuousOn
    have hf_lo : f (-Real.pi / 2) = wMinus u := by
      dsimp [f]
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one]
      have hneg : -Real.sqrt (2 * u) < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))
      unfold WR; rw [if_pos hneg, neg_sq, Real.sq_sqrt (by linarith)]
      congr 1; ring
    have hf_hi : f (Real.pi / 2) = wPlus u := by
      dsimp [f]
      rw [Real.sin_pi_div_two, mul_one]
      have hpos : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.mpr (by linarith)
      unfold WR; rw [if_neg (not_lt.mpr (le_of_lt hpos)), if_pos hpos, Real.sq_sqrt (by linarith)]
      congr 1; ring
    rw [hf_lo, hf_hi] at hch
    -- Simplify (g ∘ f) θ * f' θ on [-π/2, π/2]!
    let p : ℝ → ℝ := fun θ =>
      Real.exp (-WR (Real.sqrt (2 * u) * Real.sin θ)) *
        (deriv Wℂ ((Real.sqrt (2 * u) * Real.sin θ : ℝ) : ℂ)).re *
        (Real.cos θ) ^ (2 * k + 2)
    have hint_eq : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (g ∘ f) θ * f' θ =
        (Real.sqrt 2 * u ^ (k + 1)) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), p θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2), neg_div] at hθ
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hh : hFun (f θ) = u * (Real.sin θ) ^ 2 := by
        have hsq := psiR_sq (f θ)
        rw [psiR_WR] at hsq
        rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
        linarith
      have husub : u - hFun (f θ) = u * (Real.cos θ) ^ 2 := by
        rw [hh]; have := Real.sin_sq_add_cos_sq θ; nlinarith
      have hrt_sub : Real.sqrt (u - hFun (f θ)) = Real.sqrt u * Real.cos θ := by
        rw [husub, Real.sqrt_mul (le_of_lt hu_pos), Real.sqrt_sq hcos_nn]
      have hrt_2u : Real.sqrt (2 * u) = Real.sqrt 2 * Real.sqrt u := Real.sqrt_mul (by norm_num) u
      have hrt_u_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
      dsimp [Function.comp_def, g, f, f', p]
      rw [hrt_sub, husub, hrt_2u, mul_pow, pow_succ u k, pow_add (Real.cos θ) (2 * k) 2, pow_mul (Real.cos θ) 2 k]
      linear_combination
        (Real.exp (-WR (Real.sqrt 2 * Real.sqrt u * Real.sin θ)) *
          (deriv Wℂ ((Real.sqrt 2 * Real.sqrt u * Real.sin θ : ℝ) : ℂ)).re *
          u ^ k * (Real.cos θ ^ 2) ^ k * Real.cos θ ^ 2 * Real.sqrt 2) * hrt_u_sq
    have hK_p : K k u = (1 / (2 ^ (k + 1) : ℝ)) * u ^ (k + 1) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), p θ := by
      unfold K
      change (1 / (2 ^ (k + 1) * Real.sqrt 2)) * ∫ w in wMinus u..wPlus u, g w = _
      rw [← hch, hint_eq]
      have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h2k : (2 ^ (k + 1) : ℝ) ≠ 0 := by positivity
      field_simp [hrt2, h2k]
    -- Step C: Average p(θ) with p(-θ) and match (Gℂ (2 u sin² θ) * cos^(2k+2) θ).re!
    have hp_cont : Continuous p := by
      have harg_cont : Continuous (fun θ : ℝ => Real.sqrt (2 * u) * Real.sin θ) :=
        continuous_const.mul Real.continuous_sin
      have hd_cont : Continuous (fun θ : ℝ => (deriv Wℂ ((Real.sqrt (2 * u) * Real.sin θ : ℝ) : ℂ)).re) :=
        Complex.continuous_re.comp (hW_deriv_cont.comp_continuous harg_cont
          (fun θ => ⟨le_of_lt (hf_arg_in θ).1, le_of_lt (hf_arg_in θ).2⟩))
      exact ((Real.continuous_exp.comp (WR_continuous.comp harg_cont).neg).mul hd_cont).mul
        (Real.continuous_cos.pow _)
    have hp_neg : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), p (-θ) = ∫ θ in (-Real.pi / 2)..(Real.pi / 2), p θ := by
      have := intervalIntegral.integral_comp_neg p (a := -Real.pi / 2) (b := Real.pi / 2)
      have h1 : -(-Real.pi / 2) = Real.pi / 2 := by ring
      have h2 : -(Real.pi / 2) = -Real.pi / 2 := by ring
      rwa [h1, h2] at this
    have hp_avg : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), p θ =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (1 / 2 : ℝ) * (p θ + p (-θ)) := by
      have hp_neg_int : IntervalIntegrable (fun θ => p (-θ)) volume (-Real.pi / 2) (Real.pi / 2) :=
        (hp_cont.comp continuous_neg).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hp_cont.intervalIntegrable _ _) hp_neg_int, hp_neg]; ring
    have hre_match : ∀ θ : ℝ,
        (Gℂ (2 * (u : ℂ) * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)).re =
          (1 / 2 : ℝ) * (p θ + p (-θ)) := by
      intro θ
      let x : ℝ := Real.sqrt (2 * u) * Real.sin θ
      have hx_in : x ∈ Ioo (-M) M := hf_arg_in θ
      have hx_cc : x ∈ Icc (-M) M := ⟨le_of_lt hx_in.1, le_of_lt hx_in.2⟩
      have hnx_in : -x ∈ Ioo (-M) M := ⟨by linarith [hx_in.2], by linarith [hx_in.1]⟩
      have hnx_cc : -x ∈ Icc (-M) M := ⟨le_of_lt hnx_in.1, le_of_lt hnx_in.2⟩
      have hx2 : ((x ^ 2 : ℝ) : ℂ) = 2 * (u : ℂ) * (Real.sin θ : ℂ) ^ 2 := by
        dsimp [x]; rw [mul_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
      rw [← hx2, (hW_prop x hx_cc).2.2]
      have hWx : Wℂ (x : ℂ) = (WR x : ℂ) := (hW_prop x hx_cc).1
      have hWnx : Wℂ (-(x : ℂ)) = (WR (-x) : ℂ) := by
        rw [← Complex.ofReal_neg]; exact (hW_prop (-x) hnx_cc).1
      have hdWx : deriv Wℂ (x : ℂ) = ((deriv Wℂ (x : ℂ)).re : ℂ) :=
        Complex.ext rfl (by simp [(hWR_deriv x hx_in).2])
      have hdWnx : deriv Wℂ (-(x : ℂ)) = ((deriv Wℂ (-(x : ℂ))).re : ℂ) := by
        have him : (deriv Wℂ (-(x : ℂ))).im = 0 := by
          rw [← Complex.ofReal_neg]; exact (hWR_deriv (-x) hnx_in).2
        exact Complex.ext rfl (by simp [him])
      have hcos_eq : (Real.cos θ : ℂ) ^ (2 * k + 2) = (((Real.cos θ) ^ (2 * k + 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hWx, hWnx, hdWx, hdWnx, hcos_eq]
      have hexp1 : Complex.exp (-(WR x : ℂ)) = (Real.exp (-WR x) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_exp]
      have hexp2 : Complex.exp (-(WR (-x) : ℂ)) = (Real.exp (-WR (-x)) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_exp]
      rw [hexp1, hexp2]
      have hcast_all : ((1 / 2 : ℂ) * ((Real.exp (-WR x) : ℂ) * ((deriv Wℂ (x : ℂ)).re : ℂ) +
            (Real.exp (-WR (-x)) : ℂ) * ((deriv Wℂ (-(x : ℂ))).re : ℂ)) * (((Real.cos θ) ^ (2 * k + 2) : ℝ) : ℂ)) =
          (((1 / 2 : ℝ) * (Real.exp (-WR x) * (deriv Wℂ (x : ℂ)).re +
            Real.exp (-WR (-x)) * (deriv Wℂ (-(x : ℂ))).re) * (Real.cos θ) ^ (2 * k + 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast_all, Complex.ofReal_re]
      dsimp [p, x]
      rw [Real.sin_neg, Real.cos_neg]
      have harg_neg : Real.sqrt (2 * u) * -Real.sin θ = -(Real.sqrt (2 * u) * Real.sin θ) := by ring
      rw [harg_neg, Complex.ofReal_neg]
      ring
    -- Match PhiR k u with (1 / 2^(k+1)) * ∫ p!
    have hPhi_eq : PhiR k u = (1 / (2 ^ (k + 1) : ℝ)) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), p θ := by
      dsimp [PhiR, Phiℂ]
      have hcast_c : (1 / (2 ^ (k + 1) : ℂ)) = ((1 / (2 ^ (k + 1) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have huΩ : (u : ℂ) ∈ Ω := ⟨by simpa using ⟨by linarith [hu.1], hu.2⟩, by simpa using hδ_pos⟩
      have hintC : IntegrableOn (fun θ : ℝ => Gℂ (2 * (u : ℂ) * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2))
          (Ioc (-Real.pi / 2) (Real.pi / 2)) volume := by
        have harg : Continuous (fun θ : ℝ => 2 * (u : ℂ) * (Real.sin θ : ℂ) ^ 2) :=
          continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2)
        have hcont : Continuous (fun θ : ℝ => Gℂ (2 * (u : ℂ) * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)) :=
          (hG_diff.continuousOn.comp_continuous harg (fun θ => hct_sub_V (hmap_in_thick (u : ℂ) huΩ θ))).mul
            ((Complex.continuous_ofReal.comp Real.continuous_cos).pow _)
        exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hre_int : (∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2),
          Gℂ (2 * (u : ℂ) * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)).re =
          ∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2),
            (Gℂ (2 * (u : ℂ) * (Real.sin θ : ℂ) ^ 2) * (Real.cos θ : ℂ) ^ (2 * k + 2)).re := by
        exact (Complex.reCLM.integral_comp_comm hintC).symm
      rw [hre_int, hp_avg, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)]
      exact setIntegral_congr_fun measurableSet_Ioc (fun θ _ => hre_match θ)
    dsimp [KExt]
    rw [hPhi_eq, hK_p]; ring
  -- Exact vanishing order k + 1 at u = 0 via Leibniz rule!
  have hvanish : ∀ k j : ℕ, j ≤ k → iteratedDeriv j (KExt k) 0 = 0 := by
    intro k j hjk
    have hcd1 : ContDiffAt ℝ j (fun u : ℝ => u ^ (k + 1)) 0 := (analyticAt_id.pow (k + 1)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℝ j (PhiR k) 0 :=
      (hPhiR_ana k 0 ⟨by linarith, by linarith⟩).contDiffAt.of_le le_top
    change iteratedDeriv j (fun u => u ^ (k + 1) * PhiR k u) 0 = 0
    rw [iteratedDeriv_fun_mul hcd1 hcd2]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hile : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iteratedDeriv_pow_at_zero (k + 1) i, if_neg (by omega)]; ring
  have hlead_pos : ∀ k : ℕ, 0 < iteratedDeriv (k + 1) (KExt k) 0 := by
    intro k
    have hcd1 : ContDiffAt ℝ (k + 1) (fun u : ℝ => u ^ (k + 1)) 0 := (analyticAt_id.pow (k + 1)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℝ (k + 1) (PhiR k) 0 :=
      (hPhiR_ana k 0 ⟨by linarith, by linarith⟩).contDiffAt.of_le le_top
    change 0 < iteratedDeriv (k + 1) (fun u => u ^ (k + 1) * PhiR k u) 0
    rw [iteratedDeriv_fun_mul hcd1 hcd2, Finset.sum_eq_single (k + 1)]
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
        iteratedDeriv_pow_at_zero, ↓reduceIte]
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (hPhiR0_pos k)
    · intro i hi hne
      rw [iteratedDeriv_pow_at_zero (k + 1) i, if_neg hne]; ring
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))
  exact ⟨δ, KExt, hδ_pos, hδ_le_half, hKExt_ana, hKExt_eq, hvanish, hlead_pos⟩

-- ============================================================================
-- 4. Compactness + Rolle uniform zero bound on [0, R]
-- ============================================================================

lemma rolle_iteratedDeriv_on_Ioo {a b : ℝ} (m : ℕ) :
    ∀ {f : ℝ → ℝ}, ContDiffOn ℝ m f (Ioo a b) →
      (∀ u ∈ Ioo a b, iteratedDeriv m f u ≠ 0) →
      ({u ∈ Ioo a b | f u = 0}).Finite ∧ ({u ∈ Ioo a b | f u = 0}).ncard ≤ m := by
  induction m with
  | zero =>
    intro f _ hne
    have hempty : {u ∈ Ioo a b | f u = 0} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu; simpa [iteratedDeriv_zero] using hne u hu
    rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
  | succ m ih =>
    intro f hcd hne
    have hcd' : ContDiffOn ℝ m (deriv f) (Ioo a b) := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hcd
      exact hcd.2.2
    have hne' : ∀ u ∈ Ioo a b, iteratedDeriv m (deriv f) u ≠ 0 := fun u hu => by
      rw [← iteratedDeriv_succ']; exact hne u hu
    have ⟨hfin_d, hcard_d⟩ := ih hcd' hne'
    have hcd1 : ContDiffOn ℝ 1 f (Ioo a b) := hcd.of_le (by norm_cast; omega)
    have hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ f u := fun u hu =>
      (hcd1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hu)
    exact rolle_zero_ncard_le (convex_Ioo a b) hcd.continuousOn hdiff hfin_d hcard_d

lemma continuousOn_iteratedDeriv_of_contDiffOn {s : Set ℝ} (hs : IsOpen s) :
    ∀ (j : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ j f s → ContinuousOn (iteratedDeriv j f) s := by
  intro j
  induction j with
  | zero =>
    intro f hf; simpa [iteratedDeriv_zero] using hf.continuousOn
  | succ j ih =>
    intro f hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs] at hf
    have hc := ih hf.2.2
    refine hc.congr (fun x _ => ?_)
    rw [iteratedDeriv_succ']

lemma ncard_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set ℝ) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [heq]
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)

theorem compact_zero_bound (n : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    ∃ M : ℕ, ∀ α : Fin (n + 1) → ℝ, α ≠ 0 →
      ({u ∈ Ioo (0 : ℝ) R | ∑ k : Fin (n + 1), α k * K k.val u = 0}).Finite ∧
      ({u ∈ Ioo (0 : ℝ) R | ∑ k : Fin (n + 1), α k * K k.val u = 0}).ncard ≤ M := by
  classical
  obtain ⟨δ, KExt, hδ_pos, _, hKExt_ana, hKExt_eq, hvanish, hlead_pos⟩ := exists_analytic_KExt hR
  let FExt : (Fin (n + 1) → ℝ) → ℝ → ℝ := fun α u => ∑ k : Fin (n + 1), α k * KExt k.val u
  have hFExt_ana : ∀ α, AnalyticOnNhd ℝ (FExt α) (Ioo (-δ) (R + δ)) := fun α u hu =>
    Finset.analyticAt_fun_sum Finset.univ (fun k _ => analyticAt_const.mul (hKExt_ana k.val u hu))
  -- Non-flatness at every (α, u0) with α ≠ 0 and u0 ∈ [0, R]!
  have hnonflat : ∀ (α : Fin (n + 1) → ℝ), α ≠ 0 → ∀ u0 ∈ Icc (0 : ℝ) R,
      ∃ j : ℕ, iteratedDeriv j (FExt α) u0 ≠ 0 := by
    intro α hα u0 hu0
    by_contra hall
    push Not at hall
    have hu0_in : u0 ∈ Ioo (-δ) (R + δ) := ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
    have hfp := (hFExt_ana α u0 hu0_in).hasFPowerSeriesAt
    have hp0 : FormalMultilinearSeries.ofScalars ℝ
        (fun m => iteratedDeriv m (FExt α) u0 / (m.factorial : ℝ)) = 0 := by
      ext m
      simp [FormalMultilinearSeries.ofScalars, hall m]
    rw [hp0] at hfp
    have hev0 : FExt α =ᶠ[𝓝 u0] 0 := hfp.eventually_eq_zero
    have hzero_on : Set.EqOn (FExt α) 0 (Ioo (-δ) (R + δ)) :=
      (hFExt_ana α).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioo _ _).isPreconnected hu0_in hev0
    have h0_in : (0 : ℝ) ∈ Ioo (-δ) (R + δ) := ⟨by linarith, by linarith⟩
    have hF0_ev : FExt α =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_in] with t ht
      exact hzero_on ht
    have hex : ∃ m : ℕ, ∃ hm : m < n + 1, α ⟨m, hm⟩ ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hα; ext k; exact hno k.val k.isLt
    let m0 : ℕ := Nat.find hex
    have hm0_spec : ∃ hm : m0 < n + 1, α ⟨m0, hm⟩ ≠ 0 := Nat.find_spec hex
    rcases hm0_spec with ⟨hm0_lt, hα_m0⟩
    have hm0_min : ∀ k : Fin (n + 1), k.val < m0 → α k = 0 := by
      intro k hk
      by_contra hne
      exact Nat.find_min hex hk ⟨k.isLt, hne⟩
    have hder_zero : iteratedDeriv (m0 + 1) (FExt α) 0 = 0 := by
      rw [hF0_ev.iteratedDeriv_eq (m0 + 1)]; simp
    have hder_sum : iteratedDeriv (m0 + 1) (FExt α) 0 =
        ∑ k : Fin (n + 1), α k * iteratedDeriv (m0 + 1) (KExt k.val) 0 := by
      dsimp [FExt]
      rw [iteratedDeriv_fun_sum (I := Finset.univ) (fun k _ =>
        ((analyticAt_const.mul (hKExt_ana k.val 0 h0_in)).contDiffAt.of_le le_top))]
      refine Finset.sum_congr rfl (fun k _ => iteratedDeriv_const_mul_field (α k) (KExt k.val))
    have hsingle : ∑ k : Fin (n + 1), α k * iteratedDeriv (m0 + 1) (KExt k.val) 0 =
        α ⟨m0, hm0_lt⟩ * iteratedDeriv (m0 + 1) (KExt m0) 0 := by
      rw [Finset.sum_eq_single ⟨m0, hm0_lt⟩]
      · intro k _ hkne
        have hval_ne : k.val ≠ m0 := fun heq => hkne (Fin.ext heq)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · rw [hm0_min k hlt, zero_mul]
        · rw [hvanish k.val (m0 + 1) hgt, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
    rw [hder_sum, hsingle] at hder_zero
    exact mul_ne_zero hα_m0 (ne_of_gt (hlead_pos m0)) hder_zero
  -- Unit sphere S_n = {α : Fin (n + 1) → ℝ | ∑ k, α k ^ 2 = 1} is compact!
  let Sn : Set (Fin (n + 1) → ℝ) := {α | ∑ k : Fin (n + 1), α k ^ 2 = 1}
  have hSn_comp : IsCompact Sn := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨?_, ?_⟩
    · exact isClosed_eq (continuous_finsetSum Finset.univ (fun k _ => (continuous_apply k).pow 2)) continuous_const
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun α hα => ?_⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      rw [Real.norm_eq_abs]
      have hsq : α k ^ 2 ≤ 1 := by
        have hle : α k ^ 2 ≤ ∑ j : Fin (n + 1), α j ^ 2 :=
          Finset.single_le_sum (f := fun j => α j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        linarith [Set.mem_ofPred_eq.mp hα]
      nlinarith [sq_abs (α k), abs_nonneg (α k)]
  have hprod_comp : IsCompact (Sn ×ˢ Icc (0 : ℝ) R) := hSn_comp.prod isCompact_Icc
  have hbox : ∀ p : (Fin (n + 1) → ℝ) × ℝ, p ∈ Sn ×ˢ Icc (0 : ℝ) R →
      ∃ (j : ℕ) (U : Set (Fin (n + 1) → ℝ)) (a b : ℝ),
        IsOpen U ∧ p.1 ∈ U ∧ a < p.2 ∧ p.2 < b ∧ Ioo a b ⊆ Ioo (-δ) (R + δ) ∧
        ∀ β ∈ U, ∀ u ∈ Ioo a b, iteratedDeriv j (FExt β) u ≠ 0 := by
    rintro ⟨α, u0⟩ ⟨hα_S, hu0⟩
    have hα_ne : α ≠ 0 := by
      intro h0; subst h0
      simp [Sn] at hα_S
    obtain ⟨j, hj⟩ := hnonflat α hα_ne u0 hu0
    let Gj : (Fin (n + 1) → ℝ) × ℝ → ℝ := fun q =>
      ∑ k : Fin (n + 1), q.1 k * iteratedDeriv j (KExt k.val) q.2
    have hGj_eq : ∀ β u, u ∈ Ioo (-δ) (R + δ) → iteratedDeriv j (FExt β) u = Gj (β, u) := by
      intro β u hu
      dsimp [FExt, Gj]
      rw [iteratedDeriv_fun_sum (I := Finset.univ) (fun k _ =>
        ((analyticAt_const.mul (hKExt_ana k.val u hu)).contDiffAt.of_le le_top))]
      refine Finset.sum_congr rfl (fun k _ => iteratedDeriv_const_mul_field (β k) (KExt k.val))
    have hGj_cont : ContinuousOn Gj (univ ×ˢ Ioo (-δ) (R + δ)) := by
      refine continuousOn_finsetSum Finset.univ (fun k _ => ?_)
      have h1 : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => q.1 k) (univ ×ˢ Ioo (-δ) (R + δ)) :=
        ((continuous_apply k).comp continuous_fst).continuousOn
      have hcd_k : ContDiffOn ℝ j (KExt k.val) (Ioo (-δ) (R + δ)) :=
        fun u hu => ((hKExt_ana k.val u hu).contDiffAt.of_le le_top).contDiffWithinAt
      have h2 : ContinuousOn (iteratedDeriv j (KExt k.val)) (Ioo (-δ) (R + δ)) :=
        continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioo j hcd_k
      exact h1.mul (h2.comp continuous_snd.continuousOn (fun _ hq => hq.2))
    have hu0_in : u0 ∈ Ioo (-δ) (R + δ) := ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
    have hGj_ne : Gj (α, u0) ≠ 0 := by rwa [← hGj_eq α u0 hu0_in]
    have hopen_ne : IsOpen ((univ ×ˢ Ioo (-δ) (R + δ)) ∩ Gj ⁻¹' ({0}ᶜ : Set ℝ)) :=
      hGj_cont.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) isOpen_compl_singleton
    have hmem_ne : (α, u0) ∈ (univ ×ˢ Ioo (-δ) (R + δ)) ∩ Gj ⁻¹' ({0}ᶜ : Set ℝ) :=
      ⟨Set.mk_mem_prod (mem_univ _) hu0_in, hGj_ne⟩
    rw [isOpen_prod_iff] at hopen_ne
    obtain ⟨U, V, hU_open, hV_open, hαU, hu0V, hUV_sub⟩ := hopen_ne α u0 hmem_ne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open u0 hu0V
    refine ⟨j, U, u0 - r, u0 + r, hU_open, hαU, by linarith, by linarith, ?_, ?_⟩
    · intro u hu
      have huV : u ∈ V := hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      exact (hUV_sub (Set.mk_mem_prod hαU huV)).1.2
    · intro β hβ u hu
      have huV : u ∈ V := hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      have hmem := hUV_sub (Set.mk_mem_prod hβ huV)
      rw [hGj_eq β u hmem.1.2]
      exact hmem.2
  choose jF UF aF bF hU_open hα_mem ha_lt hb_lt hI_sub hne_box using
    fun p : (Sn ×ˢ Icc (0 : ℝ) R) => hbox p.1 p.2
  let openBox : (Sn ×ˢ Icc (0 : ℝ) R) → Set ((Fin (n + 1) → ℝ) × ℝ) :=
    fun p => UF p ×ˢ Ioo (aF p) (bF p)
  have hcov : Sn ×ˢ Icc (0 : ℝ) R ⊆ ⋃ p, openBox p := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ⟨hα_mem ⟨q, hq⟩, ha_lt ⟨q, hq⟩, hb_lt ⟨q, hq⟩⟩⟩
  obtain ⟨t, ht_cov⟩ := hprod_comp.elim_finite_subcover openBox
    (fun p => (hU_open p).prod isOpen_Ioo) hcov
  refine ⟨∑ p ∈ t, jF p, fun α hα => ?_⟩
  let normSq : ℝ := ∑ k : Fin (n + 1), α k ^ 2
  have hnormSq_pos : 0 < normSq := by
    have hex : ∃ k : Fin (n + 1), α k ≠ 0 := by
      by_contra hno; push Not at hno; apply hα; ext k; exact hno k
    rcases hex with ⟨k0, hk0⟩
    have hle : α k0 ^ 2 ≤ normSq :=
      Finset.single_le_sum (f := fun k => α k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k0)
    linarith [sq_pos_of_ne_zero hk0]
  let c : ℝ := (Real.sqrt normSq)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hnormSq_pos)
  let β : Fin (n + 1) → ℝ := fun k => c * α k
  have hβ_Sn : β ∈ Sn := by
    show ∑ k : Fin (n + 1), (c * α k) ^ 2 = 1
    have hpull : ∑ k : Fin (n + 1), (c * α k) ^ 2 = c ^ 2 * normSq := by
      dsimp [normSq]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hpull]
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (le_of_lt hnormSq_pos), inv_mul_cancel₀ (ne_of_gt hnormSq_pos)]
  have hsub_union : {u ∈ Ioo (0 : ℝ) R | ∑ k : Fin (n + 1), α k * K k.val u = 0} ⊆
      ⋃ p ∈ t.filter (fun p => β ∈ UF p), {u ∈ Ioo (aF p) (bF p) | FExt β u = 0} := by
    intro u ⟨hu, hz⟩
    have hu_cc : u ∈ Icc (0 : ℝ) R := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hmem_cov := ht_cov (Set.mk_mem_prod hβ_Sn hu_cc)
    rw [Set.mem_iUnion₂] at hmem_cov ⊢
    rcases hmem_cov with ⟨p, hpt, hβp, hup⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨hpt, hβp⟩, hup, ?_⟩
    have hF_eq : FExt β u = c * ∑ k : Fin (n + 1), α k * K k.val u := by
      dsimp [FExt, β]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hKExt_eq k.val u ⟨hu.1, lt_trans hu.2 (by linarith)⟩]; ring
    rw [hF_eq, hz, mul_zero]
  have hpiece : ∀ p ∈ t.filter (fun p => β ∈ UF p),
      ({u ∈ Ioo (aF p) (bF p) | FExt β u = 0}).Finite ∧
      ({u ∈ Ioo (aF p) (bF p) | FExt β u = 0}).ncard ≤ jF p := by
    intro p hp
    have hβp : β ∈ UF p := (Finset.mem_filter.mp hp).2
    have hcd_p : ContDiffOn ℝ (jF p) (FExt β) (Ioo (aF p) (bF p)) :=
      fun u hu => ((hFExt_ana β u (hI_sub p hu)).contDiffAt.of_le le_top).contDiffWithinAt
    exact rolle_iteratedDeriv_on_Ioo (jF p) hcd_p (hne_box p β hβp)
  have hunion_fin : (⋃ p ∈ t.filter (fun p => β ∈ UF p), {u ∈ Ioo (aF p) (bF p) | FExt β u = 0}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun p hp => (hpiece p hp).1)
  have hunion_card : (⋃ p ∈ t.filter (fun p => β ∈ UF p), {u ∈ Ioo (aF p) (bF p) | FExt β u = 0}).ncard ≤
      ∑ p ∈ t, jF p := by
    have h1 := ncard_biUnion_finset_le (t.filter (fun p => β ∈ UF p))
      (fun p => {u ∈ Ioo (aF p) (bF p) | FExt β u = 0})
    have h2 : ∑ p ∈ t.filter (fun p => β ∈ UF p), ({u ∈ Ioo (aF p) (bF p) | FExt β u = 0}).ncard ≤
        ∑ p ∈ t.filter (fun p => β ∈ UF p), jF p :=
      Finset.sum_le_sum (fun p hp => (hpiece p hp).2)
    have h3 : ∑ p ∈ t.filter (fun p => β ∈ UF p), jF p ≤ ∑ p ∈ t, jF p :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact le_trans h1 (le_trans h2 h3)
  exact ⟨hunion_fin.subset hsub_union, le_trans (Set.ncard_le_ncard hsub_union hunion_fin) hunion_card⟩

-- ============================================================================
-- 5. Main Theorem: OMA.S_mo_157966.main
-- ============================================================================

theorem main_proof : type_of% @OMA.S_mo_157966.main := by
  intro n
  obtain ⟨R, hR, hlarge⟩ := large_u_zero_bound n
  obtain ⟨M, hcompact⟩ := compact_zero_bound n hR
  refine ⟨M + (2 * n + 1) + 2, fun P Q hP hQ => ?_⟩
  obtain ⟨α, hα_eq⟩ := abelianIntegral_eq_sum_J hP hQ
  by_cases hα : α = 0
  · left
    have hIoo : ∀ c ∈ Ioo (0 : ℝ) (1 / 2), OMA.S_mo_157966.abelianIntegral P Q c = 0 := by
      intro c hc; rw [hα_eq c hc, hα]; simp
    intro c hc
    rcases eq_or_lt_of_le hc.1 with rfl | hc0
    · exact abelianIntegral_zero_of_eq_zero_Ioo P Q hIoo
    · rcases eq_or_lt_of_le hc.2 with rfl | hc1
      · exact abelianIntegral_half P Q
      · exact hIoo c ⟨hc0, hc1⟩
  · right
    have ⟨hfin_L, hcard_L⟩ := hlarge α hα
    have ⟨hfin_C, hcard_C⟩ := hcompact α hα
    let Z_u : Set ℝ := {u ∈ Ioi (0 : ℝ) | ∑ k : Fin (n + 1), α k * K k.val u = 0}
    have hZu_sub : Z_u ⊆ {u ∈ Ioo (0 : ℝ) R | ∑ k : Fin (n + 1), α k * K k.val u = 0} ∪
        {u ∈ Ici R | ∑ k : Fin (n + 1), α k * K k.val u = 0} := by
      intro u ⟨hu_pos, hz⟩
      rcases lt_or_ge u R with hlt | hge
      · exact Or.inl ⟨⟨hu_pos, hlt⟩, hz⟩
      · exact Or.inr ⟨hge, hz⟩
    have hZu_fin : Z_u.Finite := (hfin_C.union hfin_L).subset hZu_sub
    have hZu_card : Z_u.ncard ≤ M + (2 * n + 1) := by
      have h1 := Set.ncard_le_ncard hZu_sub (hfin_C.union hfin_L)
      have h2 := Set.ncard_union_le
        {u ∈ Ioo (0 : ℝ) R | ∑ k : Fin (n + 1), α k * K k.val u = 0}
        {u ∈ Ici R | ∑ k : Fin (n + 1), α k * K k.val u = 0}
      omega
    -- Map Z_u into Ioo 0 (1/2) via cOfU and union with {0, 1/2}!
    let Z_c : Set ℝ := {c ∈ Icc (0 : ℝ) (1 / 2) | OMA.S_mo_157966.abelianIntegral P Q c = 0}
    have hZc_sub : Z_c ⊆ ({0, 1 / 2} : Set ℝ) ∪ cOfU '' Z_u := by
      intro c ⟨hc_cc, hzc⟩
      rcases eq_or_lt_of_le hc_cc.1 with rfl | hc0
      · exact Or.inl (Or.inl rfl)
      · rcases eq_or_lt_of_le hc_cc.2 with rfl | hc1
        · exact Or.inl (Or.inr rfl)
        · right
          let u : ℝ := -Real.log (2 * c)
          have h2c_pos : 0 < 2 * c := by linarith
          have h2c_lt1 : 2 * c < 1 := by linarith
          have hu_pos : 0 < u := by
            dsimp [u]; linarith [Real.log_neg h2c_pos h2c_lt1]
          have hcOfU : cOfU u = c := by
            unfold cOfU; dsimp [u]; rw [neg_neg, Real.exp_log h2c_pos]; ring
          refine ⟨u, ⟨hu_pos, ?_⟩, hcOfU⟩
          rw [← hcOfU] at hzc
          rw [hα_eq (cOfU u) (cOfU_mem hu_pos)] at hzc
          have hpull : ∑ k : Fin (n + 1), α k * J k.val (cOfU u) =
              Real.exp (-u) * ∑ k : Fin (n + 1), α k * K k.val u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [J_eq_exp_neg_mul_K k.val hu_pos]; ring
          rw [hpull] at hzc
          exact (mul_eq_zero.mp hzc).resolve_left (ne_of_gt (Real.exp_pos _))
    have hpair_fin : ({0, 1 / 2} : Set ℝ).Finite := Set.toFinite _
    have himg_fin : (cOfU '' Z_u).Finite := hZu_fin.image cOfU
    have hZc_fin : Z_c.Finite := (hpair_fin.union himg_fin).subset hZc_sub
    change Z_c.Finite ∧ Z_c.ncard ≤ M + (2 * n + 1) + 2
    refine ⟨hZc_fin, ?_⟩
    have h1 := Set.ncard_le_ncard hZc_sub (hpair_fin.union himg_fin)
    have h2 := Set.ncard_union_le ({0, 1 / 2} : Set ℝ) (cOfU '' Z_u)
    have h3 : (cOfU '' Z_u).ncard ≤ Z_u.ncard := Set.ncard_image_le hZu_fin
    have h4 : ({0, 1 / 2} : Set ℝ).ncard ≤ 2 := by
      calc ({0, 1 / 2} : Set ℝ).ncard ≤ ({(0 : ℝ)} : Set ℝ).ncard + ({(1 / 2 : ℝ)} : Set ℝ).ncard :=
            Set.ncard_union_le _ _
        _ = 1 + 1 := by simp
        _ = 2 := by norm_num
    omega

end
end

end MO157966

theorem OMA.solution : type_of% @OMA.S_mo_157966.main :=
  MO157966.main_proof
