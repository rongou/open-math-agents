import OMAReductions.R_arxiv_2212_04444_R1_H1_R2

/-!
# Proof of `arxiv-2212.04444.R1.H1.R2.H1` (`transition 1 ≤ transition 2`)

We prove `transition 1 ≤ Real.log 3 / Real.log 2 ≤ transition 2`, following Ben Av et al.
(Theorem 1.1 for N = 5) with a streamlined algebraic proof for N = 3 via the exponent
`q = log 4 / log 3` and a direct 4-case decomposition for N = 5.
-/

open scoped BigOperators

namespace FrameTransition12

open OMA.S_arxiv_2212_04444

/-! ### Part 1: Fundamental constants `pStar = log 3 / log 2` and `qStar = log 4 / log 3` -/

private noncomputable def pStar : ℝ := Real.log 3 / Real.log 2
private noncomputable def qStar : ℝ := Real.log 4 / Real.log 3

private lemma log2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
private lemma log3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)

private lemma log4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h, Real.log_pow]; norm_num

private lemma pStar_mul_qStar : pStar * qStar = 2 := by
  rw [pStar, qStar, log4_eq]
  have h2 : Real.log 2 ≠ 0 := log2_pos.ne'
  have h3 : Real.log 3 ≠ 0 := log3_pos.ne'
  field_simp

private lemma qStar_gt_five_fourths : (5 : ℝ) / 4 < qStar := by
  rw [qStar, lt_div_iff₀ log3_pos]
  have h : (5 : ℝ) * Real.log 3 < 4 * Real.log 4 := by
    have h1 : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((4 : ℝ) ^ (4 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simpa [Real.log_pow] using h1
  linarith

private lemma qStar_lt_four_thirds : qStar < (4 : ℝ) / 3 := by
  rw [qStar, div_lt_iff₀ log3_pos]
  have h : (3 : ℝ) * Real.log 4 < 4 * Real.log 3 := by
    have h1 : Real.log ((4 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (4 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simpa [Real.log_pow] using h1
  linarith

private lemma pStar_gt_three_halves : (3 : ℝ) / 2 < pStar := by
  have hq := qStar_lt_four_thirds
  have hqpos : 0 < qStar := by linarith [qStar_gt_five_fourths]
  have hpq := pStar_mul_qStar
  nlinarith

private lemma pStar_lt_eight_fifths : pStar < (8 : ℝ) / 5 := by
  have hq := qStar_gt_five_fourths
  have hpq := pStar_mul_qStar
  nlinarith

private lemma pStar_pos : 0 < pStar := by linarith [pStar_gt_three_halves]
private lemma pStar_gt_one : 1 < pStar := by linarith [pStar_gt_three_halves]
private lemma pStar_lt_two : pStar < 2 := by linarith [pStar_lt_eight_fifths]
private lemma qStar_gt_one : 1 < qStar := by linarith [qStar_gt_five_fourths]
private lemma qStar_lt_two : qStar < 2 := by linarith [qStar_lt_four_thirds]

private lemma two_rpow_pStar : (2 : ℝ) ^ pStar = 3 := by
  rw [pStar, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : Real.log 2 ≠ 0 := log2_pos.ne'
  rw [mul_div_cancel₀ _ h2, Real.exp_log (by norm_num)]

private lemma half_rpow_pStar : ((1 : ℝ) / 2) ^ pStar = 1 / 3 := by
  rw [one_div, Real.inv_rpow (by norm_num), two_rpow_pStar, one_div]

private lemma three_rpow_qStar : (3 : ℝ) ^ qStar = 4 := by
  rw [qStar, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h3 : Real.log 3 ≠ 0 := log3_pos.ne'
  rw [mul_div_cancel₀ _ h3, Real.exp_log (by norm_num)]

private lemma three_rpow_qStar_half : (3 : ℝ) ^ (qStar / 2) = 2 := by
  have hsq : ((3 : ℝ) ^ (qStar / 2)) ^ (2 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [three_rpow_qStar]
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (qStar / 2) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-! ### Part 2: `framePotential` on `repeatedAxes` and upper bound `transition 1 ≤ pStar` -/

private lemma framePotential_repeatedAxes_1 {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes 1) = 2 := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  simp [framePotential, repeatedAxes, Finset.sum_erase_eq_sub, Fin.sum_univ_three, h0]
  norm_num

private lemma framePotential_repeatedAxes_2 {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes 2) = 8 := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  simp [framePotential, repeatedAxes, Finset.sum_erase_eq_sub, Fin.sum_univ_five, h0]
  norm_num

private noncomputable def mercedesBenz : Configuration 3 :=
  fun i c =>
    match i.val, c.val with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, 0 => -1 / 2
    | 1, _ => Real.sqrt 3 / 2
    | _, 0 => -1 / 2
    | _, _ => -Real.sqrt 3 / 2

private lemma mercedesBenz_unit : UnitConfiguration mercedesBenz := by
  intro i
  fin_cases i <;> simp [mercedesBenz, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num

private lemma framePotential_mercedesBenz (p : ℝ) :
    framePotential p mercedesBenz = 6 * ((1 : ℝ) / 2) ^ p := by
  simp only [framePotential, Fin.sum_univ_three, Fin.sum_univ_two, Finset.sum_erase_eq_sub,
    Finset.mem_univ, mercedesBenz]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : |(-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2)| = 1 / 2 := by
    have : (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2) = -1 / 2 := by
      nlinarith [h3]
    rw [this]; norm_num
  have h2 : |(-1 / 2 : ℝ) * (-1 / 2) + -(Real.sqrt 3 / 2) * (Real.sqrt 3 / 2)| = 1 / 2 := by
    have : (-1 / 2 : ℝ) * (-1 / 2) + -(Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = -1 / 2 := by
      nlinarith [h3]
    rw [this]; norm_num
  have h4 : |(-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)| = 1 := by
    have : (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by
      nlinarith [h3]
    rw [this]; norm_num
  have h5 : |(-1 / 2 : ℝ) * (-1 / 2) + -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2)| = 1 := by
    have : (-1 / 2 : ℝ) * (-1 / 2) + -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) = 1 := by
      nlinarith [h3]
    rw [this]; norm_num
  have h6 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have h7 : |(-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * -(Real.sqrt 3 / 2)| = 1 / 2 := by
    simpa [neg_div] using h1
  simp [h1, h4, h6]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num
  ring

private lemma transition_one_le : transition 1 ≤ pStar := by
  unfold transition
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro p hp1 hp2
    linarith
  · intro p₀ hp₀
    by_contra hgt
    push Not at hgt
    let p := (pStar + p₀) / 2
    have hp_eq : p = (pStar + p₀) / 2 := rfl
    have hp_pos : 0 < p := by linarith [pStar_pos, hp_eq]
    have hp_lt : p < p₀ := by linarith [hp_eq]
    have hp_gt : pStar < p := by linarith [hp_eq]
    have hineq := hp₀ p hp_pos hp_lt mercedesBenz mercedesBenz_unit
    rw [framePotential_repeatedAxes_1 hp_pos, framePotential_mercedesBenz] at hineq
    have hpow : ((1 : ℝ) / 2) ^ p < ((1 : ℝ) / 2) ^ pStar :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp_gt
    rw [half_rpow_pStar] at hpow
    linarith

/-! ### Part 3: Upper bound for `BddAbove` of `transition 2` set -/

private noncomputable def pyth5 : Configuration 5 :=
  fun i c =>
    match i.val, c.val with
    | 0, 0 => 1 | 0, _ => 0
    | 1, 0 => 0 | 1, _ => 1
    | 2, 0 => 3 / 5 | 2, _ => 4 / 5
    | 3, 0 => 4 / 5 | 3, _ => -3 / 5
    | _, 0 => 12 / 13 | _, _ => 5 / 13

private lemma pyth5_unit : UnitConfiguration pyth5 := by
  intro i
  fin_cases i <;> simp [pyth5, Fin.sum_univ_two] <;> norm_num

private lemma pyth5_dot_le (i j : Fin 5) (hij : i ≠ j) :
    |∑ c : Fin 2, pyth5 i c * pyth5 j c| ≤ (64 : ℝ) / 65 := by
  fin_cases i <;> fin_cases j <;> simp_all [pyth5, Fin.sum_univ_two] <;> norm_num

private lemma transition_two_bddAbove :
    BddAbove {p₀ : ℝ | ∀ p : ℝ, 0 < p → p < p₀ →
      ∀ X : Configuration 5,
        UnitConfiguration X → framePotential p (repeatedAxes 2) ≤ framePotential p X} := by
  refine ⟨200, ?_⟩
  intro p₀ hp₀
  by_contra hgt
  push Not at hgt
  have hp_pos : (0 : ℝ) < 200 := by norm_num
  have hineq := hp₀ 200 hp_pos hgt pyth5 pyth5_unit
  rw [framePotential_repeatedAxes_2 hp_pos] at hineq
  have hfp_le : framePotential 200 pyth5 ≤ 20 * ((64 : ℝ) / 65) ^ (200 : ℝ) := by
    unfold framePotential
    have h1 : ∀ i : Fin 5,
        ∑ j ∈ Finset.univ.erase i, |∑ c : Fin 2, pyth5 i c * pyth5 j c| ^ (200 : ℝ) ≤
          ∑ _j ∈ Finset.univ.erase i, ((64 : ℝ) / 65) ^ (200 : ℝ) := by
      intro i
      apply Finset.sum_le_sum
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact Real.rpow_le_rpow (abs_nonneg _) (pyth5_dot_le i j hij) (by norm_num)
    calc ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, |∑ c : Fin 2, pyth5 i c * pyth5 j c| ^ (200 : ℝ)
        ≤ ∑ i : Fin 5, ∑ _j ∈ Finset.univ.erase i, ((64 : ℝ) / 65) ^ (200 : ℝ) :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = 20 * ((64 : ℝ) / 65) ^ (200 : ℝ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ _)]; ring
  have hsmall : ((64 : ℝ) / 65) ^ (200 : ℝ) < 1 / 5 := by
    rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hstep : ((64 : ℝ) / 65) ^ (65 : ℕ) ≤ 1 / 2 := by
      have h1 : ((65 : ℝ) / 64) ^ (65 : ℕ) ≥ 1 + 65 * (1 / 64 : ℝ) := by
        have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 64) 65
        linarith [show (1 + 1 / 64 : ℝ) = 65 / 64 by norm_num]
      have h2 : (2 : ℝ) ≤ ((65 : ℝ) / 64) ^ (65 : ℕ) := by linarith
      have hinv : ((64 : ℝ) / 65) ^ (65 : ℕ) = (((65 : ℝ) / 64) ^ (65 : ℕ))⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv, one_div]
      exact inv_anti₀ (by norm_num) h2
    calc ((64 : ℝ) / 65) ^ (200 : ℕ)
        ≤ ((64 : ℝ) / 65) ^ (195 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      _ = (((64 : ℝ) / 65) ^ (65 : ℕ)) ^ (3 : ℕ) := by rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hstep 3
      _ < 1 / 5 := by norm_num
  linarith

/-! ### Part 4: Potential function `W` and basic properties -/

private noncomputable def W (θ : ℝ) : ℝ := |Real.cos θ| ^ pStar

private lemma W_nonneg (θ : ℝ) : 0 ≤ W θ := Real.rpow_nonneg (abs_nonneg _) _

private lemma W_neg (θ : ℝ) : W (-θ) = W θ := by simp [W, Real.cos_neg]

private lemma W_add_pi (θ : ℝ) : W (θ + Real.pi) = W θ := by
  simp [W, Real.cos_add_pi]

private lemma W_sub_pi (θ : ℝ) : W (θ - Real.pi) = W θ := by
  simp [W, Real.cos_sub_pi]

private lemma W_pi_sub (θ : ℝ) : W (Real.pi - θ) = W θ := by
  simp [W, Real.cos_pi_sub]

private lemma W_zero : W 0 = 1 := by simp [W]

private lemma W_pi_div_three : W (Real.pi / 3) = 1 / 3 := by
  rw [W, Real.cos_pi_div_three, abs_of_pos (by norm_num), half_rpow_pStar]

private lemma W_cos_sin_ge_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β ≤ Real.pi / 2) :
    W α + W β ≥ 1 := by
  have hα_le : α ≤ Real.pi / 2 := by linarith
  have hβ_le : β ≤ Real.pi / 2 - α := by linarith
  have hcos_α_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα_le⟩
  have hcos_β_ge : Real.sin α ≤ Real.cos β := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hβ (by linarith [Real.pi_pos]) hβ_le
  have hsin_α_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith [Real.pi_pos])
  have hcos_β_nn : 0 ≤ Real.cos β := le_trans hsin_α_nn hcos_β_ge
  have h1 : (Real.cos α) ^ (2 : ℝ) ≤ (Real.cos α) ^ pStar :=
    Real.rpow_le_rpow_of_exponent_ge' hcos_α_nn (Real.cos_le_one α) pStar_pos.le pStar_lt_two.le
  have h2 : (Real.sin α) ^ (2 : ℝ) ≤ (Real.sin α) ^ pStar :=
    Real.rpow_le_rpow_of_exponent_ge' hsin_α_nn (Real.sin_le_one α) pStar_pos.le pStar_lt_two.le
  have h3 : (Real.sin α) ^ pStar ≤ (Real.cos β) ^ pStar :=
    Real.rpow_le_rpow hsin_α_nn hcos_β_ge pStar_pos.le
  have hsq : (Real.cos α) ^ (2 : ℝ) + (Real.sin α) ^ (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact Real.cos_sq_add_sin_sq α
  rw [W, W, abs_of_nonneg hcos_α_nn, abs_of_nonneg hcos_β_nn]
  linarith

/-! ### Part 5: Lemma 1 — `W θ ≥ 1 - 2θ/π` on `[0, π/3]` -/

private lemma hasDerivAt_cos_rpow {θ : ℝ} (hcos : 0 < Real.cos θ) :
    HasDerivAt (fun t => (Real.cos t) ^ pStar)
      (-pStar * (Real.cos θ) ^ (pStar - 1) * Real.sin θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).rpow_const (p := pStar) (Or.inl hcos.ne')
  convert h1 using 1
  ring

private lemma hasDerivAt_cos_rpow_deriv {θ : ℝ} (hcos : 0 < Real.cos θ) :
    HasDerivAt (fun t => -pStar * (Real.cos t) ^ (pStar - 1) * Real.sin t)
      (pStar * (Real.cos θ) ^ (pStar - 2) * (pStar * (Real.sin θ) ^ 2 - 1)) θ := by
  have h1 : HasDerivAt (fun t => (Real.cos t) ^ (pStar - 1))
      ((pStar - 1) * (Real.cos θ) ^ (pStar - 1 - 1) * (-Real.sin θ)) θ := by
    convert (Real.hasDerivAt_cos θ).rpow_const (p := pStar - 1) (Or.inl hcos.ne') using 1; ring
  have h2 := (h1.const_mul (-pStar)).mul (Real.hasDerivAt_sin θ)
  refine h2.congr_deriv ?_
  have hc2 : (Real.cos θ) ^ (pStar - 1) = (Real.cos θ) ^ (pStar - 2) * (Real.cos θ) ^ (1 : ℝ) := by
    rw [← Real.rpow_add hcos]; congr 1; ring
  have hcs : Real.cos θ * Real.cos θ = 1 - (Real.sin θ) ^ 2 := by rw [← sq]; exact Real.cos_sq' θ
  rw [show pStar - 1 - 1 = pStar - 2 by ring, hc2, Real.rpow_one]
  calc -pStar * ((pStar - 1) * Real.cos θ ^ (pStar - 2) * -Real.sin θ) * Real.sin θ +
          -pStar * (Real.cos θ ^ (pStar - 2) * Real.cos θ) * Real.cos θ
      = pStar * Real.cos θ ^ (pStar - 2) * ((pStar - 1) * Real.sin θ ^ 2 - Real.cos θ * Real.cos θ) := by ring
    _ = pStar * Real.cos θ ^ (pStar - 2) * (pStar * Real.sin θ ^ 2 - 1) := by rw [hcs]; ring

private lemma W_ge_V_on_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) :
    1 - 2 * θ / Real.pi ≤ W θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 3), 0 < Real.cos t := by
    intro t ht
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Inflection point θ₀ = arcsin(1 / √pStar) ∈ (0, π/3)
  let s₀ : ℝ := 1 / Real.sqrt pStar
  have hs₀_pos : 0 < s₀ := div_pos one_pos (Real.sqrt_pos.mpr pStar_pos)
  have hs₀_lt : s₀ < Real.sqrt 3 / 2 := by
    rw [show s₀ = 1 / Real.sqrt pStar from rfl, div_lt_div_iff₀ (Real.sqrt_pos.mpr pStar_pos) (by norm_num)]
    have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 3 * Real.sqrt pStar) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt pStar_pos.le]
      linarith [pStar_gt_three_halves]
    have hnn : 0 ≤ Real.sqrt 3 * Real.sqrt pStar := mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg pStar)
    nlinarith
  let θ₀ : ℝ := Real.arcsin s₀
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr hs₀_pos
  have hθ₀_lt : θ₀ < Real.pi / 3 := by
    have hle1 : Real.sqrt 3 / 2 ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hsin_pi3 : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
      rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith) (by linarith)]
    rw [← hsin_pi3]
    exact Real.arcsin_lt_arcsin (by linarith) hs₀_lt hle1
  have hsin_θ₀ : Real.sin θ₀ = s₀ := Real.sin_arcsin (by linarith) (by
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith)
  let f : ℝ → ℝ := fun t => (Real.cos t) ^ pStar - (1 - 2 * t / Real.pi)
  let fp : ℝ → ℝ := fun t => -pStar * (Real.cos t) ^ (pStar - 1) * Real.sin t + 2 / Real.pi
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 3), HasDerivAt f (fp t) t := by
    intro t ht
    have h1 := hasDerivAt_cos_rpow (hcos_pos t ht)
    have h2 : HasDerivAt (fun x => 1 - 2 * x / Real.pi) (-(2 / Real.pi)) t := by
      have h2a := ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const Real.pi
      exact ((hasDerivAt_const t (1 : ℝ)).sub h2a).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hfp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 3),
      HasDerivAt fp (pStar * (Real.cos t) ^ (pStar - 2) * (pStar * (Real.sin t) ^ 2 - 1)) t := by
    intro t ht
    have h1 := hasDerivAt_cos_rpow_deriv (hcos_pos t ht)
    exact (h1.add (hasDerivAt_const t (2 / Real.pi))).congr_deriv (by ring)
  -- Sign of f'' on [0, θ₀] and [θ₀, π/3]
  have hsin_sq_le : ∀ t ∈ Set.Icc (0 : ℝ) θ₀, pStar * (Real.sin t) ^ 2 - 1 ≤ 0 := by
    intro t ht
    have hst : Real.sin t ≤ s₀ := by
      rw [← hsin_θ₀]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith [hθ₀_lt]) ht.2
    have hsnn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, hθ₀_lt])
    have hsq : (Real.sin t) ^ 2 ≤ s₀ ^ 2 := sq_le_sq' (by linarith) hst
    have hs0sq : s₀ ^ 2 = 1 / pStar := by
      simp [s₀, Real.sq_sqrt pStar_pos.le]
    rw [hs0sq] at hsq
    have : pStar * (Real.sin t) ^ 2 ≤ pStar * (1 / pStar) :=
      mul_le_mul_of_nonneg_left hsq pStar_pos.le
    rw [mul_one_div_cancel pStar_pos.ne'] at this
    linarith
  have hsin_sq_ge : ∀ t ∈ Set.Icc θ₀ (Real.pi / 3), 0 ≤ pStar * (Real.sin t) ^ 2 - 1 := by
    intro t ht
    have hst : s₀ ≤ Real.sin t := by
      rw [← hsin_θ₀]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₀_pos]) (by linarith [ht.2]) ht.1
    have hsq : s₀ ^ 2 ≤ (Real.sin t) ^ 2 := sq_le_sq' (by linarith) hst
    have hs0sq : s₀ ^ 2 = 1 / pStar := by
      simp [s₀, Real.sq_sqrt pStar_pos.le]
    rw [hs0sq] at hsq
    have : pStar * (1 / pStar) ≤ pStar * (Real.sin t) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq pStar_pos.le
    rw [mul_one_div_cancel pStar_pos.ne'] at this
    linarith
  -- Step 1: On [θ₀, π/3], fp is monotone and fp(π/3) ≤ 0, hence f is antitone and f ≥ f(π/3) = 0
  have hfp_mono : MonotoneOn fp (Set.Icc θ₀ (Real.pi / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hfp_deriv t ⟨by linarith [ht.1, hθ₀_pos], ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hfp_deriv t ⟨by linarith [ht.1, hθ₀_pos], ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hmem : t ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := ⟨by linarith [ht.1, hθ₀_pos], ht.2.le⟩
      rw [(hfp_deriv t hmem).deriv]
      exact mul_nonneg (mul_nonneg pStar_pos.le (Real.rpow_nonneg (hcos_pos t hmem).le _))
        (hsin_sq_ge t ⟨ht.1.le, ht.2.le⟩)
  have hfp_pi3 : fp (Real.pi / 3) ≤ 0 := by
    have h1 : (Real.cos (Real.pi / 3)) ^ (pStar - 1) = 2 / 3 := by
      rw [Real.cos_pi_div_three, Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2),
        half_rpow_pStar, Real.rpow_one]
      norm_num
    have h2 : fp (Real.pi / 3) = -pStar * (Real.sqrt 3 / 3) + 2 / Real.pi := by
      simp only [fp, h1, Real.sin_pi_div_three]; ring
    rw [h2]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq3 : (17 : ℝ) / 10 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hdiv : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi3
    have hprod : 2 / 3 < pStar * (Real.sqrt 3 / 3) := by nlinarith [pStar_gt_three_halves]
    linarith
  have hf_anti : AntitoneOn f (Set.Icc θ₀ (Real.pi / 3)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      exact (hf_deriv t ⟨by linarith [ht.1, hθ₀_pos], ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hf_deriv t ⟨by linarith [ht.1, hθ₀_pos], ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hmem : t ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := ⟨by linarith [ht.1, hθ₀_pos], ht.2.le⟩
      rw [(hf_deriv t hmem).deriv]
      exact le_trans (hfp_mono ⟨ht.1.le, ht.2.le⟩ ⟨hθ₀_lt.le, le_rfl⟩ ht.2.le) hfp_pi3
  have hf_pi3 : f (Real.pi / 3) = 0 := by
    simp only [f, Real.cos_pi_div_three, half_rpow_pStar]
    have hne : Real.pi ≠ 0 := hpi.ne'
    field_simp; ring
  have hf_ge_right : ∀ t ∈ Set.Icc θ₀ (Real.pi / 3), 0 ≤ f t := by
    intro t ht
    rw [← hf_pi3]
    exact hf_anti ht ⟨hθ₀_lt.le, le_rfl⟩ ht.2
  -- Step 2: On [0, θ₀], f is concave with f(0) = 0 and f(θ₀) ≥ 0, hence f ≥ 0
  have hf_ge_left : ∀ t ∈ Set.Icc (0 : ℝ) θ₀, 0 ≤ f t := by
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) θ₀) f := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      · intro t ht
        exact (hf_deriv t ⟨ht.1, by linarith [ht.2, hθ₀_lt]⟩).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hf_deriv t ⟨ht.1.le, by linarith [ht.2, hθ₀_lt]⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hmem : t ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := ⟨ht.1.le, by linarith [ht.2, hθ₀_lt]⟩
        have hderiv_eq : deriv f =ᶠ[nhds t] fp := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
          exact (hf_deriv x ⟨hx.1.le, by linarith [hx.2, hθ₀_lt]⟩).deriv
        exact (hderiv_eq.differentiableAt_iff.mpr (hfp_deriv t hmem).differentiableAt).differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hmem : t ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := ⟨ht.1.le, by linarith [ht.2, hθ₀_lt]⟩
        have hderiv_eq : deriv f =ᶠ[nhds t] fp := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
          exact (hf_deriv x ⟨hx.1.le, by linarith [hx.2, hθ₀_lt]⟩).deriv
        change deriv (deriv f) t ≤ 0
        rw [hderiv_eq.deriv_eq, (hfp_deriv t hmem).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg pStar_pos.le (Real.rpow_nonneg (hcos_pos t hmem).le _))
          (hsin_sq_le t ⟨ht.1.le, ht.2.le⟩)
    intro t ht
    have hf0 : f 0 = 0 := by simp [f]
    have hfθ0 : 0 ≤ f θ₀ := hf_ge_right θ₀ ⟨le_rfl, hθ₀_lt.le⟩
    let a : ℝ := 1 - t / θ₀
    let b : ℝ := t / θ₀
    have ha : 0 ≤ a := by
      have : t / θ₀ ≤ 1 := (div_le_one hθ₀_pos).mpr ht.2
      linarith
    have hb : 0 ≤ b := div_nonneg ht.1 hθ₀_pos.le
    have hab : a + b = 1 := by ring
    have hcomb : a • (0 : ℝ) + b • θ₀ = t := by
      simp [a, b, smul_eq_mul, div_mul_cancel₀ _ hθ₀_pos.ne']
    have h1 := hconc.2 ⟨le_rfl, hθ₀_pos.le⟩ ⟨hθ₀_pos.le, le_rfl⟩ ha hb hab
    rw [hcomb, hf0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at h1
    exact le_trans (mul_nonneg hb hfθ0) h1
  -- Conclude for θ ∈ [0, π/3]
  have hfθ : 0 ≤ f θ := by
    by_cases hle : θ ≤ θ₀
    · exact hf_ge_left θ ⟨h0, hle⟩
    · exact hf_ge_right θ ⟨le_of_not_ge hle, h1⟩
  rw [W, abs_of_pos (hcos_pos θ ⟨h0, h1⟩)]
  linarith [hfθ]

private lemma W_ge_V_outer {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hfar : Real.pi / 6 ≤ |θ - Real.pi / 2|) :
    |1 - 2 * θ / Real.pi| ≤ W θ := by
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · have hθ : θ ≤ Real.pi / 3 := by
      rw [abs_of_nonpos (by linarith)] at hfar; linarith
    have hnn : 0 ≤ 1 - 2 * θ / Real.pi := by
      have : 2 * θ / Real.pi ≤ 2 / 3 := by
        rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith
      linarith
    rw [abs_of_nonneg hnn]
    exact W_ge_V_on_Icc h0 hθ
  · have hθ : 2 * Real.pi / 3 ≤ θ := by
      rw [abs_of_pos (by linarith)] at hfar; linarith
    have hnp : 1 - 2 * θ / Real.pi ≤ 0 := by
      have : 4 / 3 ≤ 2 * θ / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
      linarith
    rw [abs_of_nonpos hnp, ← W_pi_sub]
    have hEq : -(1 - 2 * θ / Real.pi) = 1 - 2 * (Real.pi - θ) / Real.pi := by
      have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp; ring
    rw [hEq]
    exact W_ge_V_on_Icc (by linarith) (by linarith)

/-! ### Part 6: Lemma 2 — `N = 3` potential bound via `q = log 4 / log 3` -/

private lemma q_one_var_phi {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (1 + 2 * s) ^ qStar - (1 + 2 * s) ^ (qStar / 2) - 2 * s ^ qStar := by
  let q := qStar
  have hq1 : 1 < q := qStar_gt_one
  have hq2 : q < 2 := qStar_lt_two
  let Φ : ℝ → ℝ := fun x => (1 + 2 * x) ^ q - (1 + 2 * x) ^ (q / 2) - 2 * x ^ q
  let Φp : ℝ → ℝ := fun x =>
    2 * q * (1 + 2 * x) ^ (q - 1) - q * (1 + 2 * x) ^ (q / 2 - 1) - 2 * q * x ^ (q - 1)
  let Φpp : ℝ → ℝ := fun x =>
    4 * q * (q - 1) * (1 + 2 * x) ^ (q - 2) -
      2 * q * (q / 2 - 1) * (1 + 2 * x) ^ (q / 2 - 2) -
      2 * q * (q - 1) * x ^ (q - 2)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := by
    refine ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))).sub
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith)))).continuousOn.sub ?_
    exact ((Continuous.rpow_const continuous_id (fun _ => Or.inr (by linarith))).const_mul 2).continuousOn
  have hΦ_deriv : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt Φ (Φp x) x := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have h12 : 0 < 1 + 2 * x := by linarith
    have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add 1
    have hd1 : HasDerivAt (fun t => (1 + 2 * t) ^ q) (2 * q * (1 + 2 * x) ^ (q - 1)) x :=
      (hlin.rpow_const (p := q) (Or.inl h12.ne')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => (1 + 2 * t) ^ (q / 2)) (q * (1 + 2 * x) ^ (q / 2 - 1)) x :=
      (hlin.rpow_const (p := q / 2) (Or.inl h12.ne')).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t => 2 * t ^ q) (2 * q * x ^ (q - 1)) x :=
      (((hasDerivAt_id x).rpow_const (p := q) (Or.inl hxpos.ne')).const_mul 2).congr_deriv (by dsimp only [id]; ring)
    exact (hd1.sub hd2).sub hd3
  have hΦp_deriv : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt Φp (Φpp x) x := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have h12 : 0 < 1 + 2 * x := by linarith
    have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add 1
    have hd1 : HasDerivAt (fun t => 2 * q * (1 + 2 * t) ^ (q - 1))
        (4 * q * (q - 1) * (1 + 2 * x) ^ (q - 2)) x :=
      ((hlin.rpow_const (p := q - 1) (Or.inl h12.ne')).const_mul (2 * q)).congr_deriv
        (by rw [show q - 1 - 1 = q - 2 by ring]; ring)
    have hd2 : HasDerivAt (fun t => q * (1 + 2 * t) ^ (q / 2 - 1))
        (2 * q * (q / 2 - 1) * (1 + 2 * x) ^ (q / 2 - 2)) x :=
      ((hlin.rpow_const (p := q / 2 - 1) (Or.inl h12.ne')).const_mul q).congr_deriv
        (by rw [show q / 2 - 1 - 1 = q / 2 - 2 by ring]; ring)
    have hd3 : HasDerivAt (fun t => 2 * q * t ^ (q - 1))
        (2 * q * (q - 1) * x ^ (q - 2)) x :=
      (((hasDerivAt_id x).rpow_const (p := q - 1) (Or.inl hxpos.ne')).const_mul (2 * q)).congr_deriv
        (by dsimp only [id]; rw [show q - 1 - 1 = q - 2 by ring]; ring)
    exact (hd1.sub hd2).sub hd3
  -- Helper ψ(x) = x^(2-q) * Φpp(x) / q is strictly increasing on (0, 1]
  let ψ : ℝ → ℝ := fun x =>
    4 * (q - 1) * (x / (1 + 2 * x)) ^ (2 - q) +
      (2 - q) * x ^ (2 - q) * (1 + 2 * x) ^ (q / 2 - 2) - 2 * (q - 1)
  have hψ_rel : ∀ x ∈ Set.Ioc (0 : ℝ) 1, Φpp x = q * x ^ (q - 2) * ψ x := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have h12 : 0 < 1 + 2 * x := by linarith
    have hcancel : x ^ (q - 2) * x ^ (2 - q) = 1 := by
      rw [← Real.rpow_add hxpos, show q - 2 + (2 - q) = 0 by ring, Real.rpow_zero]
    have hdiv : (x / (1 + 2 * x)) ^ (2 - q) = x ^ (2 - q) * (1 + 2 * x) ^ (q - 2) := by
      rw [Real.div_rpow hxpos.le h12.le, div_eq_mul_inv, ← Real.rpow_neg h12.le]
      congr 2; ring
    simp only [Φpp, ψ, hdiv]
    calc 4 * q * (q - 1) * (1 + 2 * x) ^ (q - 2) -
            2 * q * (q / 2 - 1) * (1 + 2 * x) ^ (q / 2 - 2) -
            2 * q * (q - 1) * x ^ (q - 2)
        = 4 * q * (q - 1) * (x ^ (q - 2) * x ^ (2 - q)) * (1 + 2 * x) ^ (q - 2) +
            q * (2 - q) * (x ^ (q - 2) * x ^ (2 - q)) * (1 + 2 * x) ^ (q / 2 - 2) -
            2 * q * (q - 1) * x ^ (q - 2) := by rw [hcancel]; ring
      _ = q * x ^ (q - 2) * (4 * (q - 1) * (x ^ (2 - q) * (1 + 2 * x) ^ (q - 2)) +
            (2 - q) * x ^ (2 - q) * (1 + 2 * x) ^ (q / 2 - 2) - 2 * (q - 1)) := by ring
  have hψ_deriv : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt ψ ((2 - q) * x ^ (1 - q) * (1 + 2 * x) ^ (q - 3) *
        (4 * (q - 1) + ((2 - q) - q * x) * (1 + 2 * x) ^ (-(q / 2)))) x := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have h12 : 0 < 1 + 2 * x := by linarith
    have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add 1
    have hd_frac : HasDerivAt (fun t => t / (1 + 2 * t)) (1 / (1 + 2 * x) ^ 2) x :=
      ((hasDerivAt_id x).div hlin h12.ne').congr_deriv (by dsimp only [id]; ring)
    have hd1 : HasDerivAt (fun t => 4 * (q - 1) * (t / (1 + 2 * t)) ^ (2 - q))
        (4 * (q - 1) * (2 - q) * (x / (1 + 2 * x)) ^ (1 - q) * (1 / (1 + 2 * x) ^ 2)) x :=
      ((hd_frac.rpow_const (p := 2 - q) (Or.inl (div_pos hxpos h12).ne')).const_mul (4 * (q - 1))).congr_deriv
        (by rw [show 2 - q - 1 = 1 - q by ring]; ring)
    have hd2a : HasDerivAt (fun t => t ^ (2 - q)) ((2 - q) * x ^ (1 - q)) x :=
      ((hasDerivAt_id x).rpow_const (p := 2 - q) (Or.inl hxpos.ne')).congr_deriv
        (by dsimp only [id]; rw [show 2 - q - 1 = 1 - q by ring]; ring)
    have hd2b : HasDerivAt (fun t => (1 + 2 * t) ^ (q / 2 - 2))
        (2 * (q / 2 - 2) * (1 + 2 * x) ^ (q / 2 - 3)) x :=
      (hlin.rpow_const (p := q / 2 - 2) (Or.inl h12.ne')).congr_deriv
        (by rw [show q / 2 - 2 - 1 = q / 2 - 3 by ring])
    have hd2 : HasDerivAt (fun t => (2 - q) * t ^ (2 - q) * (1 + 2 * t) ^ (q / 2 - 2))
        ((2 - q) * ((2 - q) * x ^ (1 - q) * (1 + 2 * x) ^ (q / 2 - 2) +
          x ^ (2 - q) * (2 * (q / 2 - 2) * (1 + 2 * x) ^ (q / 2 - 3)))) x :=
      ((hd2a.mul hd2b).const_mul (2 - q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun t => by dsimp only [Pi.mul_apply]; ring))
    have hsum := (hd1.add hd2).sub (hasDerivAt_const x (2 * (q - 1)))
    have hEq_val : 4 * (q - 1) * (2 - q) * (x / (1 + 2 * x)) ^ (1 - q) * (1 / (1 + 2 * x) ^ 2) +
        (2 - q) * ((2 - q) * x ^ (1 - q) * (1 + 2 * x) ^ (q / 2 - 2) +
          x ^ (2 - q) * (2 * (q / 2 - 2) * (1 + 2 * x) ^ (q / 2 - 3))) - 0 =
        (2 - q) * x ^ (1 - q) * (1 + 2 * x) ^ (q - 3) *
        (4 * (q - 1) + (2 - q - q * x) * (1 + 2 * x) ^ (-(q / 2))) := by
      have hpow1 : (x / (1 + 2 * x)) ^ (1 - q) * (1 / (1 + 2 * x) ^ 2) =
          x ^ (1 - q) * (1 + 2 * x) ^ (q - 3) := by
        rw [Real.div_rpow hxpos.le h12.le, div_eq_mul_inv, one_div,
          ← Real.rpow_neg h12.le, ← Real.rpow_natCast (1 + 2 * x) 2,
          ← Real.rpow_neg h12.le, mul_assoc, ← Real.rpow_add h12]
        congr 2; ring
      have hpow2 : (1 + 2 * x) ^ (q / 2 - 2) =
          (1 + 2 * x) ^ (q - 3) * (1 + 2 * x) ^ (-(q / 2)) * (1 + 2 * x) := by
        rw [← Real.rpow_add h12, ← Real.rpow_add_one h12.ne']
        congr 1; ring
      have hpow3 : (1 + 2 * x) ^ (q / 2 - 3) =
          (1 + 2 * x) ^ (q - 3) * (1 + 2 * x) ^ (-(q / 2)) := by
        rw [← Real.rpow_add h12]; congr 1; ring
      have hpow4 : x ^ (2 - q) = x ^ (1 - q) * x := by
        rw [← Real.rpow_add_one hxpos.ne']; congr 1; ring
      rw [mul_assoc (4 * (q - 1) * (2 - q)), hpow1, hpow2, hpow3, hpow4]; ring
    exact hsum.congr_deriv hEq_val
  have hψ_strictMono : StrictMonoOn ψ (Set.Ioc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
    · intro x hx; exact (hψ_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioc] at hx
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
      rw [(hψ_deriv x hx').deriv]
      have hxpos : 0 < x := hx.1
      have h12 : 1 ≤ 1 + 2 * x := by linarith
      have hfactor : 0 < (2 - q) * x ^ (1 - q) * (1 + 2 * x) ^ (q - 3) := by
        have h1 : 0 < 2 - q := by linarith
        have h2 : 0 < x ^ (1 - q) := Real.rpow_pos_of_pos hxpos _
        have h3 : 0 < (1 + 2 * x) ^ (q - 3) := Real.rpow_pos_of_pos (by linarith) _
        positivity
      have hbrack : 0 < 4 * (q - 1) + ((2 - q) - q * x) * (1 + 2 * x) ^ (-(q / 2)) := by
        have hpow_le : (1 + 2 * x) ^ (-(q / 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h12 (by linarith)
        have hpow_pos : 0 < (1 + 2 * x) ^ (-(q / 2)) := Real.rpow_pos_of_pos (by linarith) _
        by_cases hsign : 0 ≤ (2 - q) - q * x
        · nlinarith
        · have hneg : (2 - q) - q * x < 0 := lt_of_not_ge hsign
          have hge1 : ((2 - q) - q * x) * 1 ≤ ((2 - q) - q * x) * (1 + 2 * x) ^ (-(q / 2)) :=
            mul_le_mul_of_nonpos_left hpow_le hneg.le
          have hge2 : 2 - 2 * q ≤ (2 - q) - q * x := by nlinarith [hx'.2]
          linarith
      exact mul_pos hfactor hbrack
  -- ψ(1) > 0 and ψ(1/100) < 0, so IVT gives a unique root s₀ ∈ (1/100, 1)
  have hψ_one : 0 < ψ 1 := by
    have h3q : (3 : ℝ) ^ (q - 2) = 4 / 9 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), show (3 : ℝ) ^ q = 4 from three_rpow_qStar]; norm_num
    have h3qh : (3 : ℝ) ^ (q / 2 - 2) = 2 / 9 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), show (3 : ℝ) ^ (q / 2) = 2 from three_rpow_qStar_half]; norm_num
    have hrel := hψ_rel 1 ⟨by norm_num, le_rfl⟩
    have hΦpp1 : 0 < Φpp 1 := by
      have h12 : (1 : ℝ) + 2 = 3 := by norm_num
      simp only [Φpp, mul_one, h12, h3q, h3qh, Real.one_rpow]
      have hq54 : (5 : ℝ) / 4 < q := qStar_gt_five_fourths
      have hq43 : q < (4 : ℝ) / 3 := qStar_lt_four_thirds
      nlinarith
    rw [Real.one_rpow, mul_one] at hrel
    nlinarith
  have hψ_small : ψ (1 / 100) < 0 := by
    have h1 : ((1 / 100 : ℝ) / (1 + 2 * (1 / 100))) ^ (2 - q) ≤ (1 / 100 : ℝ) ^ (2 / 3 : ℝ) := by
      have hbase : (1 / 100 : ℝ) / (1 + 2 * (1 / 100)) ≤ 1 / 100 := by norm_num
      calc ((1 / 100 : ℝ) / (1 + 2 * (1 / 100))) ^ (2 - q)
          ≤ (1 / 100 : ℝ) ^ (2 - q) := Real.rpow_le_rpow (by norm_num) hbase (by linarith)
        _ ≤ (1 / 100 : ℝ) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [qStar_lt_four_thirds])
    have h2 : (1 / 100 : ℝ) ^ (2 - q) ≤ (1 / 100 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [qStar_lt_four_thirds])
    have h3 : (1 + 2 * (1 / 100 : ℝ)) ^ (q / 2 - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h4 : (1 / 100 : ℝ) ^ (2 / 3 : ℝ) < 1 / 20 := by
      have hcube : ((1 / 100 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < (1 / 20 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hge
      push Not at hge
      have hle : (1 / 20 : ℝ) ^ (3 : ℕ) ≤ ((1 / 100 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have h5 : 0 ≤ (1 / 100 : ℝ) ^ (2 - q) := Real.rpow_nonneg (by norm_num) _
    have hq54 : (5 : ℝ) / 4 < q := qStar_gt_five_fourths
    have hq43 : q < (4 : ℝ) / 3 := qStar_lt_four_thirds
    have hprod : (1 / 100 : ℝ) ^ (2 - q) * (1 + 2 * (1 / 100 : ℝ)) ^ (q / 2 - 2) ≤ (1 / 100 : ℝ) ^ (2 / 3 : ℝ) := by
      calc (1 / 100 : ℝ) ^ (2 - q) * (1 + 2 * (1 / 100 : ℝ)) ^ (q / 2 - 2)
          ≤ (1 / 100 : ℝ) ^ (2 - q) * 1 := mul_le_mul_of_nonneg_left h3 h5
        _ = (1 / 100 : ℝ) ^ (2 - q) := mul_one _
        _ ≤ (1 / 100 : ℝ) ^ (2 / 3 : ℝ) := h2
    simp only [ψ]
    nlinarith
  have hψ_cont : ContinuousOn ψ (Set.Icc (1 / 100) 1) := by
    intro x hx
    exact (hψ_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (ψ (1 / 100)) (ψ 1) := ⟨hψ_small.le, hψ_one.le⟩
  obtain ⟨s₀, hs₀_mem, hψ_s₀⟩ := intermediate_value_Icc (by norm_num : (1 / 100 : ℝ) ≤ 1) hψ_cont hzero_mem
  have hs₀_pos : 0 < s₀ := by linarith [hs₀_mem.1]
  -- On [s₀, 1]: Φpp ≥ 0, Φp(1) = 0, Φ(1) = 0 → Φp ≤ 0 → Φ ≥ 0
  have hΦp_mono : MonotoneOn Φp (Set.Icc s₀ 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx; exact (hΦp_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hΦp_deriv x ⟨by linarith [hx.1], hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
      rw [(hΦp_deriv x hx').deriv, hψ_rel x hx']
      have hψx : 0 ≤ ψ x := by
        rw [← hψ_s₀]
        exact hψ_strictMono.monotoneOn ⟨hs₀_pos, hs₀_mem.2⟩ hx' hx.1.le
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx'.1.le _)) hψx
  have hΦp_one : Φp 1 = 0 := by
    have h3q : (3 : ℝ) ^ (q - 1) = 4 / 3 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), show (3 : ℝ) ^ q = 4 from three_rpow_qStar]; norm_num
    have h3qh : (3 : ℝ) ^ (q / 2 - 1) = 2 / 3 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), show (3 : ℝ) ^ (q / 2) = 2 from three_rpow_qStar_half]; norm_num
    simp only [Φp, mul_one, Real.one_rpow, show (1 : ℝ) + 2 = 3 by norm_num, h3q, h3qh]; ring
  have hΦ_anti : AntitoneOn Φ (Set.Icc s₀ 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hΦ_cont.mono (Set.Icc_subset_Icc hs₀_pos.le le_rfl)
    · intro x hx; rw [interior_Icc] at hx
      exact (hΦ_deriv x ⟨by linarith [hx.1], hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
      rw [(hΦ_deriv x hx').deriv, ← hΦp_one]
      exact hΦp_mono ⟨hx.1.le, hx.2.le⟩ ⟨hs₀_mem.2, le_rfl⟩ hx.2.le
  have hΦ_one : Φ 1 = 0 := by
    simp only [Φ, mul_one, Real.one_rpow, show (1 : ℝ) + 2 = 3 by norm_num,
      show (3 : ℝ) ^ q = 4 from three_rpow_qStar,
      show (3 : ℝ) ^ (q / 2) = 2 from three_rpow_qStar_half]; norm_num
  have hΦ_ge_right : ∀ x ∈ Set.Icc s₀ 1, 0 ≤ Φ x := by
    intro x hx
    rw [← hΦ_one]
    exact hΦ_anti hx ⟨hs₀_mem.2, le_rfl⟩ hx.2
  -- On [0, s₀]: Φpp ≤ 0 (concave), Φ(0) = 0, Φ(s₀) ≥ 0 → Φ ≥ 0
  have hΦ_ge_left : ∀ x ∈ Set.Icc (0 : ℝ) s₀, 0 ≤ Φ x := by
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) s₀) Φ := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      · exact hΦ_cont.mono (Set.Icc_subset_Icc le_rfl hs₀_mem.2)
      · intro x hx; rw [interior_Icc] at hx
        exact (hΦ_deriv x ⟨hx.1, by linarith [hx.2, hs₀_mem.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, hs₀_mem.2]⟩
        have hdeq : deriv Φ =ᶠ[nhds x] Φp := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
          exact (hΦ_deriv t ⟨ht.1, by linarith [ht.2, hs₀_mem.2]⟩).deriv
        exact (hdeq.differentiableAt_iff.mpr (hΦp_deriv x hx').differentiableAt).differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, hs₀_mem.2]⟩
        have hdeq : deriv Φ =ᶠ[nhds x] Φp := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
          exact (hΦ_deriv t ⟨ht.1, by linarith [ht.2, hs₀_mem.2]⟩).deriv
        change deriv (deriv Φ) x ≤ 0
        rw [hdeq.deriv_eq, (hΦp_deriv x hx').deriv, hψ_rel x hx']
        have hψx : ψ x ≤ 0 := by
          rw [← hψ_s₀]
          exact hψ_strictMono.monotoneOn hx' ⟨hs₀_pos, hs₀_mem.2⟩ hx.2.le
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1.le _)) hψx
    intro x hx
    have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow (by linarith : q ≠ 0)]
    have hΦs0 : 0 ≤ Φ s₀ := hΦ_ge_right s₀ ⟨le_rfl, hs₀_mem.2⟩
    let a : ℝ := 1 - x / s₀
    let b : ℝ := x / s₀
    have ha : 0 ≤ a := by
      have : x / s₀ ≤ 1 := (div_le_one hs₀_pos).mpr hx.2
      linarith
    have hb : 0 ≤ b := div_nonneg hx.1 hs₀_pos.le
    have hab : a + b = 1 := by ring
    have hcomb : a • (0 : ℝ) + b • s₀ = x := by
      simp [a, b, smul_eq_mul, div_mul_cancel₀ _ hs₀_pos.ne']
    have h1 := hconc.2 ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩ ha hb hab
    rw [hcomb, hΦ0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at h1
    exact le_trans (mul_nonneg hb hΦs0) h1
  by_cases hle : s ≤ s₀
  · exact hΦ_ge_left s ⟨hs0, hle⟩
  · exact hΦ_ge_right s ⟨le_of_not_ge hle, hs1⟩

private lemma q_two_var_step {u t : ℝ} (hu1 : 1 / 3 ≤ u)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t ^ qStar + (1 - t) ^ qStar + 2 * u ^ (qStar / 2) * (t * (1 - t)) ^ (qStar / 2) ≤
      2 * (1 / 2 : ℝ) ^ qStar + 2 * u ^ (qStar / 2) * ((1 / 4 : ℝ)) ^ (qStar / 2) := by
  let q := qStar
  let r := q / 2
  let c : ℝ := u ^ r
  have hr_gt : 1 / 2 < r := by simp only [r]; linarith [qStar_gt_one]
  have hr_lt : r < 2 / 3 := by simp only [r]; linarith [qStar_lt_four_thirds]
  have hc_ge : (1 / 2 : ℝ) ≤ c := by
    have h3 : ((1 / 3 : ℝ)) ^ r = 1 / 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), show r = qStar / 2 from rfl, three_rpow_qStar_half, one_div]
    rw [← h3]
    exact Real.rpow_le_rpow (by norm_num) hu1 (by linarith)
  have hc_gt : 2 * r - 1 < c := by linarith
  -- Step A: For y ∈ (0, 1], y^(1-r) - y^r ≤ c * (1 - y)
  have haux : ∀ y ∈ Set.Ioc (0 : ℝ) 1, y ^ (1 - r) - y ^ r ≤ c * (1 - y) := by
    let h : ℝ → ℝ := fun y => c * (1 - y) - (y ^ (1 - r) - y ^ r)
    let hp : ℝ → ℝ := fun y => -c - (1 - r) * y ^ (-r) + r * y ^ (r - 1)
    let hpp : ℝ → ℝ := fun y => r * (1 - r) * y ^ (-r - 1) * (1 - y ^ (2 * r - 1))
    have hh_deriv : ∀ y ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt h (hp y) y := by
      intro y hy
      have hd1 : HasDerivAt (fun x => c * (1 - x)) (-c) y :=
        (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).const_mul c).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x => x ^ (1 - r)) ((1 - r) * y ^ (-r)) y :=
        ((hasDerivAt_id y).rpow_const (p := 1 - r) (Or.inl hy.1.ne')).congr_deriv
          (by dsimp only [id]; rw [show 1 - r - 1 = -r by ring]; ring)
      have hd3 : HasDerivAt (fun x => x ^ r) (r * y ^ (r - 1)) y :=
        ((hasDerivAt_id y).rpow_const (p := r) (Or.inl hy.1.ne')).congr_deriv (by dsimp only [id]; ring)
      exact (hd1.sub (hd2.sub hd3)).congr_deriv (by simp only [hp]; ring)
    have hhp_deriv : ∀ y ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt hp (hpp y) y := by
      intro y hy
      have hd1 : HasDerivAt (fun x => (1 - r) * x ^ (-r)) ((1 - r) * (-r) * y ^ (-r - 1)) y :=
        (((hasDerivAt_id y).rpow_const (p := -r) (Or.inl hy.1.ne')).const_mul (1 - r)).congr_deriv (by dsimp only [id]; ring)
      have hd2 : HasDerivAt (fun x => r * x ^ (r - 1)) (r * (r - 1) * y ^ (r - 2)) y :=
        (((hasDerivAt_id y).rpow_const (p := r - 1) (Or.inl hy.1.ne')).const_mul r).congr_deriv
          (by dsimp only [id]; rw [show r - 1 - 1 = r - 2 by ring]; ring)
      have hres := ((hasDerivAt_const y (-c)).sub hd1).add hd2
      have hpow : y ^ (-r - 1) * y ^ (2 * r - 1) = y ^ (r - 2) := by
        rw [← Real.rpow_add hy.1]; congr 1; ring
      have hval : 0 - (1 - r) * -r * y ^ (-r - 1) + r * (r - 1) * y ^ (r - 2) = hpp y := by
        simp only [hpp]
        have h1 : r * (1 - r) * y ^ (-r - 1) * (1 - y ^ (2 * r - 1)) =
            r * (1 - r) * y ^ (-r - 1) - r * (1 - r) * (y ^ (-r - 1) * y ^ (2 * r - 1)) := by ring
        rw [h1, hpow]; ring
      exact hres.congr_deriv hval
    have hhp_mono : MonotoneOn hp (Set.Ioc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      · intro y hy; exact (hhp_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Ioc] at hy
        exact (hhp_deriv y ⟨hy.1, hy.2.le⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Ioc] at hy
        rw [(hhp_deriv y ⟨hy.1, hy.2.le⟩).deriv]
        have h1 : y ^ (2 * r - 1) ≤ 1 := Real.rpow_le_one hy.1.le hy.2.le (by linarith)
        have h2 : 0 ≤ r * (1 - r) * y ^ (-r - 1) :=
          mul_nonneg (by nlinarith) (Real.rpow_nonneg hy.1.le _)
        exact mul_nonneg h2 (by linarith)
    have hhp1 : hp 1 ≤ 0 := by
      simp only [hp, Real.one_rpow, mul_one]; linarith
    have hh_anti : AntitoneOn h (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · intro y hy; exact (hh_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Ioc] at hy
        exact (hh_deriv y ⟨hy.1, hy.2.le⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Ioc] at hy
        rw [(hh_deriv y ⟨hy.1, hy.2.le⟩).deriv]
        exact le_trans (hhp_mono ⟨hy.1, hy.2.le⟩ ⟨by norm_num, le_rfl⟩ hy.2.le) hhp1
    intro y hy
    have h1 : h 1 ≤ h y := hh_anti hy ⟨by norm_num, le_rfl⟩ hy.2
    simp only [h, sub_self, mul_zero, Real.one_rpow] at h1
    linarith
  -- Step B: F(t) is monotone on [0, 1/2]
  let F : ℝ → ℝ := fun x => x ^ q + (1 - x) ^ q + 2 * c * (x * (1 - x)) ^ r
  have hq0 : 0 ≤ q := by linarith [qStar_gt_one]
  have hF_cont : ContinuousOn F (Set.Icc 0 (1 / 2)) := by
    refine ((Continuous.rpow_const continuous_id (fun _ => Or.inr hq0)).add
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hq0))).continuousOn.add ?_
    exact ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))).const_mul (2 * c)).continuousOn
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt F (q * (x ^ (q - 1) - (1 - x) ^ (q - 1) +
        c * (x * (1 - x)) ^ (r - 1) * (1 - 2 * x))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hprod : 0 < x * (1 - x) := mul_pos hx0 hx1
    have hd1 : HasDerivAt (fun t => t ^ q) (q * x ^ (q - 1)) x :=
      ((hasDerivAt_id x).rpow_const (p := q) (Or.inl hx0.ne')).congr_deriv (by dsimp only [id]; ring)
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => (1 - t) ^ q) (-q * (1 - x) ^ (q - 1)) x :=
      (hsub.rpow_const (p := q) (Or.inl hx1.ne')).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t => 2 * c * (t * (1 - t)) ^ r)
        (2 * c * (r * (x * (1 - x)) ^ (r - 1) * (1 - 2 * x))) x := by
      have hmul : HasDerivAt (fun t => t * (1 - t)) (1 - 2 * x) x :=
        ((hasDerivAt_id x).mul hsub).congr_deriv (by dsimp only [id]; ring)
      exact ((hmul.rpow_const (p := r) (Or.inl hprod.ne')).const_mul (2 * c)).congr_deriv (by ring)
    have hres := (hd1.add hd2).add hd3
    have hval : q * (x ^ (q - 1) - (1 - x) ^ (q - 1) + c * (x * (1 - x)) ^ (r - 1) * (1 - 2 * x)) =
        q * x ^ (q - 1) + -q * (1 - x) ^ (q - 1) + 2 * c * (r * (x * (1 - x)) ^ (r - 1) * (1 - 2 * x)) := by
      simp only [r]; ring
    rw [hval]; exact hres
  have hF_mono : MonotoneOn F (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact hF_cont
    · intro x hx; rw [interior_Icc] at hx
      exact (hF_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hF_deriv x hx).deriv]
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hprod : 0 < x * (1 - x) := mul_pos hx0 hx1
      apply mul_nonneg (by linarith)
      let y := x / (1 - x)
      have hy : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hx0 hx1, (div_le_one hx1).mpr (by linarith [hx.2])⟩
      have hya := haux y hy
      -- Multiply hya by (1 - x) > 0 and divide by (x * (1 - x))^(1 - r) > 0
      have hmult : ((1 - x) * (y ^ (1 - r) - y ^ r)) ≤ (1 - x) * (c * (1 - y)) :=
        mul_le_mul_of_nonneg_left hya hx1.le
      have hrhs : (1 - x) * (c * (1 - y)) = c * (1 - 2 * x) := by
        simp only [y]; field_simp [hx1.ne']; ring
      have hlhs : (1 - x) * (y ^ (1 - r) - y ^ r) =
          (x * (1 - x)) ^ (1 - r) * ((1 - x) ^ (q - 1) - x ^ (q - 1)) := by
        have h1 : (1 - x) * y ^ (1 - r) = x ^ (1 - r) * (1 - x) ^ r := by
          simp only [y, Real.div_rpow hx0.le hx1.le]
          rw [mul_div_assoc', mul_comm (1 - x), mul_div_assoc]
          have hdiv : (1 - x) / (1 - x) ^ (1 - r) = (1 - x) ^ r := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hx1 _).ne', ← Real.rpow_add hx1,
              show r + (1 - r) = 1 by ring, Real.rpow_one]
          rw [hdiv]
        have h2 : (1 - x) * y ^ r = x ^ r * (1 - x) ^ (1 - r) := by
          simp only [y, Real.div_rpow hx0.le hx1.le]
          rw [mul_div_assoc', mul_comm (1 - x), mul_div_assoc]
          have hdiv : (1 - x) / (1 - x) ^ r = (1 - x) ^ (1 - r) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hx1 _).ne', ← Real.rpow_add hx1,
              show 1 - r + r = 1 by ring, Real.rpow_one]
          rw [hdiv]
        have h3 : (x * (1 - x)) ^ (1 - r) * (1 - x) ^ (q - 1) = x ^ (1 - r) * (1 - x) ^ r := by
          rw [Real.mul_rpow hx0.le hx1.le, mul_assoc, ← Real.rpow_add hx1]
          congr 2; simp only [r]; ring
        have h4 : (x * (1 - x)) ^ (1 - r) * x ^ (q - 1) = x ^ r * (1 - x) ^ (1 - r) := by
          rw [Real.mul_rpow hx0.le hx1.le, mul_right_comm, ← Real.rpow_add hx0]
          congr 2; simp only [r]; ring
        linarith
      rw [hrhs, hlhs] at hmult
      have hpos_p : 0 < (x * (1 - x)) ^ (1 - r) := Real.rpow_pos_of_pos hprod _
      have hinv : (x * (1 - x)) ^ (r - 1) = ((x * (1 - x)) ^ (1 - r))⁻¹ := by
        rw [← Real.rpow_neg hprod.le]; congr 1; ring
      rw [hinv]
      have := (le_div_iff₀' hpos_p).mpr hmult
      rw [div_eq_inv_mul] at this
      linarith
  have hfinal := hF_mono ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
  simp only [F, c, r, q, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hfinal
  linarith

private lemma q_three_var_bound {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hsum : u + v + w = 1) :
    u ^ qStar + v ^ qStar + w ^ qStar + 2 * (u * v * w) ^ (qStar / 2) ≤ 1 := by
  -- Reduce by symmetry to the case u ≥ v and u ≥ w (so u ≥ 1/3)
  suffices hmain : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      b ≤ a → c ≤ a →
      a ^ qStar + b ^ qStar + c ^ qStar + 2 * (a * b * c) ^ (qStar / 2) ≤ 1 by
    rcases le_total u v with huv | hvu
    · rcases le_total v w with hvw | hwv
      · have := hmain w u v hw hu hv (by linarith) (by linarith) hvw
        simpa only [show w * u * v = u * v * w by ring, add_comm, add_left_comm, add_assoc] using this
      · have := hmain v u w hv hu hw (by linarith) huv hwv
        simpa only [show v * u * w = u * v * w by ring, add_comm, add_left_comm, add_assoc] using this
    · rcases le_total u w with huw | hwu
      · have := hmain w u v hw hu hv (by linarith) huw (by linarith)
        simpa only [show w * u * v = u * v * w by ring, add_comm, add_left_comm, add_assoc] using this
      · exact hmain u v w hu hv hw hsum hvu hwu
  intro a b c ha hb hc h1 hba hca
  have ha_ge : 1 / 3 ≤ a := by linarith
  by_cases ha1 : a = 1
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    subst ha1 hb0 hc0
    simp [Real.zero_rpow (by linarith [qStar_gt_one] : qStar ≠ 0),
      Real.zero_rpow (by linarith [qStar_gt_one] : qStar / 2 ≠ 0)]
  · have ha_lt : a < 1 := lt_of_le_of_ne (by linarith) ha1
    have hS : 0 < 1 - a := by linarith
    -- WLOG b ≤ c
    wlog hbc : b ≤ c generalizing b c
    · have := this c b hc hb (by linarith) hca hba (le_of_not_ge hbc)
      simpa only [show a * c * b = a * b * c by ring, add_comm, add_left_comm, add_assoc] using this
    let t := b / (1 - a)
    have ht0 : 0 ≤ t := div_nonneg hb hS.le
    have ht1 : t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hS (by norm_num)]; linarith
    have hb_eq : b = (1 - a) * t := by simp [t, mul_div_cancel₀ _ hS.ne']
    have hc_eq : c = (1 - a) * (1 - t) := by
      have : b + c = 1 - a := by linarith
      linarith [hb_eq]
    have hstep := q_two_var_step ha_ge ht0 ht1
    have hscaled : b ^ qStar + c ^ qStar + 2 * (a * b * c) ^ (qStar / 2) ≤
        (1 - a) ^ qStar * (2 * (1 / 2 : ℝ) ^ qStar +
          2 * a ^ (qStar / 2) * (1 / 4 : ℝ) ^ (qStar / 2)) := by
      have hEq : b ^ qStar + c ^ qStar + 2 * (a * b * c) ^ (qStar / 2) =
          (1 - a) ^ qStar * (t ^ qStar + (1 - t) ^ qStar +
            2 * a ^ (qStar / 2) * (t * (1 - t)) ^ (qStar / 2)) := by
        rw [hb_eq, hc_eq, Real.mul_rpow hS.le ht0, Real.mul_rpow hS.le (by linarith)]
        have h3 : (a * ((1 - a) * t) * ((1 - a) * (1 - t))) ^ (qStar / 2) =
            (1 - a) ^ qStar * (a ^ (qStar / 2) * (t * (1 - t)) ^ (qStar / 2)) := by
          have hrw : a * ((1 - a) * t) * ((1 - a) * (1 - t)) =
              ((1 - a) ^ (2 : ℕ)) * (a * (t * (1 - t))) := by ring
          rw [hrw, Real.mul_rpow (by positivity) (by nlinarith),
            Real.mul_rpow ha (by nlinarith),
            ← Real.rpow_natCast (1 - a) 2, ← Real.rpow_mul hS.le]
          congr 2; ring
        rw [h3]; ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hS.le _)
    let s := (1 - a) / (2 * a)
    have ha_pos : 0 < a := by linarith
    have hs0 : 0 ≤ s := div_nonneg hS.le (by linarith)
    have hs1 : s ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h12s : 1 + 2 * s = 1 / a := by simp only [s]; field_simp [ha_pos.ne']; ring
    have hphi := q_one_var_phi hs0 hs1
    have hG_le : a ^ qStar + (1 - a) ^ qStar * (2 * (1 / 2 : ℝ) ^ qStar +
        2 * a ^ (qStar / 2) * (1 / 4 : ℝ) ^ (qStar / 2)) ≤ 1 := by
      have h1_4 : ((1 / 4 : ℝ)) ^ (qStar / 2) = (1 / 2 : ℝ) ^ qStar := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hs_pow : (1 - a) ^ qStar * (1 / 2 : ℝ) ^ qStar = a ^ qStar * s ^ qStar := by
        rw [← Real.mul_rpow hS.le (by norm_num), ← Real.mul_rpow ha_pos.le hs0]
        congr 1; simp only [s]; field_simp [ha_pos.ne']
      let y := (1 + 2 * s) ^ (qStar / 2)
      have hy_pos : 0 < y := Real.rpow_pos_of_pos (by linarith) _
      have hy_sq : y ^ 2 = (1 + 2 * s) ^ qStar := by
        simp only [y, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + 2 * s)]
        congr 1; ring
      have ha_q : a ^ qStar = (y ^ 2)⁻¹ := by
        rw [hy_sq, h12s, one_div, Real.inv_rpow ha_pos.le, inv_inv]
      have ha_qh : a ^ (qStar / 2) = y⁻¹ := by
        simp only [y, h12s, one_div, Real.inv_rpow ha_pos.le, inv_inv]
      have hmul_phi : 0 ≤ (y + 1) * (y * (y - 1) - 2 * s ^ qStar) := by
        have : y * (y - 1) - 2 * s ^ qStar = (1 + 2 * s) ^ qStar - (1 + 2 * s) ^ (qStar / 2) - 2 * s ^ qStar := by
          rw [← hy_sq]; simp only [y]; ring
        rw [this]
        exact mul_nonneg (by linarith) hphi
      have h2s : 1 + 2 * s ^ qStar * (1 + y⁻¹) ≤ y ^ 2 := by
        have hstep1 : 2 * s ^ qStar * (y + 1) ≤ (y ^ 2 - 1) * y := by nlinarith
        have hstep2 := (div_le_iff₀ hy_pos).mpr hstep1
        have hEq1 : 2 * s ^ qStar * (y + 1) / y = 2 * s ^ qStar * (1 + y⁻¹) := by
          field_simp [hy_pos.ne']
        linarith
      have hEqG : a ^ qStar + (1 - a) ^ qStar * (2 * (1 / 2 : ℝ) ^ qStar +
          2 * a ^ (qStar / 2) * (1 / 4 : ℝ) ^ (qStar / 2)) =
          (y ^ 2)⁻¹ * (1 + 2 * s ^ qStar * (1 + y⁻¹)) := by
        rw [h1_4]
        calc a ^ qStar + (1 - a) ^ qStar * (2 * (1 / 2 : ℝ) ^ qStar + 2 * a ^ (qStar / 2) * (1 / 2 : ℝ) ^ qStar)
            = a ^ qStar + 2 * ((1 - a) ^ qStar * (1 / 2 : ℝ) ^ qStar) * (1 + a ^ (qStar / 2)) := by ring
          _ = a ^ qStar + 2 * (a ^ qStar * s ^ qStar) * (1 + a ^ (qStar / 2)) := by rw [hs_pow]
          _ = (y ^ 2)⁻¹ * (1 + 2 * s ^ qStar * (1 + y⁻¹)) := by rw [ha_q, ha_qh]; ring
      rw [hEqG]
      calc (y ^ 2)⁻¹ * (1 + 2 * s ^ qStar * (1 + y⁻¹))
          ≤ (y ^ 2)⁻¹ * y ^ 2 := mul_le_mul_of_nonneg_left h2s (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    linarith

private lemma N3_algebraic {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hrel : x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * z = 1) :
    1 ≤ x ^ pStar + y ^ pStar + z ^ pStar := by
  by_contra hlt
  push Not at hlt
  let S := x ^ pStar + y ^ pStar + z ^ pStar
  have hS_pos : 0 < S := by
    have h1 : 0 ≤ x ^ pStar := Real.rpow_nonneg hx _
    have h2 : 0 ≤ y ^ pStar := Real.rpow_nonneg hy _
    have h3 : 0 ≤ z ^ pStar := Real.rpow_nonneg hz _
    by_contra h0
    have hS0 : S = 0 := le_antisymm (le_of_not_gt h0) (by linarith)
    have hx0 : x = 0 := by
      have : x ^ pStar = 0 := by linarith
      exact (Real.rpow_eq_zero hx pStar_pos.ne').mp this
    have hy0 : y = 0 := by
      have : y ^ pStar = 0 := by linarith
      exact (Real.rpow_eq_zero hy pStar_pos.ne').mp this
    have hz0 : z = 0 := by
      have : z ^ pStar = 0 := by linarith
      exact (Real.rpow_eq_zero hz pStar_pos.ne').mp this
    rw [hx0, hy0, hz0] at hrel; norm_num at hrel
  let u := x ^ pStar / S
  let v := y ^ pStar / S
  let w := z ^ pStar / S
  have hq3 := q_three_var_bound (div_nonneg (Real.rpow_nonneg hx _) hS_pos.le)
    (div_nonneg (Real.rpow_nonneg hy _) hS_pos.le)
    (div_nonneg (Real.rpow_nonneg hz _) hS_pos.le)
    (by rw [← add_div, ← add_div, div_self hS_pos.ne'])
  have hSq_lt : S ^ qStar < 1 := Real.rpow_lt_one hS_pos.le hlt (by linarith [qStar_gt_one])
  have hx2 : x ^ 2 = S ^ qStar * u ^ qStar := by
    rw [← Real.mul_rpow hS_pos.le (div_nonneg (Real.rpow_nonneg hx _) hS_pos.le)]
    simp only [mul_div_cancel₀ _ hS_pos.ne']
    rw [← Real.rpow_mul hx, pStar_mul_qStar, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hy2 : y ^ 2 = S ^ qStar * v ^ qStar := by
    rw [← Real.mul_rpow hS_pos.le (div_nonneg (Real.rpow_nonneg hy _) hS_pos.le)]
    simp only [mul_div_cancel₀ _ hS_pos.ne']
    rw [← Real.rpow_mul hy, pStar_mul_qStar, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hz2 : z ^ 2 = S ^ qStar * w ^ qStar := by
    rw [← Real.mul_rpow hS_pos.le (div_nonneg (Real.rpow_nonneg hz _) hS_pos.le)]
    simp only [mul_div_cancel₀ _ hS_pos.ne']
    rw [← Real.rpow_mul hz, pStar_mul_qStar, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hxyz : x * y * z = S ^ (3 * qStar / 2) * (u * v * w) ^ (qStar / 2) := by
    have hmul : (x * y * z) ^ pStar = S ^ (3 : ℕ) * (u * v * w) := by
      rw [Real.mul_rpow (mul_nonneg hx hy) hz, Real.mul_rpow hx hy]
      simp only [u, v, w]; field_simp [hS_pos.ne']
    have h1 : x * y * z = ((x * y * z) ^ pStar) ^ (qStar / 2) := by
      rw [← Real.rpow_mul (by positivity), show pStar * (qStar / 2) = 1 by linarith [pStar_mul_qStar],
        Real.rpow_one]
    rw [h1, hmul, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast S 3, ← Real.rpow_mul hS_pos.le]
    congr 2; ring
  have hSq32 : S ^ (3 * qStar / 2) ≤ S ^ qStar :=
    Real.rpow_le_rpow_of_exponent_ge hS_pos hlt.le (by linarith [qStar_gt_one])
  have h1 : 1 ≤ S ^ qStar * (u ^ qStar + v ^ qStar + w ^ qStar + 2 * (u * v * w) ^ (qStar / 2)) := by
    have h2xyz : 2 * x * y * z = 2 * (x * y * z) := by ring
    rw [← hrel, hx2, hy2, hz2, h2xyz, hxyz]
    have hnn : 0 ≤ (u * v * w) ^ (qStar / 2) := Real.rpow_nonneg (by positivity) _
    nlinarith
  have h2 : S ^ qStar * (u ^ qStar + v ^ qStar + w ^ qStar + 2 * (u * v * w) ^ (qStar / 2)) ≤ S ^ qStar := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq3 (Real.rpow_nonneg hS_pos.le _)
  linarith

private lemma N3_angles {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = Real.pi) :
    1 ≤ W a + W b + W c := by
  by_cases ha2 : Real.pi / 2 ≤ a
  · linarith [W_cos_sin_ge_one hb hc (by linarith), W_nonneg a]
  by_cases hb2 : Real.pi / 2 ≤ b
  · linarith [W_cos_sin_ge_one ha hc (by linarith), W_nonneg b]
  by_cases hc2 : Real.pi / 2 ≤ c
  · linarith [W_cos_sin_ge_one ha hb (by linarith), W_nonneg c]
  push Not at ha2 hb2 hc2
  have hca : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha2.le⟩
  have hcb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb2.le⟩
  have hcc : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hc2.le⟩
  have hrel : (Real.cos a) ^ 2 + (Real.cos b) ^ 2 + (Real.cos c) ^ 2 +
      2 * Real.cos a * Real.cos b * Real.cos c = 1 := by
    have hc_eq : Real.cos c = -Real.cos (a + b) := by
      rw [show c = Real.pi - (a + b) by linarith, Real.cos_pi_sub]
    rw [hc_eq, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  rw [W, W, W, abs_of_nonneg hca, abs_of_nonneg hcb, abs_of_nonneg hcc]
  exact N3_algebraic hca hcb hcc hrel

private lemma N3_general (θ₀ θ₁ θ₂ : ℝ) :
    1 ≤ W (θ₁ - θ₀) + W (θ₂ - θ₁) + W (θ₂ - θ₀) := by
  -- Reduce to sorted angles in [0, π)
  have hshift : ∀ x : ℝ, ∃ k : ℤ, 0 ≤ x - k * Real.pi ∧ x - k * Real.pi < Real.pi := by
    intro x
    refine ⟨⌊x / Real.pi⌋, ?_, ?_⟩
    · have := Int.floor_le (x / Real.pi)
      have := (mul_le_mul_of_nonneg_right this Real.pi_pos.le)
      rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at this; linarith
    · have := Int.lt_floor_add_one (x / Real.pi)
      have := (mul_lt_mul_of_pos_right this Real.pi_pos)
      rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at this; linarith
  have hW_int : ∀ x : ℝ, ∀ k : ℤ, W (x + k * Real.pi) = W x := by
    intro x k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, W_add_pi, ih]
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, W_sub_pi, ih]
  obtain ⟨k₀, h0a, h0b⟩ := hshift θ₀
  obtain ⟨k₁, h1a, h1b⟩ := hshift θ₁
  obtain ⟨k₂, h2a, h2b⟩ := hshift θ₂
  let x₀ := θ₀ - k₀ * Real.pi
  let x₁ := θ₁ - k₁ * Real.pi
  let x₂ := θ₂ - k₂ * Real.pi
  have hW01 : W (θ₁ - θ₀) = W (x₁ - x₀) := by
    have : θ₁ - θ₀ = (x₁ - x₀) + ((k₁ - k₀ : ℤ) : ℝ) * Real.pi := by
      simp only [x₀, x₁, Int.cast_sub]; ring
    rw [this, hW_int]
  have hW12 : W (θ₂ - θ₁) = W (x₂ - x₁) := by
    have : θ₂ - θ₁ = (x₂ - x₁) + ((k₂ - k₁ : ℤ) : ℝ) * Real.pi := by
      simp only [x₁, x₂, Int.cast_sub]; ring
    rw [this, hW_int]
  have hW02 : W (θ₂ - θ₀) = W (x₂ - x₀) := by
    have : θ₂ - θ₀ = (x₂ - x₀) + ((k₂ - k₀ : ℤ) : ℝ) * Real.pi := by
      simp only [x₀, x₂, Int.cast_sub]; ring
    rw [this, hW_int]
  rw [hW01, hW12, hW02]
  -- Sort x₀, x₁, x₂
  suffices hsorted : ∀ y₀ y₁ y₂ : ℝ, 0 ≤ y₀ → y₀ ≤ y₁ → y₁ ≤ y₂ → y₂ < Real.pi →
      1 ≤ W (y₁ - y₀) + W (y₂ - y₁) + W (y₂ - y₀) by
    rcases le_total x₀ x₁ with h01 | h10
    · rcases le_total x₁ x₂ with h12 | h21
      · exact hsorted x₀ x₁ x₂ h0a h01 h12 h2b
      · rcases le_total x₀ x₂ with h02 | h20
        · have := hsorted x₀ x₂ x₁ h0a h02 h21 h1b
          rw [← W_neg (x₁ - x₂), neg_sub] at this
          linarith
        · have := hsorted x₂ x₀ x₁ h2a h20 h01 h1b
          rw [← W_neg (x₀ - x₂), ← W_neg (x₁ - x₂), neg_sub, neg_sub] at this
          linarith
    · rcases le_total x₀ x₂ with h02 | h20
      · have := hsorted x₁ x₀ x₂ h1a h10 h02 h2b
        rw [← W_neg (x₀ - x₁), neg_sub] at this
        linarith
      · rcases le_total x₁ x₂ with h12 | h21
        · have := hsorted x₁ x₂ x₀ h1a h12 h20 h0b
          rw [← W_neg (x₀ - x₁), ← W_neg (x₀ - x₂), neg_sub, neg_sub] at this
          linarith
        · have := hsorted x₂ x₁ x₀ h2a h21 h10 h0b
          rw [← W_neg (x₁ - x₂), ← W_neg (x₀ - x₁), ← W_neg (x₀ - x₂), neg_sub, neg_sub, neg_sub] at this
          linarith
  intro y₀ y₁ y₂ hy0 h01 h12 hy2
  rw [← W_pi_sub (y₂ - y₀)]
  exact N3_angles (by linarith) (by linarith) (by linarith) (by ring)

/-! ### Part 7: Lemma 3 — `T₁` bound `W(w) + W(w - (π/2 + ρ)) ≥ 1 + (sin ρ)^pStar` -/

private lemma T1_bound {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ Real.pi / 6)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2 - ρ) :
    1 + (Real.sin ρ) ^ pStar ≤ (Real.sin (α + ρ)) ^ pStar + (Real.cos α) ^ pStar := by
  let h : ℝ → ℝ := fun t => (Real.sin (t + ρ)) ^ pStar + (Real.cos t) ^ pStar
  -- Symmetry: h(π/2 - ρ - t) = h(t), so WLOG α ≤ (π/2 - ρ)/2
  suffices hhalf : ∀ t : ℝ, 0 ≤ t → t ≤ (Real.pi / 2 - ρ) / 2 →
      1 + (Real.sin ρ) ^ pStar ≤ h t by
    rcases le_total α ((Real.pi / 2 - ρ) / 2) with hle | hge
    · exact hhalf α hα0 hle
    · let t := Real.pi / 2 - ρ - α
      have ht_eq : t = Real.pi / 2 - ρ - α := rfl
      have ht := hhalf t (by linarith [ht_eq]) (by linarith [ht_eq])
      have hsym : h t = h α := by
        simp only [h, t]
        rw [show Real.pi / 2 - ρ - α + ρ = Real.pi / 2 - α by ring, Real.sin_pi_div_two_sub,
          show Real.pi / 2 - ρ - α = Real.pi / 2 - (α + ρ) by ring, Real.cos_pi_div_two_sub, add_comm]
      rwa [hsym] at ht
  intro t ht0 ht1
  -- Auxiliary φ(x) = (cos x)^(pStar - 1) * sin x on [0, π/2]
  let φ : ℝ → ℝ := fun x => (Real.cos x) ^ (pStar - 1) * Real.sin x
  let s₀ : ℝ := 1 / Real.sqrt pStar
  have hs₀_pos : 0 < s₀ := div_pos one_pos (Real.sqrt_pos.mpr pStar_pos)
  let θ₀ : ℝ := Real.arcsin s₀
  have hθ₀_gt : Real.pi / 4 < θ₀ := by
    have hs : Real.sqrt 2 / 2 < s₀ := by
      simp only [s₀]
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr pStar_pos)]
      have hsq : (Real.sqrt 2 * Real.sqrt pStar) ^ 2 < 2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt pStar_pos.le]
        linarith [pStar_lt_two]
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg pStar]
    have hsin4 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
      rw [← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← hsin4]
    have hs1 : s₀ ≤ 1 := by
      simp only [s₀]; rw [div_le_one (Real.sqrt_pos.mpr pStar_pos)]
      rw [Real.le_sqrt (by norm_num) pStar_pos.le]; linarith [pStar_gt_one]
    exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg 2]) hs hs1
  have hθ₀_lt : θ₀ < Real.pi / 2 := by
    have hs1 : s₀ < 1 := by
      simp only [s₀]; rw [div_lt_one (Real.sqrt_pos.mpr pStar_pos)]
      rw [Real.lt_sqrt (by norm_num)]; linarith [pStar_gt_one]
    have hsin2 : Real.arcsin 1 = Real.pi / 2 := Real.arcsin_one
    rw [← hsin2]
    exact Real.arcsin_lt_arcsin (by linarith [hs₀_pos]) hs1 le_rfl
  have hsin_θ₀ : Real.sin θ₀ = s₀ := by
    apply Real.sin_arcsin
    · linarith [hs₀_pos]
    · simp only [s₀]; rw [div_le_one (Real.sqrt_pos.mpr pStar_pos)]
      rw [Real.le_sqrt (by norm_num) pStar_pos.le]; linarith [pStar_gt_one]
  have hφ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt φ ((Real.cos x) ^ (pStar - 2) * (1 - pStar * (Real.sin x) ^ 2)) x := by
    intro x hx
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have h1 := hasDerivAt_cos_rpow_deriv hcos
    have h2 : HasDerivAt (fun z => -pStar * φ z)
        (pStar * (Real.cos x) ^ (pStar - 2) * (pStar * (Real.sin x) ^ 2 - 1)) x :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by simp only [φ]; ring))
    have h3 : HasDerivAt φ
        ((-1 / pStar) * (pStar * (Real.cos x) ^ (pStar - 2) * (pStar * (Real.sin x) ^ 2 - 1))) x :=
      (h2.const_mul (-1 / pStar)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun z => by field_simp [pStar_pos.ne']))
    exact h3.congr_deriv (by field_simp [pStar_pos.ne']; ring)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (Real.pi / 2)) := by
    have h1 : Continuous (fun x => (Real.cos x) ^ (pStar - 1)) :=
      Continuous.rpow_const Real.continuous_cos (fun _ => Or.inr (by linarith [pStar_gt_one]))
    exact (h1.mul Real.continuous_sin).continuousOn
  have hφ_mono : MonotoneOn φ (Set.Icc 0 θ₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact hφ_cont.mono (Set.Icc_subset_Icc le_rfl hθ₀_lt.le)
    · intro x hx; rw [interior_Icc] at hx
      exact (hφ_deriv x ⟨hx.1, by linarith [hx.2, hθ₀_lt]⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hφ_deriv x ⟨hx.1, by linarith [hx.2, hθ₀_lt]⟩).deriv]
      have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hθ₀_lt]⟩
      have hst : Real.sin x ≤ s₀ := by
        rw [← hsin_θ₀]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hθ₀_lt.le hx.2.le
      have hsq : (Real.sin x) ^ 2 ≤ s₀ ^ 2 :=
        sq_le_sq' (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, hθ₀_lt])]) hst
      have hs0sq : s₀ ^ 2 = 1 / pStar := by simp [s₀, Real.sq_sqrt pStar_pos.le]
      rw [hs0sq] at hsq
      have : pStar * (Real.sin x) ^ 2 ≤ 1 := by
        calc pStar * (Real.sin x) ^ 2 ≤ pStar * (1 / pStar) := mul_le_mul_of_nonneg_left hsq pStar_pos.le
          _ = 1 := mul_one_div_cancel pStar_pos.ne'
      exact mul_nonneg (Real.rpow_nonneg hcos.le _) (by linarith)
  have hφ_anti : AntitoneOn φ (Set.Icc θ₀ (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hφ_cont.mono (Set.Icc_subset_Icc (by linarith [hθ₀_gt, Real.pi_pos]) le_rfl)
    · intro x hx; rw [interior_Icc] at hx
      exact (hφ_deriv x ⟨by linarith [hx.1, hθ₀_gt, Real.pi_pos], hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hφ_deriv x ⟨by linarith [hx.1, hθ₀_gt, Real.pi_pos], hx.2⟩).deriv]
      have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, hθ₀_gt, Real.pi_pos], hx.2⟩
      have hst : s₀ ≤ Real.sin x := by
        rw [← hsin_θ₀]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₀_gt, Real.pi_pos]) hx.2.le hx.1.le
      have hsq : s₀ ^ 2 ≤ (Real.sin x) ^ 2 :=
        sq_le_sq' (by linarith [hs₀_pos]) hst
      have hs0sq : s₀ ^ 2 = 1 / pStar := by simp [s₀, Real.sq_sqrt pStar_pos.le]
      rw [hs0sq] at hsq
      have : 1 ≤ pStar * (Real.sin x) ^ 2 := by
        calc 1 = pStar * (1 / pStar) := (mul_one_div_cancel pStar_pos.ne').symm
          _ ≤ pStar * (Real.sin x) ^ 2 := mul_le_mul_of_nonneg_left hsq pStar_pos.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hcos.le _) (by linarith)
  -- Show h is monotone on [0, (π/2 - ρ)/2]
  have hh_mono : MonotoneOn h (Set.Icc 0 ((Real.pi / 2 - ρ) / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · have h1 : Continuous (fun x => (Real.sin (x + ρ)) ^ pStar) :=
        Continuous.rpow_const (by fun_prop) (fun _ => Or.inr pStar_pos.le)
      have h2 : Continuous (fun x => (Real.cos x) ^ pStar) :=
        Continuous.rpow_const Real.continuous_cos (fun _ => Or.inr pStar_pos.le)
      exact (h1.add h2).continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have hsin_pos : 0 < Real.sin (x + ρ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
      have hcos_pos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
      have hd1 := (((hasDerivAt_id x).add_const ρ).sin).rpow_const (p := pStar) (Or.inl hsin_pos.ne')
      have hd2 := (Real.hasDerivAt_cos x).rpow_const (p := pStar) (Or.inl hcos_pos.ne')
      exact (hd1.add hd2).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hsin_pos : 0 < Real.sin (x + ρ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
      have hcos_pos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
      have hd1 : HasDerivAt (fun z => (Real.sin (z + ρ)) ^ pStar)
          (pStar * (Real.sin (x + ρ)) ^ (pStar - 1) * Real.cos (x + ρ)) x :=
        ((((hasDerivAt_id x).add_const ρ).sin).rpow_const (p := pStar) (Or.inl hsin_pos.ne')).congr_deriv
          (by dsimp only [id]; ring)
      have hd2 := hasDerivAt_cos_rpow hcos_pos
      have hdh : HasDerivAt h (pStar * (φ (Real.pi / 2 - ρ - x) - φ x)) x :=
        (hd1.add hd2).congr_deriv (by
          simp only [φ]
          rw [show Real.pi / 2 - ρ - x = Real.pi / 2 - (x + ρ) by ring,
            Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; ring)
      rw [hdh.deriv]
      apply mul_nonneg pStar_pos.le
      let u := Real.pi / 2 - ρ - x
      have hxu : x ≤ u := by simp only [u]; linarith [hx.2]
      have hu_le : u ≤ Real.pi / 2 - x := by simp only [u]; linarith
      have hx_le4 : x ≤ Real.pi / 4 := by linarith [hx.2]
      have hφ_ge : φ x ≤ φ u := by
        by_cases huθ : u ≤ θ₀
        · exact hφ_mono ⟨hx.1.le, by linarith⟩ ⟨by linarith [hx.1], huθ⟩ hxu
        · have hu_gt : θ₀ ≤ u := le_of_not_ge huθ
          have h1 : φ (Real.pi / 2 - x) ≤ φ u :=
            hφ_anti ⟨hu_gt, by linarith [hx.1]⟩ ⟨by linarith, by linarith [hx.1]⟩ hu_le
          have h2 : φ x ≤ φ (Real.pi / 2 - x) := by
            simp only [φ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
            have hsc : Real.sin x ≤ Real.cos x := by
              rw [← Real.cos_pi_div_two_sub]
              exact Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [hx.1, Real.pi_pos]) (by linarith [hx_le4])
            have hs_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos])
            have hpow : (Real.sin x) ^ (2 - pStar) ≤ (Real.cos x) ^ (2 - pStar) :=
              Real.rpow_le_rpow hs_pos.le hsc (by linarith [pStar_lt_two])
            have hmul := mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (Real.rpow_nonneg hcos_pos.le (pStar - 1)) (Real.rpow_nonneg hs_pos.le (pStar - 1)))
            have hL : (Real.cos x) ^ (pStar - 1) * (Real.sin x) ^ (pStar - 1) * (Real.sin x) ^ (2 - pStar) =
                (Real.cos x) ^ (pStar - 1) * Real.sin x := by
              rw [mul_assoc, ← Real.rpow_add hs_pos, show pStar - 1 + (2 - pStar) = 1 by ring, Real.rpow_one]
            have hR : (Real.cos x) ^ (pStar - 1) * (Real.sin x) ^ (pStar - 1) * (Real.cos x) ^ (2 - pStar) =
                (Real.sin x) ^ (pStar - 1) * Real.cos x := by
              rw [mul_right_comm, ← Real.rpow_add hcos_pos, show pStar - 1 + (2 - pStar) = 1 by ring,
                Real.rpow_one, mul_comm]
            linarith
          exact le_trans h2 h1
      linarith
  have h0_le := hh_mono ⟨le_rfl, by linarith⟩ ⟨ht0, ht1⟩ ht0
  simp only [h, zero_add, Real.cos_zero, Real.one_rpow] at h0_le
  linarith

/-! ### Part 8: Proposition 2.1 for `N = 5` and Main `N = 5` Potential Bound -/

private lemma prop21_N5 (x0 x1 x2 x3 x4 : ℝ) :
    4 ≤ |1 - (x1 - x0)| + |1 - (x2 - x0)| + |1 - (x3 - x0)| + |1 - (x4 - x0)| +
        |1 - (x2 - x1)| + |1 - (x3 - x1)| + |1 - (x4 - x1)| +
        |1 - (x3 - x2)| + |1 - (x4 - x2)| + |1 - (x4 - x3)| := by
  linarith [
    le_abs_self (1 - (x1 - x0)),
    le_abs_self (1 - (x2 - x0)),
    neg_le_abs (1 - (x3 - x0)),
    neg_le_abs (1 - (x4 - x0)),
    le_abs_self (1 - (x2 - x1)),
    le_abs_self (1 - (x3 - x1)),
    neg_le_abs (1 - (x4 - x1)),
    le_abs_self (1 - (x3 - x2)),
    le_abs_self (1 - (x4 - x2)),
    le_abs_self (1 - (x4 - x3))
  ]

/-- Sum of `W(θ_j - θ_i)` over all `i < j` in `Fin 5`. -/
private noncomputable def pairSum5 (θ : Fin 5 → ℝ) : ℝ :=
  W (θ 1 - θ 0) + W (θ 2 - θ 0) + W (θ 3 - θ 0) + W (θ 4 - θ 0) +
  W (θ 2 - θ 1) + W (θ 3 - θ 1) + W (θ 4 - θ 1) +
  W (θ 3 - θ 2) + W (θ 4 - θ 2) + W (θ 4 - θ 3)

private lemma pairSum5_eq_half_sum (θ : Fin 5 → ℝ) :
    ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, W (θ i - θ j) = 2 * pairSum5 θ := by
  simp only [pairSum5, Fin.sum_univ_five, Finset.sum_erase_eq_sub, Finset.mem_univ, sub_self]
  have hW : ∀ a b : ℝ, W (a - b) = W (b - a) := fun a b => by rw [← W_neg (a - b), neg_sub]
  rw [hW (θ 0) (θ 1), hW (θ 0) (θ 2), hW (θ 0) (θ 3), hW (θ 0) (θ 4),
    hW (θ 1) (θ 2), hW (θ 1) (θ 3), hW (θ 1) (θ 4),
    hW (θ 2) (θ 3), hW (θ 2) (θ 4), hW (θ 3) (θ 4)]
  ring

private lemma pairSum5_perm (θ : Fin 5 → ℝ) (σ : Equiv.Perm (Fin 5)) :
    pairSum5 (θ ∘ σ) = pairSum5 θ := by
  have h : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, W ((θ ∘ σ) i - (θ ∘ σ) j) =
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, W (θ i - θ j) := by
    refine Fintype.sum_bijective σ σ.bijective _ _ (fun i => ?_)
    simp only [Function.comp_apply]
    refine Finset.sum_bij (s := Finset.univ.erase i) (t := Finset.univ.erase (σ i))
      (fun j _ => σ j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h => hj.1 (σ.injective h), Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro b hb
      rw [Finset.mem_erase] at hb
      refine ⟨σ.symm b, ?_, by simp⟩
      rw [Finset.mem_erase]
      exact ⟨fun h => hb.1 (by rw [← h]; simp), Finset.mem_univ _⟩
  linarith [pairSum5_eq_half_sum (θ ∘ σ), pairSum5_eq_half_sum θ, h]

private lemma pairSum5_shift_mod_pi (θ : Fin 5 → ℝ) (c : ℝ) (k : Fin 5 → ℤ) :
    pairSum5 (fun i => θ i + c + k i * Real.pi) = pairSum5 θ := by
  have hW_int : ∀ x : ℝ, ∀ m : ℤ, W (x + m * Real.pi) = W x := by
    intro x m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, W_add_pi, ih]
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, W_sub_pi, ih]
  have hpair : ∀ i j : Fin 5,
      W ((θ j + c + k j * Real.pi) - (θ i + c + k i * Real.pi)) = W (θ j - θ i) := by
    intro i j
    have : (θ j + c + k j * Real.pi) - (θ i + c + k i * Real.pi) =
        (θ j - θ i) + ((k j - k i : ℤ) : ℝ) * Real.pi := by simp; ring
    rw [this, hW_int]
  simp only [pairSum5, hpair]

private lemma pairSum5_neg (θ : Fin 5 → ℝ) :
    pairSum5 (fun i => -θ i) = pairSum5 θ := by
  simp only [pairSum5]
  have h : ∀ a b : ℝ, W (-b - -a) = W (b - a) := fun a b => by
    rw [show -b - -a = -(b - a) by ring, W_neg]
  simp only [h]

/-- Distance of `x` modulo `π` to `π / 2`: `|x mod π - π / 2|`. -/
private noncomputable def distPi2 (x : ℝ) : ℝ :=
  |x - ↑⌊x / Real.pi⌋ * Real.pi - Real.pi / 2|

private lemma distPi2_nonneg (x : ℝ) : 0 ≤ distPi2 x := abs_nonneg _

private lemma distPi2_symm (x : ℝ) : distPi2 (-x) = distPi2 x := by
  simp only [distPi2]
  by_cases hint : ∃ m : ℤ, x = m * Real.pi
  · obtain ⟨m, rfl⟩ := hint
    have h1 : ⌊(m * Real.pi) / Real.pi⌋ = m := by
      rw [mul_div_cancel_right₀ _ Real.pi_pos.ne', Int.floor_intCast]
    have h2 : ⌊(-(m * Real.pi)) / Real.pi⌋ = -m := by
      rw [neg_div, mul_div_cancel_right₀ _ Real.pi_pos.ne', ← Int.cast_neg, Int.floor_intCast]
    rw [h1, h2]; simp [abs_neg]
  · have hnf : ¬ ∃ m : ℤ, x / Real.pi = m := fun ⟨m, hm⟩ =>
      hint ⟨m, by rw [← hm, div_mul_cancel₀ _ Real.pi_pos.ne']⟩
    have hfl : ⌊(-x) / Real.pi⌋ = -⌊x / Real.pi⌋ - 1 := by
      rw [neg_div, Int.floor_neg]
      have hne : (⌊x / Real.pi⌋ : ℝ) ≠ x / Real.pi := fun h => hnf ⟨⌊x / Real.pi⌋, h.symm⟩
      have hlt : (⌊x / Real.pi⌋ : ℝ) < x / Real.pi := lt_of_le_of_ne (Int.floor_le _) hne
      have hceil : ⌈x / Real.pi⌉ = ⌊x / Real.pi⌋ + 1 := by
        apply le_antisymm
        · exact Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
        · have : ⌊x / Real.pi⌋ < ⌈x / Real.pi⌉ := by
            exact_mod_cast lt_of_lt_of_le hlt (Int.le_ceil _)
          omega
      omega
    rw [hfl]
    push_cast
    rw [show -x - (-↑⌊x / Real.pi⌋ - 1) * Real.pi - Real.pi / 2 =
        -(x - ↑⌊x / Real.pi⌋ * Real.pi - Real.pi / 2) by ring, abs_neg]

private lemma distPi2_eq_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi) :
    distPi2 x = |x - Real.pi / 2| := by
  have hfl : ⌊x / Real.pi⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0 Real.pi_pos.le, (div_lt_one Real.pi_pos).mpr h1⟩
  simp [distPi2, hfl]

/-- For a normalized configuration with `θ 0 = 0`, `θ 1 = π/2 + ρ` (`0 ≤ ρ < π/6`) realizing
    the minimal distance to `π/2`, every remaining angle `u ∈ [0, π)` lies in
    `T₁ = {0} ∪ [π/2 + ρ, π)` or `T₂ = [2ρ, π/2 - ρ]`. -/
private lemma angle_in_T1_or_T2 {ρ u : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < Real.pi / 6)
    (hu0 : 0 ≤ u) (hu1 : u < Real.pi)
    (hmin0 : ρ ≤ distPi2 u) (hmin1 : ρ ≤ distPi2 (u - (Real.pi / 2 + ρ))) :
    (u = 0 ∨ Real.pi / 2 + ρ ≤ u) ∨ (2 * ρ ≤ u ∧ u ≤ Real.pi / 2 - ρ) := by
  rw [distPi2_eq_of_mem_Ico hu0 hu1] at hmin0
  by_cases hhi : Real.pi / 2 + ρ ≤ u
  · exact Or.inl (Or.inr hhi)
  · have hu_le : u ≤ Real.pi / 2 - ρ := by
      rcases le_or_gt u (Real.pi / 2) with h | h
      · rw [abs_of_nonpos (by linarith)] at hmin0; linarith
      · rw [abs_of_pos (by linarith)] at hmin0; linarith
    by_cases hu_zero : u = 0
    · exact Or.inl (Or.inl hu_zero)
    · right
      refine ⟨?_, hu_le⟩
      -- Show 2*ρ ≤ u using ρ ≤ distPi2 (u - (π/2 + ρ))
      have hdiff_in : 0 ≤ u - (Real.pi / 2 + ρ) + Real.pi ∧
          u - (Real.pi / 2 + ρ) + Real.pi < Real.pi := by
        constructor <;> linarith [Real.pi_pos]
      have hfl : ⌊(u - (Real.pi / 2 + ρ)) / Real.pi⌋ = -1 := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ Real.pi_pos]; norm_num; linarith [Real.pi_pos]
        · rw [div_lt_iff₀ Real.pi_pos]; norm_num; linarith
      simp only [distPi2, hfl, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at hmin1
      rw [show u - (Real.pi / 2 + ρ) + Real.pi - Real.pi / 2 = u - ρ by ring] at hmin1
      -- Wait: if u < ρ, then |u - ρ| = ρ - u < ρ since u > 0!
      have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
      rcases le_or_gt u ρ with h | h
      · rw [abs_of_nonpos (by linarith)] at hmin1; linarith
      · rw [abs_of_pos (by linarith)] at hmin1; linarith

private lemma T1_contrib {ρ w : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ Real.pi / 6)
    (hw : w = 0 ∨ (Real.pi / 2 + ρ ≤ w ∧ w < Real.pi)) :
    1 + (Real.sin ρ) ^ pStar ≤ W w + W (w - (Real.pi / 2 + ρ)) := by
  rcases hw with rfl | ⟨hw1, hw2⟩
  · rw [W_zero, zero_sub, W_neg, W, add_comm (Real.pi / 2) ρ, Real.cos_add_pi_div_two, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hρ0 (by linarith [Real.pi_pos]))]
  · let α := w - (Real.pi / 2 + ρ)
    have hα0 : 0 ≤ α := by simp only [α]; linarith
    have hα1 : α ≤ Real.pi / 2 - ρ := by simp only [α]; linarith
    have h1 : W w = (Real.sin (α + ρ)) ^ pStar := by
      have : w = Real.pi / 2 + (α + ρ) := by simp only [α]; ring
      rw [this, W, show Real.pi / 2 + (α + ρ) = (α + ρ) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))]
    have h2 : W (w - (Real.pi / 2 + ρ)) = (Real.cos α) ^ pStar := by
      rw [show w - (Real.pi / 2 + ρ) = α from rfl, W,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)]
    rw [h1, h2]
    exact T1_bound hρ0 hρ1 hα0 hα1

private lemma pairSum5_ge_four (θ : Fin 5 → ℝ) : 4 ≤ pairSum5 θ := by
  -- Check whether any pair has distPi2 < π/6
  by_cases hex : ∃ p : Fin 5 × Fin 5, p.1 ≠ p.2 ∧ distPi2 (θ p.2 - θ p.1) < Real.pi / 6
  · -- Case II: pick the pair minimizing distPi2
    let S : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hSne : S.Nonempty := ⟨(0, 1), by simp [S]⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := S.exists_min_image (fun p => distPi2 (θ p.2 - θ p.1)) hSne
    have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀_mem).2
    let ρ := distPi2 (θ p₀.2 - θ p₀.1)
    have hρ0 : 0 ≤ ρ := distPi2_nonneg _
    have hρ1 : ρ < Real.pi / 6 := by
      obtain ⟨q, hq_ne, hq_lt⟩ := hex
      exact lt_of_le_of_lt (hp₀_min q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_ne⟩)) hq_lt
    -- Reindex so p₀.1 ↦ 0 and p₀.2 ↦ 1
    have hperm : ∃ σ : Equiv.Perm (Fin 5), σ 0 = p₀.1 ∧ σ 1 = p₀.2 := by
      let σ₁ := Equiv.swap (0 : Fin 5) p₀.1
      let q := σ₁.symm p₀.2
      have hq0 : q ≠ 0 := by
        intro h; apply hp₀_ne
        have : p₀.2 = σ₁ 0 := by rw [← h]; simp [q]
        simpa [σ₁] using this.symm
      let σ₂ := Equiv.swap (1 : Fin 5) q
      refine ⟨σ₂.trans σ₁, ?_, ?_⟩
      · simp [Equiv.trans_apply, σ₂, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hq0.symm, σ₁]
      · simp [Equiv.trans_apply, σ₂, q]
    obtain ⟨σ, hσ0, hσ1⟩ := hperm
    rw [← pairSum5_perm θ σ]
    let φ := θ ∘ σ
    have hφ_min : ∀ i j : Fin 5, i ≠ j → ρ ≤ distPi2 (φ j - φ i) := fun i j hij =>
      hp₀_min (σ i, σ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hij (σ.injective h)⟩)
    have hφ01 : distPi2 (φ 1 - φ 0) = ρ := by simp [φ, hσ0, hσ1, ρ]
    -- Shift by -φ 0 and reduce modulo π into [0, π)
    let k : Fin 5 → ℤ := fun i => -⌊(φ i - φ 0) / Real.pi⌋
    let ψ : Fin 5 → ℝ := fun i => φ i + (-φ 0) + k i * Real.pi
    rw [← pairSum5_shift_mod_pi φ (-φ 0) k]
    have hψ_mem : ∀ i : Fin 5, 0 ≤ ψ i ∧ ψ i < Real.pi := by
      intro i
      simp only [ψ, k, Int.cast_neg, neg_mul]
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((φ i - φ 0) / Real.pi)) Real.pi_pos.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((φ i - φ 0) / Real.pi)) Real.pi_pos
      rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1 h2
      constructor <;> linarith
    have hψ0 : ψ 0 = 0 := by simp [ψ, k]
    have hψ_dist : ∀ i j : Fin 5, distPi2 (ψ j - ψ i) = distPi2 (φ j - φ i) := by
      intro i j
      have hdiff : ψ j - ψ i = (φ j - φ i) + ((k j - k i : ℤ) : ℝ) * Real.pi := by
        simp only [ψ, Int.cast_sub]; ring
      rw [hdiff]
      simp only [distPi2]
      have hfl : ⌊((φ j - φ i) + ((k j - k i : ℤ) : ℝ) * Real.pi) / Real.pi⌋ =
          ⌊(φ j - φ i) / Real.pi⌋ + (k j - k i) := by
        rw [add_div, mul_div_cancel_right₀ _ Real.pi_pos.ne', Int.floor_add_intCast]
      rw [hfl]; push_cast; ring_nf
    have hψ1_abs : |ψ 1 - Real.pi / 2| = ρ := by
      rw [← distPi2_eq_of_mem_Ico (hψ_mem 1).1 (hψ_mem 1).2, ← sub_zero (ψ 1), ← hψ0, hψ_dist, hφ01]
    -- Optionally negate and reduce mod π so ψ 1 = π/2 + ρ
    suffices hnorm : ∀ η : Fin 5 → ℝ,
        η 0 = 0 → η 1 = Real.pi / 2 + ρ →
        (∀ i : Fin 5, 0 ≤ η i ∧ η i < Real.pi) →
        (∀ i : Fin 5, i ≠ 0 → ρ ≤ distPi2 (η i)) →
        (∀ i : Fin 5, i ≠ 1 → ρ ≤ distPi2 (η i - (Real.pi / 2 + ρ))) →
        4 ≤ pairSum5 η by
      rcases le_or_gt (Real.pi / 2) (ψ 1) with hge | hlt
      · have hψ1 : ψ 1 = Real.pi / 2 + ρ := by
          rw [abs_of_nonneg (by linarith)] at hψ1_abs; linarith
        refine hnorm ψ hψ0 hψ1 hψ_mem ?_ ?_
        · intro i hi
          have := hφ_min 0 i hi.symm
          rwa [← hψ_dist, hψ0, sub_zero] at this
        · intro i hi
          have := hφ_min 1 i hi.symm
          rwa [← hψ_dist, hψ1] at this
      · have hψ1 : ψ 1 = Real.pi / 2 - ρ := by
          rw [abs_of_nonpos (by linarith)] at hψ1_abs; linarith
        -- Reflect: η i = (-ψ i) mod π
        rw [← pairSum5_neg ψ]
        let k' : Fin 5 → ℤ := fun i => -⌊(-ψ i) / Real.pi⌋
        let η : Fin 5 → ℝ := fun i => -ψ i + 0 + k' i * Real.pi
        rw [← pairSum5_shift_mod_pi (fun i => -ψ i) 0 k']
        have hη_mem : ∀ i : Fin 5, 0 ≤ η i ∧ η i < Real.pi := by
          intro i
          simp only [η, k', add_zero, Int.cast_neg, neg_mul]
          have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((-ψ i) / Real.pi)) Real.pi_pos.le
          have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((-ψ i) / Real.pi)) Real.pi_pos
          rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1 h2
          constructor <;> linarith
        have hη0 : η 0 = 0 := by simp [η, k', hψ0]
        have hη1 : η 1 = Real.pi / 2 + ρ := by
          have h1_pos : 0 < ψ 1 := by linarith [Real.pi_pos]
          have hfl : ⌊(-ψ 1) / Real.pi⌋ = -1 := by
            rw [Int.floor_eq_iff]
            constructor
            · rw [le_div_iff₀ Real.pi_pos]; norm_num; linarith [(hψ_mem 1).2]
            · rw [div_lt_iff₀ Real.pi_pos]; norm_num; linarith
          simp only [η, k', add_zero]; rw [hfl, hψ1]; push_cast; ring
        have hη_dist : ∀ i j : Fin 5, distPi2 (η j - η i) = distPi2 (ψ j - ψ i) := by
          intro i j
          have hdiff : η j - η i = -(ψ j - ψ i) + ((k' j - k' i : ℤ) : ℝ) * Real.pi := by
            simp only [η, Int.cast_sub]; ring
          rw [hdiff]
          simp only [distPi2]
          have hfl : ⌊(-(ψ j - ψ i) + ((k' j - k' i : ℤ) : ℝ) * Real.pi) / Real.pi⌋ =
              ⌊(-(ψ j - ψ i)) / Real.pi⌋ + (k' j - k' i) := by
            rw [add_div, mul_div_cancel_right₀ _ Real.pi_pos.ne', Int.floor_add_intCast]
          rw [hfl]; push_cast
          have : -(ψ j - ψ i) + (↑(k' j) - ↑(k' i)) * Real.pi -
              (↑⌊-(ψ j - ψ i) / Real.pi⌋ + (↑(k' j) - ↑(k' i))) * Real.pi - Real.pi / 2 =
              -(ψ j - ψ i) - ↑⌊-(ψ j - ψ i) / Real.pi⌋ * Real.pi - Real.pi / 2 := by ring
          rw [this]
          exact distPi2_symm (ψ j - ψ i)
        refine hnorm η hη0 hη1 hη_mem ?_ ?_
        · intro i hi
          have := hφ_min 0 i hi.symm
          rw [← hψ_dist, ← hη_dist, hη0, sub_zero] at this
          exact this
        · intro i hi
          have := hφ_min 1 i hi.symm
          rw [← hψ_dist, ← hη_dist, hη1] at this
          exact this
    -- Now prove 4 ≤ pairSum5 η for normalized η (η 0 = 0, η 1 = π/2 + ρ)
    intro η hη0 hη1 hη_mem hmin0 hmin1
    let s := (Real.sin ρ) ^ pStar
    have hWb : W (η 1 - η 0) = s := by
      rw [hη0, hη1, sub_zero, W, show Real.pi / 2 + ρ = ρ + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hρ0 (by linarith [Real.pi_pos]))]
    have hclass : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 →
        (η i = 0 ∨ Real.pi / 2 + ρ ≤ η i) ∨ (2 * ρ ≤ η i ∧ η i ≤ Real.pi / 2 - ρ) :=
      fun i hi0 hi1 => angle_in_T1_or_T2 hρ0 hρ1 (hη_mem i).1 (hη_mem i).2 (hmin0 i hi0) (hmin1 i hi1)
    have hT1 : ∀ i : Fin 5, (η i = 0 ∨ Real.pi / 2 + ρ ≤ η i) →
        1 + s ≤ W (η i - η 0) + W (η i - η 1) := by
      intro i hi
      rw [hη0, sub_zero, hη1]
      exact T1_contrib hρ0 hρ1.le (hi.imp id (fun h => ⟨h, (hη_mem i).2⟩))
    have hT2 : ∀ i : Fin 5, 1 - s ≤ W (η i - η 0) + W (η i - η 1) := by
      intro i
      have h3 := N3_general (η 0) (η 1) (η i)
      rw [hWb] at h3
      linarith
    have hrem : 1 ≤ W (η 3 - η 2) + W (η 4 - η 3) + W (η 4 - η 2) :=
      N3_general (η 2) (η 3) (η 4)
    have hs_nn : 0 ≤ s := Real.rpow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hρ0 (by linarith [Real.pi_pos])) _
    have hdecomp : pairSum5 η =
        W (η 1 - η 0) +
        (W (η 2 - η 0) + W (η 2 - η 1)) +
        (W (η 3 - η 0) + W (η 3 - η 1)) +
        (W (η 4 - η 0) + W (η 4 - η 1)) +
        (W (η 3 - η 2) + W (η 4 - η 3) + W (η 4 - η 2)) := by
      simp only [pairSum5]; ring
    -- Split on membership of η 2, η 3, η 4 in T₁ vs T₂
    rcases hclass 2 (by decide) (by decide) with h2T1 | h2T2
    · -- At least one in T₁ (i = 2): cases (3,0), (2,1), (1,2) ALL work directly via hdecomp!
      have hc2 := hT1 2 h2T1
      rcases hclass 3 (by decide) (by decide) with h3T1 | _
      · have hc3 := hT1 3 h3T1
        have hc4 := hT2 4
        rw [hdecomp, hWb]; linarith
      · rcases hclass 4 (by decide) (by decide) with h4T1 | _
        · have hc3 := hT2 3
          have hc4 := hT1 4 h4T1
          rw [hdecomp, hWb]; linarith
        · have hc3 := hT2 3
          have hc4 := hT2 4
          rw [hdecomp, hWb]; linarith
    · rcases hclass 3 (by decide) (by decide) with h3T1 | h3T2
      · have hc2 := hT2 2
        have hc3 := hT1 3 h3T1
        have hc4 := hT2 4
        rw [hdecomp, hWb]; linarith
      · rcases hclass 4 (by decide) (by decide) with h4T1 | h4T2
        · have hc2 := hT2 2
          have hc3 := hT2 3
          have hc4 := hT1 4 h4T1
          rw [hdecomp, hWb]; linarith
        · -- Case (0, 3): all three η 2, η 3, η 4 ∈ T₂ = [2ρ, π/2 - ρ]
          -- Drop {u, b} where u = min(η 2, η 3, η 4)
          suffices h03 : ∀ u v w : ℝ,
              2 * ρ ≤ u → u ≤ v → v ≤ Real.pi / 2 - ρ →
              u ≤ w → w ≤ Real.pi / 2 - ρ →
              4 ≤ W (Real.pi / 2 + ρ) + W u + W v + W w +
                  W (u - (Real.pi / 2 + ρ)) + W (v - (Real.pi / 2 + ρ)) + W (w - (Real.pi / 2 + ρ)) +
                  W (v - u) + W (w - u) + W (w - v) by
            have hEq : pairSum5 η =
                W (Real.pi / 2 + ρ) + W (η 2) + W (η 3) + W (η 4) +
                W (η 2 - (Real.pi / 2 + ρ)) + W (η 3 - (Real.pi / 2 + ρ)) + W (η 4 - (Real.pi / 2 + ρ)) +
                W (η 3 - η 2) + W (η 4 - η 2) + W (η 4 - η 3) := by
              simp only [pairSum5, hη0, hη1, sub_zero]
            rw [hEq]
            rcases le_total (η 2) (η 3) with h23 | h32
            · rcases le_total (η 2) (η 4) with h24 | h42
              · exact h03 (η 2) (η 3) (η 4) h2T2.1 h23 h3T2.2 h24 h4T2.2
              · have := h03 (η 4) (η 2) (η 3) h4T2.1 h42 h2T2.2 (le_trans h42 h23) h3T2.2
                rw [← W_neg (η 2 - η 4), ← W_neg (η 3 - η 4), neg_sub, neg_sub] at this
                linarith
            · rcases le_total (η 3) (η 4) with h34 | h43
              · have := h03 (η 3) (η 2) (η 4) h3T2.1 h32 h2T2.2 h34 h4T2.2
                rw [← W_neg (η 2 - η 3), neg_sub] at this
                linarith
              · have := h03 (η 4) (η 3) (η 2) h4T2.1 h43 h3T2.2 (le_trans h43 h32) h2T2.2
                rw [← W_neg (η 3 - η 4), ← W_neg (η 2 - η 4), ← W_neg (η 2 - η 3),
                  neg_sub, neg_sub, neg_sub] at this
                linarith
          intro u v w hu huv hv huw hw
          have ht1 : 1 ≤ W v + W (w - v) + W w := by
            have := N3_general 0 v w; simpa only [sub_zero] using this
          have ht2 : 1 ≤ W (Real.pi / 2 + ρ) + W (u - (Real.pi / 2 + ρ)) + W u := by
            have := N3_general 0 (Real.pi / 2 + ρ) u; simpa only [sub_zero] using this
          have hv_c : 1 ≤ W (v - u) + W (v - (Real.pi / 2 + ρ)) := by
            rw [← W_neg (v - (Real.pi / 2 + ρ)), neg_sub]
            exact W_cos_sin_ge_one (by linarith) (by linarith) (by linarith)
          have hw_c : 1 ≤ W (w - u) + W (w - (Real.pi / 2 + ρ)) := by
            rw [← W_neg (w - (Real.pi / 2 + ρ)), neg_sub]
            exact W_cos_sin_ge_one (by linarith) (by linarith) (by linarith)
          linarith
  · -- Case I: all pairwise distPi2 ≥ π/6
    push Not at hex
    -- Reduce all angles modulo π into [0, π) and sort them
    let k : Fin 5 → ℤ := fun i => -⌊θ i / Real.pi⌋
    let ψ : Fin 5 → ℝ := fun i => θ i + 0 + k i * Real.pi
    rw [← pairSum5_shift_mod_pi θ 0 k]
    have hψ_mem : ∀ i : Fin 5, 0 ≤ ψ i ∧ ψ i < Real.pi := by
      intro i
      simp only [ψ, k, add_zero, Int.cast_neg, neg_mul]
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (θ i / Real.pi)) Real.pi_pos.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ i / Real.pi)) Real.pi_pos
      rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1 h2
      constructor <;> linarith
    have hψ_far : ∀ i j : Fin 5, i ≠ j → Real.pi / 6 ≤ distPi2 (ψ j - ψ i) := by
      intro i j hij
      have hdiff : ψ j - ψ i = (θ j - θ i) + ((k j - k i : ℤ) : ℝ) * Real.pi := by
        simp only [ψ, add_zero, Int.cast_sub]; ring
      rw [hdiff]
      simp only [distPi2]
      have hfl : ⌊((θ j - θ i) + ((k j - k i : ℤ) : ℝ) * Real.pi) / Real.pi⌋ =
          ⌊(θ j - θ i) / Real.pi⌋ + (k j - k i) := by
        rw [add_div, mul_div_cancel_right₀ _ Real.pi_pos.ne', Int.floor_add_intCast]
      rw [hfl]; push_cast
      have : (θ j - θ i) + (↑(k j) - ↑(k i)) * Real.pi -
          (↑⌊(θ j - θ i) / Real.pi⌋ + (↑(k j) - ↑(k i))) * Real.pi - Real.pi / 2 =
          (θ j - θ i) - ↑⌊(θ j - θ i) / Real.pi⌋ * Real.pi - Real.pi / 2 := by ring
      rw [this]
      exact hex (i, j) hij
    -- Sort ψ via Tuple.sort
    let σ := Tuple.sort ψ
    rw [← pairSum5_perm ψ σ]
    let η := ψ ∘ σ
    have hη_mono : Monotone η := Tuple.monotone_sort ψ
    have hη_pair : ∀ i j : Fin 5, i < j →
        |1 - (2 * η j / Real.pi - 2 * η i / Real.pi)| ≤ W (η j - η i) := by
      intro i j hij
      have h0 : 0 ≤ η j - η i := sub_nonneg.mpr (hη_mono hij.le)
      have hpi : η j - η i < Real.pi := by
        dsimp only [η, Function.comp_apply]
        linarith [(hψ_mem (σ i)).1, (hψ_mem (σ j)).2]
      have hfar : Real.pi / 6 ≤ |η j - η i - Real.pi / 2| := by
        rw [← distPi2_eq_of_mem_Ico h0 hpi]
        exact hψ_far (σ i) (σ j) (fun h => hij.ne (σ.injective h))
      have hEq : 1 - (2 * η j / Real.pi - 2 * η i / Real.pi) = 1 - 2 * (η j - η i) / Real.pi := by
        ring
      rw [hEq]
      exact W_ge_V_outer h0 hpi.le hfar
    have hp21 := prop21_N5 (2 * η 0 / Real.pi) (2 * η 1 / Real.pi) (2 * η 2 / Real.pi)
      (2 * η 3 / Real.pi) (2 * η 4 / Real.pi)
    simp only [pairSum5]
    linarith [
      hη_pair 0 1 (by decide), hη_pair 0 2 (by decide), hη_pair 0 3 (by decide), hη_pair 0 4 (by decide),
      hη_pair 1 2 (by decide), hη_pair 1 3 (by decide), hη_pair 1 4 (by decide),
      hη_pair 2 3 (by decide), hη_pair 2 4 (by decide), hη_pair 3 4 (by decide)
    ]

/-! ### Part 9: Angle parameterization of `UnitConfiguration` and `pStar ≤ transition 2` -/

private lemma unit_vec_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, (Real.cos θ = x ∧ Real.sin θ = y) ∨ (Real.cos θ = -x ∧ Real.sin θ = -y) := by
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Or.inl ⟨Real.cos_arccos (by nlinarith) (by nlinarith), ?_⟩⟩
    rw [Real.sin_arccos]
    have : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [this, Real.sqrt_sq hy]
  · refine ⟨Real.arccos (-x), Or.inr ⟨Real.cos_arccos (by nlinarith) (by nlinarith), ?_⟩⟩
    rw [Real.sin_arccos]
    have : 1 - (-x) ^ 2 = (-y) ^ 2 := by linarith
    rw [this, Real.sqrt_sq (by linarith)]

private lemma framePotential_ge_eight {p : ℝ} (hp0 : 0 < p) (hp1 : p < pStar)
    (X : Configuration 5) (hX : UnitConfiguration X) :
    8 ≤ framePotential p X := by
  have hang : ∀ i : Fin 5, ∃ θ : ℝ,
      (Real.cos θ = X i 0 ∧ Real.sin θ = X i 1) ∨
      (Real.cos θ = -X i 0 ∧ Real.sin θ = -X i 1) := by
    intro i
    have hi := hX i
    simp only [Fin.sum_univ_two] at hi
    exact unit_vec_angle hi
  choose θ hθ using hang
  have hdot : ∀ i j : Fin 5, |∑ c : Fin 2, X i c * X j c| = |Real.cos (θ i - θ j)| := by
    intro i j
    simp only [Fin.sum_univ_two, Real.cos_sub]
    rcases hθ i with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩ <;> rcases hθ j with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
    · rw [hi0, hi1, hj0, hj1]
    · rw [hi0, hi1, hj0, hj1, show X i 0 * -X j 0 + X i 1 * -X j 1 = -(X i 0 * X j 0 + X i 1 * X j 1) by ring, abs_neg]
    · rw [hi0, hi1, hj0, hj1, show -X i 0 * X j 0 + -X i 1 * X j 1 = -(X i 0 * X j 0 + X i 1 * X j 1) by ring, abs_neg]
    · rw [hi0, hi1, hj0, hj1, show -X i 0 * -X j 0 + -X i 1 * -X j 1 = X i 0 * X j 0 + X i 1 * X j 1 by ring]
  have hge_pStar : framePotential pStar X ≤ framePotential p X := by
    unfold framePotential
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    rw [hdot i j]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (Real.abs_cos_le_one _) hp0.le hp1.le
  have hfp_eq : framePotential pStar X = 2 * pairSum5 θ := by
    unfold framePotential
    simp_rw [hdot]
    exact pairSum5_eq_half_sum θ
  linarith [pairSum5_ge_four θ, hfp_eq, hge_pStar]

private lemma pStar_le_transition_two : pStar ≤ transition 2 := by
  unfold transition
  apply le_csSup transition_two_bddAbove
  intro p hp0 hp1 X hX
  rw [framePotential_repeatedAxes_2 hp0]
  exact framePotential_ge_eight hp0 hp1 X hX

end FrameTransition12

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1_H1_R2.H1 :=
  le_trans FrameTransition12.transition_one_le FrameTransition12.pStar_le_transition_two
