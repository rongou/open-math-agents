import OMAStatements.S_mo_512788
/- References:
Edward Nw., Taylor expansion nonlocal, 2026. https://mathoverflow.net/questions/512788/taylor-expansion-nonlocal?r=31
-/
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_512788
open scoped ENNReal Topology ContDiff NNReal

namespace FractionalEndpoint

noncomputable def q0 (q : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  q ^ j * Real.sin ((4 : ℝ) ^ j * x)

noncomputable def q1 (q x : ℝ) : ℝ := ∑' j, q0 q j x

lemma q2 {q : ℝ} (hq : 0 ≤ q) (j : ℕ) (x : ℝ) :
    ‖q0 q j x‖ ≤ q ^ j := by
  rw [q0, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq _), Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((4 : ℝ) ^ j * x)) (pow_nonneg hq j)

lemma q3 {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : Summable (fun j : ℕ => q ^ j) :=
  summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])

lemma q4 {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (x : ℝ) :
    Summable (fun j => q0 q j x) :=
  (q3 h0 h1).of_norm_bounded (fun j => q2 h0 j x)

lemma q5 {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : Continuous (q1 q) :=
  continuous_tsum (fun j => by unfold q0; fun_prop) (q3 h0 h1) (q2 h0)

lemma q6 {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (x : ℝ) :
    ‖q1 q x‖ ≤ (1 - q)⁻¹ := by
  have hn := (q3 h0 h1).of_nonneg_of_le (fun j => norm_nonneg (q0 q j x))
    (fun j => q2 h0 j x)
  calc
    _ ≤ ∑' j, ‖q0 q j x‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j : ℕ, q ^ j := hn.tsum_le_tsum (fun j => q2 h0 j x) (q3 h0 h1)
    _ = _ := tsum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])

/-- A majorant preserved by the recursion of the source partial sums. -/
noncomputable def q7 (t : ℝ) : ℝ := if t ≤ 1 then 4 * Real.sqrt t - t else 2

lemma q8 {t : ℝ} (ht : 0 ≤ t) :
    min t 1 + q7 (4 * t) / 2 ≤ q7 t := by
  have hs : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num]
  rcases le_or_gt t (1/4) with h | h
  · have ht1 : t ≤ 1 := by linarith
    rw [q7, if_pos (by linarith : 4 * t ≤ 1), q7, if_pos ht1,
      min_eq_left ht1, hs]
    linarith
  · rcases le_or_gt t 1 with h1 | h1
    · have hs1 : (1/2 : ℝ) ≤ Real.sqrt t := by
        have this := Real.sqrt_le_sqrt h.le
        rwa [show Real.sqrt (1/4 : ℝ) = 1/2 by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
          norm_num] at this
      have hst : t ≤ Real.sqrt t := by
        have hsq := Real.sq_sqrt ht
        have hs1' : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
        nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hs1')]
      rw [q7, if_neg (by linarith : ¬4 * t ≤ 1), q7, if_pos h1, min_eq_left h1]
      linarith
    · rw [q7, if_neg (by linarith : ¬4 * t ≤ 1), q7, if_neg h1.not_ge,
        min_eq_right h1.le]
      norm_num

lemma q9 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ q7 t := by
  by_cases h : t ≤ 1
  · have hst : t ≤ Real.sqrt t := by
      have hsq := Real.sq_sqrt ht
      have hs1 : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt h
      nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hs1)]
    rw [q7, if_pos h]
    linarith [Real.sqrt_nonneg t]
  · simp [q7, h]

lemma q10 (q : ℝ) (j : ℕ) (x : ℝ) :
    q0 q (j + 1) x = q * q0 q j (4 * x) := by
  unfold q0
  rw [pow_succ, pow_succ]
  ring_nf

lemma q11 (N : ℕ) (x : ℝ) :
    |∑ j ∈ Finset.range N, q0 (1/2) j x| ≤ q7 |x| := by
  induction N generalizing x with
  | zero => simpa using q9 (abs_nonneg x)
  | succ N ih =>
    rw [Finset.sum_range_succ', show q0 (1/2) 0 x = Real.sin x by simp [q0]]
    simp_rw [q10, ← Finset.mul_sum]
    calc
      _ ≤ |Real.sin x| + (1/2) * |∑ j ∈ Finset.range N, q0 (1/2) j (4 * x)| := by
        simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), add_comm] using
          abs_add_le ((1/2 : ℝ) * ∑ j ∈ Finset.range N, q0 (1/2) j (4 * x)) (Real.sin x)
      _ ≤ min |x| 1 + (1/2) * q7 (4 * |x|) := by
        have hi := ih (4 * x)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hi
        gcongr
        exact le_min Real.abs_sin_le_abs (Real.abs_sin_le_one x)
      _ ≤ _ := by
        have h := q8 (abs_nonneg x)
        linarith only [h]

lemma q12 {x : ℝ} (hx : |x| ≤ 1) :
    |q1 (1/2) x| ≤ 4 * Real.sqrt |x| := by
  have ht : Tendsto (fun N => ∑ j ∈ Finset.range N, q0 (1/2) j x) atTop
      (𝓝 (q1 (1/2) x)) :=
    (q4 (by norm_num) (by norm_num) x).hasSum.tendsto_sum_nat
  have hb : |q1 (1/2) x| ≤ q7 |x| :=
    le_of_tendsto ht.abs (Eventually.of_forall (fun N => q11 N x))
  rw [q7, if_pos hx] at hb
  linarith [abs_nonneg x]

/-- Every sine strictly above frequency 4^N vanishes at this q13. -/
noncomputable def q13 (N : ℕ) : ℝ := (Real.pi / 2) * (1/4 : ℝ) ^ N

lemma q14 (N : ℕ) : 0 < q13 N := by unfold q13; positivity

lemma q15 : Tendsto q13 atTop (𝓝 0) := by
  unfold q13
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/4 by norm_num) (show (1/4 : ℝ) < 1 by norm_num)).const_mul (Real.pi / 2)

lemma q16 (j : ℕ) : (1/4 : ℝ)^j * 4^j = 1 := by
  rw [← mul_pow]
  norm_num

lemma q17 (N : ℕ) :
    (N + 1 : ℕ) * (2 / Real.pi) * q13 N ≤ q1 (1/4) (q13 N) := by
  have pos := q14 N
  have hsum := (q4 (q := 1/4) (by norm_num) (by norm_num) (q13 N)).sum_add_tsum_nat_add (N+1)
  change _ + _ = q1 (1/4) (q13 N) at hsum
  have tail (j : ℕ) : q0 (1/4) (j + (N + 1)) (q13 N) = 0 := by
    have harg : (4 : ℝ) ^ (j + (N+1)) * q13 N = (↑(2 * 4^j : ℕ) : ℝ) * Real.pi := by
      unfold q13
      push_cast
      rw [pow_add, pow_succ]
      calc
        _ = 2 * 4^j * Real.pi * ((1/4 : ℝ)^N * 4^N) := by ring
        _ = _ := by rw [q16, mul_one]
    rw [q0, harg, Real.sin_nat_mul_pi, mul_zero]
  simp_rw [tail, tsum_zero, add_zero] at hsum
  rw [← hsum]
  calc
    _ = ∑ _j ∈ Finset.range (N + 1), 2 / Real.pi * q13 N := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hjN : j ≤ N := by simpa using hj
      have hpot : (4 : ℝ)^j ≤ 4^N := pow_le_pow_right₀ (by norm_num) hjN
      have harg : (4 : ℝ)^j * q13 N ≤ Real.pi / 2 := by
        calc
          _ ≤ (4 : ℝ)^N * q13 N := mul_le_mul_of_nonneg_right hpot pos.le
          _ = _ := by
            unfold q13
            calc
              _ = Real.pi / 2 * ((1/4 : ℝ)^N * 4^N) := by ring
              _ = _ := by rw [q16, mul_one]
      have hs := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ 4^j * q13 N) harg
      calc
        _ = (1/4 : ℝ)^j * (2 / Real.pi * (4^j * q13 N)) := by
          calc
            _ = (2 / Real.pi * q13 N) * ((1/4 : ℝ)^j * 4^j) := by rw [q16, mul_one]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

noncomputable def q18 (z : ℝ) : ℝ :=
  if |z| ≤ 1 then |z| ^ (-1/2 : ℝ) else |z| ^ (-3/2 : ℝ)

lemma q19 (z : ℝ) : 0 ≤ q18 z := by
  unfold q18
  split <;> exact Real.rpow_nonneg (abs_nonneg _) _

lemma q20 : Integrable q18 := by
  have hn : IntegrableOn (fun z : ℝ => z ^ (-1/2 : ℝ)) (Ioc 0 1) := by
    simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -1/2) (by norm_num)).def'
  have hf := integrableOn_Ioi_rpow_of_lt (show (-3/2 : ℝ) < -1 by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
  let p : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun z => z ^ (-1/2 : ℝ))
    + (Ioi (1 : ℝ)).indicator (fun z => z ^ (-3/2 : ℝ))
  have hp : Integrable p := (hn.integrable_indicator measurableSet_Ioc).add
    (hf.integrable_indicator measurableSet_Ioi)
  refine (hp.add hp.comp_neg).congr (Eventually.of_forall fun z => ?_)
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hneg : 0 < -z := neg_pos.mpr hz
    rcases le_or_gt (-z) 1 with h | h
    · simp [p, q18, abs_of_neg hz, hz.not_gt, hneg, h, not_lt.mpr h, show ¬1 < z by linarith]
    · simp [p, q18, abs_of_neg hz, hz.not_gt, hneg, h, h.not_ge, show ¬1 < z by linarith]
  · simp [p, q18, Real.zero_rpow (show (-1/2 : ℝ) ≠ 0 by norm_num)]
  · rcases le_or_gt z 1 with h | h
    · simp [p, q18, abs_of_pos hz, hz, h, not_lt.mpr h, show ¬1 < -z by linarith,
        show ¬0 < -z by linarith]
    · simp [p, q18, abs_of_pos hz, hz, h, h.not_ge, show ¬1 < -z by linarith,
        show ¬0 < -z by linarith]

lemma q21 {z b C : ℝ} (hb : ‖b‖ ≤ C * |z|) :
    ‖b / |z| ^ (3/2 : ℝ)‖ ≤ C * |z| ^ (-1/2 : ℝ) := by
  by_cases hz : z = 0
  · subst z
    simp [Real.zero_rpow (show (3/2 : ℝ) ≠ 0 by norm_num),
      Real.zero_rpow (show (-1/2 : ℝ) ≠ 0 by norm_num)]
  · have hpos : 0 < |z| := abs_pos.mpr hz
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    calc
      _ ≤ (C * |z|) / |z| ^ (3/2 : ℝ) :=
        div_le_div_of_nonneg_right hb (Real.rpow_nonneg hpos.le _)
      _ = _ := by
        rw [mul_div_assoc]
        congr 1
        simpa only [Real.rpow_one, show (1 - 3/2 : ℝ) = -1/2 by norm_num] using
          (Real.rpow_sub hpos 1 (3/2)).symm

noncomputable def q22 (φ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  (2 * φ x - φ (x + z) - φ (x - z)) / |z| ^ (3/2 : ℝ)

noncomputable def q23 (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, q22 φ x z

/-- The small increments use the Lipschitz bound, and the large increments use translation invariance. -/
lemma q24 {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) (hsupport : ∀ x, 1 ≤ |x| → φ x = 0) :
    Integrable (Function.uncurry (q22 φ)) ((volume : Measure ℝ).prod volume) := by
  have hφ : Integrable φ := hc.continuous.integrable_of_hasCompactSupport hcompact
  obtain ⟨L, hL⟩ := hcompact.deriv.exists_bound_of_continuous
    (hc.continuous_deriv (by simp))
  let K : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hlip : LipschitzWith K φ :=
    lipschitzWith_of_nnnorm_deriv_le (hc.differentiable (by simp)) fun x => by
      change ‖deriv φ x‖ ≤ max L 0
      exact (hL x).trans (le_max_left _ _)
  have hslices (z : ℝ) : Integrable (fun x => q22 φ x z) := by
    unfold q22
    have hdiff := ((hφ.const_mul 2).sub (hφ.comp_add_right z)).sub (hφ.comp_sub_right z)
    exact (hdiff.mul_const (|z| ^ (3/2 : ℝ))⁻¹).congr
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply, div_eq_mul_inv])
  have hφm : Measurable φ := hc.continuous.measurable
  have hmeas : Measurable (Function.uncurry (q22 φ)) := by
    unfold Function.uncurry q22
    fun_prop
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hslices, ?_⟩
  let N : ℝ := ∫ x, ‖φ x‖
  have hN : 0 ≤ N := integral_nonneg fun x => norm_nonneg _
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  refine (q20.const_mul (8 * (K : ℝ) + 4 * N)).mono' ?_
    (Eventually.of_forall fun z => ?_)
  · have hswap : Measurable (fun zx : ℝ × ℝ => ‖q22 φ zx.2 zx.1‖) :=
      (measurable_norm.comp hmeas).comp (measurable_snd.prodMk measurable_fst)
    exact hswap.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    by_cases hz : |z| ≤ 1
    · have hbound (x : ℝ) :
          ‖q22 φ x z‖ ≤ (Icc (-2 : ℝ) 2).indicator
            (fun _ => 2 * (K : ℝ) * q18 z) x := by
        by_cases hx : x ∈ Icc (-2 : ℝ) 2
        · rw [indicator_of_mem hx, q18, if_pos hz]
          apply q21
          have ha := hlip.norm_sub_le x (x+z)
          have hb := hlip.norm_sub_le x (x-z)
          rw [show x-(x+z) = -z by ring, norm_neg, Real.norm_eq_abs] at ha
          rw [show x-(x-z) = z by ring, Real.norm_eq_abs] at hb
          calc
            _ = ‖(φ x - φ (x+z)) + (φ x - φ (x-z))‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (by
              simp only [Real.norm_eq_abs] at ha hb ⊢
              linarith)
        · rw [indicator_of_notMem hx]
          have hx' : 2 < |x| := by
            contrapose! hx
            exact abs_le.mp hx
          have hp : 1 ≤ |x+z| := by
            have h := abs_sub_le x (-z) (0 : ℝ)
            simp only [sub_zero, sub_neg_eq_add, abs_neg] at h
            linarith
          have hm : 1 ≤ |x-z| := by
            have h := abs_sub_le x z (0 : ℝ)
            simp only [sub_zero] at h
            linarith
          simp [q22, hsupport x (by linarith), hsupport _ hp, hsupport _ hm]
      have hi : IntegrableOn (fun _ : ℝ => 2 * (K : ℝ) * q18 z) (Icc (-2 : ℝ) 2) :=
        integrableOn_const (measure_Icc_lt_top : volume (Icc (-2 : ℝ) 2) < ⊤).ne
      refine (integral_mono (hslices z).norm (hi.integrable_indicator measurableSet_Icc) hbound).trans ?_
      rw [integral_indicator_const _ measurableSet_Icc]
      have hvol : (volume (Icc (-2 : ℝ) 2)).toReal = 4 := by norm_num [Real.volume_Icc]
      simp only [Measure.real, hvol, smul_eq_mul]
      nlinarith [mul_nonneg hN (q19 z)]
    · let b : ℝ → ℝ := fun x =>
        (2 * ‖φ x‖ + ‖φ (x+z)‖ + ‖φ (x-z)‖) * q18 z
      have hb : Integrable b :=
        ((((hφ.norm.const_mul 2).add (hφ.norm.comp_add_right z)).add
          (hφ.norm.comp_sub_right z))).mul_const _
      have hle (x : ℝ) : ‖q22 φ x z‖ ≤ b x := by
        unfold q22 b
        rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _),
          q18, if_neg hz, show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg (abs_nonneg z),
          div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg z) _))
        calc
          _ ≤ ‖2 * φ x - φ (x+z)‖ + ‖φ (x-z)‖ := norm_sub_le _ _
          _ ≤ _ := by
            have h := norm_sub_le (2 * φ x) (φ (x+z))
            rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num] at h
            linarith
      refine (integral_mono (hslices z).norm hb hle).trans ?_
      unfold b
      have hadd := integral_add ((hφ.norm.const_mul 2).add (hφ.norm.comp_add_right z))
        (hφ.norm.comp_sub_right z)
      simp only [Pi.add_apply] at hadd
      rw [integral_mul_const, hadd, integral_add (hφ.norm.const_mul 2) (hφ.norm.comp_add_right z),
        integral_const_mul]
      have hplus : (∫ x, ‖φ (x+z)‖) = N :=
        integral_add_right_eq_self (fun x => ‖φ x‖) z
      have hsub : (∫ x, ‖φ (x-z)‖) = N := by
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x => ‖φ x‖) (-z)
      rw [hplus, hsub]
      change (2 * N + N + N) * _ ≤ _
      nlinarith [mul_nonneg hK (q19 z)]

noncomputable def q25 (a z : ℝ) : ℝ :=
  (2 - 2 * Real.cos (a*z)) / |z| ^ (3/2 : ℝ)

noncomputable def q26 : ℝ := ∫ z, q25 1 z

lemma q27 {a : ℝ} (ha : 0 < a) :
    (∫ z, q25 a z) = Real.sqrt a * q26 := by
  have hs (z : ℝ) : q25 a z = a ^ (3/2 : ℝ) * q25 1 (a*z) := by
    unfold q25
    rw [one_mul, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg z)]
    by_cases hz : z = 0
    · simp [hz]
    · have hzpow := Real.rpow_pos_of_pos (abs_pos.mpr hz) (3/2 : ℝ)
      field_simp [ne_of_gt (Real.rpow_pos_of_pos ha (3/2 : ℝ)), hzpow.ne']
  simp_rw [hs]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  change a ^ (3/2 : ℝ) * (a⁻¹ * q26) = Real.sqrt a * q26
  rw [show (3/2 : ℝ) = 1/2+1 by norm_num, Real.rpow_add ha, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp

/-- Move the test-function shifts onto the sine, then evaluate the multiplier by scaling. -/
lemma q28 {φ : ℝ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hk : Integrable (fun xz : ℝ × ℝ => q22 φ xz.1 xz.2)
      ((volume : Measure ℝ).prod volume))
    {a : ℝ} (ha : 0 < a) :
    (∫ x, Real.sin (a*x) * q23 φ x) =
      Real.sqrt a * q26 * (∫ x, Real.sin (a*x) * φ x) := by
  let v : ℝ → ℝ := fun x => Real.sin (a*x)
  have huv : Continuous v := by unfold v; fun_prop
  have bv (x : ℝ) : ‖v x‖ ≤ 1 := Real.abs_sin_le_one _
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hpair : Integrable (Function.uncurry (fun x z => v x * q22 φ x z))
      ((volume : Measure ℝ).prod volume) := by
    refine hk.bdd_mul (c := 1) (huv.measurable.comp measurable_fst).aestronglyMeasurable ?_
    exact Eventually.of_forall fun xz => bv xz.1
  have hslice (z : ℝ) :
      (∫ x, v x * q22 φ x z) = q25 a z * (∫ x, v x * φ x) := by
    have integ (ψ : ℝ → ℝ) (hψ : Integrable ψ) : Integrable (fun x => v x * ψ x) :=
      hψ.bdd_mul huv.aestronglyMeasurable (Eventually.of_forall bv)
    have integShift (b : ℝ) : Integrable (fun x => v (x+b) * φ x) :=
      hi.bdd_mul (by fun_prop)
        (Eventually.of_forall fun x => bv (x+b))
    have hplus : (∫ x, v x * φ (x+z)) = ∫ x, v (x-z) * φ x := by
      simpa only [add_sub_cancel_right] using
        integral_add_right_eq_self (fun x => v (x-z) * φ x) z
    have hminus : (∫ x, v x * φ (x-z)) = ∫ x, v (x+z) * φ x := by
      simpa only [sub_eq_add_neg, show ∀ x : ℝ, x + -z + z = x by intro x; ring] using
        integral_add_right_eq_self (μ := volume) (fun x => v (x+z) * φ x) (-z)
    have hshiftneg : Integrable (fun x => v (x-z) * φ x) := by
      simpa only [sub_eq_add_neg] using integShift (-z)
    simp only [q22]
    simp_rw [show ∀ x : ℝ, v x * ((2 * φ x - φ (x+z) - φ (x-z)) / |z|^(3/2 : ℝ)) =
      (2 * (v x * φ x) - v x * φ (x+z) - v x * φ (x-z)) * (|z|^(3/2 : ℝ))⁻¹ by
        intro x; rw [div_eq_mul_inv]; ring]
    have hsub₁ := integral_sub (((integ φ hi).const_mul 2).sub (integ _ (hi.comp_add_right z)))
      (integ _ (hi.comp_sub_right z))
    have hsub₂ := integral_sub ((integ φ hi).const_mul 2) (integ _ (hi.comp_add_right z))
    have hsub₃ := integral_sub ((integ φ hi).const_mul 2) hshiftneg
    have hsub₄ := integral_sub (((integ φ hi).const_mul 2).sub hshiftneg) (integShift z)
    simp only [Pi.sub_apply] at hsub₁ hsub₄
    rw [integral_mul_const, hsub₁, hsub₂, hplus, hminus, ← hsub₃, ← hsub₄]
    have htrig (x : ℝ) :
        2 * (v x * φ x) - v (x-z) * φ x - v (x+z) * φ x =
          (2 - 2 * Real.cos (a*z)) * (v x * φ x) := by
      simp only [v, mul_sub, mul_add, Real.sin_sub, Real.sin_add]
      ring
    simp_rw [htrig]
    rw [integral_const_mul, q25, div_eq_mul_inv]
    ring
  change (∫ x, v x * q23 φ x) = _
  simp only [q23, ← integral_const_mul]
  rw [integral_integral_swap hpair]
  simp_rw [hslice]
  rw [integral_mul_const, q27 ha, integral_const_mul]

lemma q29 {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) {ψ : ℝ → ℝ}
    (hψ : Integrable ψ) :
    (∫ x, q1 q x * ψ x) = ∑' j, ∫ x, q0 q j x * ψ x := by
  have hw (j : ℕ) : Continuous (q0 q j) := by unfold q0; fun_prop
  have hi (j : ℕ) : Integrable (fun x => q0 q j x * ψ x) :=
    hψ.bdd_mul (hw j).aestronglyMeasurable (Eventually.of_forall (q2 h0 j))
  have hsum : Summable (fun j => ∫ x, ‖q0 q j x * ψ x‖) := by
    refine ((q3 h0 h1).mul_right (∫ x, ‖ψ x‖)).of_nonneg_of_le
      (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => ?_)
    rw [← integral_const_mul]
    refine integral_mono (hi j).norm (hψ.norm.const_mul _) (fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (q2 h0 j x) (norm_nonneg _)
  calc
    _ = ∫ x, ∑' j, q0 q j x * ψ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact ((q4 h0 h1 x).hasSum.mul_right (ψ x)).tsum_eq.symm
    _ = _ := (hasSum_integral_of_summable_integral_norm hi hsum).tsum_eq.symm

lemma q30 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hvanish : ∀ x : ℝ, 1 ≤ |x| → φ x = 0) :
    (∫ x, q1 (1/4) x * q23 φ x) = ∫ x, (q26 * q1 (1/2) x) * φ x := by
  have hk := q24 hφ hc hvanish
  have ho : Integrable (q23 φ) := hk.integral_prod_left
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  rw [q29 (by norm_num) (by norm_num) ho]
  simp only [mul_assoc q26, integral_const_mul]
  rw [q29 (by norm_num) (by norm_num) hi, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [q0, mul_assoc, integral_const_mul]
  rw [q28 hφ.continuous hc hk (by positivity)]
  have hs : Real.sqrt ((4 : ℝ)^j) = 2^j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (4 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow,
      show Real.sqrt (4 : ℝ) = 2 by norm_num, Real.rpow_natCast]
  rw [hs]
  have heq : (1/4 : ℝ)^j * 2^j = (1/2 : ℝ)^j := by rw [← mul_pow]; norm_num
  linear_combination (q26 * (∫ x, Real.sin (4^j*x)*φ x)) * heq

noncomputable def q31 : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x => x 0
      invFun := fun t => EuclideanSpace.single 0 t
      left_inv := by
        intro x
        ext i
        fin_cases i
        simp
      right_inv := by intro t; simp
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  norm_map' := by
    intro x
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs,
      abs_abs]

lemma q32 (x : Space 1) (i : Fin 1) : x i = q31 x := by
  fin_cases i
  rfl

lemma q33 (x : Space 1) : |q31 x| = ‖x‖ := by
  rw [← Real.norm_eq_abs, q31.norm_map]

lemma q34 (x : ℝ) : ‖q31.symm x‖ = |x| := by
  rw [← Real.norm_eq_abs, q31.symm.norm_map]

lemma q35 (g : ℝ → ℝ) : (∫ x : Space 1, g (q31 x)) = ∫ t, g t :=
  q31.measurePreserving.integral_comp q31.toHomeomorph.measurableEmbedding g

lemma q36 (φ : Space 1 → ℝ) (x : Space 1) :
    fractionalLaplacianTest (1/4) φ x = q23 (φ ∘ q31.symm) (q31 x) := by
  unfold fractionalLaplacianTest q23
  rw [← q35]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [q22, Function.comp_apply, ← q31.map_add, ← q31.map_sub,
    q31.symm_apply_apply, q33]
  norm_num

lemma q37 :
    Solves (1/4) (q1 (1/4) ∘ q31) (fun x => q26 * q1 (1/2) (q31 x)) := by
  intro φ hφ hc hsupport
  let ψ := φ ∘ q31.symm
  have hd : ContDiff ℝ ∞ ψ := hφ.comp q31.symm.toContinuousLinearEquiv.contDiff
  have hcompact : HasCompactSupport ψ := hc.comp_homeomorph q31.symm.toHomeomorph
  have hvanish : ∀ t : ℝ, 1 ≤ |t| → ψ t = 0 := by
    intro t ht
    by_contra hn
    have hmem := hsupport (subset_tsupport φ hn)
    rw [Metric.mem_ball, dist_zero_right, q34] at hmem
    exact (not_lt_of_ge ht) hmem
  have hl : (∫ x : Space 1, q1 (1/4) (q31 x) * fractionalLaplacianTest (1/4) φ x) =
      ∫ t, q1 (1/4) t * q23 ψ t := by
    simp_rw [q36]
    exact q35 (fun t => q1 (1/4) t * q23 ψ t)
  have hr : (∫ x : Space 1, (q26 * q1 (1/2) (q31 x)) * φ x) =
      ∫ t, (q26 * q1 (1/2) t) * ψ t := by
    simpa only [ψ, Function.comp_apply, q31.symm_apply_apply] using
      q35 (fun t => (q26 * q1 (1/2) t) * ψ t)
  change (∫ x : Space 1, q1 (1/4) (q31 x) * fractionalLaplacianTest (1/4) φ x) = _
  rw [hl, hr]
  exact q30 hd hcompact hvanish

lemma q38 {v w : Space 1 → ℝ} (hv : Continuous v) (hw : Continuous w)
    {ρ : ℝ} (h : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Space 1) ρ), v x ≤ w x) :
    ∀ x ∈ Metric.ball (0 : Space 1) ρ, v x ≤ w x := by
  let bad := Metric.ball (0 : Space 1) ρ ∩ {x | w x < v x}
  have hbad : IsOpen bad := Metric.isOpen_ball.inter (isOpen_lt hw hv)
  have hzero : (volume : Measure (Space 1)) bad = 0 := by
    have hnull := ae_iff.mp ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp h)
    refine measure_mono_null ?_ hnull
    intro x hx hgood
    exact hx.2.not_ge (hgood hx.1)
  intro x hx
  by_contra! hn
  exact (hbad.measure_pos volume ⟨x, hx, hn⟩).ne' hzero

lemma q39 (P : MvPolynomial (Fin 1) ℝ) :
    Differentiable ℝ (fun t : ℝ => MvPolynomial.eval (fun _ => t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using differentiable_const (c := a)
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hP.mul differentiable_id

lemma q40 (p : ℝ → ℝ) (hp : Differentiable ℝ p) {A ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ t : ℝ, |t| < ρ → |q1 (1/4) t - p t| ≤ A * |t|) : False := by
  have hp0 : p 0 = 0 := by
    have h := hb 0 (by simpa using hρ)
    have hw : q1 (1/4) 0 = 0 := by simp [q1, q0]
    rw [hw, zero_sub, abs_neg, abs_zero, mul_zero] at h
    exact abs_nonpos_iff.mp h
  obtain ⟨B, hB⟩ := (hp 0).hasDerivAt.isBigO_sub.isBigOWith
  have hb' : ∀ᶠ t : ℝ in 𝓝 0, |p t| ≤ B * |t| := by
    simpa only [hp0, sub_zero, Real.norm_eq_abs] using hB.bound
  have hsρ : ∀ᶠ N in atTop, |q13 N| < ρ := q15.abs.eventually
    (gt_mem_nhds (by simpa using hρ))
  have hsB := q15.eventually hb'
  obtain ⟨k, hk⟩ := exists_nat_gt ((A+B) * (Real.pi / 2))
  have hsome : ∀ᶠ N : ℕ in atTop, |q13 N| < ρ ∧
      |p (q13 N)| ≤ B * |q13 N| ∧ k ≤ N :=
    hsρ.and (hsB.and (eventually_ge_atTop k))
  obtain ⟨N, hNr, hNB, hkN⟩ := hsome.exists
  have hpos := q14 N
  have hupper : q1 (1/4) (q13 N) ≤ (A+B) * q13 N := by
    have h1 := (le_abs_self _).trans (hb (q13 N) hNr)
    have h2 := (le_abs_self _).trans hNB
    rw [abs_of_pos hpos] at h1 h2
    linarith
  have hlow := q17 N
  have hcoeff : (↑(N + 1) : ℝ) * (2 / Real.pi) ≤ A+B :=
    le_of_mul_le_mul_right (hlow.trans hupper) hpos
  have hkN' : (k : ℝ) ≤ ↑(N + 1) := by exact_mod_cast (hkN.trans (Nat.le_succ N))
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← mul_div_assoc] at hcoeff
  have hc := (div_le_iff₀ hpi).mp hcoeff
  nlinarith

end FractionalEndpoint

open FractionalEndpoint

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512788.main) := by
  intro h
  have hs : (0 : ℝ) < 1/4 := by norm_num
  have hs' : (1/4 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 1/2 := by norm_num
  have hnint (k : ℤ) : (1/2 : ℝ) ≠ (k : ℝ) := by
    intro he
    have hke : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    exact (show (2 : ℤ) * k ≠ 1 by omega) (by exact_mod_cast hke)
  let u : Space 1 → ℝ := q1 (1/4) ∘ q31
  let f : Space 1 → ℝ := fun x => q26 * q1 (1/2) (q31 x)
  have hu : Continuous u := (q5 (by norm_num) (by norm_num)).comp q31.continuous
  have hf : Continuous f := ((q5 (by norm_num) (by norm_num)).comp
    q31.continuous).const_mul _
  have hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : Space 1 ∂volume, |u x| ≤ M := by
    refine ⟨(1-(1/4 : ℝ))⁻¹, by norm_num, Eventually.of_forall fun x => ?_⟩
    exact q6 (by norm_num) (by norm_num) (q31 x)
  have hg : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.ball (0 : Space 1) 1, |f x| ≤ C * ‖x‖^(1/2 : ℝ) := by
    refine ⟨4 * |q26| + 1, by positivity, fun x hx => ?_⟩
    have hx1 : |q31 x| ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact (q33 x).trans_le hx.le
    have hbound := q12 hx1
    rw [q33, Real.sqrt_eq_rpow] at hbound
    simp only [f, abs_mul]
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg q26)).trans (by
      nlinarith [Real.rpow_nonneg (norm_nonneg x) (1/2 : ℝ)])
  obtain ⟨P, _, A, ρ, _, hρ, _, hrem⟩ := h 1 (by norm_num) (1/4) (1/2) hs hs' hγ hnint u f
    hu.measurable hf.measurable hb hg q37
  let p : ℝ → ℝ := fun t => MvPolynomial.eval (fun _ => t) P
  have hp : Differentiable ℝ p := q39 P
  simp_rw [q32, show (1/2 : ℝ) + 2*(1/4 : ℝ) = 1 by norm_num,
    Real.rpow_one] at hrem
  have hpoint := q38 (hu.sub (hp.continuous.comp q31.continuous)).abs
    (continuous_norm.const_mul A) hrem
  apply q40 p hp hρ
  intro t ht
  have hx : q31.symm t ∈ Metric.ball (0 : Space 1) ρ := by
    rwa [Metric.mem_ball, dist_zero_right, q34]
  specialize hpoint (q31.symm t) hx
  change |u (q31.symm t) - p (q31 (q31.symm t))| ≤
    A * ‖q31.symm t‖ at hpoint
  simpa only [u, p, Function.comp_apply, q31.apply_symm_apply, q34]
    using hpoint
