import OMAStatements.S_mo_150024

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_150024

private theorem weight_eq (x t : ℝ) :
    weight x t = Real.exp (-x * (Real.cosh t - 1)) := by
  have ht := Real.cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at ht
  have hc := Real.cosh_sq_sub_sinh_sq (t / 2)
  unfold weight
  congr 1
  linear_combination x * ht + x * hc

private theorem weight_pos (x t : ℝ) : 0 < weight x t :=
  Real.exp_pos _

private theorem weight_le_one {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : weight x t ≤ 1 := by
  rw [weight, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

private theorem weight_mono {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    weight x b ≤ weight x a := by
  rw [weight_eq, weight_eq]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_right ?_ 1) (neg_nonpos.mpr hx))
  exact Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)] using hab)

private theorem half_sq_le_cosh_sub_one {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 2 ≤ Real.cosh t - 1 := by
  have hd (z : ℝ) :
      HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh z - 1) z :=
    (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
  have hm : MonotoneOn (fun z : ℝ => Real.sinh z - z) univ := by
    refine monotoneOn_of_deriv_nonneg convex_univ (by fun_prop)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun z _ => ?_)
    rw [(hd z).deriv, sub_nonneg, ← Real.cosh_zero]
    exact Real.cosh_le_cosh.mpr (by simp)
  have hs : t / 2 ≤ Real.sinh (t / 2) := by
    have h := hm (mem_univ (0 : ℝ)) (mem_univ (t / 2)) (by positivity : 0 ≤ t / 2)
    simpa using (sub_nonneg.mp (by simpa using h : 0 ≤ Real.sinh (t / 2) - t / 2))
  have hc := Real.cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at hc
  have hi := Real.cosh_sq_sub_sinh_sq (t / 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ Real.sinh (t / 2) + t / 2 by linarith)]

private theorem moment_continuous (k : ℕ) (x : ℝ) :
    Continuous (fun t : ℝ => t ^ k * weight x t) := by
  unfold weight
  fun_prop

private theorem expMoment (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(r * t))) =
      (k.factorial : ℝ) / r ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_one,
    ← Nat.cast_add, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast, Nat.cast_one] at h
  simpa [div_pow, div_eq_inv_mul, mul_comm] using h

private theorem expMoment_integrable (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(r * t))) (Ioi (0 : ℝ)) := by
  by_contra h
  have he := expMoment k hr
  rw [integral_undef h] at he
  have hp : 0 < (k.factorial : ℝ) / r ^ (k + 1) := by positivity
  linarith

private theorem moment_tail (k : ℕ) {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => t ^ k * weight x t) (Ioi R) ∧
      0 ≤ (∫ t in Ioi R, t ^ k * weight x t) ∧
      (∫ t in Ioi R, t ^ k * weight x t) ≤ tailBound k x R := by
  let r := Real.sqrt x / 2
  let C := weight (x / 2) R * Real.exp (1 / 4)
  have hr : 0 < r := by dsimp [r]; positivity
  have hC : 0 < C := mul_pos (weight_pos _ _) (Real.exp_pos _)
  have env0 : IntegrableOn (fun t : ℝ => C * (t ^ k * Real.exp (-(r * t)))) (Ioi (0 : ℝ)) :=
    (expMoment_integrable k hr).const_mul C
  have envR := env0.mono_set (Ioi_subset_Ioi hR)
  have hpoint (t : ℝ) (ht : t ∈ Ioi R) :
      t ^ k * weight x t ≤ C * (t ^ k * Real.exp (-(r * t))) := by
    have htn : 0 ≤ t := hR.trans ht.le
    have hdecay : weight (x / 2) t ≤ Real.exp (1 / 4) * Real.exp (-(r * t)) := by
      rw [weight_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        -(x / 2) * (Real.cosh t - 1) ≤ -(x / 2) * (t ^ 2 / 2) :=
          mul_le_mul_of_nonpos_left (half_sq_le_cosh_sub_one htn) (by linarith)
        _ = -(r * t) ^ 2 := by
          dsimp [r]
          calc
            -(x / 2) * (t ^ 2 / 2) = -(x * t ^ 2 / 4) := by ring
            _ = -((Real.sqrt x / 2) * t) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hx.le]
              ring
        _ ≤ 1 / 4 + -(r * t) := by nlinarith [sq_nonneg (r * t - 1 / 2)]
    have hs : weight x t = weight (x / 2) t * weight (x / 2) t := by
      simp only [weight, ← Real.exp_add]
      congr 1
      ring
    have hm := mul_le_mul (weight_mono (by positivity : 0 ≤ x / 2) hR ht.le) hdecay
      (weight_pos _ _).le (weight_pos _ _).le
    rw [← hs] at hm
    calc
      t ^ k * weight x t ≤ t ^ k *
          (weight (x / 2) R * (Real.exp (1 / 4) * Real.exp (-(r * t)))) :=
        mul_le_mul_of_nonneg_left hm (pow_nonneg htn _)
      _ = _ := by dsimp [C]; ring
  have hnonneg (t : ℝ) (ht : t ∈ Ioi R) : 0 ≤ t ^ k * weight x t :=
    mul_nonneg (pow_nonneg (hR.trans ht.le) _) (weight_pos _ _).le
  have hf : IntegrableOn (fun t : ℝ => t ^ k * weight x t) (Ioi R) :=
    envR.mono' (moment_continuous k x).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t ht)]
        exact hpoint t ht)
  refine ⟨hf, setIntegral_nonneg measurableSet_Ioi hnonneg, ?_⟩
  calc
    (∫ t in Ioi R, t ^ k * weight x t) ≤
        ∫ t in Ioi R, C * (t ^ k * Real.exp (-(r * t))) :=
      setIntegral_mono_on hf envR measurableSet_Ioi hpoint
    _ ≤ ∫ t in Ioi (0 : ℝ), C * (t ^ k * Real.exp (-(r * t))) :=
      setIntegral_mono_set env0
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          exact mul_nonneg hC.le (mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le))
        (Filter.Eventually.of_forall (Ioi_subset_Ioi hR))
    _ = tailBound k x R := by
      rw [integral_const_mul, expMoment k hr]
      rfl


private theorem mesh_bounds (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (n : ℕ) :
    let R := h * (n : ℝ)
    let Q := meshMoment k x h n
    Q - h * (R ^ k - (0 : ℝ) ^ k) ≤ (∫ t in 0..R, t ^ k * weight x t) ∧
      (∫ t in 0..R, t ^ k * weight x t) ≤ Q + h * R ^ k := by
  let a (j : ℕ) := h * (j : ℝ)
  let R := a n
  have ha (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  have ha0 : a 0 = 0 := by simp [a]
  have hstep (j : ℕ) : a (j + 1) - a j = h := by
    dsimp [a]
    push_cast
    ring
  have hle (j : ℕ) : a j ≤ a (j + 1) := by linarith [hstep j]
  have hcell (j : ℕ) (hj : j < n) :
      h * ((a (j + 1)) ^ k * weight x (a (j + 1)) -
          ((a (j + 1)) ^ k - (a j) ^ k)) ≤
          (∫ t in a j..a (j + 1), t ^ k * weight x t) ∧
      (∫ t in a j..a (j + 1), t ^ k * weight x t) ≤
        h * ((a (j + 1)) ^ k * weight x (a (j + 1)) +
          R ^ k * (weight x (a j) - weight x (a (j + 1)))) := by
    have hb : a (j + 1) ≤ R :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_of_lt hj)) hh.le
    have hcont := (moment_continuous k x).intervalIntegrable (μ := volume) (a j) (a (j + 1))
    have hconst (c : ℝ) : (∫ _ in a j..a (j + 1), c) = h * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep]
    refine ⟨?_, ?_⟩
    · rw [← hconst]
      apply intervalIntegral.integral_mono_on (hle j) (continuous_const.intervalIntegrable _ _) hcont
      intro t ht
      have ht0 := (ha j).trans ht.1
      have hkn := pow_nonneg ht0 k
      have hkat := pow_le_pow_left₀ (ha j) ht.1 k
      have hktb := pow_le_pow_left₀ ht0 ht.2 k
      have hw := weight_mono hx.le ht0 ht.2
      have hw1 := weight_le_one hx.le (a (j + 1))
      calc
        (a (j + 1)) ^ k * weight x (a (j + 1)) - ((a (j + 1)) ^ k - (a j) ^ k) ≤
            t ^ k * weight x (a (j + 1)) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hktb) (sub_nonneg.mpr hw1)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hw hkn
    · rw [← hconst]
      apply intervalIntegral.integral_mono_on (hle j) hcont (continuous_const.intervalIntegrable _ _)
      intro t ht
      have ht0 := (ha j).trans ht.1
      have hktR := pow_le_pow_left₀ ht0 (ht.2.trans hb) k
      have hktb := pow_le_pow_left₀ ht0 ht.2 k
      have hw1 := weight_mono hx.le (ha j) ht.1
      have hw2 := weight_mono hx.le ht0 ht.2
      calc
        t ^ k * weight x t ≤ t ^ k * weight x (a j) :=
          mul_le_mul_of_nonneg_left hw1 (pow_nonneg ht0 _)
        _ ≤ _ := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hktR) (sub_nonneg.mpr (hw2.trans hw1)),
            mul_nonneg (sub_nonneg.mpr hktb) (weight_pos x (a (j + 1))).le]
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := a)
    (f := fun t : ℝ => t ^ k * weight x t) (μ := volume) (n := n)
    (fun k _ => (moment_continuous _ x).intervalIntegrable (μ := volume) _ _)
  rw [ha0] at hi
  have hl := Finset.sum_le_sum fun j (hj : j ∈ Finset.range n) =>
    (hcell j (Finset.mem_range.mp hj)).1
  have hu := Finset.sum_le_sum fun j (hj : j ∈ Finset.range n) =>
    (hcell j (Finset.mem_range.mp hj)).2
  rw [hi, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => (a j) ^ k),
    ha0, mul_sub] at hl
  rw [hi, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun j => weight x (a j)), ha0, mul_add] at hu
  change _ ≤ (∫ t in 0..R, t ^ k * weight x t) ∧ _
  refine ⟨hl, hu.trans ?_⟩
  change h * (∑ j ∈ Finset.range n, (a (j + 1)) ^ k * weight x (a (j + 1))) +
        h * (R ^ k * (weight x 0 - weight x R)) ≤
      h * (∑ j ∈ Finset.range n, (a (j + 1)) ^ k * weight x (a (j + 1))) + h * R ^ k
  have hp : 0 ≤ R ^ k := pow_nonneg (ha n) k
  have hw : weight x 0 - weight x R ≤ 1 := by
    linarith [weight_le_one hx.le 0, weight_pos x R]
  have hw' : R ^ k * (weight x 0 - weight x R) ≤ R ^ k := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hp
  exact add_le_add_right (mul_le_mul_of_nonneg_left hw' hh.le) _

private theorem moment_bounds (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (n : ℕ) :
    let R := h * (n : ℝ)
    let Q := meshMoment k x h n
    Q - h * (R ^ k - (0 : ℝ) ^ k) ≤ (∫ t in Ioi (0 : ℝ), t ^ k * weight x t) ∧
      (∫ t in Ioi (0 : ℝ), t ^ k * weight x t) ≤ Q + h * R ^ k + tailBound k x R := by
  let R := h * (n : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hb := mesh_bounds k hx hh n
  have ht := moment_tail k hx hR
  have hs := intervalIntegral.integral_interval_add_Ioi'
    ((moment_continuous k x).intervalIntegrable (μ := volume) (0 : ℝ) R) ht.1
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · calc
      _ ≤ ∫ t in 0..R, t ^ k * weight x t := hb.1
      _ ≤ _ := hs ▸ le_add_of_nonneg_right ht.2.1
  · rw [← hs]
    exact add_le_add hb.2 ht.2.2

private theorem besselRatio_eq (x : ℝ) :
    besselRatio x =
      (∫ t in Ioi (0 : ℝ), t ^ 2 * weight x t) /
      (∫ t in Ioi (0 : ℝ), t ^ (0 : ℕ) * weight x t) := by
  have hc (k : ℕ) :
      (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-x * Real.cosh t)) =
        Real.exp (-x) * (∫ t in Ioi (0 : ℝ), t ^ k * weight x t) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [weight_eq]
    calc
      t ^ k * Real.exp (-x * Real.cosh t) =
          t ^ k * (Real.exp (-x) * Real.exp (-x * (Real.cosh t - 1))) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  have hd := hc 0
  simp only [pow_zero, one_mul] at hd
  unfold besselRatio
  rw [hc 2, hd]
  simp only [pow_zero, one_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos (-x)).ne'

end OMA.S_mo_150024

open OMA.S_mo_150024

theorem OMA.solution : type_of% @OMA.S_mo_150024.main := by
  intro x h n hx hh hn
  let R := h * (n : ℝ)
  let D := meshMoment 0 x h n
  let N := meshMoment 2 x h n
  let A := ∫ t in Ioi (0 : ℝ), t ^ (0 : ℕ) * weight x t
  let M := ∫ t in Ioi (0 : ℝ), t ^ (2 : ℕ) * weight x t
  have hD : 0 < D := by
    apply mul_pos hh
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (by positivity) (weight_pos _ _).le
    · exact ⟨0, Finset.mem_range.mpr hn, mul_pos (by simp) (weight_pos _ _)⟩
  have hDA : D ≤ A := by
    have h₀ := (moment_bounds 0 hx hh n).1
    simpa [D, A] using h₀
  have hA := hD.trans_le hDA
  have hN : 0 ≤ N := by
    apply mul_nonneg hh.le
    exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (weight_pos _ _).le
  have hNR : N ≤ R ^ 2 * D := by
    unfold N D meshMoment
    rw [mul_left_comm (R ^ 2) h]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← mul_assoc, pow_zero, mul_one]
    have hnode : h * ((j + 1 : ℕ) : ℝ) ≤ R :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)) hh.le
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hh.le (Nat.cast_nonneg _)) hnode 2) (weight_pos _ _).le
  have hAerr : A - D ≤ h + tailBound 0 x R := by
    have h₀ := (moment_bounds 0 hx hh n).2
    simp only [pow_zero, mul_one] at h₀
    change (∫ t in Ioi (0 : ℝ), 1 * weight x t) ≤ D + h + tailBound 0 x R at h₀
    change A ≤ D + h + tailBound 0 x R at h₀
    linarith
  have hMerr : |M - N| ≤ h * R ^ 2 + tailBound 2 x R := by
    have hT : 0 ≤ tailBound 2 x R := by
      unfold tailBound
      exact mul_nonneg (mul_nonneg (weight_pos _ _).le (Real.exp_pos _).le) (by positivity)
    have hb := moment_bounds 2 hx hh n
    change N - h * (R ^ 2 - (0 : ℝ) ^ 2) ≤ M ∧
      M ≤ N + h * R ^ 2 + tailBound 2 x R at hb
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hb
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hprod : N / D * (A - D) ≤ R ^ 2 * (h + tailBound 0 x R) := by
    exact mul_le_mul ((div_le_iff₀ hD).mpr hNR) hAerr
      (sub_nonneg.mpr hDA) (sq_nonneg _)
  have heq : N / D - M / A = (N / D * (A - D) - (M - N)) / A := by
    field_simp
    ring
  change 0 < D ∧ |N / D - besselRatio x| ≤ _
  refine ⟨hD, ?_⟩
  rw [besselRatio_eq]
  change |N / D - M / A| ≤ _
  rw [heq, abs_div, abs_of_pos hA]
  have herr :
      |N / D * (A - D) - (M - N)| ≤
        2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hN hD.le) (sub_nonneg.mpr hDA))]
    linarith [add_le_add hprod hMerr]
  exact ((div_le_div_iff_of_pos_right hA).mpr herr).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans herr) hD hDA)
