import FormalConjectures.ErdosProblems.«997»
import Mathlib

/-!
Elementary proof of Erdős Problem 997 (irrational variant):
there exists an irrational `α` such that `n ↦ fract (α * p_n)` is not well-distributed.
-/

namespace OMA_Erdos997

open scoped BigOperators
open Filter Set

noncomputable section

/- Section 1: Trigonometric polynomial Q_R, interval integrals, and Baire category -/

def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; push_cast; rw [mul_add, Complex.exp_add]

lemma eC_neg (x : ℝ) : eC (-x) = (eC x)⁻¹ := by
  unfold eC; push_cast; rw [mul_neg, Complex.exp_neg]

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma continuous_eC_mul (ξ : ℝ) : Continuous (fun x : ℝ => eC (ξ * x)) := by
  unfold eC; fun_prop

lemma integral_eC_eq (ξ a b : ℝ) (hξ : ξ ≠ 0) :
    ∫ x in a..b, eC (ξ * x) = (eC (ξ * b) - eC (ξ * a)) / (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
  set c : ℂ := 2 * Real.pi * Complex.I * (ξ : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => eC (ξ * t) / c) (eC (ξ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x :=
      h1.cexp
    have h3 : ∀ t : ℝ, eC (ξ * t) = Complex.exp (c * (t : ℂ)) := by
      intro t; unfold eC; dsimp [c]; push_cast; ring_nf
    simp_rw [h3]
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun x : ℝ => eC (ξ * x)) MeasureTheory.volume a b :=
    (continuous_eC_mul ξ).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

lemma norm_integral_eC_le (ξ a b : ℝ) (hξ : ξ ≠ 0) :
    ‖∫ x in a..b, eC (ξ * x)‖ ≤ 1 / (Real.pi * |ξ|) := by
  rw [integral_eC_eq ξ a b hξ, norm_div]
  have hnum : ‖eC (ξ * b) - eC (ξ * a)‖ ≤ 2 := by
    calc ‖eC (ξ * b) - eC (ξ * a)‖ ≤ ‖eC (ξ * b)‖ + ‖eC (ξ * a)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_eC, norm_eC]; norm_num
  have hden : ‖(2 : ℂ) * Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
  rw [hden]
  have hpos : 0 < 2 * Real.pi * |ξ| := by positivity
  calc ‖eC (ξ * b) - eC (ξ * a)‖ / (2 * Real.pi * |ξ|) ≤ 2 / (2 * Real.pi * |ξ|) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = 1 / (Real.pi * |ξ|) := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hξ]

lemma integral_eC_unit_int (n : ℤ) :
    ∫ x in (0 : ℝ)..1, eC ((n : ℝ) * x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [eC_zero]
  · rw [if_neg hn, integral_eC_eq (n : ℝ) 0 1 (Int.cast_ne_zero.mpr hn)]
    have h1 : eC ((n : ℝ) * 1) = 1 := by
      rw [mul_one]; unfold eC; push_cast
      have : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1, mul_zero, eC_zero, sub_self, zero_div]

def qPoly (R : ℕ) (x : ℝ) : ℝ := ((1 + Real.sin (2 * Real.pi * x)) / 2) ^ R

lemma qPoly_bounds (R : ℕ) (x : ℝ) : 0 ≤ qPoly R x ∧ qPoly R x ≤ 1 := by
  have h1 := Real.neg_one_le_sin (2 * Real.pi * x)
  have h2 := Real.sin_le_one (2 * Real.pi * x)
  exact ⟨pow_nonneg (by linarith) R, pow_le_one₀ (by linarith) (by linarith)⟩

lemma qPoly_le_half_pow (R : ℕ) {x : ℝ} (h : Real.sin (2 * Real.pi * x) ≤ 0) :
    qPoly R x ≤ (1 / 2 : ℝ) ^ R := by
  have h1 := Real.neg_one_le_sin (2 * Real.pi * x)
  exact pow_le_pow_left₀ (by linarith) (by linarith) R

lemma sin_gt_zero_of_qPoly_gt (R : ℕ) {x : ℝ} (h : (1 / 2 : ℝ) ^ R < qPoly R x) :
    0 < Real.sin (2 * Real.pi * x) := by
  by_contra hle; push Not at hle
  linarith [qPoly_le_half_pow R hle]

lemma cos_ge_one_sub_sq_div_two (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t :=
  Real.one_sub_sq_div_two_le_cos (x := t)

lemma qPoly_integral_lb (k R : ℕ) (hk : 1 ≤ k) :
    (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R ≤ ∫ x in (0 : ℝ)..1, qPoly R x := by
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set ε : ℝ := 1 / (8 * (k : ℝ))
  have hε : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ha0 : 0 ≤ (1 / 4 : ℝ) - ε := by linarith
  have hb1 : (1 / 4 : ℝ) + ε ≤ 1 := by linarith
  have hab : (1 / 4 : ℝ) - ε ≤ (1 / 4 : ℝ) + ε := by linarith
  have hcont : Continuous (qPoly R) := by unfold qPoly; fun_prop
  have hpt : ∀ x ∈ Set.Icc ((1 / 4 : ℝ) - ε) ((1 / 4 : ℝ) + ε),
      (1 - 1 / (6 * (k : ℝ))) ^ R ≤ qPoly R x := by
    intro x hx
    have hsin : Real.sin (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - 1 / 4)) := by
      have : 2 * Real.pi * x = 2 * Real.pi * (x - 1 / 4) + Real.pi / 2 := by ring
      rw [this, Real.sin_add_pi_div_two]
    have hcos := cos_ge_one_sub_sq_div_two (2 * Real.pi * (x - 1 / 4))
    have hdx : |x - 1 / 4| ≤ ε := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpi : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hsq : (2 * Real.pi * (x - 1 / 4)) ^ 2 / 2 ≤ 1 / (3 * (k : ℝ)) := by
      have h1 : |2 * Real.pi * (x - 1 / 4)| ≤ 2 * Real.pi * ε := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact mul_le_mul_of_nonneg_left hdx (by positivity)
      have h2 : (2 * Real.pi * (x - 1 / 4)) ^ 2 ≤ (2 * Real.pi * ε) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : (2 * Real.pi * ε) ^ 2 / 2 = Real.pi ^ 2 / (32 * (k : ℝ) ^ 2) := by
        dsimp [ε]; field_simp; ring
      have h4 : Real.pi ^ 2 / (32 * (k : ℝ) ^ 2) ≤ 1 / (3 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi2 : Real.pi ^ 2 ≤ 10.24 := by nlinarith [Real.pi_pos]
        nlinarith
      linarith
    have hbase : 1 - 1 / (6 * (k : ℝ)) ≤ (1 + Real.sin (2 * Real.pi * x)) / 2 := by
      have hdiv : (1 / (3 * (k : ℝ))) / 2 = 1 / (6 * (k : ℝ)) := by ring
      rw [hsin]; linarith
    exact pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) hbase R
  have h1 : ∫ x in (0 : ℝ)..((1 / 4 : ℝ) - ε), qPoly R x ≥ 0 :=
    intervalIntegral.integral_nonneg ha0 (fun x _ => (qPoly_bounds R x).1)
  have h2 : ∫ x in ((1 / 4 : ℝ) + ε)..1, qPoly R x ≥ 0 :=
    intervalIntegral.integral_nonneg hb1 (fun x _ => (qPoly_bounds R x).1)
  have h3 : ∫ x in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), (1 - 1 / (6 * (k : ℝ))) ^ R ≤
      ∫ x in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), qPoly R x :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (hcont.intervalIntegrable _ _) hpt
  have h3c : ∫ _ in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), (1 - 1 / (6 * (k : ℝ))) ^ R =
      (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : ((1 / 4 : ℝ) + ε) - ((1 / 4 : ℝ) - ε) = 1 / (4 * (k : ℝ)) := by
      dsimp [ε]; field_simp; ring
    rw [this]
  have hsplit : (∫ x in (0 : ℝ)..((1 / 4 : ℝ) - ε), qPoly R x) +
      (∫ x in ((1 / 4 : ℝ) - ε)..((1 / 4 : ℝ) + ε), qPoly R x) +
      (∫ x in ((1 / 4 : ℝ) + ε)..1, qPoly R x) = ∫ x in (0 : ℝ)..1, qPoly R x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  linarith

lemma qPoly_choose_R (k : ℕ) (hk : 1 ≤ k) :
    ∃ R : ℕ, (1 / 2 : ℝ) ^ R < (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, qPoly R x) ^ k := by
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbern : (5 / 6 : ℝ) ≤ (1 - 1 / (6 * (k : ℝ))) ^ k := by
    have h1 := one_add_mul_le_pow (a := -(1 / (6 * (k : ℝ)))) (by
      have : 1 / (6 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith) k
    have h2 : (1 : ℝ) + (k : ℝ) * -(1 / (6 * (k : ℝ))) = 5 / 6 := by
      field_simp; ring
    rw [sub_eq_add_neg]; linarith
  have h53 : (1 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨R, hR⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h53).eventually_gt_atTop (2 * (4 * (k : ℝ)) ^ k)).exists
  refine ⟨R, ?_⟩
  have hlb := qPoly_integral_lb k R hk
  have hnn : 0 ≤ (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R := by
    have : 0 ≤ 1 - 1 / (6 * (k : ℝ)) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    positivity
  have hpow : ((1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R) ^ k ≤
      (∫ x in (0 : ℝ)..1, qPoly R x) ^ k := pow_le_pow_left₀ hnn hlb k
  have hpow2 : (1 / (4 * (k : ℝ)) ^ k) * (5 / 6 : ℝ) ^ R ≤
      ((1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R) ^ k := by
    rw [mul_pow (1 / (4 * (k : ℝ))), one_div_pow, ← pow_mul, mul_comm R k, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbern R) (by positivity)
  have hstrict : (1 / 2 : ℝ) ^ R < (1 / 2 : ℝ) * ((1 / (4 * (k : ℝ)) ^ k) * (5 / 6 : ℝ) ^ R) := by
    have hpos : (0 : ℝ) < (4 * (k : ℝ)) ^ k := by positivity
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ R := by positivity
    have h53eq : (5 / 3 : ℝ) ^ R = (5 / 6 : ℝ) ^ R / (1 / 2 : ℝ) ^ R := by
      rw [← div_pow]; norm_num
    rw [h53eq, lt_div_iff₀ hpos2] at hR
    have : (1 / 2 : ℝ) ^ R * (2 * (4 * (k : ℝ)) ^ k) < (5 / 6 : ℝ) ^ R := by linarith
    have := div_lt_div_of_pos_right this (show (0 : ℝ) < 2 * (4 * (k : ℝ)) ^ k by positivity)
    rw [mul_div_cancel_right₀ _ (by positivity)] at this
    calc (1 / 2 : ℝ) ^ R < (5 / 6 : ℝ) ^ R / (2 * (4 * (k : ℝ)) ^ k) := this
      _ = (1 / 2 : ℝ) * ((1 / (4 * (k : ℝ)) ^ k) * (5 / 6 : ℝ) ^ R) := by field_simp
  linarith

def w3 (u : Fin 3) : ℂ := match u.1 with | 0 => 1 / 2 | 1 => -Complex.I / 4 | _ => Complex.I / 4
def v3 (u : Fin 3) : ℤ := match u.1 with | 0 => 0 | 1 => 1 | _ => -1

lemma sum_norm_w3 : ∑ u : Fin 3, ‖w3 u‖ = 1 := by
  rw [Fin.sum_univ_three]
  simp only [w3, Fin.val_zero, Fin.val_one, Fin.val_two, norm_div, norm_neg, Complex.norm_I,
    norm_one, Complex.norm_ofNat]
  norm_num

lemma qPoly_one_expand (x : ℝ) :
    (((1 + Real.sin (2 * Real.pi * x)) / 2 : ℝ) : ℂ) = ∑ u : Fin 3, w3 u * eC ((v3 u : ℝ) * x) := by
  rw [Fin.sum_univ_three]
  simp only [w3, v3, Fin.val_zero, Fin.val_one, Fin.val_two, Int.cast_zero, zero_mul, eC_zero,
    mul_one, Int.cast_one, one_mul, Int.cast_neg, neg_mul, eC_neg]
  have hsin : (Real.sin (2 * Real.pi * x) : ℂ) = (eC x - (eC x)⁻¹) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    unfold eC
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have h1' : (2 : ℂ) * (Real.pi : ℂ) * (x : ℂ) * Complex.I = (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) := by ring
    have h2' : -((2 : ℂ) * (Real.pi : ℂ) * (x : ℂ)) * Complex.I = -((2 : ℂ) * Real.pi * Complex.I * (x : ℂ)) := by ring
    rw [h1', h2', Complex.exp_neg]
    field_simp [Complex.I_ne_zero]
    ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat, hsin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have heC : eC x ≠ 0 := Complex.exp_ne_zero _
  field_simp [hI, heC]
  ring_nf; rw [Complex.I_sq]; ring

lemma qPoly_expand (R : ℕ) (x : ℝ) :
    (qPoly R x : ℂ) = ∑ σ : Fin R → Fin 3, (∏ r : Fin R, w3 (σ r)) * eC (((∑ r : Fin R, v3 (σ r) : ℤ) : ℝ) * x) := by
  unfold qPoly; rw [Complex.ofReal_pow, qPoly_one_expand, Fintype.sum_pow]
  apply Finset.sum_congr rfl; intro σ _
  rw [Finset.prod_mul_distrib]
  congr 1
  have hprod : ∀ (s : Finset (Fin R)),
      ∏ r ∈ s, eC ((v3 (σ r) : ℝ) * x) = eC (((∑ r ∈ s, v3 (σ r) : ℤ) : ℝ) * x) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [eC_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Int.cast_add, add_mul, eC_add]
  exact hprod Finset.univ

lemma qPoly_integral_eq_zero_freq (R : ℕ) :
    ((∫ x in (0 : ℝ)..1, qPoly R x : ℝ) : ℂ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin R → Fin 3 => ∑ r : Fin R, v3 (σ r) = 0),
        ∏ r : Fin R, w3 (σ r) := by
  have h1 : ((∫ x in (0 : ℝ)..1, qPoly R x : ℝ) : ℂ) = ∫ x in (0 : ℝ)..1, (qPoly R x : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  rw [h1]
  simp_rw [qPoly_expand R]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_eC_unit_int]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro σ _
    split_ifs <;> simp
  · intro σ _; exact ((continuous_eC_mul _).const_mul _).intervalIntegrable 0 1

lemma dense_U_of_no_small_rel
    (hNoRel : ∀ (k H M : ℕ), 1 ≤ k → ∃ m : ℕ, ∀ h : Fin k → ℤ,
      (∀ j, |h j| ≤ (H : ℤ)) → h ≠ 0 →
      (M : ℤ) < |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)|)
    (k : ℕ) (hk : 1 ≤ k) :
    Dense (⋃ m : ℕ, ⋂ j ∈ Finset.Ioc m (m + k),
      {α : ℝ | 0 < Real.sin (2 * Real.pi * (α * (Nat.nth Nat.Prime j : ℝ)))}) := by
  rw [Metric.dense_iff]
  intro α₀ δ hδ
  obtain ⟨R, hR⟩ := qPoly_choose_R k hk
  set I0 : ℝ := ∫ x in (0 : ℝ)..1, qPoly R x
  have hI0_pos : 0 < I0 := by
    have h1 := qPoly_integral_lb k R hk
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : 0 < 1 - 1 / (6 * (k : ℝ)) := by
      have : 1 / (6 * (k : ℝ)) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have : 0 < (1 / (4 * (k : ℝ))) * (1 - 1 / (6 * (k : ℝ))) ^ R := by positivity
    linarith
  set gap : ℝ := I0 ^ k - (1 / 2 : ℝ) ^ R
  have hgap : 0 < gap := by dsimp [gap]; linarith [pow_pos hI0_pos k]
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (Real.pi * δ * gap))
  obtain ⟨m, hm⟩ := hNoRel k R M hk
  let p := Nat.nth Nat.Prime
  set a : ℝ := α₀ - δ / 2; set b : ℝ := α₀ + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hba : b - a = δ := by dsimp [a, b]; ring
  let F : ℝ → ℝ := fun α => ∏ j : Fin k, qPoly R (α * (p (m + 1 + j.1) : ℝ))
  have hF_expand : ∀ α : ℝ, (F α : ℂ) =
      ∑ τ : Fin k → (Fin R → Fin 3),
        (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        eC ((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) * α) := by
    intro α
    dsimp [F]; rw [Complex.ofReal_prod]
    simp_rw [qPoly_expand R]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro τ _
    rw [Finset.prod_mul_distrib]
    congr 1
    have hprod : ∀ s : Finset (Fin k),
        ∏ j ∈ s, eC (((∑ r : Fin R, v3 (τ j r) : ℤ) : ℝ) * (α * (p (m + 1 + j.1) : ℝ))) =
        eC (((∑ j ∈ s, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [eC_zero]
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, Int.cast_add, add_mul, eC_add]
        congr 1; congr 1; push_cast; ring
    exact hprod Finset.univ
  have hInt_F : ((∫ α in a..b, F α : ℝ) : ℂ) =
      ∑ τ : Fin k → (Fin R → Fin 3),
        (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) := by
    rw [(intervalIntegral.integral_ofReal).symm]
    simp_rw [hF_expand]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro τ _; rw [intervalIntegral.integral_const_mul]
    · intro τ _; exact ((continuous_eC_mul _).const_mul _).intervalIntegrable a b
  let Z : Finset (Fin k → Fin R → Fin 3) :=
    Finset.univ.filter (fun τ => ∀ j : Fin k, ∑ r : Fin R, v3 (τ j r) = 0)
  have hZ_sum : ∑ τ ∈ Z, (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) = ((I0 ^ k : ℝ) : ℂ) := by
    have h1 : (I0 ^ k : ℂ) = (∑ σ ∈ Finset.univ.filter (fun σ : Fin R → Fin 3 => ∑ r : Fin R, v3 (σ r) = 0),
        ∏ r : Fin R, w3 (σ r)) ^ k := by
      rw [← qPoly_integral_eq_zero_freq R]
    rw [Complex.ofReal_pow, h1, Finset.sum_pow']
    symm
    refine Finset.sum_bij (fun τ _ => τ) ?_ ?_ ?_ ?_
    · intro τ hτ; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j; exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hτ j)).2
    · intro _ _ _ _ h; exact h
    · intro τ hτ; refine ⟨τ, ?_, rfl⟩
      rw [Fintype.mem_piFinset]; intro j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2 j⟩
    · intro _ _; rfl
  have h1norm : ∑ σ : Fin R → Fin 3, ∏ r : Fin R, ‖w3 (σ r)‖ = 1 := by
    rw [← Fintype.prod_sum (f := fun (_ : Fin R) (u : Fin 3) => ‖w3 u‖)]
    simp [sum_norm_w3]
  have hsum_norm : ∑ τ : Fin k → (Fin R → Fin 3), ‖∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)‖ = 1 := by
    simp_rw [norm_prod]
    rw [← Fintype.prod_sum (f := fun (_ : Fin k) (σ : Fin R → Fin 3) => ∏ r : Fin R, ‖w3 (σ r)‖)]
    simp [h1norm]
  have hsplit : ((∫ α in a..b, F α : ℝ) : ℂ) - ((δ * I0 ^ k : ℝ) : ℂ) =
      ∑ τ ∈ Zᶜ, (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) := by
    rw [hInt_F, ← Finset.sum_add_sum_compl Z]
    have hmain : ∑ τ ∈ Z, (∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
        (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) =
        ((δ * I0 ^ k : ℝ) : ℂ) := by
      have hterm : ∀ τ ∈ Z,
          (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)) = (δ : ℂ) := by
        intro τ hτ
        have hz : ∀ j : Fin k, ∑ r : Fin R, v3 (τ j r) = 0 := (Finset.mem_filter.mp hτ).2
        simp [hz, eC_zero, hba]
      rw [Finset.sum_congr rfl (fun τ hτ => by rw [hterm τ hτ]), ← Finset.sum_mul, hZ_sum]
      push_cast; ring
    rw [hmain]; ring
  have herr : |(∫ α in a..b, F α) - δ * I0 ^ k| ≤ 1 / (Real.pi * (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    have hcast : |(∫ α in a..b, F α) - δ * I0 ^ k| = ‖((∫ α in a..b, F α : ℝ) : ℂ) - ((δ * I0 ^ k : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hcast, hsplit]
    calc ‖∑ τ ∈ Zᶜ, _‖ ≤ ∑ τ ∈ Zᶜ, ‖(∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)) *
            (∫ α in a..b, eC (((∑ j : Fin k, (∑ r : Fin R, v3 (τ j r)) * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ τ ∈ Zᶜ, ‖∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)‖ * (1 / (Real.pi * (M : ℝ))) := by
          apply Finset.sum_le_sum; intro τ hτ
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          let h : Fin k → ℤ := fun j => ∑ r : Fin R, v3 (τ j r)
          have hh_ne : h ≠ 0 := by
            intro h0; apply (Finset.mem_compl.mp hτ)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => congrFun h0 j⟩
          have hh_bd : ∀ j : Fin k, |h j| ≤ (R : ℤ) := fun j => by
            calc |∑ r : Fin R, v3 (τ j r)| ≤ ∑ r : Fin R, |v3 (τ j r)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ : Fin R, (1 : ℤ) := Finset.sum_le_sum fun r _ => by
                  rcases τ j r with ⟨u, hu⟩; interval_cases u <;> norm_num [v3]
              _ = R := by simp
          have hξ_gt : (M : ℤ) < |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| := hm h hh_bd hh_ne
          have hξ_r : (M : ℝ) < |((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ)| := by
            exact_mod_cast hξ_gt
          have hξ_ne : ((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) ≠ 0 := by
            intro h0; rw [h0, abs_zero] at hξ_r; linarith
          calc ‖∫ α in a..b, eC (((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ) * α)‖
              ≤ 1 / (Real.pi * |((∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) : ℤ) : ℝ)|) :=
                norm_integral_eC_le _ a b hξ_ne
            _ ≤ 1 / (Real.pi * (M : ℝ)) := by
                apply one_div_le_one_div_of_le (by positivity)
                exact mul_le_mul_of_nonneg_left hξ_r.le Real.pi_pos.le
      _ ≤ (∑ τ : Fin k → (Fin R → Fin 3), ‖∏ j : Fin k, ∏ r : Fin R, w3 (τ j r)‖) * (1 / (Real.pi * (M : ℝ))) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _) (by positivity)
      _ = 1 / (Real.pi * (M : ℝ)) := by rw [hsum_norm, one_mul]
  have herr_lt : 1 / (Real.pi * (M : ℝ)) < δ * gap / 2 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    rw [div_lt_iff₀ (by positivity)] at hM
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hint_gt : δ * (1 / 2 : ℝ) ^ R < ∫ α in a..b, F α := by
    have := (abs_le.mp herr).1
    dsimp [gap] at herr_lt; nlinarith
  have hex : ∃ α ∈ Set.Icc a b, (1 / 2 : ℝ) ^ R < F α := by
    by_contra hall; push Not at hall
    have hF_cont : Continuous F := by
      dsimp [F]; apply continuous_finsetProd; intro j _; unfold qPoly; fun_prop
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le
      (hF_cont.intervalIntegrable a b) (continuous_const.intervalIntegrable a b) hall
    rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hle
    linarith
  obtain ⟨α, hα_mem, hF_gt⟩ := hex
  refine ⟨α, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at hα_mem; constructor <;> linarith [hα_mem.1, hα_mem.2]
  · refine mem_iUnion.mpr ⟨m, mem_iInter₂.mpr fun j hj => ?_⟩
    have hj_b := Finset.mem_Ioc.mp hj
    let idx : Fin k := ⟨j - (m + 1), by omega⟩
    have hj_eq : m + 1 + idx.1 = j := by dsimp [idx]; omega
    have hq_gt : (1 / 2 : ℝ) ^ R < qPoly R (α * (p j : ℝ)) := by
      by_contra hle; push Not at hle
      have hF_le : F α ≤ (1 / 2 : ℝ) ^ R := by
        dsimp [F]
        calc ∏ i : Fin k, qPoly R (α * (p (m + 1 + i.1) : ℝ))
            ≤ ∏ i : Fin k, (if i = idx then (1 / 2 : ℝ) ^ R else 1) := by
              apply Finset.prod_le_prod (fun i _ => (qPoly_bounds R _).1)
              intro i _; split_ifs with hi
              · subst hi; rw [hj_eq]; exact hle
              · exact (qPoly_bounds R _).2
          _ = (1 / 2 : ℝ) ^ R := by simp
      linarith
    exact sin_gt_zero_of_qPoly_gt R hq_gt

lemma irrational_of_dense_U
    (hDense : ∀ k : ℕ, 1 ≤ k →
      Dense (⋃ m : ℕ, ⋂ j ∈ Finset.Ioc m (m + k),
        {α : ℝ | 0 < Real.sin (2 * Real.pi * (α * (Nat.nth Nat.Prime j : ℝ)))})) :
    ∃ α : ℝ, Irrational α ∧
      ¬ Erdos997.IsWellDistributed (fun n ↦ Int.fract (α * (n.nth Nat.Prime))) := by
  let p := Nat.nth Nat.Prime
  let U (k : ℕ) : Set ℝ := ⋃ m : ℕ, ⋂ j ∈ Finset.Ioc m (m + (k + 1)),
    {α : ℝ | 0 < Real.sin (2 * Real.pi * (α * (p j : ℝ)))}
  have ho (k : ℕ) : IsOpen (U k) :=
    isOpen_iUnion fun _ => isOpen_biInter_finset fun _ _ =>
      isOpen_lt continuous_const (by fun_prop)
  have hd (k : ℕ) : Dense (U k) := hDense (k + 1) (by omega)
  have hres := dense_irrational.inter_of_Gδ IsGδ.setOfPred_irrational
    (IsGδ.iInter_of_isOpen ho) (dense_iInter_of_isOpen ho hd)
  obtain ⟨α, hα_irr, hα_U⟩ := hres.nonempty
  refine ⟨α, hα_irr, fun hwell => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hwell (1 / 4) (by norm_num))
  let K := k + 1
  obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hα_U k)
  have hmissed : ((Finset.Ioc m (m + K)).filter
      (fun j => Int.fract (α * (p j : ℝ)) ∈ Set.Ico (1 / 2 : ℝ) 1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj hmem
    have hsin : 0 < Real.sin (2 * Real.pi * (α * (p j : ℝ))) := mem_iInter₂.mp hm j hj
    have hper : Real.sin (2 * Real.pi * (α * (p j : ℝ))) =
        Real.sin (2 * Real.pi * Int.fract (α * (p j : ℝ))) := by
      have h1 : 2 * Real.pi * (α * (p j : ℝ)) =
          2 * Real.pi * Int.fract (α * (p j : ℝ)) + (⌊α * (p j : ℝ)⌋ : ℤ) * (2 * Real.pi) := by
        unfold Int.fract; ring
      rw [h1, Real.sin_add_int_mul_two_pi]
    rw [hper] at hsin
    have hle : Real.sin (2 * Real.pi * Int.fract (α * (p j : ℝ))) ≤ 0 := by
      have hsub : Real.sin (2 * Real.pi * Int.fract (α * (p j : ℝ)) - Real.pi) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [hmem.1, Real.pi_pos]) (by nlinarith [hmem.2, Real.pi_pos])
      rw [Real.sin_sub_pi] at hsub; linarith
    linarith
  have hw := hk K (by dsimp [K]; omega) m (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  dsimp only at hw
  rw [hmissed, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (show 0 ≤ (1 - 1 / 2 : ℝ) * (K : ℝ) by positivity)] at hw
  have hK : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  linarith

/- Section 2: Chebyshev lower bound and Markov gap bound -/

lemma chebyshev_prime_lb :
    ∀ᶠ X : ℝ in atTop, X / (8 * Real.log X) ≤ (((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) := by
  have hlog : Tendsto (fun X : ℝ => Real.log X / X) atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  filter_upwards [eventually_ge_atTop (100 : ℝ), hlog.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
    with X hX hlogX
  set n : ℕ := ⌊X⌋₊ / 2
  have hX_fl : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
  have hn_ge : 4 ≤ n := by
    have : (100 : ℕ) ≤ ⌊X⌋₊ := Nat.le_floor hX
    dsimp [n]; omega
  have h2n_le : 2 * n ≤ ⌊X⌋₊ := Nat.mul_div_le ⌊X⌋₊ 2
  have h4pow := Nat.four_pow_lt_mul_centralBinom n hn_ge
  have hprod := Nat.prod_pow_factorization_centralBinom n
  set P := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hcb_le : n.centralBinom ≤ (2 * n) ^ P.card := by
    rw [← hprod]
    have hsub : (Finset.range (2 * n + 1)).filter Nat.Prime ⊆ P := by
      intro p hp; rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_Icc.mpr ⟨hp.2.one_le, by have := Finset.mem_range.mp hp.1; omega⟩, hp.2⟩
    have hfilt : ∏ p ∈ Finset.range (2 * n + 1), p ^ n.centralBinom.factorization p =
        ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, p ^ n.centralBinom.factorization p := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl; intro p _
      split_ifs with hp
      · rfl
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    rw [hfilt]
    calc ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, p ^ n.centralBinom.factorization p
        ≤ ∏ _ ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, (2 * n) := by
          apply Finset.prod_le_prod'
          intro p _
          simpa [Nat.centralBinom_eq_two_mul_choose] using
            Nat.pow_factorization_choose_le (p := p) (n := 2 * n) (k := n) (by omega)
      _ = (2 * n) ^ ((Finset.range (2 * n + 1)).filter Nat.Prime).card := Finset.prod_const _
      _ ≤ (2 * n) ^ P.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hlt : (4 : ℝ) ^ n < (n : ℝ) * (2 * (n : ℝ)) ^ P.card := by
    have : 4 ^ n < n * (2 * n) ^ P.card := lt_of_lt_of_le h4pow (Nat.mul_le_mul_left n hcb_le)
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2n_leX : 2 * (n : ℝ) ≤ X := by
    have : (2 * n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h2n_le
    exact this.trans (Nat.floor_le (by linarith))
  have hlog_lt := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow, Real.log_mul hn_pos.ne' (by positivity), Real.log_pow] at hlog_lt
  have hlog2n : Real.log (2 * (n : ℝ)) ≤ Real.log X := Real.log_le_log h2n_pos h2n_leX
  have hlogn : Real.log (n : ℝ) ≤ Real.log X := Real.log_le_log hn_pos (by linarith)
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hn_lb : X / 2 - 1 ≤ (n : ℝ) := by
    have : (⌊X⌋₊ : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have : ⌊X⌋₊ ≤ 2 * n + 1 := by dsimp [n]; omega
      exact_mod_cast this
    linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_lt : Real.log X < X / 8 := by
    have : Real.log X / X < 1 / 8 := hlogX
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < X)).mp this
    linarith
  have hnum : X / 8 ≤ (P.card : ℝ) * Real.log X := by
    have h1 : (n : ℝ) < (n : ℝ) * Real.log 4 := by nlinarith
    have h2 : (P.card : ℝ) * Real.log (2 * (n : ℝ)) ≤ (P.card : ℝ) * Real.log X :=
      mul_le_mul_of_nonneg_left hlog2n (Nat.cast_nonneg _)
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/- Section 2B: Markov gap bound for good prime blocks -/

def goodPrimes (k : ℕ) (X : ℝ) : Finset ℕ :=
  let L := ⌊64 * (k : ℝ) * Real.log X⌋₊
  (Finset.range (⌊X⌋₊ + 1)).filter (fun m =>
    Nat.nth Nat.Prime (m + k) ≤ ⌊X⌋₊ ∧
    Nat.nth Nat.Prime (m + k) - Nat.nth Nat.Prime (m + 1) ≤ L ∧
    X / (Real.log X) ^ 2 < (Nat.nth Nat.Prime (m + 1) : ℝ))

lemma nth_prime_le_of_lt_pi (X : ℕ) (i : ℕ)
    (hi : i < ((Finset.Icc 1 X).filter Nat.Prime).card) :
    Nat.nth Nat.Prime i ≤ X := by
  by_contra hgt; push Not at hgt
  set P := (Finset.Icc 1 X).filter Nat.Prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hinj : Set.InjOn (Nat.count Nat.Prime) (P : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a.Prime := (Finset.mem_filter.mp ha).2
    have hb' : b.Prime := (Finset.mem_filter.mp hb).2
    rw [← Nat.nth_count ha', ← Nat.nth_count hb', hab]
  have hmaps : Set.MapsTo (Nat.count Nat.Prime) (P : Set ℕ) (Finset.range i : Set ℕ) := by
    intro q hq
    have hq_le : q ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hlt : Nat.nth Nat.Prime (Nat.count Nat.Prime q) < Nat.nth Nat.Prime i := by
      rw [Nat.nth_count hq_pr]; exact lt_of_le_of_lt hq_le hgt
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hmono.lt_iff_lt.mp hlt))
  have hcard : P.card ≤ (Finset.range i).card :=
    Finset.card_le_card_of_injOn (Nat.count Nat.Prime) hmaps hinj
  rw [Finset.card_range] at hcard
  omega

lemma markov_good_primes (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ X : ℝ in atTop, X / (32 * Real.log X) ≤ ((goodPrimes k X).card : ℝ) := by
  have hcheb := chebyshev_prime_lb
  have hlog : ∀ᶠ X : ℝ in atTop, Real.log X / X < 1 / (64 * (k : ℝ)) := by
    have ht : Tendsto (fun X : ℝ => Real.log X / X) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact (tendsto_order.mp ht).2 _ (by positivity)
  have hlog64 : ∀ᶠ X : ℝ in atTop, (64 : ℝ) ≤ Real.log X :=
    (tendsto_atTop.mp Real.tendsto_log_atTop) 64
  filter_upwards [hcheb, hlog, hlog64, eventually_ge_atTop (100 : ℝ)] with X hπ hlogX hlog64 hX100
  set p := Nat.nth Nat.Prime
  set L := ⌊64 * (k : ℝ) * Real.log X⌋₊
  set P := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  set N := P.card
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlogX_pos : 0 < Real.log X := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hN_le : N ≤ ⌊X⌋₊ := by
    calc N ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_filter_le _ _
      _ = ⌊X⌋₊ := by simp
  have hM_def : (k : ℝ) ≤ X / (64 * Real.log X) := by
    have h0 := (div_lt_iff₀ (by linarith : (0 : ℝ) < X)).mp hlogX
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_lt_mul_of_pos_right h0 (show (0 : ℝ) < 64 * (k : ℝ) by positivity)
    have h3 : (1 / (64 * (k : ℝ))) * X * (64 * (k : ℝ)) = X := by field_simp [hk_pos.ne']
    linarith
  have hk_le_N : k ≤ N := by
    have : (k : ℝ) ≤ (N : ℝ) := by
      have : X / (64 * Real.log X) ≤ X / (8 * Real.log X) := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      linarith
    exact_mod_cast this
  set M := N - k
  set I := Finset.range M
  have hp_leX : ∀ i < N, p i ≤ ⌊X⌋₊ := fun i hi => nth_prime_le_of_lt_pi ⌊X⌋₊ i hi
  set Bgap := I.filter (fun m => L < p (m + k) - p (m + 1))
  set Bsmall := I.filter (fun m => (p (m + 1) : ℝ) ≤ X / (Real.log X) ^ 2)
  have hsub : I \ (Bgap ∪ Bsmall) ⊆ goodPrimes k X := by
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_union] at hm
    obtain ⟨hmI, hnot⟩ := hm
    have hmM : m < M := Finset.mem_range.mp hmI
    have hmk : m + k < N := by dsimp [M] at hmM; omega
    have hle1 : m < ⌊X⌋₊ + 1 := by omega
    have hle2 : p (m + k) ≤ ⌊X⌋₊ := hp_leX (m + k) hmk
    have hnot1 : ¬ L < p (m + k) - p (m + 1) := fun h => hnot (Or.inl (Finset.mem_filter.mpr ⟨hmI, h⟩))
    have hnot2 : ¬ (p (m + 1) : ℝ) ≤ X / (Real.log X) ^ 2 :=
      fun h => hnot (Or.inr (Finset.mem_filter.mpr ⟨hmI, h⟩))
    simp only [goodPrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨hle1, hle2, Nat.le_of_not_lt hnot1, lt_of_not_ge hnot2⟩
  have hBgap_bound : (Bgap.card : ℝ) ≤ X / (64 * Real.log X) := by
    have hsum_le : ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) ≤ (k : ℝ) * X := by
      have hterm : ∀ m ∈ I, (p (m + k) : ℝ) - (p (m + 1) : ℝ) ≤
          ∑ j ∈ Finset.range k, ((p (m + j + 1) : ℝ) - (p (m + j) : ℝ)) := by
        intro m _
        have htel : ∑ j ∈ Finset.range k, ((p (m + (j + 1)) : ℝ) - (p (m + j) : ℝ)) =
            (p (m + k) : ℝ) - (p (m + 0) : ℝ) :=
          Finset.sum_range_sub (fun j => (p (m + j) : ℝ)) k
        have htel' : ∑ j ∈ Finset.range k, ((p (m + j + 1) : ℝ) - (p (m + j) : ℝ)) =
            (p (m + k) : ℝ) - (p m : ℝ) := by
          simpa [Nat.add_assoc] using htel
        rw [htel']
        have : (p m : ℝ) ≤ (p (m + 1) : ℝ) := by exact_mod_cast (hmono (Nat.lt_succ_self m)).le
        linarith
      calc ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ))
          ≤ ∑ m ∈ I, ∑ j ∈ Finset.range k, ((p (m + j + 1) : ℝ) - (p (m + j) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ j ∈ Finset.range k, ∑ m ∈ I, ((p (m + 1 + j) : ℝ) - (p (m + j) : ℝ)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro m _
            rw [show m + j + 1 = m + 1 + j by omega]
        _ = ∑ j ∈ Finset.range k, ((p (M + j) : ℝ) - (p j : ℝ)) := by
            apply Finset.sum_congr rfl; intro j _
            simpa using Finset.sum_range_sub (fun m => (p (m + j) : ℝ)) M
        _ ≤ ∑ _ ∈ Finset.range k, X := by
            apply Finset.sum_le_sum; intro j hj
            have hj_lt : j < k := Finset.mem_range.mp hj
            have hMj : M + j < N := by dsimp [M]; omega
            have h1 : (p (M + j) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hp_leX (M + j) hMj
            have h2 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
            have h3 : (0 : ℝ) ≤ (p j : ℝ) := Nat.cast_nonneg _
            linarith
        _ = (k : ℝ) * X := by simp
    have hsum_lb : (Bgap.card : ℝ) * (64 * (k : ℝ) * Real.log X) ≤
        ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) := by
      have hterm_ge : ∀ m ∈ Bgap, 64 * (k : ℝ) * Real.log X ≤ (p (m + k) : ℝ) - (p (m + 1) : ℝ) := by
        intro m hm
        have hlt : L < p (m + k) - p (m + 1) := (Finset.mem_filter.mp hm).2
        have hle : p (m + 1) ≤ p (m + k) := hmono.monotone (by omega)
        have h1 : 64 * (k : ℝ) * Real.log X < (L + 1 : ℝ) := Nat.lt_floor_add_one _
        have h2 : (L + 1 : ℝ) ≤ ((p (m + k) - p (m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_sub hle] at h2
        linarith
      calc (Bgap.card : ℝ) * (64 * (k : ℝ) * Real.log X)
          = ∑ _ ∈ Bgap, (64 * (k : ℝ) * Real.log X) := by simp
        _ ≤ ∑ m ∈ Bgap, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ m ∈ I, ((p (m + k) : ℝ) - (p (m + 1) : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro m _ _
            have : (p (m + 1) : ℝ) ≤ (p (m + k) : ℝ) := by exact_mod_cast hmono.monotone (by omega)
            linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hBsmall_bound : (Bsmall.card : ℝ) ≤ X / (Real.log X) ^ 2 := by
    let B := ⌊X / (Real.log X) ^ 2⌋₊
    have hmaps : Set.MapsTo (fun m => p (m + 1)) (Bsmall : Set ℕ) (Finset.Icc 1 B : Set ℕ) := by
      intro m hm
      have hle : (p (m + 1) : ℝ) ≤ X / (Real.log X) ^ 2 := (Finset.mem_filter.mp hm).2
      have hge1 : 1 ≤ p (m + 1) := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m + 1)).one_lt.le
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hge1, Nat.le_floor hle⟩)
    have hinj : Set.InjOn (fun m => p (m + 1)) (Bsmall : Set ℕ) := by
      intro a _ b _ hab
      have := hmono.injective hab; omega
    have hcard : Bsmall.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card_of_injOn _ hmaps hinj
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  have hBsmall_le : (Bsmall.card : ℝ) ≤ X / (64 * Real.log X) := by
    calc (Bsmall.card : ℝ) ≤ X / (Real.log X) ^ 2 := hBsmall_bound
      _ ≤ X / (64 * Real.log X) := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        nlinarith
  have hcard_ge : ((I \ (Bgap ∪ Bsmall)).card : ℝ) ≤ ((goodPrimes k X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsdiff : I.card ≤ (I \ (Bgap ∪ Bsmall)).card + Bgap.card + Bsmall.card := by
    have h1 : I.card ≤ (I \ (Bgap ∪ Bsmall)).card + (Bgap ∪ Bsmall).card := by
      have := Finset.card_sdiff_add_card_inter I (Bgap ∪ Bsmall)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := Bgap ∪ Bsmall))
      omega
    have h3 := Finset.card_union_le Bgap Bsmall
    omega
  have hsdiff_r : (M : ℝ) ≤ ((I \ (Bgap ∪ Bsmall)).card : ℝ) + (Bgap.card : ℝ) + (Bsmall.card : ℝ) := by
    have hIcard : I.card = M := Finset.card_range M
    rw [hIcard] at hsdiff
    exact_mod_cast hsdiff
  have hM_eq : (M : ℝ) = (N : ℝ) - (k : ℝ) := by
    dsimp [M]; exact Nat.cast_sub hk_le_N
  have h64 : X / (8 * Real.log X) - 3 * (X / (64 * Real.log X)) ≥ X / (32 * Real.log X) := by
    have : X / (8 * Real.log X) - 3 * (X / (64 * Real.log X)) = 5 * (X / (64 * Real.log X)) := by ring
    have : X / (32 * Real.log X) = 2 * (X / (64 * Real.log X)) := by ring
    have : 0 ≤ X / (64 * Real.log X) := by positivity
    linarith
  linarith

/- Section 3: Inductive divisor function, squarefree harmonic lower bound, and singular series -/

def divCount : ℕ → ℕ → ℕ
  | 0, m => if m = 1 then 1 else 0
  | s + 1, m => ∑ u ∈ m.divisors, divCount s u

lemma divCount_one (s : ℕ) : divCount s 1 = 1 := by
  induction s with
  | zero => simp [divCount]
  | succ s ih => simp [divCount, ih]

lemma divCount_prime (s p : ℕ) (hp : p.Prime) : divCount s p = s := by
  induction s with
  | zero => simp [divCount, hp.ne_one]
  | succ s ih =>
    simp [divCount, hp.divisors, Finset.sum_pair hp.ne_one.symm, divCount_one, ih]
    omega

lemma divCount_mul_coprime (s : ℕ) :
    ∀ a b : ℕ, Nat.Coprime a b → divCount s (a * b) = divCount s a * divCount s b := by
  induction s with
  | zero =>
    intro a b _
    simp only [divCount, mul_eq_one]
    split_ifs <;> simp_all
  | succ s ih =>
    intro a b hcop
    simp only [divCount]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product] at hx
      have hx1 := Nat.mem_divisors.mp hx.1
      have hx2 := Nat.mem_divisors.mp hx.2
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hx1.1 hx2.1, mul_ne_zero hx1.2 hx2.2⟩
    · intro x hx y hy hxy
      rw [Finset.mem_product] at hx hy
      have hx1 := Nat.mem_divisors.mp hx.1
      have hx2 := Nat.mem_divisors.mp hx.2
      have hy1 := Nat.mem_divisors.mp hy.1
      have hy2 := Nat.mem_divisors.mp hy.2
      have h12 : x.1 ∣ y.1 := (hcop.coprime_dvd_left hx1.1 |>.coprime_dvd_right hy2.1).dvd_of_dvd_mul_right
        ⟨x.2, hxy.symm⟩
      have h21 : y.1 ∣ x.1 := (hcop.coprime_dvd_left hy1.1 |>.coprime_dvd_right hx2.1).dvd_of_dvd_mul_right
        ⟨y.2, hxy⟩
      have hfst : x.1 = y.1 := Nat.dvd_antisymm h12 h21
      have hx1_ne : x.1 ≠ 0 := ne_zero_of_dvd_ne_zero hx1.2 hx1.1
      have hsnd : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1_ne) (by rwa [← hfst] at hxy)
      exact Prod.ext hfst hsnd
    · intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd.1
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hd.2
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hd.2
      exact ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha0⟩, Nat.mem_divisors.mpr ⟨hv, hb0⟩⟩, rfl⟩
    · intro x hx
      rw [Finset.mem_product] at hx
      have hcop' : Nat.Coprime x.1 x.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx.1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hx.2)
      exact (ih x.1 x.2 hcop').symm

lemma divCount_mul_le (s : ℕ) : ∀ a b : ℕ, divCount s (a * b) ≤ divCount s a * divCount s b := by
  induction s with
  | zero =>
    intro a b
    simp only [divCount, mul_eq_one]
    split_ifs <;> simp_all
  | succ s ih =>
    intro a b
    simp only [divCount]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd.1
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hu, left_ne_zero_of_mul hd.2⟩,
         Nat.mem_divisors.mpr ⟨hv, right_ne_zero_of_mul hd.2⟩⟩, rfl⟩
    calc ∑ d ∈ (a * b).divisors, divCount s d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2), divCount s d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ ∑ x ∈ a.divisors ×ˢ b.divisors, divCount s (x.1 * x.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ x ∈ a.divisors ×ˢ b.divisors, divCount s x.1 * divCount s x.2 :=
          Finset.sum_le_sum (fun x _ => ih x.1 x.2)

lemma divCount_prod_primes (s : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    divCount s (∏ p ∈ S, p) = s ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [divCount_one]
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ']
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := hS q (Finset.mem_insert_of_mem hq)
      exact (hp_pr.coprime_iff_not_dvd).mpr (fun hdvd => hp ((hq_pr.dvd_iff_eq hp_pr.ne_one).mp hdvd ▸ hq))
    rw [divCount_mul_coprime s p _ hcop, divCount_prime s p hp_pr,
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]

lemma divCount_sqfree (s n : ℕ) (hn : Squarefree n) :
    divCount s n = s ^ n.primeFactors.card := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hn
  conv_lhs => rw [← hprod]
  exact divCount_prod_primes s n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

lemma divCount_prime_pow_le (s p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, divCount s (p ^ e) ≤ (e + 1) ^ s := by
  induction s with
  | zero =>
    intro e; simp [divCount]; split_ifs <;> omega
  | succ s ih =>
    intro e
    simp only [divCount]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    calc ∑ k ∈ Finset.range (e + 1), divCount s (p ^ k)
        ≤ ∑ k ∈ Finset.range (e + 1), (k + 1) ^ s := Finset.sum_le_sum (fun k _ => ih k)
      _ ≤ ∑ _ ∈ Finset.range (e + 1), (e + 1) ^ s := by
          apply Finset.sum_le_sum; intro k hk
          exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) s
      _ = (e + 1) ^ (s + 1) := by simp [pow_succ']

lemma divCount_pow_four_le (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ((divCount s m : ℝ)) ^ 4 ≤ C * (m : ℝ) := by
  set P0 := ⌊Real.exp (4 * (s : ℝ))⌋₊
  set a : ℝ := Real.log 2 / (4 * (s : ℝ) + 1)
  have ha_pos : 0 < a := div_pos (Real.log_pos one_lt_two) (by positivity)
  have ha_le1 : a ≤ 1 := by
    have hlog2 : Real.log 2 < 1 := by
      have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
    rw [div_le_one (by positivity)]
    linarith
  set K : ℝ := (1 / a) ^ (4 * s)
  have hK_ge1 : 1 ≤ K := one_le_pow₀ ((one_le_div ha_pos).mpr ha_le1)
  refine ⟨K ^ (P0 + 1), by positivity, fun m hm => ?_⟩
  have hm_ne : m ≠ 0 := by omega
  have hprod_le : divCount s m ≤ ∏ p ∈ m.primeFactors, divCount s (p ^ m.factorization p) := by
    have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
      Nat.prod_factorization_pow_eq_self hm_ne
    conv_lhs => rw [← hfac]
    have hgen : ∀ S : Finset ℕ, ∀ f : ℕ → ℕ, divCount s (∏ p ∈ S, f p) ≤ ∏ p ∈ S, divCount s (f p) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [divCount_one]
      | insert q S hq ih =>
        rw [Finset.prod_insert hq, Finset.prod_insert hq]
        exact (divCount_mul_le s _ _).trans (Nat.mul_le_mul_left _ ih)
    exact hgen m.primeFactors (fun p => p ^ m.factorization p)
  have hterm : ∀ p ∈ m.primeFactors,
      ((divCount s (p ^ m.factorization p) : ℝ)) ^ 4 ≤
        (if p ≤ P0 then K else 1) * ((p ^ m.factorization p : ℕ) : ℝ) := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e := m.factorization p
    have h1 : (divCount s (p ^ e) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ s := by
      exact_mod_cast divCount_prime_pow_le s p hp_pr e
    have h2 : ((divCount s (p ^ e) : ℝ)) ^ 4 ≤ ((e : ℝ) + 1) ^ (4 * s) := by
      calc ((divCount s (p ^ e) : ℝ)) ^ 4
          ≤ (((e + 1 : ℕ) : ℝ) ^ s) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
        _ = ((e : ℝ) + 1) ^ (4 * s) := by rw [← pow_mul, mul_comm s 4]; push_cast; rfl
    split_ifs with hle
    · have hlin : (e : ℝ) + 1 ≤ (1 / a) * Real.exp (a * (e : ℝ)) := by
        have hexp : a * (e : ℝ) + 1 ≤ Real.exp (a * (e : ℝ)) := Real.add_one_le_exp _
        have hmul : (e : ℝ) + 1 ≤ (1 / a) * (a * (e : ℝ) + 1) := by
          field_simp [ha_pos.ne']
          have : 1 ≤ 1 / a := (one_le_div ha_pos).mpr ha_le1
          nlinarith
        exact hmul.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      calc ((divCount s (p ^ e) : ℝ)) ^ 4
          ≤ ((e : ℝ) + 1) ^ (4 * s) := h2
        _ ≤ ((1 / a) * Real.exp (a * (e : ℝ))) ^ (4 * s) := pow_le_pow_left₀ (by positivity) hlin _
        _ = K * (Real.exp (a * (e : ℝ))) ^ (4 * s) := by rw [mul_pow]
        _ = K * Real.exp ((4 * (s : ℝ) * a) * (e : ℝ)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ K * Real.exp (Real.log 2 * (e : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have h4sa : 4 * (s : ℝ) * a ≤ Real.log 2 := by
              dsimp [a]
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
              nlinarith
            exact mul_le_mul_of_nonneg_right h4sa (Nat.cast_nonneg e)
        _ = K * (2 : ℝ) ^ e := by
            rw [mul_comm (Real.log 2), Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ K * ((p ^ e : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [Nat.cast_pow]
            exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp_pr.two_le) e
    · rw [one_mul]
      have hp_gt : Real.exp (4 * (s : ℝ)) < (p : ℝ) := by
        have hlt : P0 + 1 ≤ p := Nat.lt_of_not_ge hle
        have h1 : (P0 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
        exact lt_of_lt_of_le (Nat.lt_floor_add_one _) h1
      have hlogp : 4 * (s : ℝ) ≤ Real.log (p : ℝ) := by
        exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hp_pr.pos)).mpr hp_gt).le
      calc ((divCount s (p ^ e) : ℝ)) ^ 4
          ≤ ((e : ℝ) + 1) ^ (4 * s) := h2
        _ ≤ (Real.exp (e : ℝ)) ^ (4 * s) := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
        _ = Real.exp ((4 * (s : ℝ)) * (e : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ Real.exp (Real.log (p : ℝ) * (e : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlogp (Nat.cast_nonneg e))
        _ = ((p ^ e : ℕ) : ℝ) := by
            rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp_pr.pos), Nat.cast_pow]
  have hprod_r : ((divCount s m : ℝ)) ^ 4 ≤
      (∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1)) * (m : ℝ) := by
    have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.prod_factorization_pow_eq_self hm_ne).symm
    calc ((divCount s m : ℝ)) ^ 4
        ≤ (∏ p ∈ m.primeFactors, (divCount s (p ^ m.factorization p) : ℝ)) ^ 4 := by
          apply pow_le_pow_left₀ (Nat.cast_nonneg _)
          exact_mod_cast hprod_le
      _ = ∏ p ∈ m.primeFactors, ((divCount s (p ^ m.factorization p) : ℝ)) ^ 4 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ p ∈ m.primeFactors, ((if p ≤ P0 then K else 1) * ((p ^ m.factorization p : ℕ) : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) hterm
      _ = (∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1)) * (m : ℝ) := by
          rw [Finset.prod_mul_distrib, ← hm_eq]
  have hK_prod : ∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1) ≤ K ^ (P0 + 1) := by
    have hfilt : ∏ p ∈ m.primeFactors, (if p ≤ P0 then K else 1) =
        ∏ _ ∈ m.primeFactors.filter (· ≤ P0), K := by
      rw [← Finset.prod_filter]
    rw [hfilt, Finset.prod_const]
    have hsub : m.primeFactors.filter (· ≤ P0) ⊆ Finset.range (P0 + 1) := by
      intro p hp; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    have hcard : (m.primeFactors.filter (· ≤ P0)).card ≤ P0 + 1 := by
      simpa using Finset.card_le_card hsub
    exact pow_le_pow_right₀ hK_ge1 hcard
  exact hprod_r.trans (mul_le_mul_of_nonneg_right hK_prod (Nat.cast_nonneg m))

lemma sum_inv_mul_sqrt_le (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / ((t : ℝ) * Real.sqrt (t : ℝ)) ≤ 3 := by
  induction N with
  | zero => norm_num
  | succ N _ =>
    cases N with
    | zero => simp
    | succ N =>
      have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n,
          (2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) =
          2 / Real.sqrt 1 - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        intro n
        have h := Finset.sum_range_sub' (fun k => 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) n
        simpa [Nat.add_assoc] using h
      have hsplit : ∑ t ∈ Finset.Icc 1 (N + 2), (1 : ℝ) / ((t : ℝ) * Real.sqrt (t : ℝ)) =
          1 + ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
        have h1 : Finset.Icc 1 (N + 2) = insert 1 (Finset.Icc 2 (N + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)]
        simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
        congr 1
        refine Finset.sum_bij (fun t _ => t - 2) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; refine ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hk; omega⟩, by omega⟩
        · intro t ht; simp only [Finset.mem_Icc] at ht
          have : t - 2 + 2 = t := by omega
          rw [this]
      rw [hsplit]
      have hterm : ∀ k ∈ Finset.range (N + 1),
          (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) ≤
            2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        intro k _
        set u : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
        set v : ℝ := Real.sqrt ((k + 2 : ℕ) : ℝ)
        have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
        have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
        have hu_le_v : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))
        have hdiff : v ^ 2 - u ^ 2 = 1 := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
        have hprod_diff : (v - u) * (v + u) = 1 := by linarith
        have hv2 : ((k + 2 : ℕ) : ℝ) = v ^ 2 := (Real.sq_sqrt (by positivity)).symm
        rw [hv2, div_sub_div _ _ hu_pos.ne' hv_pos.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : u * v * (v + u) ≤ 2 * v ^ 3 := by nlinarith
        have hvu_nn : 0 ≤ v - u := by linarith
        have h5 := mul_le_mul_of_nonneg_left h3 hvu_nn
        have h6 : (v - u) * (u * v * (v + u)) = u * v := by
          calc (v - u) * (u * v * (v + u)) = ((v - u) * (v + u)) * (u * v) := by ring
            _ = 1 * (u * v) := by rw [hprod_diff]
            _ = u * v := one_mul _
        linarith [show (v - u) * (2 * v ^ 3) = (2 * v - 2 * u) * (v ^ 2 * v) by ring]
      calc 1 + ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ))
          ≤ 1 + ∑ k ∈ Finset.range (N + 1),
              (2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
            linarith [Finset.sum_le_sum hterm]
        _ = 1 + (2 / Real.sqrt 1 - 2 / Real.sqrt ((N + 2 : ℕ) : ℝ)) := by rw [htel]
        _ ≤ 3 := by
            have : 0 ≤ 2 / Real.sqrt ((N + 2 : ℕ) : ℝ) := by positivity
            rw [Real.sqrt_one]; linarith

lemma sum_divCount_sq_div_le (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2) ≤ C := by
  obtain ⟨C0, hC0, hbound⟩ := divCount_pow_four_le s
  refine ⟨3 * Real.sqrt C0, by positivity, fun N => ?_⟩
  have hterm : ∀ t ∈ Finset.Icc 1 N,
      (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2) ≤ Real.sqrt C0 * (1 / ((t : ℝ) * Real.sqrt (t : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have h1 : (divCount s (t ^ 2) : ℝ) ≤ ((divCount s t : ℝ)) ^ 2 := by
      have := divCount_mul_le s t t
      rw [sq, sq]; exact_mod_cast this
    have h2 : ((divCount s t : ℝ)) ^ 2 ≤ Real.sqrt C0 * Real.sqrt (t : ℝ) := by
      have hsq : (((divCount s t : ℝ)) ^ 2) ^ 2 ≤ C0 * (t : ℝ) := by
        simpa [← pow_mul] using hbound t ht1
      calc ((divCount s t : ℝ)) ^ 2
          = Real.sqrt ((((divCount s t : ℝ)) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (C0 * (t : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt C0 * Real.sqrt (t : ℝ) := Real.sqrt_mul hC0.le _
    have h3 : (divCount s (t ^ 2) : ℝ) ≤ Real.sqrt C0 * Real.sqrt (t : ℝ) := h1.trans h2
    calc (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)
        ≤ (Real.sqrt C0 * Real.sqrt (t : ℝ)) / ((t : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = Real.sqrt C0 * (1 / ((t : ℝ) * Real.sqrt (t : ℝ))) := by
          have hsqt : (Real.sqrt (t : ℝ)) ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
          field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
          nlinarith
  calc ∑ t ∈ Finset.Icc 1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)
      ≤ ∑ t ∈ Finset.Icc 1 N, Real.sqrt C0 * (1 / ((t : ℝ) * Real.sqrt (t : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = Real.sqrt C0 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / ((t : ℝ) * Real.sqrt (t : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.sqrt C0 * 3 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le N) (Real.sqrt_nonneg _)
    _ = 3 * Real.sqrt C0 := by ring

lemma harmonic_log_lb (M : ℕ) : Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) by positivity)
      have h2 : ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    linarith

lemma divCount_harmonic_pow_lb (s B : ℕ) :
    (Real.log ((B + 1 : ℕ) : ℝ)) ^ s ≤ ∑ m ∈ Finset.Icc 1 (B ^ s), (divCount s m : ℝ) / (m : ℝ) := by
  induction s with
  | zero => simp [divCount_one]
  | succ s ih =>
    have hlog_nn : 0 ≤ Real.log ((B + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le B))
    calc (Real.log ((B + 1 : ℕ) : ℝ)) ^ (s + 1)
        = (Real.log ((B + 1 : ℕ) : ℝ)) ^ s * Real.log ((B + 1 : ℕ) : ℝ) := pow_succ _ _
      _ ≤ (∑ u ∈ Finset.Icc 1 (B ^ s), (divCount s u : ℝ) / (u : ℝ)) *
          (∑ v ∈ Finset.Icc 1 B, (1 : ℝ) / (v : ℝ)) :=
          mul_le_mul ih (harmonic_log_lb B) hlog_nn
            (Finset.sum_nonneg fun _ _ => by positivity)
      _ = ∑ x ∈ Finset.Icc 1 (B ^ s) ×ˢ Finset.Icc 1 B,
            (divCount s x.1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          apply Finset.sum_congr rfl; intro x _
          rw [Nat.cast_mul]; ring
      _ ≤ ∑ m ∈ Finset.Icc 1 (B ^ (s + 1)), ∑ u ∈ m.divisors, (divCount s u : ℝ) / (m : ℝ) := by
          have hsig : ∑ m ∈ Finset.Icc 1 (B ^ (s + 1)), ∑ u ∈ m.divisors, (divCount s u : ℝ) / (m : ℝ) =
              ∑ y ∈ (Finset.Icc 1 (B ^ (s + 1))).sigma Nat.divisors, (divCount s y.2 : ℝ) / (y.1 : ℝ) :=
            Finset.sum_sigma' _ _ (fun (m : ℕ) (u : ℕ) => (divCount s u : ℝ) / (m : ℝ))
          rw [hsig]
          let f : ℕ × ℕ → Σ m : ℕ, ℕ := fun x => ⟨x.1 * x.2, x.1⟩
          have hmaps : Set.MapsTo f (↑(Finset.Icc 1 (B ^ s) ×ˢ Finset.Icc 1 B) : Set (ℕ × ℕ))
              (↑((Finset.Icc 1 (B ^ (s + 1))).sigma Nat.divisors) : Set (Σ m : ℕ, ℕ)) := by
            intro x hx
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            refine ⟨⟨Nat.mul_pos hx.1.1 hx.2.1, ?_⟩, ⟨x.2, rfl⟩, (Nat.mul_pos hx.1.1 hx.2.1).ne'⟩
            calc x.1 * x.2 ≤ B ^ s * B := Nat.mul_le_mul hx.1.2 hx.2.2
              _ = B ^ (s + 1) := (pow_succ B s).symm
          have hinj : Set.InjOn f (↑(Finset.Icc 1 (B ^ s) ×ˢ Finset.Icc 1 B) : Set (ℕ × ℕ)) := by
            intro x hx y hy hxy
            have h1 : x.1 = y.1 := by simpa [f] using congrArg Sigma.snd hxy
            have h2 : x.1 * x.2 = y.1 * y.2 := by simpa [f] using congrArg Sigma.fst hxy
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hx
            have h3 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx.1.1 (by rwa [← h1] at h2)
            exact Prod.ext h1 h3
          calc ∑ x ∈ Finset.Icc 1 (B ^ s) ×ˢ Finset.Icc 1 B,
                (divCount s x.1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
              = ∑ y ∈ (Finset.Icc 1 (B ^ s) ×ˢ Finset.Icc 1 B).image f,
                  (divCount s y.2 : ℝ) / (y.1 : ℝ) := by
                rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
            _ ≤ ∑ y ∈ (Finset.Icc 1 (B ^ (s + 1))).sigma Nat.divisors,
                  (divCount s y.2 : ℝ) / (y.1 : ℝ) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro y hy
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
                  exact Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hx))
                · intro _ _ _; positivity
      _ = ∑ m ∈ Finset.Icc 1 (B ^ (s + 1)), (divCount (s + 1) m : ℝ) / (m : ℝ) := by
          apply Finset.sum_congr rfl; intro m _
          simp only [divCount, Nat.cast_sum, Finset.sum_div]

lemma exists_sqfree_mul_sq (m : ℕ) (hm : 1 ≤ m) :
    ∃ n t : ℕ, m = n * t ^ 2 ∧ Squarefree n ∧ 1 ≤ n ∧ 1 ≤ t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsq : Squarefree m
    · exact ⟨m, 1, by ring, hsq, hm, le_rfl⟩
    · simp only [Squarefree, not_forall] at hsq
      obtain ⟨p, hdvd, hnotu⟩ := hsq
      have hp2 : 2 ≤ p := by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp at hdvd; omega
        · rcases eq_or_ne p 1 with rfl | hp1
          · exact False.elim (hnotu isUnit_one)
          · omega
      obtain ⟨m', hm'⟩ := hdvd
      have hm'_pos : 1 ≤ m' := by
        by_contra h0; push Not at h0
        have : m' = 0 := by omega
        subst this; simp at hm'; omega
      have hm'_lt : m' < m := by
        have : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨n, t, hnt, hnsq, hn1, ht1⟩ := ih m' hm'_lt hm'_pos
      refine ⟨n, t * p, ?_, hnsq, hn1, Nat.mul_pos ht1 (by omega)⟩
      rw [hm', hnt]; ring

lemma sqfree_div_sum_lb (s : ℕ) (hs : 1 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c * (Real.log (N : ℝ)) ^ s ≤
        ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) := by
  obtain ⟨Csq, hCsq_pos, hCsq⟩ := sum_divCount_sq_div_le s
  refine ⟨1 / ((s : ℝ) ^ s * Csq), by positivity, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  set B := ⌊(N : ℝ) ^ ((1 : ℝ) / (s : ℝ))⌋₊
  have hBs_le : B ^ s ≤ N := by
    have h1 : (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := Nat.floor_le (by positivity)
    have h2 : ((B ^ s : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_pow]
      calc (B : ℝ) ^ s ≤ ((N : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg B) h1 s
        _ = (N : ℝ) ^ (((1 : ℝ) / (s : ℝ)) * (s : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        _ = (N : ℝ) := by rw [one_div_mul_cancel hs_pos.ne', Real.rpow_one]
    exact_mod_cast h2
  have hlog_B : Real.log (N : ℝ) / (s : ℝ) ≤ Real.log ((B + 1 : ℕ) : ℝ) := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (s : ℝ)) < ((B + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hlog := (Real.log_lt_log (by positivity) hlt).le
    rw [Real.log_rpow hN_pos, one_div_mul_eq_div] at hlog
    exact hlog
  have hharm : (Real.log (N : ℝ) / (s : ℝ)) ^ s ≤
      ∑ m ∈ Finset.Icc 1 N, (divCount s m : ℝ) / (m : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) / (s : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) hs_pos.le
    calc (Real.log (N : ℝ) / (s : ℝ)) ^ s
        ≤ (Real.log ((B + 1 : ℕ) : ℝ)) ^ s := pow_le_pow_left₀ hlog_nn hlog_B s
      _ ≤ ∑ m ∈ Finset.Icc 1 (B ^ s), (divCount s m : ℝ) / (m : ℝ) := divCount_harmonic_pow_lb s B
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (divCount s m : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hBs_le)
            (fun _ _ _ => by positivity)
  have hdecomp : ∑ m ∈ Finset.Icc 1 N, (divCount s m : ℝ) / (m : ℝ) ≤
      (∑ n ∈ (Finset.Icc 1 N).filter Squarefree, (divCount s n : ℝ) / (n : ℝ)) *
      (∑ t ∈ Finset.Icc 1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)) := by
    let g : ℕ → ℕ × ℕ := fun m =>
      if h : 1 ≤ m then
        let n := Classical.choose (exists_sqfree_mul_sq m h)
        let t := Classical.choose (Classical.choose_spec (exists_sqfree_mul_sq m h))
        (n, t)
      else (1, 1)
    have hg_spec : ∀ m ∈ Finset.Icc 1 N,
        m = (g m).1 * (g m).2 ^ 2 ∧ Squarefree (g m).1 ∧ 1 ≤ (g m).1 ∧ 1 ≤ (g m).2 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      simpa [g, hm1] using Classical.choose_spec (Classical.choose_spec (exists_sqfree_mul_sq m hm1))
    have hmaps : Set.MapsTo g (Finset.Icc 1 N : Set ℕ)
        (↑((Finset.Icc 1 N).filter Squarefree ×ˢ Finset.Icc 1 N) : Set (ℕ × ℕ)) := by
      intro m hm
      have hm_b := Finset.mem_Icc.mp (Finset.mem_coe.mp hm)
      obtain ⟨heq, hsq, hn1, ht1⟩ := hg_spec m (Finset.mem_coe.mp hm)
      have hn_le : (g m).1 ≤ N := by
        calc (g m).1 ≤ (g m).1 * (g m).2 ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
          _ = m := heq.symm
          _ ≤ N := hm_b.2
      have ht_le : (g m).2 ≤ N := by
        calc (g m).2 ≤ (g m).2 ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ (g m).1 * (g m).2 ^ 2 := Nat.le_mul_of_pos_left _ hn1
          _ = m := heq.symm
          _ ≤ N := hm_b.2
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨hn1, hn_le⟩, hsq⟩, ⟨ht1, ht_le⟩⟩
    have hinj : Set.InjOn g (Finset.Icc 1 N : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (hg_spec a (Finset.mem_coe.mp ha)).1
      have hb' := (hg_spec b (Finset.mem_coe.mp hb)).1
      rw [ha', hb', hab]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    calc ∑ m ∈ Finset.Icc 1 N, (divCount s m : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 N,
            ((divCount s (g m).1 : ℝ) / ((g m).1 : ℝ)) *
            ((divCount s ((g m).2 ^ 2) : ℝ) / (((g m).2 : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum; intro m hm
          obtain ⟨heq, _, _, _⟩ := hg_spec m hm
          have hsub : (divCount s m : ℝ) ≤ (divCount s (g m).1 : ℝ) * (divCount s ((g m).2 ^ 2) : ℝ) := by
            conv_lhs => rw [heq]
            exact_mod_cast divCount_mul_le s (g m).1 ((g m).2 ^ 2)
          have hmeq_r : (m : ℝ) = ((g m).1 : ℝ) * (((g m).2 : ℝ) ^ 2) := by
            conv_lhs => rw [heq]
            push_cast; rfl
          rw [hmeq_r, ← mul_div_mul_comm]
          exact div_le_div_of_nonneg_right hsub (by positivity)
      _ = ∑ x ∈ (Finset.Icc 1 N).image g,
            ((divCount s x.1 : ℝ) / (x.1 : ℝ)) * ((divCount s (x.2 ^ 2) : ℝ) / ((x.2 : ℝ) ^ 2)) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ x ∈ (Finset.Icc 1 N).filter Squarefree ×ˢ Finset.Icc 1 N,
            ((divCount s x.1 : ℝ) / (x.1 : ℝ)) * ((divCount s (x.2 ^ 2) : ℝ) / ((x.2 : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hm))
          · intro _ _ _; positivity
  have hsum_eq : ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, (divCount s n : ℝ) / (n : ℝ) =
      ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) := by
    apply Finset.sum_congr rfl; intro n hn
    rw [divCount_sqfree s n (Finset.mem_filter.mp hn).2]
    push_cast; rfl
  have hcomb : (Real.log (N : ℝ)) ^ s / (s : ℝ) ^ s ≤
      (∑ n ∈ (Finset.Icc 1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)) * Csq := by
    rw [← div_pow]
    calc (Real.log (N : ℝ) / (s : ℝ)) ^ s
        ≤ ∑ m ∈ Finset.Icc 1 N, (divCount s m : ℝ) / (m : ℝ) := hharm
      _ ≤ (∑ n ∈ (Finset.Icc 1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)) *
          (∑ t ∈ Finset.Icc 1 N, (divCount s (t ^ 2) : ℝ) / ((t : ℝ) ^ 2)) := by
            rw [← hsum_eq]; exact hdecomp
      _ ≤ (∑ n ∈ (Finset.Icc 1 N).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)) * Csq :=
          mul_le_mul_of_nonneg_left (hCsq N) (Finset.sum_nonneg fun _ _ => by positivity)
  have hdiv := div_le_div_of_nonneg_right hcomb hCsq_pos.le
  rw [mul_div_cancel_right₀ _ hCsq_pos.ne'] at hdiv
  calc 1 / ((s : ℝ) ^ s * Csq) * (Real.log (N : ℝ)) ^ s
      = (Real.log (N : ℝ)) ^ s / (s : ℝ) ^ s / Csq := by ring
    _ ≤ _ := hdiv

lemma prod_one_add_inv_Icc (M : ℕ) :
    ∏ n ∈ Finset.Icc 1 M, (1 + (1 : ℝ) / (n : ℝ)) = ((M + 1 : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    push_cast
    field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]

lemma sing_series_bound (s A : ℕ) (hA : 1 ≤ A) :
    ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) ≤
      Real.exp (2 * (s : ℝ)) * (Real.log (A : ℝ) + 3) ^ s := by
  set y : ℝ := max 2 (Real.log (A : ℝ))
  have hy2 : 2 ≤ y := le_max_left _ _
  have hyA : Real.log (A : ℝ) ≤ y := le_max_right _ _
  have hy_pos : 0 < y := by linarith
  set Psmall := A.primeFactors.filter (· ≤ ⌊y⌋₊)
  set Pbig := A.primeFactors.filter (fun p => ¬ p ≤ ⌊y⌋₊)
  have hsplit : ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) =
      (∏ p ∈ Psmall, (1 + (s : ℝ) / (p : ℝ))) * (∏ p ∈ Pbig, (1 + (s : ℝ) / (p : ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not A.primeFactors (· ≤ ⌊y⌋₊) _).symm
  rw [hsplit]
  have hsmall : ∏ p ∈ Psmall, (1 + (s : ℝ) / (p : ℝ)) ≤ (Real.log (A : ℝ) + 3) ^ s := by
    have hsub : Psmall ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp1.1).pos, hp1.2⟩
    have hterm : ∀ p ∈ Psmall, 1 + (s : ℝ) / (p : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ s := by
      intro p _
      have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (p : ℝ) by linarith) s
      linarith [show (s : ℝ) * (1 / (p : ℝ)) = (s : ℝ) / (p : ℝ) by ring]
    calc ∏ p ∈ Psmall, (1 + (s : ℝ) / (p : ℝ))
        ≤ ∏ p ∈ Psmall, (1 + 1 / (p : ℝ)) ^ s :=
          Finset.prod_le_prod (fun _ _ => by positivity) hterm
      _ = (∏ p ∈ Psmall, (1 + 1 / (p : ℝ))) ^ s := Finset.prod_pow _ _ _
      _ ≤ (∏ n ∈ Finset.Icc 1 ⌊y⌋₊, (1 + 1 / (n : ℝ))) ^ s := by
          apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity)
          rw [← Finset.prod_sdiff hsub]
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
            (Finset.one_le_prod fun n _ => by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
      _ = ((⌊y⌋₊ + 1 : ℕ) : ℝ) ^ s := by rw [prod_one_add_inv_Icc]
      _ ≤ (Real.log (A : ℝ) + 3) ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_pos.le
          have hlog_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA)
          have hy_le : y ≤ Real.log (A : ℝ) + 2 := max_le (by linarith) (by linarith)
          push_cast; linarith
  have hbig : ∏ p ∈ Pbig, (1 + (s : ℝ) / (p : ℝ)) ≤ Real.exp (2 * (s : ℝ)) := by
    have hprod_leA : ∏ p ∈ Pbig, p ≤ A := by
      have hdvd : ∏ p ∈ Pbig, p ∣ A :=
        (Finset.prod_dvd_prod_of_subset Pbig A.primeFactors id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd A)
      exact Nat.le_of_dvd (by omega) hdvd
    have hpow_le : y ^ Pbig.card ≤ (A : ℝ) := by
      calc y ^ Pbig.card
          = ∏ _ ∈ Pbig, y := (Finset.prod_const y).symm
        _ ≤ ∏ p ∈ Pbig, (p : ℝ) := by
            apply Finset.prod_le_prod (fun _ _ => hy_pos.le)
            intro p hp
            have hlt : ⌊y⌋₊ < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
            exact (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hlt)
        _ = ((∏ p ∈ Pbig, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ (A : ℝ) := by exact_mod_cast hprod_leA
    have hlog_card : (Pbig.card : ℝ) * Real.log y ≤ Real.log (A : ℝ) := by
      have := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_pow] at this
    have hlogy_ge : (1 / 2 : ℝ) ≤ Real.log y := by
      have h4 : (1 : ℝ) < Real.log 4 := by
        have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
      exact hlog2.trans (Real.log_le_log (by norm_num) hy2)
    have hcard_div : (Pbig.card : ℝ) / y ≤ 2 := by
      rw [div_le_iff₀ hy_pos]
      have h1 : (Pbig.card : ℝ) * (1 / 2) ≤ (Pbig.card : ℝ) * Real.log y :=
        mul_le_mul_of_nonneg_left hlogy_ge (Nat.cast_nonneg _)
      linarith
    calc ∏ p ∈ Pbig, (1 + (s : ℝ) / (p : ℝ))
        ≤ ∏ p ∈ Pbig, Real.exp ((s : ℝ) / (p : ℝ)) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro p _
          simpa [add_comm] using Real.add_one_le_exp ((s : ℝ) / (p : ℝ))
      _ ≤ ∏ _ ∈ Pbig, Real.exp ((s : ℝ) / y) := by
          apply Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
          intro p hp
          apply Real.exp_le_exp.mpr
          have hlt : ⌊y⌋₊ < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
          have hyp : y ≤ (p : ℝ) := (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hlt)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg s) hy_pos hyp
      _ = Real.exp ((Pbig.card : ℝ) * ((s : ℝ) / y)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * (s : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (Pbig.card : ℝ) * ((s : ℝ) / y) = ((Pbig.card : ℝ) / y) * (s : ℝ) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hcard_div (Nat.cast_nonneg s)
  rw [mul_comm (Real.exp (2 * (s : ℝ)))]
  exact mul_le_mul hsmall hbig (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

/- Section 4: Elementary Selberg s-tuple upper-bound sieve -/

def tuplePrimes (s : ℕ) (D : Fin s → ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ∀ a : Fin s, (n + D a).Prime)

def badRes {s : ℕ} (D : Fin s → ℕ) (q : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin s)).image (fun a => (q - D a % q) % q)

lemma mem_badRes_iff {s : ℕ} (D : Fin s → ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    n % q ∈ badRes D q ↔ ∃ a : Fin s, q ∣ n + D a := by
  simp only [badRes, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← ha]
    by_cases h0 : D a % q = 0
    · simp [h0]
    · have hlt : D a % q < q := Nat.mod_lt _ hq
      have hpos : 0 < D a % q := Nat.pos_of_ne_zero h0
      have hsub : (q - D a % q) % q = q - D a % q := Nat.mod_eq_of_lt (by omega)
      rw [hsub, show q - D a % q + D a % q = q by omega, Nat.mod_self]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at ha
    have hlt1 : n % q < q := Nat.mod_lt _ hq
    have hlt2 : D a % q < q := Nat.mod_lt _ hq
    by_cases h0 : D a % q = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
      rw [h0, add_zero, Nat.mod_mod] at ha
      exact ha.symm
    · have hpos : 0 < D a % q := Nat.pos_of_ne_zero h0
      have hsub : (q - D a % q) % q = q - D a % q := Nat.mod_eq_of_lt (by omega)
      rw [hsub]
      have hsum : n % q + D a % q = q := by
        have hlt_sum : n % q + D a % q < 2 * q := by omega
        by_cases hge : q ≤ n % q + D a % q
        · have : (n % q + D a % q) % q = n % q + D a % q - q := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at ha; omega
      omega

lemma card_filter_mod_sub_div_le (N Q r : ℕ) (hQ : 1 ≤ Q) (hr : r < Q) :
    |(((Finset.Icc 1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ)| ≤ 1 := by
  set S := (Finset.Icc 1 N).filter (fun n => n % Q = r)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hlb : N / Q ≤ S.card := by
    let f : ℕ → ℕ := fun k => if r = 0 then (k + 1) * Q else k * Q + r
    have hmaps : Set.MapsTo f (Finset.range (N / Q) : Set ℕ) (S : Set ℕ) := by
      intro k hk
      have hk_lt : k < N / Q := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      have hdiv_le : (N / Q) * Q ≤ N := Nat.div_mul_le_self N Q
      rw [Finset.mem_coe]; simp only [S, Finset.mem_filter, Finset.mem_Icc]
      by_cases hr0 : r = 0
      · subst hr0; simp only [f, ↓reduceIte]
        refine ⟨⟨by nlinarith, by nlinarith⟩, by simp⟩
      · simp only [f, hr0, ↓reduceIte]
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have hinj : Set.InjOn f (Finset.range (N / Q) : Set ℕ) := by
      intro a _ b _ hab
      dsimp [f] at hab; split_ifs at hab
      · have : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_right (by omega) hab; omega
      · have : a * Q = b * Q := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  have hub : S.card ≤ N / Q + 1 := by
    have hmaps : Set.MapsTo (fun n => n / Q) (S : Set ℕ) (Finset.range (N / Q + 1) : Set ℕ) := by
      intro n hn
      have hn_le : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn_le)))
    have hinj : Set.InjOn (fun n => n / Q) (S : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have hra : a % Q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hrb : b % Q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have ha_eq := (Nat.div_add_mod a Q).symm
      have hb_eq := (Nat.div_add_mod b Q).symm
      rw [hab, hra, ← hrb] at ha_eq; omega
    simpa using Finset.card_le_card_of_injOn (fun n => n / Q) hmaps hinj
  have hdiv1 : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]; exact_mod_cast Nat.div_mul_le_self N Q
  have hdiv2 : (N : ℝ) / (Q : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hQ_pos]
    have : N < (N / Q + 1) * Q := by
      have := Nat.div_add_mod N Q
      have := Nat.mod_lt N (show 0 < Q by omega)
      nlinarith
    have : (N : ℝ) < (((N / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by exact_mod_cast this
    linarith
  have hlb_r : ((N / Q : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlb
  have hub_r : (S.card : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hub
  rw [abs_le]; constructor <;> linarith

lemma card_goodMod_eq {s : ℕ} (D : Fin s → ℕ) (t : Finset ℕ) (ht : ∀ q ∈ t, q.Prime) :
    ((Finset.range (∏ q ∈ t, q)).filter (fun r => ∀ q ∈ t, r % q ∈ badRes D q)).card =
      ∏ q ∈ t, (badRes D q).card := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert q t hqt ih =>
    have hq_pr : q.Prime := ht q (Finset.mem_insert_self q t)
    have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr := ht_pr p hp
      exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd => hqt ((hp_pr.dvd_iff_eq hq_pr.ne_one).mp hdvd ▸ hp)
    rw [Finset.prod_insert hqt, Finset.prod_insert hqt, ← ih ht_pr]
    set Q := ∏ p ∈ t, p
    have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (ht_pr p hp).pos
    set LHS := (Finset.range (q * Q)).filter (fun r => ∀ p ∈ insert q t, r % p ∈ badRes D p)
    set RHS := badRes D q ×ˢ (Finset.range Q).filter (fun r => ∀ p ∈ t, r % p ∈ badRes D p)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun r _ => (r % q, r % Q)) ?_ ?_ ?_
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      refine Finset.mem_product.mpr ⟨hr'.2 q (Finset.mem_insert_self q t),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hQ_pos), fun p hp => ?_⟩⟩
      have hdvd : p ∣ Q := Finset.dvd_prod_of_mem _ hp
      rw [Nat.mod_mod_of_dvd r hdvd]
      exact hr'.2 p (Finset.mem_insert_of_mem hp)
    · intro a ha b hb hab
      have ha_lt : a < q * Q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb_lt : b < q * Q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have h1 : a ≡ b [MOD q] := congrArg Prod.fst hab
      have h2 : a ≡ b [MOD Q] := congrArg Prod.snd hab
      have h12 : a ≡ b [MOD q * Q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h12
    · intro x hx
      rw [Finset.mem_product] at hx
      have hx1 : x.1 < q := by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx.1
        rw [← ha]; exact Nat.mod_lt _ hq_pr.pos
      have hx2 : x.2 < Q := Finset.mem_range.mp (Finset.mem_filter.mp hx.2).1
      let crt := Nat.chineseRemainder hcop x.1 x.2
      let r := crt.val % (q * Q)
      have hr_q : r % q = x.1 := by
        have hmod : r % q = crt.val % q := Nat.mod_mod_of_dvd _ (dvd_mul_right q Q)
        rw [hmod, crt.property.1, Nat.mod_eq_of_lt hx1]
      have hr_Q : r % Q = x.2 := by
        have hmod : r % Q = crt.val % Q := Nat.mod_mod_of_dvd _ (dvd_mul_left Q q)
        rw [hmod, crt.property.2, Nat.mod_eq_of_lt hx2]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq_pr.pos hQ_pos)),
        fun p hp => ?_⟩, Prod.ext hr_q hr_Q⟩
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rw [hr_q]; exact hx.1
      · have hdvd : p ∣ Q := Finset.dvd_prod_of_mem _ hp'
        rw [← Nat.mod_mod_of_dvd r hdvd, hr_Q]
        exact (Finset.mem_filter.mp hx.2).2 p hp'

lemma card_hitSet_approx {s : ℕ} (D : Fin s → ℕ) (N : ℕ) (t : Finset ℕ) (ht : ∀ q ∈ t, q.Prime) :
    |(((Finset.Icc 1 N).filter (fun n => ∀ q ∈ t, n % q ∈ badRes D q)).card : ℝ) -
        (N : ℝ) * ((∏ q ∈ t, (badRes D q).card : ℕ) : ℝ) / ((∏ q ∈ t, q : ℕ) : ℝ)| ≤
      ((∏ q ∈ t, (badRes D q).card : ℕ) : ℝ) := by
  set Q := ∏ q ∈ t, q
  have hQ_pos : 1 ≤ Q := Nat.succ_le_of_lt (Finset.prod_pos fun q hq => (ht q hq).pos)
  set Gmod := (Finset.range Q).filter (fun r => ∀ q ∈ t, r % q ∈ badRes D q)
  have hGcard : Gmod.card = ∏ q ∈ t, (badRes D q).card := card_goodMod_eq D t ht
  set H := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ t, n % q ∈ badRes D q)
  have hpart : H.card = ∑ r ∈ Gmod, ((Finset.Icc 1 N).filter (fun n => n % Q = r)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun n => n % Q) (s := H) (t := Gmod) (fun n hn => ?_)
    · rw [hfib]
      apply Finset.sum_congr rfl; intro r hr
      congr 1; ext n
      simp only [H, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hn1, _⟩, hn2⟩; exact ⟨hn1, hn2⟩
      · rintro ⟨hn1, hn2⟩
        refine ⟨⟨hn1, fun q hq => ?_⟩, hn2⟩
        have hdvd : q ∣ Q := Finset.dvd_prod_of_mem _ hq
        rw [← Nat.mod_mod_of_dvd n hdvd, hn2]
        exact (Finset.mem_filter.mp hr).2 q hq
    · have hn' := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n (by omega)), fun q hq => ?_⟩
      have hdvd : q ∣ Q := Finset.dvd_prod_of_mem _ hq
      rw [Nat.mod_mod_of_dvd n hdvd]
      exact hn'.2 q hq
  have hH_r : (H.card : ℝ) - (N : ℝ) * (Gmod.card : ℝ) / (Q : ℝ) =
      ∑ r ∈ Gmod, ((((Finset.Icc 1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ)) := by
    rw [hpart, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← hGcard, hH_r]
  calc |∑ r ∈ Gmod, ((((Finset.Icc 1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ))|
      ≤ ∑ r ∈ Gmod, |(((Finset.Icc 1 N).filter (fun n => n % Q = r)).card : ℝ) - (N : ℝ) / (Q : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Gmod, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro r hr
        exact card_filter_mod_sub_div_le N Q r hQ_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (Gmod.card : ℝ) := by simp

lemma prod_primeFactors_inj {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (heq : ∏ p ∈ A, p = ∏ p ∈ B, p) : A = B := by
  ext p
  constructor
  · intro hp
    have hp_pr := hA p hp
    have hdvd : p ∣ ∏ q ∈ B, q := heq ▸ Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff id).mp hdvd
    have heq_pq : q = p := ((hB q hq).dvd_iff_eq hp_pr.ne_one).mp hpq
    rwa [← heq_pq]
  · intro hp
    have hp_pr := hB p hp
    have hdvd : p ∣ ∏ q ∈ A, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff id).mp hdvd
    have heq_pq : q = p := ((hA q hq).dvd_iff_eq hp_pr.ne_one).mp hpq
    rwa [← heq_pq]

lemma sum_powerset_neg_one_pow (S : Finset ℕ) :
    ∑ w ∈ S.powerset, (-1 : ℝ) ^ w.card = if S = ∅ then 1 else 0 := by
  have h1 : ∏ _ ∈ S, (1 + (-1 : ℝ)) = ∑ w ∈ S.powerset, ∏ _ ∈ w, (-1 : ℝ) := Finset.prod_one_add _
  simp only [Finset.prod_const] at h1
  rw [← h1]
  by_cases hS : S = ∅
  · subst hS; simp
  · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp [hS, zero_pow hpos.ne']

lemma selberg_weights_exists (Pset : Finset ℕ) (ν : ℕ → ℕ) (z : ℕ)
    (hz : 1 ≤ z) (hPset_pr : ∀ q ∈ Pset, q.Prime) (hν_pos : ∀ q ∈ Pset, 1 ≤ ν q)
    (hν_lt : ∀ q ∈ Pset, ν q < q) :
    let T : Finset (Finset ℕ) := Pset.powerset.filter (fun t => ∏ q ∈ t, q ≤ z)
    let f : Finset ℕ → ℝ := fun t => ∏ q ∈ t, ((q : ℝ) / (ν q : ℝ))
    let g : Finset ℕ → ℝ := fun t => ∏ q ∈ t, (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ))
    let G : ℝ := ∑ u ∈ T, (1 / g u)
    ∃ lam : Finset ℕ → ℝ,
      1 ≤ G ∧ lam ∅ = 1 ∧ (∀ t ∈ T, |lam t| ≤ 1) ∧
      ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ / f (t₁ ∪ t₂) = 1 / G := by
  intro T f g G
  have hf_pos : ∀ t ⊆ Pset, 0 < f t := fun t ht =>
    Finset.prod_pos fun q hq => div_pos (by exact_mod_cast (hPset_pr q (ht hq)).pos)
      (by exact_mod_cast (show 0 < ν q by have := hν_pos q (ht hq); omega))
  have hg_pos : ∀ t ⊆ Pset, 0 < g t := fun t ht =>
    Finset.prod_pos fun q hq => by
      have h1 : (ν q : ℝ) < (q : ℝ) := by exact_mod_cast hν_lt q (ht hq)
      have h2 : (0 : ℝ) < (ν q : ℝ) := by exact_mod_cast (show 0 < ν q by have := hν_pos q (ht hq); omega)
      exact div_pos (by linarith) h2
  have hf_eq_sum_g : ∀ t ⊆ Pset, f t = ∑ u ∈ t.powerset, g u := fun t ht => by
    have h1 : ∀ q ∈ t, (q : ℝ) / (ν q : ℝ) = 1 + ((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ) := fun q hq => by
      have h2 : (ν q : ℝ) ≠ 0 := by exact_mod_cast (show ν q ≠ 0 by have := hν_pos q (ht hq); omega)
      field_simp [h2]; ring
    dsimp only [f, g]
    rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
  have hf_union : ∀ t₁ t₂ : Finset ℕ, t₁ ⊆ Pset → t₂ ⊆ Pset →
      1 / f (t₁ ∪ t₂) = f (t₁ ∩ t₂) / (f t₁ * f t₂) := fun t₁ t₂ ht₁ ht₂ => by
    have hmul : f (t₁ ∪ t₂) * f (t₁ ∩ t₂) = f t₁ * f t₂ := Finset.prod_union_inter
    have h1 := (hf_pos (t₁ ∪ t₂) (Finset.union_subset ht₁ ht₂)).ne'
    have h2 := (hf_pos t₁ ht₁).ne'
    have h3 := (hf_pos t₂ ht₂).ne'
    field_simp [h1, h2, h3]; linarith
  have hf_div_g : ∀ t ⊆ Pset, f t / g t = ∑ v ∈ t.powerset, (1 / g v) := fun t ht => by
    dsimp only [f, g]
    rw [← Finset.prod_div_distrib]
    have h1 : ∀ q ∈ t, ((q : ℝ) / (ν q : ℝ)) / (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ)) =
        1 + 1 / (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ)) := fun q hq => by
      have hν0 : (ν q : ℝ) ≠ 0 := by exact_mod_cast (show ν q ≠ 0 by have := hν_pos q (ht hq); omega)
      have hdiff0 : (q : ℝ) - (ν q : ℝ) ≠ 0 := by
        have : (ν q : ℝ) < (q : ℝ) := by exact_mod_cast hν_lt q (ht hq)
        linarith
      field_simp [hν0, hdiff0]; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have hT_sub : ∀ t ∈ T, t ⊆ Pset := fun t ht => Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hT_down : ∀ u t : Finset ℕ, t ∈ T → u ⊆ t → u ∈ T := fun u t ht hut => by
    have ht_sub := hT_sub t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hut.trans ht_sub), ?_⟩
    have hle : ∏ q ∈ u, q ≤ ∏ q ∈ t, q := by
      rw [← Finset.prod_sdiff hut]
      exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun q hq => (hPset_pr q (ht_sub (Finset.sdiff_subset hq))).pos)
    exact hle.trans (Finset.mem_filter.mp ht).2
  have hempty_T : (∅ : Finset ℕ) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, Finset.prod_empty, true_and]
    exact hz
  have hG_ge1 : 1 ≤ G := by
    have hterm : 1 / g ∅ = 1 := by simp [g]
    calc (1 : ℝ) = 1 / g ∅ := hterm.symm
      _ ≤ ∑ u ∈ T, (1 / g u) :=
          Finset.single_le_sum (fun u hu => (div_pos one_pos (hg_pos u (hT_sub u hu))).le) hempty_T
  have hG_pos : 0 < G := by linarith
  let lam : Finset ℕ → ℝ := fun t =>
    ((-1 : ℝ) ^ t.card) * (f t / G) * ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u)
  refine ⟨lam, hG_ge1, ?_, ?_, ?_⟩
  · have hfilt : T.filter (fun u => (∅ : Finset ℕ) ⊆ u) = T := by ext u; simp
    simp only [lam, Finset.card_empty, pow_zero, one_mul, f, Finset.prod_empty, hfilt]
    exact one_div_mul_cancel hG_pos.ne'
  · intro t ht
    have ht_sub := hT_sub t ht
    have hft_pos := hf_pos t ht_sub
    have hsum_nn : 0 ≤ ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u) :=
      Finset.sum_nonneg fun u hu => (div_pos one_pos (hg_pos u (hT_sub u (Finset.mem_filter.mp hu).1))).le
    have habs : |lam t| = (f t / G) * ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u) := by
      dsimp only [lam]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (div_pos hft_pos hG_pos), abs_of_nonneg hsum_nn]
    rw [habs, div_mul_eq_mul_div, div_le_one hG_pos]
    set W := T.filter (fun w => Disjoint t w ∧ ∏ q ∈ t ∪ w, q ≤ z)
    have hsum_eq : ∑ u ∈ T.filter (fun u => t ⊆ u), (1 / g u) =
        (1 / g t) * ∑ w ∈ W, (1 / g w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u \ t) ?_ ?_ ?_ ?_
      · intro u hu
        have hu1 := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hT_down (u \ t) u hu1.1 Finset.sdiff_subset,
          Finset.disjoint_sdiff, ?_⟩
        rw [Finset.union_sdiff_of_subset hu1.2]
        exact (Finset.mem_filter.mp hu1.1).2
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro w hw
        have hw1 := Finset.mem_filter.mp hw
        refine ⟨t ∪ w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset ht_sub (hT_sub w hw1.1)), hw1.2.2⟩,
          Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hw1.2.1⟩
      · intro u hu
        have hu_sub := (Finset.mem_filter.mp hu).2
        have hgu : g u = g t * g (u \ t) := by
          dsimp only [g]; rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hu_sub]
        rw [hgu, one_div_mul_one_div]
    rw [hsum_eq, ← mul_assoc, mul_one_div, hf_div_g t ht_sub, Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : Set.MapsTo (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2)
        (↑(t.powerset ×ˢ W) : Set (Finset ℕ × Finset ℕ)) (T : Set (Finset ℕ)) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx
      have hw := Finset.mem_filter.mp hx.2
      have htw_T : t ∪ x.2 ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset ht_sub (hT_sub x.2 hw.1)), hw.2.2⟩
      exact Finset.mem_coe.mpr (hT_down (x.1 ∪ x.2) (t ∪ x.2) htw_T (Finset.union_subset_union_left hx.1))
    have hinj : Set.InjOn (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2)
        (↑(t.powerset ×ˢ W) : Set (Finset ℕ × Finset ℕ)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx hy
      have hdx : Disjoint t x.2 := (Finset.mem_filter.mp hx.2).2.1
      have hdy : Disjoint t y.2 := (Finset.mem_filter.mp hy.2).2.1
      have h1 : x.1 = y.1 := by
        have hix : (x.1 ∪ x.2) ∩ t = x.1 := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx.1,
            Finset.disjoint_iff_inter_eq_empty.mp hdx.symm, Finset.union_empty]
        have hiy : (y.1 ∪ y.2) ∩ t = y.1 := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hy.1,
            Finset.disjoint_iff_inter_eq_empty.mp hdy.symm, Finset.union_empty]
        rw [← hix, ← hiy, hxy]
      have h2 : x.2 = y.2 := by
        have hsx : (x.1 ∪ x.2) \ t = x.2 := by
          rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hx.1, Finset.empty_union,
            hdx.symm.sdiff_eq_left]
        have hsy : (y.1 ∪ y.2) \ t = y.2 := by
          rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hy.1, Finset.empty_union,
            hdy.symm.sdiff_eq_left]
        rw [← hsx, ← hsy, hxy]
      exact Prod.ext h1 h2
    calc ∑ x ∈ t.powerset ×ˢ W, (1 / g x.1) * (1 / g x.2)
        = ∑ x ∈ t.powerset ×ˢ W, (1 / g (x.1 ∪ x.2)) := by
          apply Finset.sum_congr rfl; intro x hx
          rw [Finset.mem_product, Finset.mem_powerset] at hx
          have hdisj : Disjoint x.1 x.2 :=
            Finset.disjoint_of_subset_left hx.1 (Finset.mem_filter.mp hx.2).2.1
          dsimp only [g]; rw [Finset.prod_union hdisj, one_div_mul_one_div]
      _ = ∑ u ∈ (t.powerset ×ˢ W).image (fun x => x.1 ∪ x.2), (1 / g u) :=
          (Finset.sum_image (f := fun u => 1 / g u) (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ u ∈ T, (1 / g u) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            exact Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hx))
          · intro u hu _; exact (div_pos one_pos (hg_pos u (hT_sub u hu))).le
  · have hy_eval : ∀ u ∈ T, ∑ t ∈ T.filter (fun t => u ⊆ t), lam t / f t =
        (-1 : ℝ) ^ u.card / (G * g u) := fun u hu => by
      have hstep1 : ∑ t ∈ T.filter (fun t => u ⊆ t), lam t / f t =
          (1 / G) * ∑ t ∈ T.filter (fun t => u ⊆ t),
            ∑ v ∈ T.filter (fun v => t ⊆ v), ((-1 : ℝ) ^ t.card * (1 / g v)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t ht
        have hft0 := (hf_pos t (hT_sub t (Finset.mem_filter.mp ht).1)).ne'
        dsimp only [lam]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro v _
        field_simp [hft0, hG_pos.ne']
      rw [hstep1]
      have hswap : ∑ t ∈ T.filter (fun t => u ⊆ t),
            ∑ v ∈ T.filter (fun v => t ⊆ v), ((-1 : ℝ) ^ t.card * (1 / g v)) =
          ∑ v ∈ T.filter (fun v => u ⊆ v),
            (1 / g v) * ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card := by
        have hl : ∑ t ∈ T.filter (fun t => u ⊆ t),
              ∑ v ∈ T.filter (fun v => t ⊆ v), ((-1 : ℝ) ^ t.card * (1 / g v)) =
            ∑ t ∈ T, ∑ v ∈ T, if u ⊆ t ∧ t ⊆ v then (-1 : ℝ) ^ t.card * (1 / g v) else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro t _
          split_ifs with hut
          · rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v _; simp [hut]
          · simp [hut]
        have hr : ∑ v ∈ T.filter (fun v => u ⊆ v),
              (1 / g v) * ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card =
            ∑ v ∈ T, ∑ t ∈ T, if u ⊆ t ∧ t ⊆ v then (-1 : ℝ) ^ t.card * (1 / g v) else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v _
          split_ifs with huv
          · rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
          · symm; apply Finset.sum_eq_zero; intro t _
            split_ifs with h
            · exact False.elim (huv (h.1.trans h.2))
            · rfl
        rw [hl, hr, Finset.sum_comm]
      rw [hswap]
      have hinner : ∀ v ∈ T.filter (fun v => u ⊆ v),
          ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card =
            if v = u then (-1 : ℝ) ^ u.card else 0 := by
        intro v hv
        have hv1 := Finset.mem_filter.mp hv
        have hbij : ∑ t ∈ T.filter (fun t => u ⊆ t ∧ t ⊆ v), (-1 : ℝ) ^ t.card =
            ∑ w ∈ (v \ u).powerset, (-1 : ℝ) ^ (u.card + w.card) := by
          refine Finset.sum_bij (fun t _ => t \ u) ?_ ?_ ?_ ?_
          · intro t ht; exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp ht).2.2 le_rfl)
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1 := (Finset.mem_filter.mp ht₁).2.1
            have h2 := (Finset.mem_filter.mp ht₂).2.1
            rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
          · intro w hw
            have hw_sub : w ⊆ v \ u := Finset.mem_powerset.mp hw
            have hdisj : Disjoint u w := Finset.disjoint_of_subset_right hw_sub Finset.disjoint_sdiff
            have huw_sub : u ∪ w ⊆ v := Finset.union_subset hv1.2 (hw_sub.trans Finset.sdiff_subset)
            refine ⟨u ∪ w, Finset.mem_filter.mpr ⟨hT_down (u ∪ w) v hv1.1 huw_sub,
              Finset.subset_union_left, huw_sub⟩, Finset.union_sdiff_cancel_left hdisj⟩
          · intro t ht
            have h1 := (Finset.mem_filter.mp ht).2.1
            have hcard : t.card = u.card + (t \ u).card := by
              have := Finset.card_union_of_disjoint (s := u) (t := t \ u) Finset.disjoint_sdiff
              rw [Finset.union_sdiff_of_subset h1] at this; exact this
            rw [hcard]
        rw [hbij]
        simp_rw [pow_add]
        rw [← Finset.mul_sum, sum_powerset_neg_one_pow]
        by_cases heq : v = u
        · subst heq; simp
        · have hne : v \ u ≠ ∅ := by
            intro h0
            exact heq (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0) hv1.2)
          simp [heq, hne]
      rw [Finset.sum_congr rfl (fun v hv => by rw [hinner v hv])]
      have hu_mem : u ∈ T.filter (fun v => u ⊆ v) := Finset.mem_filter.mpr ⟨hu, le_rfl⟩
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte]; ring
      · intro v _ hvu; simp [hvu]
      · intro hnu; exact False.elim (hnu hu_mem)
    have hstep1 : ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ / f (t₁ ∪ t₂) =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ (t₁ ∩ t₂).powerset,
          g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) := by
      apply Finset.sum_congr rfl; intro t₁ ht₁
      apply Finset.sum_congr rfl; intro t₂ ht₂
      have h1 := hf_union t₁ t₂ (hT_sub t₁ ht₁) (hT_sub t₂ ht₂)
      have h2 := hf_eq_sum_g (t₁ ∩ t₂) (Finset.inter_subset_left.trans (hT_sub t₁ ht₁))
      calc lam t₁ * lam t₂ / f (t₁ ∪ t₂)
          = lam t₁ * lam t₂ * (1 / f (t₁ ∪ t₂)) := by ring
        _ = lam t₁ * lam t₂ * (f (t₁ ∩ t₂) / (f t₁ * f t₂)) := by rw [h1]
        _ = (∑ u ∈ (t₁ ∩ t₂).powerset, g u) * (lam t₁ / f t₁) * (lam t₂ / f t₂) := by rw [h2]; ring
        _ = ∑ u ∈ (t₁ ∩ t₂).powerset, g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) := by
            rw [Finset.sum_mul, Finset.sum_mul]
    rw [hstep1]
    have hstep2 : ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ (t₁ ∩ t₂).powerset,
          g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) =
        ∑ u ∈ T, g u * (∑ t₁ ∈ T.filter (fun t => u ⊆ t), lam t₁ / f t₁) *
          (∑ t₂ ∈ T.filter (fun t => u ⊆ t), lam t₂ / f t₂) := by
      have hl : ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ (t₁ ∩ t₂).powerset,
            g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) =
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑ u ∈ T,
            if u ⊆ t₁ ∧ u ⊆ t₂ then g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) else 0 := by
        apply Finset.sum_congr rfl; intro t₁ ht₁
        apply Finset.sum_congr rfl; intro t₂ _
        rw [← Finset.sum_filter]
        congr 1; ext u
        simp only [Finset.mem_powerset, Finset.subset_inter_iff, Finset.mem_filter]
        exact ⟨fun h => ⟨hT_down u t₁ ht₁ h.1, h⟩, fun h => h.2⟩
      have hr : ∑ u ∈ T, g u * (∑ t₁ ∈ T.filter (fun t => u ⊆ t), lam t₁ / f t₁) *
            (∑ t₂ ∈ T.filter (fun t => u ⊆ t), lam t₂ / f t₂) =
          ∑ u ∈ T, ∑ t₁ ∈ T, ∑ t₂ ∈ T,
            if u ⊆ t₁ ∧ u ⊆ t₂ then g u * (lam t₁ / f t₁) * (lam t₂ / f t₂) else 0 := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum (a := g u), Finset.sum_mul, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro t₁ _
        split_ifs with hu1
        · rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro t₂ _; simp [hu1]
        · simp [hu1]
      rw [hl, hr]
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext t₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
    rw [hstep2]
    have hstep3 : ∑ u ∈ T, g u * (∑ t₁ ∈ T.filter (fun t => u ⊆ t), lam t₁ / f t₁) *
          (∑ t₂ ∈ T.filter (fun t => u ⊆ t), lam t₂ / f t₂) =
        (1 / G ^ 2) * ∑ u ∈ T, (1 / g u) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u hu
      rw [hy_eval u hu]
      have hgu0 := (hg_pos u (hT_sub u hu)).ne'
      have hsq1 : ((-1 : ℝ) ^ u.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      field_simp [hG_pos.ne', hgu0]
      nlinarith [hsq1]
    rw [hstep3]
    change (1 / G ^ 2) * G = 1 / G
    field_simp [hG_pos.ne']

lemma selberg_tuple_bound (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (D : Fin s → ℕ) (X : ℝ) (z : ℕ),
      1 ≤ L → StrictMono D → D ⟨0, by omega⟩ = 0 → (∀ a, D a ≤ L) → 2 ≤ z → (z : ℝ) ≤ X →
        ((tuplePrimes s D X).card : ℝ) ≤
          C * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4 := by
  obtain ⟨cs, hcs_pos, hsqf⟩ := sqfree_div_sum_lb s hs
  set C1 : ℝ := (s : ℝ) ^ 2 + (s : ℝ) * Real.log ((s : ℝ) + 1) + 3
  have hC1_pos : 0 < C1 := by
    have : 0 ≤ Real.log ((s : ℝ) + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s])
    positivity
  refine ⟨Real.exp (2 * (s : ℝ)) * C1 ^ s / cs, by positivity,
    fun L D X z hL hDmono hD0 hDle hz hzX => ?_⟩
  set N := ⌊X⌋₊
  have hX_pos : 0 < X := by
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hN_leX : (N : ℝ) ≤ X := Nat.floor_le hX_pos.le
  set Pset : Finset ℕ := (Finset.Ioc s z).filter Nat.Prime
  have hPset_pr : ∀ q ∈ Pset, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hPset_gt : ∀ q ∈ Pset, s < q := fun q hq => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
  have hPset_le : ∀ q ∈ Pset, q ≤ z := fun q hq => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
  let ν : ℕ → ℕ := fun q => (badRes D q).card
  have hν_pos : ∀ q, 1 ≤ ν q := fun q => by
    have : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.card_pos.mpr (this.image _)
  have hν_le_s : ∀ q, ν q ≤ s := fun q => by
    dsimp only [ν, badRes]
    simpa using Finset.card_image_le (f := fun a : Fin s => (q - D a % q) % q) (s := Finset.univ)
  have hν_lt_q : ∀ q ∈ Pset, ν q < q := fun q hq => lt_of_le_of_lt (hν_le_s q) (hPset_gt q hq)
  set T : Finset (Finset ℕ) := Pset.powerset.filter (fun t => ∏ q ∈ t, q ≤ z)
  let f : Finset ℕ → ℝ := fun t => ∏ q ∈ t, ((q : ℝ) / (ν q : ℝ))
  let g : Finset ℕ → ℝ := fun t => ∏ q ∈ t, (((q : ℝ) - (ν q : ℝ)) / (ν q : ℝ))
  set G : ℝ := ∑ u ∈ T, (1 / g u)
  have hT_sub : ∀ t ∈ T, t ⊆ Pset := fun t ht => Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hempty_T : (∅ : Finset ℕ) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, Finset.prod_empty, true_and]
    omega
  have hg_pos : ∀ t ⊆ Pset, 0 < g t := fun t ht =>
    Finset.prod_pos fun q hq => by
      have h1 : (ν q : ℝ) < (q : ℝ) := by exact_mod_cast hν_lt_q q (ht hq)
      have h2 : (0 : ℝ) < (ν q : ℝ) := by exact_mod_cast (show 0 < ν q by have := hν_pos q; omega)
      exact div_pos (by linarith) h2
  obtain ⟨lam, hG_ge1, hlam_empty, hlam_abs, hdiag⟩ :=
    selberg_weights_exists Pset ν z (by omega) hPset_pr (fun q _ => hν_pos q) hν_lt_q
  have hG_pos : 0 < G := by linarith
  set Sbig := (tuplePrimes s D X).filter (fun n => z < n)
  have hSbig_le : (Sbig.card : ℝ) ≤ (N : ℝ) / G + (z : ℝ) ^ 4 := by
    have hsq_ge : (Sbig.card : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 := by
      calc (Sbig.card : ℝ) = ∑ _ ∈ Sbig, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Sbig, (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 := by
            apply Finset.sum_le_sum; intro n hn
            have hn1 := Finset.mem_filter.mp hn
            have hn_pr : ∀ a : Fin s, (n + D a).Prime := (Finset.mem_filter.mp hn1.1).2
            have hn_gt : z < n := hn1.2
            have honly : T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q) = {∅} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨htT, hall⟩
                by_contra hne
                obtain ⟨q, hqt⟩ := Finset.nonempty_iff_ne_empty.mpr hne
                have hqP := hT_sub t htT hqt
                have hq_pr := hPset_pr q hqP
                have hq_le := hPset_le q hqP
                obtain ⟨a, ha⟩ := (mem_badRes_iff D hq_pr.pos n).mp (hall q hqt)
                have hlt : q < n + D a := by omega
                exact hlt.ne ((hn_pr a).dvd_iff_eq hq_pr.ne_one |>.mp ha).symm
              · rintro rfl; exact ⟨hempty_T, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
            rw [honly, Finset.sum_singleton, hlam_empty, one_pow]
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
              (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            · intro _ _ _; exact sq_nonneg _
    have hexpand : ∑ n ∈ Finset.Icc 1 N,
          (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ *
          (((Finset.Icc 1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ) := by
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          (∑ t ∈ T.filter (fun t => ∀ q ∈ t, n % q ∈ badRes D q), lam t) ^ 2 =
          ∑ t₁ ∈ T, ∑ t₂ ∈ T,
            if ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q then lam t₁ * lam t₂ else 0 := by
        intro n _
        rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro t₁ _
        split_ifs with h1
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro t₂ _
          by_cases h2 : ∀ q ∈ t₂, n % q ∈ badRes D q
          · have h12 : ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q := by
              intro q hq; rcases Finset.mem_union.mp hq with hq | hq
              · exact h1 q hq
              · exact h2 q hq
            rw [if_pos h2, if_pos h12]
          · have h12 : ¬ ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q :=
              fun hall => h2 fun q hq => hall q (Finset.mem_union_right t₁ hq)
            rw [if_neg h2, if_neg h12]
        · symm; apply Finset.sum_eq_zero; intro t₂ _
          have h12 : ¬ ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q :=
            fun hall => h1 fun q hq => hall q (Finset.mem_union_left t₂ hq)
          rw [if_neg h12]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t₂ _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hT_card : T.card ≤ z := by
      have hmaps : Set.MapsTo (fun t : Finset ℕ => ∏ q ∈ t, q) (T : Set (Finset ℕ))
          (Finset.Icc 1 z : Set ℕ) := by
        intro t ht
        have ht' := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
        have hpos : 1 ≤ ∏ q ∈ t, q := Nat.succ_le_of_lt
          (Finset.prod_pos fun q hq => (hPset_pr q (hT_sub t (Finset.mem_coe.mp ht) hq)).pos)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, ht'.2⟩)
      have hinj : Set.InjOn (fun t : Finset ℕ => ∏ q ∈ t, q) (T : Set (Finset ℕ)) :=
        fun a ha b hb hab => prod_primeFactors_inj
          (fun q hq => hPset_pr q (hT_sub a (Finset.mem_coe.mp ha) hq))
          (fun q hq => hPset_pr q (hT_sub b (Finset.mem_coe.mp hb) hq)) hab
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    have hmain_err : ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ *
          (((Finset.Icc 1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ) ≤
        (N : ℝ) / G + (z : ℝ) ^ 4 := by
      have hterm : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
          lam t₁ * lam t₂ *
            (((Finset.Icc 1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ) ≤
          (N : ℝ) * (lam t₁ * lam t₂ / f (t₁ ∪ t₂)) + (z : ℝ) ^ 2 := by
        intro t₁ ht₁ t₂ ht₂
        have ht12_sub : t₁ ∪ t₂ ⊆ Pset := Finset.union_subset (hT_sub t₁ ht₁) (hT_sub t₂ ht₂)
        have happrox := card_hitSet_approx D N (t₁ ∪ t₂) (fun q hq => hPset_pr q (ht12_sub hq))
        have hf12 : (N : ℝ) * ((∏ q ∈ t₁ ∪ t₂, ν q : ℕ) : ℝ) / ((∏ q ∈ t₁ ∪ t₂, q : ℕ) : ℝ) =
            (N : ℝ) / f (t₁ ∪ t₂) := by
          dsimp only [f]
          rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
          have h1 : ∏ q ∈ t₁ ∪ t₂, (q : ℝ) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun q hq => by exact_mod_cast (hPset_pr q (ht12_sub hq)).ne_zero
          have h2 : ∏ q ∈ t₁ ∪ t₂, (ν q : ℝ) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast (show ν q ≠ 0 by have := hν_pos q; omega)
          field_simp [h1, h2]
        rw [hf12] at happrox
        set Hc : ℝ := (((Finset.Icc 1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ)
        have hdiff : |lam t₁ * lam t₂ * (Hc - (N : ℝ) / f (t₁ ∪ t₂))| ≤ (z : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul]
          have hν_le : ((∏ q ∈ t₁ ∪ t₂, ν q : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
            have h1 : ∏ q ∈ t₁ ∪ t₂, ν q ≤ ∏ q ∈ t₁ ∪ t₂, q :=
              Finset.prod_le_prod' fun q hq => (hν_lt_q q (ht12_sub hq)).le
            have h2 : ∏ q ∈ t₁ ∪ t₂, q ≤ (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) := by
              have hmul : (∏ q ∈ t₁ ∪ t₂, q) * (∏ q ∈ t₁ ∩ t₂, q) = (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) :=
                Finset.prod_union_inter
              have hpos : 0 < ∏ q ∈ t₁ ∩ t₂, q :=
                Finset.prod_pos fun q hq => (hPset_pr q (hT_sub t₁ ht₁ (Finset.mem_inter.mp hq).1)).pos
              calc ∏ q ∈ t₁ ∪ t₂, q ≤ (∏ q ∈ t₁ ∪ t₂, q) * (∏ q ∈ t₁ ∩ t₂, q) :=
                    Nat.le_mul_of_pos_right _ hpos
                _ = (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) := hmul
            have h3 : (∏ q ∈ t₁, q) * (∏ q ∈ t₂, q) ≤ z * z :=
              Nat.mul_le_mul (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
            have h4 : ∏ q ∈ t₁ ∪ t₂, ν q ≤ z ^ 2 := by rw [sq]; exact h1.trans (h2.trans h3)
            exact_mod_cast h4
          calc |lam t₁| * |lam t₂| * |Hc - (N : ℝ) / f (t₁ ∪ t₂)|
              ≤ (1 * 1) * ((∏ q ∈ t₁ ∪ t₂, ν q : ℕ) : ℝ) := by
                apply mul_le_mul (mul_le_mul (hlam_abs t₁ ht₁) (hlam_abs t₂ ht₂) (abs_nonneg _) zero_le_one)
                  happrox (abs_nonneg _) (by norm_num)
            _ ≤ (z : ℝ) ^ 2 := by linarith
        have hdiff2 := (abs_le.mp hdiff).2
        linarith [show lam t₁ * lam t₂ * (Hc - (N : ℝ) / f (t₁ ∪ t₂)) =
          lam t₁ * lam t₂ * Hc - (N : ℝ) * (lam t₁ * lam t₂ / f (t₁ ∪ t₂)) by ring]
      calc ∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ *
              (((Finset.Icc 1 N).filter (fun n => ∀ q ∈ t₁ ∪ t₂, n % q ∈ badRes D q)).card : ℝ)
          ≤ ∑ t₁ ∈ T, ∑ t₂ ∈ T, ((N : ℝ) * (lam t₁ * lam t₂ / f (t₁ ∪ t₂)) + (z : ℝ) ^ 2) :=
            Finset.sum_le_sum fun t₁ ht₁ => Finset.sum_le_sum fun t₂ ht₂ => hterm t₁ ht₁ t₂ ht₂
        _ = (N : ℝ) * (∑ t₁ ∈ T, ∑ t₂ ∈ T, lam t₁ * lam t₂ / f (t₁ ∪ t₂)) +
              (T.card : ℝ) * (T.card : ℝ) * (z : ℝ) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
        _ = (N : ℝ) / G + (T.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by rw [hdiag]; ring
        _ ≤ (N : ℝ) / G + (z : ℝ) ^ 4 := by
            have hTc : (T.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hT_card
            have hsq : (T.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTc 2
            nlinarith
    exact hsq_ge.trans (hexpand ▸ hmain_err)
  have hsmall_le : (((tuplePrimes s D X).filter (fun n => ¬ z < n)).card : ℝ) ≤ (z : ℝ) := by
    have hsub : (tuplePrimes s D X).filter (fun n => ¬ z < n) ⊆ Finset.Icc 1 z := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hn_ge1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1.1).1).1
      exact Finset.mem_Icc.mpr ⟨hn_ge1, Nat.le_of_not_lt hn1.2⟩
    have hcard : ((tuplePrimes s D X).filter (fun n => ¬ z < n)).card ≤ z := by
      simpa using Finset.card_le_card hsub
    exact_mod_cast hcard
  have hcard_split : ((tuplePrimes s D X).card : ℝ) ≤ (N : ℝ) / G + 2 * (z : ℝ) ^ 4 := by
    have hadd : (tuplePrimes s D X).card =
        Sbig.card + ((tuplePrimes s D X).filter (fun n => ¬ z < n)).card :=
      (Finset.card_filter_add_card_filter_not (s := tuplePrimes s D X) (p := fun n => z < n)).symm
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith [sq_nonneg ((z : ℝ) - 1)]
    have hadd_r : ((tuplePrimes s D X).card : ℝ) =
        (Sbig.card : ℝ) + (((tuplePrimes s D X).filter (fun n => ¬ z < n)).card : ℝ) := by
      exact_mod_cast hadd
    linarith
  set pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.1 < x.2)
  set Δ : ℕ := ∏ x ∈ pairs, (D x.2 - D x.1)
  have hΔ_pos : 1 ≤ Δ := Nat.succ_le_of_lt (Finset.prod_pos fun x hx =>
    Nat.sub_pos_of_lt (hDmono (Finset.mem_filter.mp hx).2))
  set Psmall_s := (Finset.Icc 1 s).filter Nat.Prime
  set Ps_prod : ℕ := ∏ p ∈ Psmall_s, p
  have hPs_pos : 1 ≤ Ps_prod := Nat.succ_le_of_lt
    (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  set A : ℕ := Ps_prod * Δ
  have hA_pos : 1 ≤ A := Nat.mul_pos hPs_pos hΔ_pos
  have hν_eq_s : ∀ q ∈ Pset, q ∉ A.primeFactors → ν q = s := by
    intro q hq hqA
    have hq_pr := hPset_pr q hq
    have hq_ndvd_Δ : ¬ q ∣ Δ := fun hdvd => hqA (Nat.mem_primeFactors.mpr
      ⟨hq_pr, dvd_mul_of_dvd_right hdvd Ps_prod, by omega⟩)
    dsimp only [ν, badRes]
    have hinj : Function.Injective (fun a : Fin s => (q - D a % q) % q) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have hmod_eq : D a % q = D b % q := by
        have ha : D a % q < q := Nat.mod_lt _ hq_pr.pos
        have hb : D b % q < q := Nat.mod_lt _ hq_pr.pos
        by_cases ha0 : D a % q = 0 <;> by_cases hb0 : D b % q = 0
        · rw [ha0, hb0]
        · have hb0' : 0 < D b % q := Nat.pos_of_ne_zero hb0
          have hsub_b : (q - D b % q) % q = q - D b % q := Nat.mod_eq_of_lt (by omega)
          rw [ha0, Nat.sub_zero, Nat.mod_self, hsub_b] at hab; omega
        · have ha0' : 0 < D a % q := Nat.pos_of_ne_zero ha0
          have hsub_a : (q - D a % q) % q = q - D a % q := Nat.mod_eq_of_lt (by omega)
          rw [hb0, Nat.sub_zero, Nat.mod_self, hsub_a] at hab; omega
        · have ha0' : 0 < D a % q := Nat.pos_of_ne_zero ha0
          have hb0' : 0 < D b % q := Nat.pos_of_ne_zero hb0
          have hsub_a : (q - D a % q) % q = q - D a % q := Nat.mod_eq_of_lt (by omega)
          have hsub_b : (q - D b % q) % q = q - D b % q := Nat.mod_eq_of_lt (by omega)
          rw [hsub_a, hsub_b] at hab; omega
      have hdvd_diff : ∀ i j : Fin s, i < j → D i % q = D j % q → q ∣ Δ := fun i j hij hmeq => by
        have h1 : q ∣ D j - D i := by
          have hle : D i ≤ D j := (hDmono hij).le
          exact (Nat.modEq_iff_dvd' hle).mp hmeq
        have hmem : (i, j) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
        exact h1.trans (Finset.dvd_prod_of_mem (fun x : Fin s × Fin s => D x.2 - D x.1) hmem)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hq_ndvd_Δ (hdvd_diff a b hlt hmod_eq)
      · exact hq_ndvd_Δ (hdvd_diff b a hgt hmod_eq.symm)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hG_sing : ∑ n ∈ (Finset.Icc 1 z).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) ≤
      G * ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) := by
    have hprod_exp : ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) =
        ∑ v ∈ A.primeFactors.powerset, ((s : ℝ) ^ v.card) / ((∏ p ∈ v, p : ℕ) : ℝ) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    rw [hprod_exp, Finset.sum_mul_sum, ← Finset.sum_product']
    let split : ℕ → Finset ℕ × Finset ℕ := fun n =>
      (n.primeFactors \ A.primeFactors, n.primeFactors ∩ A.primeFactors)
    have hmaps : Set.MapsTo split (↑((Finset.Icc 1 z).filter Squarefree) : Set ℕ)
        (↑(T ×ˢ A.primeFactors.powerset) : Set (Finset ℕ × Finset ℕ)) := by
      intro n hn
      have hn1 := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hn_b := Finset.mem_Icc.mp hn1.1
      have hprod_n : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hn1.2
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun q hq => ?_, ?_⟩, Finset.inter_subset_right⟩
      · have hq1 := Finset.mem_sdiff.mp hq
        have hq_pr := Nat.prime_of_mem_primeFactors hq1.1
        have hq_le : q ≤ z := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq1.1)).trans hn_b.2
        have hq_gt : s < q := by
          by_contra hle; push Not at hle
          have hqPs : q ∈ Psmall_s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.pos, hle⟩, hq_pr⟩
          have hdvdA : q ∣ A := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hqPs) Δ
          exact hq1.2 (Nat.mem_primeFactors.mpr ⟨hq_pr, hdvdA, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, hq_pr⟩
      · have hsub : n.primeFactors \ A.primeFactors ⊆ n.primeFactors := Finset.sdiff_subset
        have hle : ∏ q ∈ n.primeFactors \ A.primeFactors, q ≤ ∏ q ∈ n.primeFactors, q := by
          rw [← Finset.prod_sdiff hsub]
          exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun q hq =>
            (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)).pos)
        rw [hprod_n] at hle; exact hle.trans hn_b.2
    have hinj : Set.InjOn split (↑((Finset.Icc 1 z).filter Squarefree) : Set ℕ) := by
      intro a ha b hb hab
      have ha_sq := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb_sq := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have h1 : a.primeFactors = b.primeFactors := by
        rw [← Finset.sdiff_union_inter a.primeFactors A.primeFactors,
          ← Finset.sdiff_union_inter b.primeFactors A.primeFactors]
        have hf := congrArg Prod.fst hab
        have hs' := congrArg Prod.snd hab
        dsimp [split] at hf hs'
        rw [hf, hs']
      rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, h1]
    calc ∑ n ∈ (Finset.Icc 1 z).filter Squarefree, ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ)
        ≤ ∑ n ∈ (Finset.Icc 1 z).filter Squarefree,
            (1 / g (split n).1) * (((s : ℝ) ^ (split n).2.card) / ((∏ p ∈ (split n).2, p : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum; intro n hn
          have hn1 := Finset.mem_filter.mp hn
          have hu_T : (split n).1 ∈ T :=
            (Finset.mem_product.mp (Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hn)))).1
          have hdisj : Disjoint (split n).1 (split n).2 := Finset.disjoint_sdiff_inter _ _
          have hunion : (split n).1 ∪ (split n).2 = n.primeFactors := Finset.sdiff_union_inter _ _
          have hcard : (split n).1.card + (split n).2.card = n.primeFactors.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hprod : (∏ q ∈ (split n).1, q) * (∏ p ∈ (split n).2, p) = n := by
            rw [← Finset.prod_union hdisj, hunion, Nat.prod_primeFactors_of_squarefree hn1.2]
          have hu_bound : ((s : ℝ) ^ (split n).1.card) / ((∏ q ∈ (split n).1, q : ℕ) : ℝ) ≤ 1 / g (split n).1 := by
            dsimp only [g]
            rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_div_distrib, ← Finset.prod_const_one,
              ← Finset.prod_div_distrib]
            apply Finset.prod_le_prod (fun _ _ => by positivity)
            intro q hq
            have hqP := hT_sub _ hu_T hq
            have hq_notA : q ∉ A.primeFactors := (Finset.mem_sdiff.mp hq).2
            have hνq := hν_eq_s q hqP hq_notA
            rw [hνq, one_div_div]
            have hq_gt : (s : ℝ) < (q : ℝ) := by exact_mod_cast hPset_gt q hqP
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by linarith) (by linarith)
          have hfrac_eq : ((s : ℝ) ^ n.primeFactors.card) / (n : ℝ) =
              (((s : ℝ) ^ (split n).1.card) / ((∏ q ∈ (split n).1, q : ℕ) : ℝ)) *
              (((s : ℝ) ^ (split n).2.card) / ((∏ p ∈ (split n).2, p : ℕ) : ℝ)) := by
            rw [← mul_div_mul_comm, ← pow_add, hcard, ← Nat.cast_mul, hprod]
          rw [hfrac_eq]
          exact mul_le_mul_of_nonneg_right hu_bound (by positivity)
      _ = ∑ x ∈ ((Finset.Icc 1 z).filter Squarefree).image split,
            (1 / g x.1) * (((s : ℝ) ^ x.2.card) / ((∏ p ∈ x.2, p : ℕ) : ℝ)) :=
          (Finset.sum_image (f := fun x : Finset ℕ × Finset ℕ =>
            (1 / g x.1) * (((s : ℝ) ^ x.2.card) / ((∏ p ∈ x.2, p : ℕ) : ℝ)))
            (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ x ∈ T ×ˢ A.primeFactors.powerset,
            (1 / g x.1) * (((s : ℝ) ^ x.2.card) / ((∏ p ∈ x.2, p : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hn))
          · intro x hx _
            have hx1 := (Finset.mem_product.mp hx).1
            exact mul_nonneg (div_pos one_pos (hg_pos x.1 (hT_sub x.1 hx1))).le (by positivity)
  have hlogA_le : Real.log (A : ℝ) + 3 ≤ C1 * (Real.log (L : ℝ) + 1) := by
    have hΔ_le : Δ ≤ L ^ (s ^ 2) := by
      have hp_card : pairs.card ≤ s ^ 2 := by
        calc pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin s × Fin s)).card := Finset.card_filter_le _ _
          _ = s ^ 2 := by simp [sq]
      calc Δ ≤ ∏ _ ∈ pairs, L := Finset.prod_le_prod' fun x _ => (Nat.sub_le _ _).trans (hDle x.2)
        _ = L ^ pairs.card := Finset.prod_const L
        _ ≤ L ^ (s ^ 2) := Nat.pow_le_pow_right hL hp_card
    have hPs_le : Ps_prod ≤ (s + 1) ^ s := by
      have hcard : Psmall_s.card ≤ s := by
        calc Psmall_s.card ≤ (Finset.Icc 1 s).card := Finset.card_filter_le _ _
          _ = s := by simp
      calc Ps_prod ≤ ∏ _ ∈ Psmall_s, (s + 1) :=
            Finset.prod_le_prod' fun p hp => Nat.le_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        _ = (s + 1) ^ Psmall_s.card := Finset.prod_const _
        _ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (by omega) hcard
    have hA_le : (A : ℝ) ≤ (((s + 1 : ℕ) : ℝ) ^ s) * ((L : ℝ) ^ (s ^ 2)) := by
      have : A ≤ (s + 1) ^ s * L ^ (s ^ 2) := Nat.mul_le_mul hPs_le hΔ_le
      exact_mod_cast this
    have hlogA := Real.log_le_log (by exact_mod_cast hA_pos) hA_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlogA
    have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    have hlogs_nn : 0 ≤ Real.log ((s : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s])
    dsimp only [C1]
    push_cast at hlogA
    have hnn1 : 0 ≤ (s : ℝ) * Real.log ((s : ℝ) + 1) * Real.log (L : ℝ) := by positivity
    have hnn2 : 0 ≤ (s : ℝ) ^ 2 := by positivity
    linarith
  have hinvG : 1 / G ≤ (Real.exp (2 * (s : ℝ)) * C1 ^ s / cs) *
      ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s := by
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlb := hsqf z (by omega)
    have hsing := sing_series_bound s A hA_pos
    have h1 : cs * (Real.log (z : ℝ)) ^ s ≤ G * (Real.exp (2 * (s : ℝ)) * (Real.log (A : ℝ) + 3) ^ s) := by
      calc cs * (Real.log (z : ℝ)) ^ s
          ≤ G * ∏ p ∈ A.primeFactors, (1 + (s : ℝ) / (p : ℝ)) := hlb.trans hG_sing
        _ ≤ G * (Real.exp (2 * (s : ℝ)) * (Real.log (A : ℝ) + 3) ^ s) :=
            mul_le_mul_of_nonneg_left hsing hG_pos.le
    have h2 : (Real.log (A : ℝ) + 3) ^ s ≤ C1 ^ s * (Real.log (L : ℝ) + 1) ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hA_pos : (1 : ℝ) ≤ A)]) hlogA_le s
    have h3 : cs * (Real.log (z : ℝ)) ^ s ≤
        G * (Real.exp (2 * (s : ℝ)) * C1 ^ s * (Real.log (L : ℝ) + 1) ^ s) := by
      calc cs * (Real.log (z : ℝ)) ^ s
          ≤ G * (Real.exp (2 * (s : ℝ)) * (Real.log (A : ℝ) + 3) ^ s) := h1
        _ ≤ G * (Real.exp (2 * (s : ℝ)) * (C1 ^ s * (Real.log (L : ℝ) + 1) ^ s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hG_pos.le
        _ = G * (Real.exp (2 * (s : ℝ)) * C1 ^ s * (Real.log (L : ℝ) + 1) ^ s) := by ring
    rw [div_pow, div_le_iff₀ hG_pos]
    have h4 := div_le_div_of_nonneg_right h3 (show (0 : ℝ) ≤ cs * (Real.log (z : ℝ)) ^ s by positivity)
    rw [div_self (by positivity)] at h4
    calc (1 : ℝ) ≤ G * (Real.exp (2 * (s : ℝ)) * C1 ^ s * (Real.log (L : ℝ) + 1) ^ s) /
            (cs * (Real.log (z : ℝ)) ^ s) := h4
      _ = Real.exp (2 * (s : ℝ)) * C1 ^ s / cs *
            ((Real.log (L : ℝ) + 1) ^ s / (Real.log (z : ℝ)) ^ s) * G := by ring
  have hNG : (N : ℝ) / G ≤ (Real.exp (2 * (s : ℝ)) * C1 ^ s / cs) * X *
      ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s := by
    calc (N : ℝ) / G = (N : ℝ) * (1 / G) := by ring
      _ ≤ X * (1 / G) := mul_le_mul_of_nonneg_right hN_leX (by positivity)
      _ ≤ X * ((Real.exp (2 * (s : ℝ)) * C1 ^ s / cs) *
            ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s) :=
          mul_le_mul_of_nonneg_left hinvG hX_pos.le
      _ = _ := by ring
  linarith

/- Section 5: No small linear relations among consecutive primes and final theorem -/

lemma bad_rel_card_small_zero (k M : ℕ) (hk : 1 ≤ k) (h : Fin k → ℤ)
    (hh_ne : h ≠ 0) (hsum0 : ∑ j : Fin k, h j = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / Real.log X := by
  set p := Nat.nth Nat.Prime
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set Supp : Finset (Fin k) := Finset.univ.filter (fun j => h j ≠ 0)
  set s := Supp.card
  have hs_ge2 : 2 ≤ s := by
    have hne : Supp.Nonempty := by
      by_contra hempty
      apply hh_ne; funext j
      by_contra hj
      exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hs1 : 1 ≤ s := Finset.card_pos.mpr hne
    by_contra hlt2
    have hs_eq1 : s = 1 := by omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hs_eq1
    have hj₀_ne : h j₀ ≠ 0 := by
      have : j₀ ∈ Supp := by rw [hj₀]; exact Finset.mem_singleton_self j₀
      exact (Finset.mem_filter.mp this).2
    have hsum_eq : ∑ j : Fin k, h j = h j₀ := by
      calc ∑ j : Fin k, h j = ∑ j ∈ Supp, h j := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hnot; by_contra hj; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        _ = h j₀ := by rw [hj₀, Finset.sum_singleton]
    exact hj₀_ne (hsum_eq ▸ hsum0)
  have : NeZero s := ⟨by omega⟩
  let e : Fin s ≃o Supp := Supp.orderIsoOfFin rfl
  let idx : Fin s → Fin k := fun a => (e a).1
  have hidx_mono : StrictMono idx := fun a b hab => e.strictMono hab
  have hidx_ne : ∀ a : Fin s, h (idx a) ≠ 0 := fun a => (Finset.mem_filter.mp (e a).2).2
  have hsum_idx : ∀ F : Fin k → ℤ, (∀ j : Fin k, h j = 0 → F j = 0) →
      ∑ j : Fin k, F j = ∑ a : Fin s, F (idx a) := fun F hF => by
    have h1 : ∑ j : Fin k, F j = ∑ j ∈ Supp, F j := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hnot; apply hF j; by_contra hj
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [h1]
    symm
    refine Finset.sum_bij (fun a _ => idx a) (fun a _ => (e a).2)
      (fun a _ b _ hab => hidx_mono.injective hab) ?_ (fun _ _ => rfl)
    intro j hj; exact ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp [idx]⟩
  have hsum_h_idx : ∑ a : Fin s, h (idx a) = 0 := by
    rw [← hsum_idx h (fun _ hj => hj)]; exact hsum0
  let a0 : Fin s := ⟨0, by omega⟩
  let alast : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨Cs, hCs_pos, hselb⟩ := selberg_tuple_bound s (by omega)
  set K1 : ℝ := ((2 * M + 1 : ℕ) : ℝ) * (65 * (k : ℝ)) ^ (s - 2) * Cs * (10 : ℝ) ^ s * (2 : ℝ) ^ s
  set K2 : ℝ := ((2 * M + 1 : ℕ) : ℝ) * (65 * (k : ℝ)) ^ (s - 2) * 2 * (5 : ℝ) ^ (s - 1)
  have ht1 : ∀ᶠ X : ℝ in atTop, K1 * ((Real.log (Real.log X)) ^ s / Real.log X) ≤ ε / 2 := by
    have hbase : Tendsto (fun u : ℝ => (Real.log u) ^ s / u) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 s one_ne_zero
    have hcomp := (hbase.comp Real.tendsto_log_atTop).const_mul K1
    rw [mul_zero] at hcomp
    exact ((tendsto_order.mp hcomp).2 (ε / 2) (by positivity)).mono fun X hX => hX.le
  have ht2 : ∀ᶠ X : ℝ in atTop, K2 * ((Real.log (X ^ (1 / 5 : ℝ))) ^ (s - 1) / X ^ (1 / 5 : ℝ)) ≤ ε / 2 := by
    have hbase : Tendsto (fun u : ℝ => (Real.log u) ^ (s - 1) / u) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (s - 1) one_ne_zero
    have hcomp := (hbase.comp (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num))).const_mul K2
    rw [mul_zero] at hcomp
    exact ((tendsto_order.mp hcomp).2 (ε / 2) (by positivity)).mono fun X hX => hX.le
  have hlog_big : ∀ᶠ X : ℝ in atTop, Real.exp (Real.log (64 * (k : ℝ)) + 1) + 10 ≤ Real.log X :=
    (tendsto_atTop.mp Real.tendsto_log_atTop) _
  have hrpow_big : ∀ᶠ X : ℝ in atTop, (4 : ℝ) ≤ X ^ (1 / 5 : ℝ) :=
    (tendsto_atTop.mp (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num))) 4
  filter_upwards [ht1, ht2, hlog_big, hrpow_big, eventually_ge_atTop (1000 : ℝ)] with X h1 h2 hlogB hrpowB hX1000
  set L := ⌊64 * (k : ℝ) * Real.log X⌋₊
  set z := ⌊X ^ (1 / 5 : ℝ)⌋₊
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hL_ge1 : 1 ≤ L := by
    apply Nat.le_floor
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog10 : (10 : ℝ) ≤ Real.log X := by linarith [Real.exp_pos (Real.log (64 * (k : ℝ)) + 1)]
    push_cast; nlinarith
  have hz_ge2 : 2 ≤ z := by
    apply Nat.le_floor; linarith
  have hz_leX : (z : ℝ) ≤ X := by
    have h1' : (z : ℝ) ≤ X ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    have h2' : X ^ (1 / 5 : ℝ) ≤ X := by
      calc X ^ (1 / 5 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = X := Real.rpow_one X
    exact h1'.trans h2'
  set Bad := (goodPrimes k X).filter (fun m => |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))
  let Dm : ℕ → Fin s → ℕ := fun m a => p (m + 1 + (idx a).1) - p (m + 1 + (idx a0).1)
  let ValidD : Finset (Fin s → ℕ) :=
    (Fintype.piFinset (fun _ : Fin s => Finset.range (L + 1))).filter (fun D =>
      StrictMono D ∧ D a0 = 0 ∧ |∑ a : Fin s, h (idx a) * (D a : ℤ)| ≤ (M : ℤ))
  have hDm_mem : ∀ m ∈ Bad, Dm m ∈ ValidD := by
    intro m hm
    have hm_good := (Finset.mem_filter.mp hm).1
    have hm_rel := (Finset.mem_filter.mp hm).2
    have hgood_p := (Finset.mem_filter.mp hm_good).2
    have hgap : p (m + k) - p (m + 1) ≤ L := hgood_p.2.1
    have hDm_le : ∀ a : Fin s, Dm m a ≤ L := fun a => by
      have h1' : p (m + 1) ≤ p (m + 1 + (idx a0).1) := hmono.monotone (by omega)
      have h2' : p (m + 1 + (idx a).1) ≤ p (m + k) := hmono.monotone (by have := (idx a).2; omega)
      dsimp only [Dm]; omega
    have hDm_mono : StrictMono (Dm m) := fun a b hab => by
      dsimp only [Dm]
      have h1' : p (m + 1 + (idx a0).1) ≤ p (m + 1 + (idx a).1) :=
        hmono.monotone (Nat.add_le_add_left (hidx_mono.monotone (Fin.zero_le a)) _)
      have h2' : p (m + 1 + (idx a).1) < p (m + 1 + (idx b).1) :=
        hmono (Nat.add_lt_add_left (hidx_mono hab) _)
      omega
    have hDm_sum : ∑ a : Fin s, h (idx a) * (Dm m a : ℤ) =
        ∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) := by
      have hcast : ∀ a : Fin s, (Dm m a : ℤ) =
          (p (m + 1 + (idx a).1) : ℤ) - (p (m + 1 + (idx a0).1) : ℤ) := fun a => by
        dsimp only [Dm]
        have hle : p (m + 1 + (idx a0).1) ≤ p (m + 1 + (idx a).1) :=
          hmono.monotone (Nat.add_le_add_left (hidx_mono.monotone (Fin.zero_le a)) _)
        exact Int.ofNat_sub hle
      simp_rw [hcast, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_h_idx, zero_mul, sub_zero]
      exact (hsum_idx (fun j => h j * (p (m + 1 + j.1) : ℤ)) (fun j hj => by simp [hj])).symm
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => Finset.mem_range.mpr (Nat.lt_succ_of_le (hDm_le a)),
      hDm_mono, by simp [Dm], by rwa [hDm_sum]⟩
  have hValid_card : ValidD.card ≤ (2 * M + 1) * (L + 1) ^ (s - 2) := by
    let enc : (Fin s → ℕ) → ℤ × (Fin (s - 2) → ℕ) := fun D =>
      (∑ a : Fin s, h (idx a) * (D a : ℤ), fun b => D ⟨b.1 + 1, by omega⟩)
    set Tgt := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ
      Fintype.piFinset (fun _ : Fin (s - 2) => Finset.range (L + 1))
    have hmaps : Set.MapsTo enc (ValidD : Set (Fin s → ℕ)) (Tgt : Set (ℤ × (Fin (s - 2) → ℕ))) := by
      intro D hD
      have hD' := Finset.mem_filter.mp (Finset.mem_coe.mp hD)
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
      exact ⟨abs_le.mp hD'.2.2.2, fun b => Fintype.mem_piFinset.mp hD'.1 ⟨b.1 + 1, by omega⟩⟩
    have hinj : Set.InjOn enc (ValidD : Set (Fin s → ℕ)) := by
      intro D₁ hD₁ D₂ hD₂ heq
      have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hD₁)).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hD₂)).2
      have hsum_eq : ∑ a : Fin s, h (idx a) * (D₁ a : ℤ) = ∑ a : Fin s, h (idx a) * (D₂ a : ℤ) :=
        congrArg Prod.fst heq
      have hmid_eq : ∀ b : Fin (s - 2), D₁ ⟨b.1 + 1, by omega⟩ = D₂ ⟨b.1 + 1, by omega⟩ := fun b =>
        congrFun (congrArg Prod.snd heq) b
      have hother : ∀ a : Fin s, a ≠ alast → D₁ a = D₂ a := fun a ha => by
        by_cases ha0 : a.1 = 0
        · have : a = a0 := Fin.ext ha0; rw [this, h1'.2.1, h2'.2.1]
        · have ha_lt : a.1 < s - 1 := by
            have : a.1 ≠ s - 1 := fun h => ha (Fin.ext h)
            omega
          let b : Fin (s - 2) := ⟨a.1 - 1, by omega⟩
          have ha_eq : a = ⟨b.1 + 1, by omega⟩ := Fin.ext (by dsimp [b]; omega)
          rw [ha_eq]; exact hmid_eq b
      have hdiff_sum : ∑ a : Fin s, h (idx a) * ((D₁ a : ℤ) - (D₂ a : ℤ)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
      rw [Finset.sum_eq_single alast] at hdiff_sum
      · have hlast_z : (D₁ alast : ℤ) = (D₂ alast : ℤ) := by
          rcases mul_eq_zero.mp hdiff_sum with h0 | h0
          · exact False.elim (hidx_ne alast h0)
          · linarith
        have hlast : D₁ alast = D₂ alast := Int.ofNat.inj hlast_z
        funext a
        by_cases ha : a = alast
        · rw [ha, hlast]
        · exact hother a ha
      · intro a _ ha; rw [hother a ha, sub_self, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hle := Finset.card_le_card_of_injOn enc hmaps hinj
    have hTgt_card : Tgt.card = (2 * M + 1) * (L + 1) ^ (s - 2) := by
      dsimp only [Tgt]
      rw [Finset.card_product, Int.card_Icc, Fintype.card_piFinset, Finset.prod_const, Finset.card_range]
      simp only [Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    rwa [hTgt_card] at hle
  have hfib : Bad.card = ∑ D ∈ ValidD, (Bad.filter (fun m => Dm m = D)).card :=
    Finset.card_eq_sum_card_fiberwise hDm_mem
  have hperD : ∀ D ∈ ValidD, ((Bad.filter (fun m => Dm m = D)).card : ℝ) ≤
      Cs * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4 := by
    intro D hD
    have hD' := Finset.mem_filter.mp hD
    have hDle : ∀ a : Fin s, D a ≤ L := fun a =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hD'.1 a))
    have hmaps : Set.MapsTo (fun m => p (m + 1 + (idx a0).1))
        (↑(Bad.filter (fun m => Dm m = D)) : Set ℕ) (tuplePrimes s D X : Set ℕ) := by
      intro m hm
      have hm1 := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      have hm_good := (Finset.mem_filter.mp hm1.1).1
      have hgood_p := (Finset.mem_filter.mp hm_good).2
      rw [Finset.mem_coe, tuplePrimes, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨(Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos,
        (hmono.monotone (by have := (idx a0).2; omega)).trans hgood_p.1⟩, fun a => ?_⟩
      have hDm_a : p (m + 1 + (idx a).1) - p (m + 1 + (idx a0).1) = D a := congrFun hm1.2 a
      have hle : p (m + 1 + (idx a0).1) ≤ p (m + 1 + (idx a).1) :=
        hmono.monotone (Nat.add_le_add_left (hidx_mono.monotone (Fin.zero_le a)) _)
      rw [← hDm_a, Nat.add_sub_cancel' hle]
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hinj : Set.InjOn (fun m => p (m + 1 + (idx a0).1))
        (↑(Bad.filter (fun m => Dm m = D)) : Set ℕ) := by
      intro a _ b _ hab; have := hmono.injective hab; omega
    have hcard_le : ((Bad.filter (fun m => Dm m = D)).card : ℝ) ≤ ((tuplePrimes s D X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn _ hmaps hinj
    exact hcard_le.trans (hselb L D X z hL_ge1 hD'.2.1 hD'.2.2.1 hDle hz_ge2 hz_leX)
  have hBad_le : (Bad.card : ℝ) ≤
      ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
        (Cs * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) := by
    have hsum : (Bad.card : ℝ) ≤ (ValidD.card : ℝ) *
        (Cs * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) := by
      rw [hfib, Nat.cast_sum]
      calc ∑ D ∈ ValidD, ((Bad.filter (fun m => Dm m = D)).card : ℝ)
          ≤ ∑ _ ∈ ValidD, (Cs * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) :=
            Finset.sum_le_sum hperD
        _ = (ValidD.card : ℝ) * (Cs * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s + 2 * (z : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hVc : (ValidD.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) := by
      exact_mod_cast hValid_card
    exact hsum.trans (mul_le_mul_of_nonneg_right hVc (by positivity))
  have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ 65 * (k : ℝ) * Real.log X := by
    have h1' : (L : ℝ) ≤ 64 * (k : ℝ) * Real.log X := Nat.floor_le (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog10 : (10 : ℝ) ≤ Real.log X := by linarith [Real.exp_pos (Real.log (64 * (k : ℝ)) + 1)]
    push_cast; nlinarith
  have hlogL_le : Real.log (L : ℝ) + 1 ≤ 2 * Real.log (Real.log X) := by
    have hL_le : (L : ℝ) ≤ 64 * (k : ℝ) * Real.log X := Nat.floor_le (by positivity)
    have h1' : Real.log (L : ℝ) ≤ Real.log (64 * (k : ℝ) * Real.log X) :=
      Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) hL_le
    rw [Real.log_mul (by positivity) hlogX_pos.ne'] at h1'
    have h2' : Real.log (64 * (k : ℝ)) + 1 ≤ Real.log (Real.log X) := by
      have hexp : Real.exp (Real.log (64 * (k : ℝ)) + 1) < Real.log X := by linarith
      exact ((Real.lt_log_iff_exp_lt hlogX_pos).mpr hexp).le
    linarith
  have hlogz_ge : (1 / 10 : ℝ) * Real.log X ≤ Real.log (z : ℝ) := by
    have hz_ge_half : X ^ (1 / 5 : ℝ) / 2 ≤ (z : ℝ) := by
      have hlt : X ^ (1 / 5 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hlog_half : Real.log (X ^ (1 / 5 : ℝ) / 2) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by positivity) hz_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith)] at hlog_half
    have hlog2_lt : Real.log 2 < 1 := by
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hlog10 : (10 : ℝ) ≤ Real.log X := by linarith [Real.exp_pos (Real.log (64 * (k : ℝ)) + 1)]
    linarith
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hterm1 : ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
      (Cs * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s) ≤ (ε / 2) * X / Real.log X := by
    have hratio : (Real.log (L : ℝ) + 1) / Real.log (z : ℝ) ≤
        20 * Real.log (Real.log X) / Real.log X := by
      have h1' : (Real.log (L : ℝ) + 1) / Real.log (z : ℝ) ≤
          (2 * Real.log (Real.log X)) / ((1 / 10 : ℝ) * Real.log X) := by
        apply div_le_div₀ (by linarith [Real.log_nonneg (by exact_mod_cast hL_ge1 : (1 : ℝ) ≤ L)])
          hlogL_le (by positivity) hlogz_ge
      linarith [show (2 * Real.log (Real.log X)) / ((1 / 10 : ℝ) * Real.log X) =
        20 * Real.log (Real.log X) / Real.log X by ring]
    have hratio_pow : ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s ≤
        (10 : ℝ) ^ s * (2 : ℝ) ^ s * (Real.log (Real.log X)) ^ s / (Real.log X) ^ s := by
      have hnn : 0 ≤ (Real.log (L : ℝ) + 1) / Real.log (z : ℝ) :=
        div_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hL_ge1 : (1 : ℝ) ≤ L)]) hlogz_pos.le
      calc ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s
          ≤ (20 * Real.log (Real.log X) / Real.log X) ^ s := pow_le_pow_left₀ hnn hratio s
        _ = (10 : ℝ) ^ s * (2 : ℝ) ^ s * (Real.log (Real.log X)) ^ s / (Real.log X) ^ s := by
            rw [div_pow, mul_pow, show (20 : ℝ) = 10 * 2 by norm_num, mul_pow]
    have hLpow : ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ (65 * (k : ℝ)) ^ (s - 2) * (Real.log X) ^ (s - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL1_le _
    have hs_pow : (Real.log X) ^ s = (Real.log X) ^ (s - 2) * (Real.log X) * (Real.log X) := by
      have : s = (s - 2) + 1 + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_add, pow_add, pow_one]
    calc ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
            (Cs * X * ((Real.log (L : ℝ) + 1) / Real.log (z : ℝ)) ^ s)
        ≤ ((2 * M + 1 : ℕ) : ℝ) * ((65 * (k : ℝ)) ^ (s - 2) * (Real.log X) ^ (s - 2)) *
            (Cs * X * ((10 : ℝ) ^ s * (2 : ℝ) ^ s * (Real.log (Real.log X)) ^ s / (Real.log X) ^ s)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hLpow (by positivity))
            (mul_le_mul_of_nonneg_left hratio_pow (by positivity)) (by positivity) (by positivity)
      _ = (K1 * ((Real.log (Real.log X)) ^ s / Real.log X)) * (X / Real.log X) := by
          dsimp only [K1]; rw [hs_pow]
          field_simp [hlogX_pos.ne']
      _ ≤ (ε / 2) * (X / Real.log X) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (ε / 2) * X / Real.log X := by ring
  have hterm2 : ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (2 * (z : ℝ) ^ 4) ≤
      (ε / 2) * X / Real.log X := by
    have hz4 : (z : ℝ) ^ 4 ≤ X ^ (4 / 5 : ℝ) := by
      have hz_le : (z : ℝ) ≤ X ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
      calc (z : ℝ) ^ 4 ≤ (X ^ (1 / 5 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le 4
        _ = X ^ ((1 / 5 : ℝ) * 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ = X ^ (4 / 5 : ℝ) := by norm_num
    have hLpow : ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ (65 * (k : ℝ)) ^ (s - 2) * (Real.log X) ^ (s - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL1_le _
    have hlog_rpow : Real.log X = 5 * Real.log (X ^ (1 / 5 : ℝ)) := by
      rw [Real.log_rpow (by linarith)]; ring
    have hx_split : X ^ (4 / 5 : ℝ) = X / X ^ (1 / 5 : ℝ) := by
      rw [eq_div_iff (by positivity), ← Real.rpow_add (by linarith)]
      norm_num
    have hs1_pow : (Real.log X) ^ (s - 2) * Real.log X = (5 : ℝ) ^ (s - 1) * (Real.log (X ^ (1 / 5 : ℝ))) ^ (s - 1) := by
      have : (s - 2) + 1 = s - 1 := by omega
      rw [← pow_succ, this, hlog_rpow, mul_pow]
    calc ((2 * M + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (2 * (z : ℝ) ^ 4)
        ≤ ((2 * M + 1 : ℕ) : ℝ) * ((65 * (k : ℝ)) ^ (s - 2) * (Real.log X) ^ (s - 2)) * (2 * X ^ (4 / 5 : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hLpow (by positivity))
            (mul_le_mul_of_nonneg_left hz4 (by norm_num)) (by positivity) (by positivity)
      _ = (K2 * ((Real.log (X ^ (1 / 5 : ℝ))) ^ (s - 1) / X ^ (1 / 5 : ℝ))) * (X / Real.log X) := by
          dsimp only [K2]; rw [hx_split]
          field_simp [hlogX_pos.ne', (show (0 : ℝ) < X ^ (1 / 5 : ℝ) by positivity).ne']
          nlinarith [hs1_pow]
      _ ≤ (ε / 2) * (X / Real.log X) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (ε / 2) * X / Real.log X := by ring
  rw [mul_add] at hBad_le
  linarith [show (ε / 2) * X / Real.log X + (ε / 2) * X / Real.log X = ε * X / Real.log X by ring]

lemma bad_rel_card_small_nonzero (k H M : ℕ) (h : Fin k → ℤ)
    (hh_bd : ∀ j : Fin k, |h j| ≤ (H : ℤ)) (hsum0 : ∑ j : Fin k, h j ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / Real.log X := by
  set p := Nat.nth Nat.Prime
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlog3 : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ 3 / X < 1 / (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) := by
    have ht : Tendsto (fun X : ℝ => (Real.log X) ^ 3 / X) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    exact (tendsto_order.mp ht).2 _ (by positivity)
  filter_upwards [hlog3, eventually_ge_atTop (100 : ℝ)] with X hlog3X hX100
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have : Real.exp 1 < X := lt_trans Real.exp_one_lt_d9 (by linarith)
    exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr this).le
  have hempty : (goodPrimes k X).filter (fun m => |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| ≤ (M : ℤ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m hm
    push Not
    have hgood := (Finset.mem_filter.mp hm).2
    set L := ⌊64 * (k : ℝ) * Real.log X⌋₊
    have hgap : p (m + k) - p (m + 1) ≤ L := hgood.2.1
    have hp1_gt : X / (Real.log X) ^ 2 < (p (m + 1) : ℝ) := hgood.2.2
    have hS1 : (1 : ℤ) ≤ |∑ j : Fin k, h j| := by
      have : 0 < |∑ j : Fin k, h j| := abs_pos.mpr hsum0
      omega
    have hdecomp : ∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ) =
        (∑ j : Fin k, h j) * (p (m + 1) : ℤ) +
        ∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hrem : |∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ))| ≤
        (k : ℤ) * (H : ℤ) * (L : ℤ) := by
      calc |∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ))|
          ≤ ∑ j : Fin k, |h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin k, (H : ℤ) * (L : ℤ) := by
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul]
            have hle1 : p (m + 1) ≤ p (m + 1 + j.1) := hmono.monotone (by omega)
            have hle2 : p (m + 1 + j.1) ≤ p (m + k) := hmono.monotone (by have := j.2; omega)
            have hd_abs : |(p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ)| ≤ (L : ℤ) := by
              rw [abs_of_nonneg (by omega)]; omega
            exact mul_le_mul (hh_bd j) hd_abs (abs_nonneg _) (Int.natCast_nonneg H)
        _ = (k : ℤ) * (H : ℤ) * (L : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hmain_lb : (p (m + 1) : ℤ) ≤ |(∑ j : Fin k, h j) * (p (m + 1) : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      calc (p (m + 1) : ℤ) = 1 * (p (m + 1) : ℤ) := (one_mul _).symm
        _ ≤ |∑ j : Fin k, h j| * (p (m + 1) : ℤ) := mul_le_mul_of_nonneg_right hS1 (Int.natCast_nonneg _)
    have htri : (p (m + 1) : ℤ) - (k : ℤ) * (H : ℤ) * (L : ℤ) ≤
        |∑ j : Fin k, h j * (p (m + 1 + j.1) : ℤ)| := by
      have h1 := abs_sub_abs_le_abs_add ((∑ j : Fin k, h j) * (p (m + 1) : ℤ))
        (∑ j : Fin k, h j * ((p (m + 1 + j.1) : ℤ) - (p (m + 1) : ℤ)))
      rw [← hdecomp] at h1
      linarith
    have hstrict_r : (M : ℝ) < (p (m + 1) : ℝ) - (k : ℝ) * (H : ℝ) * (L : ℝ) := by
      have hL_le : (L : ℝ) ≤ 64 * (k : ℝ) * Real.log X := Nat.floor_le (by positivity)
      have hdenom_pos : (0 : ℝ) < 64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1 := by positivity
      have h0 := (div_lt_iff₀ (by linarith : (0 : ℝ) < X)).mp hlog3X
      have h1 := mul_lt_mul_of_pos_right h0 hdenom_pos
      have h2 : (1 / (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1)) * X *
          (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) = X := by
        field_simp [hdenom_pos.ne']
      have h3 : (Real.log X) ^ 3 * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) < X := by linarith
      have h4 : (Real.log X) * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) < X / (Real.log X) ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        linarith [show (Real.log X) * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) * (Real.log X) ^ 2 =
          (Real.log X) ^ 3 * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) by ring]
      have hkHL : (k : ℝ) * (H : ℝ) * (L : ℝ) ≤ 64 * (k : ℝ) ^ 2 * (H : ℝ) * Real.log X := by
        have : (k : ℝ) * (H : ℝ) * (L : ℝ) ≤ (k : ℝ) * (H : ℝ) * (64 * (k : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
        linarith
      have hM_le : (M : ℝ) ≤ Real.log X * ((M : ℝ) + 1) := by nlinarith
      have hk_nn : 0 ≤ 64 * (k : ℝ) ^ 2 * Real.log X := by positivity
      have hcomb : (M : ℝ) + 64 * (k : ℝ) ^ 2 * (H : ℝ) * Real.log X ≤
          Real.log X * (64 * (k : ℝ) ^ 2 * ((H : ℝ) + 1) + (M : ℝ) + 1) := by linarith
      linarith
    have hstrict_z : (M : ℤ) < (p (m + 1) : ℤ) - (k : ℤ) * (H : ℤ) * (L : ℤ) := by
      exact_mod_cast hstrict_r
    exact lt_of_lt_of_le hstrict_z htri
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  exact div_nonneg (mul_nonneg hε.le (by linarith)) hlogX_pos.le

lemma bad_rel_card_small (k H M : ℕ) (hk : 1 ≤ k) (h : Fin k → ℤ)
    (hh_bd : ∀ j : Fin k, |h j| ≤ (H : ℤ)) (hh_ne : h ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / Real.log X := by
  by_cases hsum0 : ∑ j : Fin k, h j = 0
  · exact bad_rel_card_small_zero k M hk h hh_ne hsum0 ε hε
  · exact bad_rel_card_small_nonzero k H M h hh_bd hsum0 ε hε

lemma no_small_rel (k H M : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, ∀ h : Fin k → ℤ, (∀ j : Fin k, |h j| ≤ (H : ℤ)) → h ≠ 0 →
      (M : ℤ) < |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| := by
  set Hset : Finset (Fin k → ℤ) :=
    (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(H : ℤ)) (H : ℤ))).filter (· ≠ 0)
  set ε : ℝ := 1 / (64 * ((Hset.card : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hall : ∀ᶠ X : ℝ in atTop, ∀ h ∈ Hset,
      (((goodPrimes k X).filter (fun m =>
        |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
      ε * X / Real.log X := by
    rw [Filter.eventually_all_finset]
    intro h hh
    have hh' := Finset.mem_filter.mp hh
    have hbd : ∀ j : Fin k, |h j| ≤ (H : ℤ) := fun j =>
      abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hh'.1 j))
    exact bad_rel_card_small k H M hk h hbd hh'.2 ε hε_pos
  have hev := (markov_good_primes k hk).and (hall.and (eventually_gt_atTop (10 : ℝ)))
  obtain ⟨X, hgood, hbad, hX10⟩ := hev.exists
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set BadAll := Hset.biUnion (fun h => (goodPrimes k X).filter (fun m =>
    |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| ≤ (M : ℤ)))
  have hBadAll_lt : (BadAll.card : ℝ) < ((goodPrimes k X).card : ℝ) := by
    have h1 : (BadAll.card : ℝ) ≤ ∑ h ∈ Hset,
        (((goodPrimes k X).filter (fun m =>
          |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ h ∈ Hset,
        (((goodPrimes k X).filter (fun m =>
          |∑ j : Fin k, h j * (Nat.nth Nat.Prime (m + 1 + j.1) : ℤ)| ≤ (M : ℤ))).card : ℝ) ≤
        (Hset.card : ℝ) * (ε * X / Real.log X) := by
      calc _ ≤ ∑ _ ∈ Hset, (ε * X / Real.log X) := Finset.sum_le_sum hbad
        _ = (Hset.card : ℝ) * (ε * X / Real.log X) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (Hset.card : ℝ) * (ε * X / Real.log X) < X / (32 * Real.log X) := by
      dsimp only [ε]
      have hlt : (Hset.card : ℝ) / ((Hset.card : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h4 : (Hset.card : ℝ) * (1 / (64 * ((Hset.card : ℝ) + 1)) * X / Real.log X) =
          ((Hset.card : ℝ) / ((Hset.card : ℝ) + 1)) * (X / (64 * Real.log X)) := by
        field_simp [hlogX_pos.ne', show (Hset.card : ℝ) + 1 ≠ 0 by positivity]
      rw [h4]
      have hpos : 0 < X / (64 * Real.log X) := by positivity
      have h5 : ((Hset.card : ℝ) / ((Hset.card : ℝ) + 1)) * (X / (64 * Real.log X)) < X / (64 * Real.log X) :=
        mul_lt_of_lt_one_left hpos hlt
      have h6 : X / (64 * Real.log X) < X / (32 * Real.log X) := by
        have : X / (32 * Real.log X) = 2 * (X / (64 * Real.log X)) := by ring
        linarith
      exact h5.trans h6
    linarith
  have hne : (goodPrimes k X \ BadAll).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : BadAll ⊆ goodPrimes k X := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
    have hcard_lt : BadAll.card < (goodPrimes k X).card := by exact_mod_cast hBadAll_lt
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
  obtain ⟨m, hm⟩ := hne
  rw [Finset.mem_sdiff] at hm
  refine ⟨m, fun h hbd hne0 => ?_⟩
  have hh_mem : h ∈ Hset := Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (abs_le.mp (hbd j)), hne0⟩
  by_contra hle; push Not at hle
  exact hm.2 (Finset.mem_biUnion.mpr ⟨h, hh_mem, Finset.mem_filter.mpr ⟨hm.1, hle⟩⟩)

theorem irrational : type_of% @Erdos997.erdos_997.variants.irrational :=
  irrational_of_dense_U (fun k hk => dense_U_of_no_small_rel no_small_rel k hk)

end
end OMA_Erdos997

theorem OMA.solution : type_of% @Erdos997.erdos_997.variants.irrational :=
  OMA_Erdos997.irrational
