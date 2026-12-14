import OMAStatements.S_mo_353644
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @AgenticEdge-CA
open MeasureTheory Set Filter Real OMA.S_mo_353644
open scoped Topology

namespace Turning

private lemma deficit_pos (x : ℝ) :
    0 < 2 - sin (2 * π * x) - sin (2 * π * √2 * x) := by
  have h := sin_le_one (2 * π * x)
  have k := sin_le_one (2 * π * √2 * x)
  by_contra! hn
  obtain ⟨m, hm⟩ := Real.sin_eq_one_iff.mp (show sin (2 * π * x) = 1 by linarith)
  obtain ⟨n, hn'⟩ := Real.sin_eq_one_iff.mp (show sin (2 * π * √2 * x) = 1 by linarith)
  have he : √2 * (4 * (m : ℝ) + 1) = 4 * (n : ℝ) + 1 := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith [congrArg (fun y : ℝ => √2 * y) hm]
  have hm0 : 4 * m + 1 ≠ 0 := by omega
  apply irrational_sqrt_two.ne_rational (4 * n + 1) (4 * m + 1)
  apply (eq_div_iff (by exact_mod_cast hm0 : ((4 * m + 1 : ℤ) : ℝ) ≠ 0)).mpr
  push_cast
  exact he

private lemma smooth (γ : ℝ) : ContDiff ℝ 2 (potential γ) := by
  unfold potential
  apply ContDiff.neg
  apply ContDiff.rpow_const_of_ne _ (fun x => (deficit_pos x).ne')
  fun_prop

private lemma negative (γ x : ℝ) : potential γ x < 0 :=
  neg_neg_of_pos (Real.rpow_pos_of_pos (deficit_pos x) γ)

-- Multiplication by the unit 17 + 12√2 preserves both residues modulo four.
private lemma phases (n : ℕ) :
    ∃ k l : ℕ, √2 * (k + 1 / 4 : ℝ) - (l + 1 / 4 : ℝ) =
      (√2 / 4 - 1 / 4) * (17 - 12 * √2) ^ n := by
  induction n with
  | zero => exact ⟨0, 0, by push_cast; ring⟩
  | succ n ih =>
    obtain ⟨k, l, h⟩ := ih
    refine ⟨17*k + 12*l + 7, 24*k + 17*l + 10, ?_⟩
    rw [pow_succ, ← mul_assoc, ← h]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

private lemma approach {γ q : ℝ} (hg : 0 < γ) (hq : q < 0) :
    ∃ k : ℕ, q < potential γ (k + 1 / 4) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr := Real.sqrt_nonneg 2
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 17 - 12 * √2 by nlinarith)
    (show 17 - 12 * √2 < 1 by nlinarith)
  let f : ℝ → ℝ := fun t => -((2 - 1 - sin (π / 2 + 2 * π * ((√2 / 4 - 1 / 4) * t))) ^ γ)
  have hf : Continuous f := by
    apply Continuous.neg
    apply Continuous.rpow_const _ (fun _ => Or.inr hg.le)
    fun_prop
  have h0 : f 0 = 0 := by norm_num [f, Real.zero_rpow hg.ne']
  obtain ⟨n, hn⟩ := ((hf.continuousAt.tendsto.comp ht).eventually
    (Ioi_mem_nhds (show q < f 0 by rwa [h0]))).exists
  obtain ⟨k, l, hkl⟩ := phases n
  refine ⟨k, ?_⟩
  have h1 : 2 * π * (k + 1 / 4 : ℝ) = π / 2 + k * (2 * π) := by ring
  have h2 : 2 * π * √2 * (k + 1 / 4 : ℝ) =
      π / 2 + 2 * π * ((√2 / 4 - 1 / 4) * (17 - 12 * √2) ^ n) + l * (2 * π) := by
    rw [← hkl]
    ring
  unfold potential
  rw [h1, h2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, Real.sin_add_nat_mul_two_pi]
  exact hn

private lemma at_nat {γ : ℝ} (hg : 0 < γ) (n : ℕ) : potential γ n ≤ -1 := by
  have h : sin (2 * π * n) = 0 := by
    simpa only [zero_add, Real.sin_zero, mul_comm (2 * π)] using
      Real.sin_add_nat_mul_two_pi 0 n
  unfold potential
  rw [h]
  exact neg_le_neg (Real.one_le_rpow (by linarith [Real.sin_le_one (2 * π * √2 * n)]) hg.le)

private lemma record_level {γ δ : ℝ} (hg : 0 < γ) (hd : 0 < δ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ IsMaxOn (potential γ) (Icc 0 b) a ∧ -δ < potential γ a ∧ deriv (potential γ) a = 0 ∧
      ∀ x ∈ Ico 0 a, potential γ x < potential γ a := by
  obtain ⟨k, hk⟩ := approach hg (show max (-δ) (-1) < 0 by exact max_lt (by linarith) (by norm_num))
  let b : ℝ := ↑(k+1 : ℕ)
  have hb : (k + 1 / 4 : ℝ) ∈ Icc 0 b := by
    unfold b
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc := (smooth γ).continuous
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hb⟩ hc.continuousOn
  have hy' := lt_of_lt_of_le hk (hmax hb)
  obtain ⟨a, ha⟩ := (isCompact_Icc.inter_right
    (isClosed_le (continuous_const (y := potential γ y)) hc)).exists_isLeast
      ⟨y, hy, le_refl (potential γ y)⟩
  have hay : potential γ y ≤ potential γ a := ha.1.2
  have hhigh := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hy') hay
  have ha0 : 0 < a := lt_of_le_of_ne ha.1.1.1 (by
    intro he
    rw [← he] at hhigh
    exact (not_lt_of_ge (by simpa using at_nat hg 0)) hhigh)
  have hab : a < b := lt_of_le_of_ne ha.1.1.2 (by
    intro he
    rw [he] at hhigh
    exact (not_lt_of_ge (at_nat hg (k+1))) hhigh)
  have hm : IsMaxOn (potential γ) (Icc 0 b) a := fun _ hx => (hmax hx).trans hay
  refine ⟨a, b, ha0, hab, hm, lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hy') hay,
    (hm.isLocalMax (Icc_mem_nhds ha0 hab)).deriv_eq_zero, ?_⟩
  intro x hx
  by_contra! h
  exact hx.2.not_ge (ha.2 ⟨⟨hx.1, hx.2.le.trans hab.le⟩, hay.trans h⟩)

private lemma end_power {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (fun x => (a - x) ^ s) (Ioo 0 a) ↔ -1 < s := by
  rw [← intervalIntegral.integrableOn_Ioo_rpow_iff ha,
    ← intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le,
    ← intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
  have h := IntervalIntegrable.comp_sub_left_iff (a := 0) (b := a)
    (f := fun x : ℝ => x ^ s) a
  rw [sub_zero, sub_self] at h
  exact ⟨fun h' => h.mp h'.symm, fun h' => (h.mpr h').symm⟩

private lemma quadratic {f : ℝ → ℝ} {a : ℝ} (hf : ContDiff ℝ 2 f)
    (ha : 0 < a) (hda : deriv f a = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioo 0 a, f a - f x ≤ C * (a - x)^2 := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdd : ContDiff ℝ 0 (deriv (deriv f)) := hd.deriv'
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le)
    hdd.continuous.continuousOn
  let C := |deriv (deriv f) z| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx
  obtain ⟨u, hu, huv⟩ := exists_deriv_eq_slope f hx.2 hf.continuous.continuousOn
    (hf.differentiable (by norm_num)).differentiableOn
  obtain ⟨v, hv, hvd⟩ := exists_deriv_eq_slope (deriv f) hu.2 hd.continuous.continuousOn
    (hd.differentiable (by norm_num)).differentiableOn
  have hv0 : v ∈ Icc 0 a := ⟨(hx.1.trans (hu.1.trans hv.1)).le, hv.2.le⟩
  have hvC : -C ≤ deriv (deriv f) v := by
    unfold C
    apply le_trans _ (show deriv (deriv f) z ≤ deriv (deriv f) v from hz hv0)
    linarith [neg_le_abs (deriv (deriv f) z)]
  rw [hvd, hda, zero_sub, le_div_iff₀ (sub_pos.mpr hu.2)] at hvC
  have huC : deriv f u ≤ C * (a - x) := by nlinarith [hu.1]
  rw [huv, div_le_iff₀ (sub_pos.mpr hx.2)] at huC
  linarith

private lemma divergent {γ a : ℝ} (ha : 0 < a) (hd : deriv (potential γ) a = 0)
    (hr : ∀ x ∈ Ico 0 a, potential γ x < potential γ a) :
    ¬ IntegrableOn (timeIntegrand γ (potential γ a)) (Ioo 0 a) := by
  obtain ⟨C, hC, hbound⟩ := quadratic (smooth γ) ha hd
  intro hi
  apply (lt_irrefl (-1 : ℝ))
  apply (end_power ha (-1)).mp
  refine (hi.integrable.const_mul (√(2 * C))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    simp only [Real.rpow_neg_one]
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hax := sub_pos.mpr hx.2
  have hp := sub_pos.mpr (hr x ⟨hx.1.le, hx.2⟩)
  have hs : 0 < √(2 * (potential γ a - potential γ x)) := by positivity
  rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hax), ← one_div,
    timeIntegrand, ← mul_div_assoc, mul_one, div_le_div_iff₀ hax hs, one_mul]
  calc
    _ ≤ √(2 * C * (a - x)^2) := Real.sqrt_le_sqrt (by linarith [hbound x hx])
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hax.le]

private lemma time_nonneg (γ r x : ℝ) : 0 ≤ timeIntegrand γ r x := by
  unfold timeIntegrand
  positivity

private lemma regular {γ a ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    (hgap : ∀ x ∈ Ico 0 a, ε * (a - x) ≤ potential γ a - potential γ x) :
    IntegrableOn (timeIntegrand γ (potential γ a)) (Ioo 0 a) := by
  have hi := (end_power ha (-(1 / 2))).mpr (by norm_num)
  refine (hi.integrable.const_mul (√(2 * ε))⁻¹).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold timeIntegrand
    have hc := (smooth γ).continuous
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hax := sub_pos.mpr hx.2
  rw [Real.norm_eq_abs, abs_of_nonneg (time_nonneg _ _ _), Real.rpow_neg hax.le,
    ← Real.sqrt_eq_rpow, mul_comm (√(2 * ε))⁻¹, ← mul_inv_rev,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * ε), ← one_div, timeIntegrand]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by linarith [hgap x ⟨hx.1.le, hx.2⟩]))

private lemma before_record {γ a b : ℝ}
    (hr : ∀ x ∈ Ico 0 a, potential γ x < potential γ a) (hb : b < a) :
    IntegrableOn (timeIntegrand γ (potential γ a)) (Ioc 0 b) := by
  have hc : ContinuousOn (timeIntegrand γ (potential γ a)) (Icc 0 b) := by
    unfold timeIntegrand
    refine continuousOn_const.div ?_ ?_
    · have hv := (smooth γ).continuous
      fun_prop
    intro x hx
    exact (Real.sqrt_pos.mpr (mul_pos (by norm_num)
      (sub_pos.mpr (hr x ⟨hx.1, hx.2.trans_lt hb⟩)))).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma large_segment {γ a : ℝ} (ha : 0 < a)
    (hr : ∀ x ∈ Ico 0 a, potential γ x < potential γ a)
    (hi : ¬ IntegrableOn (timeIntegrand γ (potential γ a)) (Ioo 0 a)) (B : ℝ) :
    ∃ b ∈ Ioo 0 a, B < ∫ x in Ioc 0 b, timeIntegrand γ (potential γ a) x := by
  by_contra! h
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictMono_tendsto' ha
  apply hi
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := B)
    (fun n => before_record hr (hu n).2) ht ?_
  apply Eventually.of_forall
  intro n
  simp only [Real.norm_eq_abs, abs_of_nonneg (time_nonneg _ _ _)]
  exact h (u n) (hu n)

-- A small linear tilt forces a positive derivative and gives a lower bound
-- for the energy gap on the entire approach to the new turning point.
private lemma tilt {γ a b t δ : ℝ} (ha : 0 < a) (hab : a < b)
    (hm : IsMaxOn (potential γ) (Icc 0 b) a) (hd : -δ < potential γ a)
    (hr : ∀ x ∈ Ico 0 a, potential γ x < potential γ a) (ht : t ∈ Ioo 0 a) :
    ∃ y : ℝ, t < y ∧ y ≤ a ∧ -δ < potential γ y ∧
      0 < deriv (potential γ) y ∧
      (∀ x ∈ Ico 0 y, potential γ x < potential γ y) ∧
      IntegrableOn (timeIntegrand γ (potential γ y)) (Ioo 0 y) := by
  have hc := (smooth γ).continuous
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ht.1.le) hc.continuousOn
  let q := max (-δ) (potential γ z)
  have hq : q < potential γ a := max_lt hd (hr z ⟨hz.1, hz.2.trans_lt ht.2⟩)
  let ε := ((potential γ a - q) / 2) / a
  have he : 0 < ε := div_pos (half_pos (sub_pos.mpr hq)) ha
  have heq : q < potential γ a - ε * a := by
    unfold ε
    rw [div_mul_cancel₀ _ ha.ne']
    linarith
  have hmem : a ∈ Icc 0 b := ⟨ha.le, hab.le⟩
  have hf : Continuous (fun x => potential γ x - ε * x) := by fun_prop
  obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hmem⟩ hf.continuousOn
  have hmax : potential γ a - ε * a ≤ potential γ y - ε * y := hymax hmem
  have hhigh : q < potential γ y := by linarith [mul_nonneg he.le hy.1]
  have hty : t < y := by
    by_contra! h
    exact hhigh.not_ge (le_trans (hzmax (show y ∈ Icc 0 t from ⟨hy.1, h⟩)) (le_max_right _ _))
  have hya : y ≤ a := by
    apply le_of_mul_le_mul_left _ he
    linarith [show potential γ y ≤ potential γ a from hm hy]
  have hy0 := ht.1.trans hty
  have hlocal := hymax.isLocalMax (Icc_mem_nhds hy0 (hya.trans_lt hab))
  have hv := ((smooth γ).differentiable (by norm_num) y).hasDerivAt
  have he' := hlocal.hasDerivAt_eq_zero (hv.sub ((hasDerivAt_id' y).const_mul ε))
  have gap : ∀ x ∈ Ico 0 y, ε * (y - x) ≤ potential γ y - potential γ x := by
    intro x hx
    have hx' : x ∈ Icc 0 b := ⟨hx.1, hx.2.le.trans hy.2⟩
    linarith [show potential γ x - ε * x ≤ potential γ y - ε * y from hymax hx']
  refine ⟨y, hty, hya, lt_of_le_of_lt (le_max_left _ _) hhigh, by linarith,
    ?_, regular hy0 he gap⟩
  intro x hx
  exact sub_pos.mp ((mul_pos he (sub_pos.mpr hx.2)).trans_le (gap x hx))

private lemma compare_times {γ a t y : ℝ}
    (hr : ∀ x ∈ Ico 0 a, potential γ x < potential γ a)
    (ht : t < y) (hya : y ≤ a)
    (hy : ∀ x ∈ Ico 0 y, potential γ x < potential γ y)
    (hi : IntegrableOn (timeIntegrand γ (potential γ y)) (Ioo 0 y)) (hy0 : 0 < y) :
    (∫ x in Ioc 0 t, timeIntegrand γ (potential γ a) x) ≤
      ∫ x in Ioo 0 y, timeIntegrand γ (potential γ y) x := by
  have hs : Ioc 0 t ⊆ Ioo 0 y := fun _ hx => ⟨hx.1, hx.2.trans_lt ht⟩
  have hv : potential γ y ≤ potential γ a := by
    rcases hya.eq_or_lt with h | h
    · exact le_of_eq (congrArg _ h)
    · exact (hr y ⟨hy0.le, h⟩).le
  calc
    _ ≤ ∫ x in Ioc 0 t, timeIntegrand γ (potential γ y) x := by
      refine setIntegral_mono_on (before_record hr (ht.trans_le hya))
        (hi.mono_set hs) measurableSet_Ioc ?_
      intro x hx
      have hpos := sub_pos.mpr (hy x ⟨hx.1.le, hx.2.trans_lt ht⟩)
      unfold timeIntegrand
      exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall (fun x => time_nonneg _ _ x))
      (Eventually.of_forall (fun _ hx => hs hx))

private lemma first_hit {γ a : ℝ} (ha : 0 < a)
    (hr : ∀ x ∈ Ico 0 a, potential γ x < potential γ a) :
    firstTurningPoint γ (potential γ a) a := by
  refine ⟨⟨ha, rfl⟩, ?_⟩
  intro x hx
  exact le_of_not_gt (fun h => (hr x ⟨hx.1.le, h⟩).ne hx.2)

end Turning

open Turning in
theorem OMA.solution : type_of% @OMA.S_mo_353644.main := by
  intro γ hg _
  constructor
  · intro δ hd
    obtain ⟨a, _, ha, _, _, hδ, hda, hr⟩ := record_level hg hd
    exact ⟨potential γ a, a, hr 0 ⟨le_rfl, ha⟩, hδ, negative γ a,
      first_hit ha hr, hda, divergent ha hda hr⟩
  intro δ p M hd hp hM
  obtain ⟨a, b, ha, hab, hm, hδ, hda, hr⟩ := record_level hg hd
  have hw : 0 < |potential γ a| ^ p :=
    Real.rpow_pos_of_pos (abs_pos.mpr (negative γ a).ne) p
  obtain ⟨t, ht, hlarge⟩ := large_segment ha hr (divergent ha hda hr)
    (M / |potential γ a| ^ p)
  obtain ⟨y, hty, hya, hδy, hdy, hy, hi⟩ := tilt ha hab hm hδ hr ht
  have hy0 := ht.1.trans hty
  refine ⟨potential γ y, y, hy 0 ⟨le_rfl, hy0⟩, hδy, negative γ y,
    first_hit hy0 hy, hdy, hi, ?_⟩
  have htime := hlarge.trans_le (compare_times hr hty hya hy hi hy0)
  have hweight : |potential γ a| ^ p ≤ |potential γ y| ^ p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp
    rw [abs_of_neg (negative γ a), abs_of_neg (negative γ y)]
    exact neg_le_neg (hm (show y ∈ Icc 0 b from ⟨hy0.le, hya.trans hab.le⟩))
  exact ((div_lt_iff₀' hw).mp htime).trans_le
    (mul_le_mul_of_nonneg_right hweight ((div_pos hM hw).trans htime).le)
