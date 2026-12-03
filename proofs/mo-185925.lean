import OMAStatements.S_mo_185925
import Mathlib

namespace MO185925
open MeasureTheory Set

def s (i : ℤ) : ℤ := if Nat.testBit 1860714767 (i % 32).toNat then 1 else -1
def W (k : ℤ) : ℤ := ∑ i ∈ Finset.range 8, s (8 * k + i)
noncomputable def f (x : ℝ) : ℂ := ((s ⌊32 * x⌋ : ℤ) : ℂ)
noncomputable def F (x : ℝ) : ℂ := ((W ⌊4 * x⌋ : ℤ) : ℂ) / 8

theorem s_or (i : ℤ) : s i = 1 ∨ s i = -1 := by unfold s; split_ifs <;> simp
theorem s_per (i : ℤ) : s (i + 32) = s i := by unfold s; rw [Int.add_emod_right]

theorem dec1 : ∀ j ∈ Finset.Icc (-8 : ℤ) 8,
    ∑ i ∈ Finset.range 32, |s ((i : ℤ) + j) - s i| ≤ 28 := by decide +kernel
theorem dec2 : ∀ i ∈ Finset.range 32, 4 ≤ |8 * s (i : ℤ) - W ((i / 8 : ℕ) : ℤ)| := by decide +kernel
theorem dec3 : ∑ i ∈ Finset.range 32, |8 * s (i : ℤ) - W ((i / 8 : ℕ) : ℤ)| = 236 := by decide +kernel

theorem meas_f : Measurable f :=
  (measurable_of_countable (fun k : ℤ => ((s k : ℤ) : ℂ))).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
theorem meas_F : Measurable F :=
  (measurable_of_countable (fun k : ℤ => ((W k : ℤ) : ℂ) / 8)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))

theorem norm_f (x : ℝ) : ‖f x‖ = 1 := by
  unfold f; rcases s_or ⌊32 * x⌋ with h | h <;> rw [h] <;> simp

theorem norm_F (x : ℝ) : ‖F x‖ ≤ 1 := by
  unfold F W
  rw [norm_div, Complex.norm_intCast]
  have : |((∑ i ∈ Finset.range 8, s (8 * ⌊4 * x⌋ + i) : ℤ) : ℝ)| ≤ 8 := by
    rw [← Int.cast_abs]
    have h : |∑ i ∈ Finset.range 8, s (8 * ⌊4 * x⌋ + (i : ℤ))| ≤ 8 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ Finset.range 8, |s (8 * ⌊4 * x⌋ + (i : ℤ))| ≤ 1 := by
        intro i _; rcases s_or (8 * ⌊4 * x⌋ + (i : ℤ)) with h | h <;> rw [h] <;> norm_num
      exact (Finset.sum_le_sum this).trans (by simp)
    exact_mod_cast h
  rw [show ‖(8 : ℂ)‖ = 8 by simp]
  linarith

theorem ii {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (G : ℝ → E) (hG : Measurable G) (C : ℝ)
    (hC : ∀ x, ‖G x‖ ≤ C) (a b : ℝ) : IntervalIntegrable G volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hG.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => (hC x).trans ?_
  exact le_abs_self C

theorem fold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℝ → E) (hG : ∀ a b, IntervalIntegrable G volume a b) (a : ℝ) (n : ℕ) :
    ∫ x in a..(a + n / 32), G x
      = ∫ x in (0 : ℝ)..(1 / 32), ∑ i ∈ Finset.range n, G (x + (a + i / 32)) := by
  rw [intervalIntegral.integral_finsetSum]
  · have h := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume)
      (a := fun k : ℕ => a + (k : ℝ) / 32) (n := n) (fun k _ => hG _ _)
    simp only [Nat.cast_zero, zero_div, add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> push_cast <;> ring
  · intro i _
    have := (hG (0 + (a + i / 32)) (1 / 32 + (a + i / 32))).comp_add_right (a + (i : ℝ) / 32)
    simpa using this

theorem fl32 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1 / 32)) (i : ℤ) : ⌊32 * (x + i / 32)⌋ = i := by
  rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]

theorem win (j : ℕ) : ∫ y in Ico ((j : ℝ) / 4) ((j + 1 : ℝ) / 4), f y = ((W j : ℤ) : ℂ) / 32 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h := fold f (fun a b => ii f meas_f 1 (fun x => (norm_f x).le) a b) ((j : ℝ) / 4) 8
  rw [show ((j + 1 : ℝ) / 4) = (j : ℝ) / 4 + ((8 : ℕ) : ℝ) / 32 by push_cast; ring, h]
  have e : ∫ x in (0 : ℝ)..(1 / 32), ∑ i ∈ Finset.range 8, f (x + ((j : ℝ) / 4 + i / 32))
      = ∫ x in (0 : ℝ)..(1 / 32), ((W j : ℤ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ 1 / 32 := by simp [ae_iff]
    filter_upwards [hne] with x hx1 hx2
    rw [Set.uIoc_of_le (by norm_num)] at hx2
    have hx : x ∈ Ioo (0 : ℝ) (1 / 32) := ⟨hx2.1, lt_of_le_of_ne hx2.2 hx1⟩
    unfold W
    skip
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [show x + ((j : ℝ) / 4 + i / 32) = x + (((8 * j + i : ℤ)) : ℝ) / 32 by push_cast; ring,
      fl32 x hx]
  rw [e, intervalIntegral.integral_const]
  simp [div_eq_inv_mul]

theorem two_pow : (2 : ℝ) ^ (1 / 50 : ℝ) ≤ 51 / 50 := by
  have := rpow_one_add_le_one_add_mul_self (s := (1 : ℝ)) (by norm_num) (p := 1 / 50) (by norm_num) (by norm_num)
  norm_num at this ⊢; linarith

theorem low (y : ℝ) (hy : 1 / 2 ≤ y) : y * (50 / 51) ≤ y ^ (51 / 50 : ℝ) := by
  have h0 : 0 < y := by linarith
  rw [show (51 / 50 : ℝ) = 1 + 1 / 50 by norm_num, Real.rpow_add h0, Real.rpow_one]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have h1 : ((1 / 2 : ℝ)) ^ (1 / 50 : ℝ) ≤ y ^ (1 / 50 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hy (by norm_num)
  refine le_trans ?_ h1
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 50 : ℝ) := by positivity
  rw [le_div_iff₀ h2]; linarith [two_pow]

theorem lhs : 236 / 8 / 32 * (50 / 51 : ℝ) ≤
    ∫ x in Ico (0 : ℝ) 1, ‖f x - F x‖ ^ (51 / 50 : ℝ) := by
  have hm : Measurable fun x => ‖f x - F x‖ ^ (51 / 50 : ℝ) :=
    ((meas_f.sub meas_F).norm).pow_const _
  have hb : ∀ x, ‖‖f x - F x‖ ^ (51 / 50 : ℝ)‖ ≤ 2 ^ (51 / 50 : ℝ) := by
    intro x
    rw [Real.norm_of_nonneg (by positivity)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    linarith [norm_sub_le (f x) (F x), norm_f x, norm_F x]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h := fold _ (fun a b => ii _ hm _ hb a b) 0 32
  norm_num only [zero_add, Nat.cast_ofNat] at h
  norm_num only
  rw [h]
  have e : ∫ x in (0 : ℝ)..(1 / 32), (236 / 8 * (50 / 51) : ℝ) ≤
      ∫ x in (0 : ℝ)..(1 / 32), ∑ i ∈ Finset.range 32,
        ‖f (x + (i : ℝ) / 32) - F (x + (i : ℝ) / 32)‖ ^ (51 / 50 : ℝ) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (by simp) ?_ ?_
    · refine ii _ ?_ (∑ i ∈ Finset.range 32, (2 : ℝ) ^ (51 / 50 : ℝ)) ?_ _ _
      · refine Finset.measurable_sum _ fun i _ => hm.comp (measurable_id.add_const _)
      · intro x
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb _)
    · intro x hx
      have h3 : (∑ i ∈ Finset.range 32, |8 * (s (i : ℤ) : ℝ) - W ((i / 8 : ℕ) : ℤ)|) = 236 := by
        exact_mod_cast dec3
      have h4 : (236 / 8 * (50 / 51) : ℝ) = ∑ i ∈ Finset.range 32,
          (|8 * (s (i : ℤ) : ℝ) - W ((i / 8 : ℕ) : ℤ)| / 8) * (50 / 51) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, h3]
      rw [h4]
      refine Finset.sum_le_sum fun i hi => ?_
      have h5 : ‖f (x + (i : ℝ) / 32) - F (x + (i : ℝ) / 32)‖
          = |8 * (s (i : ℤ) : ℝ) - W ((i / 8 : ℕ) : ℤ)| / 8 := by
        have e1 : ⌊32 * (x + (i : ℝ) / 32)⌋ = (i : ℤ) := by
          have q := fl32 x hx (i : ℤ)
          rw [Int.cast_natCast] at q; exact q
        have e2 : ⌊4 * (x + (i : ℝ) / 32)⌋ = ((i / 8 : ℕ) : ℤ) := by
          have a1 : (8 * ((i / 8 : ℕ) : ℝ)) ≤ i := by exact_mod_cast (by omega : 8 * (i / 8) ≤ i)
          have a2 : (i : ℝ) ≤ 8 * ((i / 8 : ℕ) : ℝ) + 7 := by
            exact_mod_cast (by omega : i ≤ 8 * (i / 8) + 7)
          rw [Int.floor_eq_iff]
          constructor
          · rw [Int.cast_natCast]; linarith [hx.1]
          · rw [Int.cast_natCast]; linarith [hx.2]
        unfold f F
        rw [e1, e2]
        rw [show ((s (i : ℤ) : ℤ) : ℂ) - ((W ((i / 8 : ℕ) : ℤ) : ℤ) : ℂ) / 8
          = (((8 * s (i : ℤ) - W ((i / 8 : ℕ) : ℤ) : ℤ)) : ℂ) / 8 by push_cast; ring]
        rw [norm_div, Complex.norm_intCast]
        simp
      rw [h5]
      apply low
      have := dec2 i hi
      have h6 : (4 : ℝ) ≤ |8 * (s (i : ℤ) : ℝ) - W ((i / 8 : ℕ) : ℤ)| := by exact_mod_cast this
      linarith
  rw [intervalIntegral.integral_const] at e
  refine le_trans ?_ e
  norm_num

theorem rhs (t : ℝ) (ht : |t| ≤ 1 / 4) :
    ∫ x in Ico (0 : ℝ) 1, ‖f (x + t) - f x‖ ^ (51 / 50 : ℝ) ≤ 14 / 32 * (2 * (51 / 50)) := by
  have hm : Measurable fun x => ‖f (x + t) - f x‖ ^ (51 / 50 : ℝ) :=
    (((meas_f.comp (measurable_id.add_const t)).sub meas_f).norm).pow_const _
  have hb : ∀ x, ‖‖f (x + t) - f x‖ ^ (51 / 50 : ℝ)‖ ≤ 2 ^ (51 / 50 : ℝ) := by
    intro x
    rw [Real.norm_of_nonneg (by positivity)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    linarith [norm_sub_le (f (x + t)) (f x), norm_f x, norm_f (x + t)]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h := fold _ (fun a b => ii _ hm _ hb a b) 0 32
  norm_num only [zero_add, Nat.cast_ofNat] at h
  norm_num only
  rw [h]
  have h2 : (2 : ℝ) ^ (51 / 50 : ℝ) ≤ 2 * (51 / 50) := by
    rw [show (51 / 50 : ℝ) = 1 + 1 / 50 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    linarith [two_pow]
  have e : ∫ x in (0 : ℝ)..(1 / 32), ∑ i ∈ Finset.range 32,
        ‖f (x + (i : ℝ) / 32 + t) - f (x + (i : ℝ) / 32)‖ ^ (51 / 50 : ℝ) ≤
      ∫ x in (0 : ℝ)..(1 / 32), (14 * (2 * (51 / 50)) : ℝ) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) ?_ (by simp) ?_
    · refine ii _ ?_ (∑ i ∈ Finset.range 32, (2 : ℝ) ^ (51 / 50 : ℝ)) ?_ _ _
      · refine Finset.measurable_sum _ fun i _ => hm.comp (measurable_id.add_const _)
      · intro x
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb _)
    · intro x hx
      set j := ⌊32 * (x + t)⌋ with hj
      have hjm : j ∈ Finset.Icc (-8 : ℤ) 8 := by
        rw [abs_le] at ht
        rw [Finset.mem_Icc]
        constructor
        · rw [hj, Int.le_floor]; push_cast; linarith [hx.1]
        · rw [← Int.lt_add_one_iff, hj, Int.floor_lt]; push_cast; linarith [hx.2]
      have h3 : ∑ i ∈ Finset.range 32, |(s ((i : ℤ) + j) : ℝ) - s i| ≤ 28 := by
        exact_mod_cast dec1 j hjm
      have h4 : ∀ i ∈ Finset.range 32,
          ‖f (x + (i : ℝ) / 32 + t) - f (x + (i : ℝ) / 32)‖ ^ (51 / 50 : ℝ)
            ≤ |(s ((i : ℤ) + j) : ℝ) - s i| / 2 * (2 * (51 / 50)) := by
        intro i _
        have e1 : ⌊32 * (x + (i : ℝ) / 32)⌋ = (i : ℤ) := by
          have q := fl32 x hx (i : ℤ)
          rw [Int.cast_natCast] at q; exact q
        have e2 : ⌊32 * (x + (i : ℝ) / 32 + t)⌋ = (i : ℤ) + j := by
          rw [show 32 * (x + (i : ℝ) / 32 + t) = ((i : ℤ) : ℝ) + 32 * (x + t) by push_cast; ring,
            Int.floor_intCast_add]
        unfold f
        rw [e1, e2, ← Int.cast_sub, Complex.norm_intCast, Int.cast_sub]
        rcases s_or ((i : ℤ) + j) with a | a <;> rcases s_or (i : ℤ) with b | b <;> rw [a, b] <;>
          norm_num
        all_goals norm_num at h2; linarith
      refine (Finset.sum_le_sum h4).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_div]
      linarith
  rw [intervalIntegral.integral_const] at e
  refine e.trans ?_
  norm_num

end MO185925

open MO185925 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_185925.main := by
  intro H
  have hf : Function.Periodic f 1 := by
    intro x
    unfold f
    rw [show 32 * (x + 1) = 32 * x + ((32 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast, s_per]
  have hL : MemLp f (ENNReal.ofReal (51 / 50)) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    MemLp.of_bound meas_f.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_f x).le)
  have key := H (51 / 50) f (1 / 2) (fun n j => (j : ℝ) / 2 ^ n) (by norm_num) hf hL
    (by norm_num) (by norm_num) (by
      intro n
      refine ⟨by simp, by simp, fun j _ => ?_⟩
      have : (0 : ℝ) < 2 ^ n := by positivity
      refine ⟨by push_cast; gcongr; linarith, le_of_eq ?_⟩
      push_cast; rw [← sub_div, div_pow, one_pow]; congr 1; ring)
    2 F (by
      intro j _ x hx
      have e : ((j : ℝ) + 1) / 4 - (j : ℝ) / 4 = 1 / 4 := by ring
      simp only [Nat.cast_add, Nat.cast_one] at hx ⊢
      norm_num only at hx ⊢
      rw [win j, e]
      have : ⌊4 * x⌋ = (j : ℤ) := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]
      unfold F
      rw [this]
      rw [Complex.real_smul]; push_cast; ring)
  have h1 : (⨆ t : {s : ℝ // |s| ≤ (1 / 2 : ℝ) ^ 2},
      (∫ x in Set.Ico (0 : ℝ) 1, ‖f (x + (t : ℝ)) - f x‖ ^ (51 / 50 : ℝ)) ^ ((51 / 50 : ℝ)⁻¹))
      ≤ (14 / 32 * (2 * (51 / 50)) : ℝ) ^ ((51 / 50 : ℝ)⁻¹) := by
    have : Nonempty {s : ℝ // |s| ≤ (1 / 2 : ℝ) ^ 2} := ⟨⟨0, by norm_num⟩⟩
    refine ciSup_le fun t => ?_
    refine Real.rpow_le_rpow (integral_nonneg fun x => by positivity) (rhs t ?_) (by norm_num)
    have := t.2
    norm_num at this ⊢; exact this
  have h2 : ((236 / 8 / 32 * (50 / 51) : ℝ)) ^ ((51 / 50 : ℝ)⁻¹) ≤ _ :=
    Real.rpow_le_rpow (by norm_num) lhs (by norm_num)
  have h3 : (14 / 32 * (2 * (51 / 50)) : ℝ) ^ ((51 / 50 : ℝ)⁻¹)
      < ((236 / 8 / 32 * (50 / 51) : ℝ)) ^ ((51 / 50 : ℝ)⁻¹) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  linarith [h2.trans (key.trans h1)]
