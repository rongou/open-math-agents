import OMAStatements.S_mo_206512

namespace OMA.P_mo_206512

open OMA.S_mo_206512

noncomputable section

private lemma contDiff_hasDerivAt_iteratedDeriv {m k : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (m : ℕ) u) (hk : k < m) (x : ℝ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x := by
  rw [iteratedDeriv_succ]
  have hdiff : Differentiable ℝ (iteratedDeriv k u) :=
    hu.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  exact (hdiff x).hasDerivAt

private lemma contDiff_continuous_iteratedDeriv {m k : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (m : ℕ) u) (hk : k ≤ m) :
    Continuous (iteratedDeriv k u) :=
  hu.continuous_iteratedDeriv k (by exact_mod_cast hk)

private lemma avg_diff_identity {a b : ℝ} (hab : a < b) {v : ℝ → ℝ}
    (hv : Continuous v) (hzero : ∫ y in a..b, v y = 0) (x : ℝ) :
    v x = (b - a)⁻¹ * ∫ y in a..b, (v x - v y) := by
  have hint1 : IntervalIntegrable (fun _ : ℝ => v x) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable v MeasureTheory.volume a b :=
    hv.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    smul_eq_mul, hzero, sub_zero]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  field_simp [hne]

private lemma integral_abs_sub {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ y in a..b, |x - y| = ((x - a) ^ 2 + (b - x) ^ 2) / 2 := by
  have hcont : Continuous (fun y : ℝ => |x - y|) :=
    continuous_abs.comp (continuous_const.sub continuous_id)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a x)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) x b)
  rw [← hsplit]
  have hleft : ∫ y in a..x, |x - y| = (x - a) ^ 2 / 2 := by
    have heq : Set.EqOn (fun y => |x - y|) (fun y => x - y) (Set.uIcc a x) := by
      intro y hy
      rw [Set.uIcc_of_le hax] at hy
      exact abs_of_nonneg (sub_nonneg.mpr hy.2)
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ Set.uIcc a x,
        HasDerivAt (fun t => -((x - t) ^ 2 / 2)) (x - y) y := by
      intro y _
      have h1 : HasDerivAt (fun t => x - t) (-1) y := (hasDerivAt_id y).const_sub x
      have h2 : HasDerivAt (fun t => (x - t) ^ 2) (2 * (x - y) ^ 1 * (-1)) y :=
        h1.pow 2
      have h3 : HasDerivAt (fun t => -((x - t) ^ 2 / 2)) (-(2 * (x - y) ^ 1 * (-1) / 2)) y :=
        (h2.div_const 2).neg
      convert h3 using 1
      ring
    have hint : IntervalIntegrable (fun y => x - y) MeasureTheory.volume a x :=
      (continuous_const.sub continuous_id).intervalIntegrable a x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hright : ∫ y in x..b, |x - y| = (b - x) ^ 2 / 2 := by
    have heq : Set.EqOn (fun y => |x - y|) (fun y => y - x) (Set.uIcc x b) := by
      intro y hy
      rw [Set.uIcc_of_le hxb] at hy
      dsimp only
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hy.1)
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ Set.uIcc x b,
        HasDerivAt (fun t => (t - x) ^ 2 / 2) (y - x) y := by
      intro y _
      have h1 : HasDerivAt (fun t => t - x) 1 y := (hasDerivAt_id y).sub_const x
      have h2 : HasDerivAt (fun t => (t - x) ^ 2) (2 * (y - x) ^ 1 * 1) y :=
        h1.pow 2
      have h3 : HasDerivAt (fun t => (t - x) ^ 2 / 2) (2 * (y - x) ^ 1 * 1 / 2) y :=
        h2.div_const 2
      convert h3 using 1
      ring
    have hint : IntervalIntegrable (fun y => y - x) MeasureTheory.volume x b :=
      (continuous_id.sub continuous_const).intervalIntegrable x b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  rw [hleft, hright]
  ring

private lemma double_integral_abs_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, (∫ y in a..b, |x - y|) = (b - a) ^ 3 / 3 := by
  have heq : Set.EqOn (fun x => ∫ y in a..b, |x - y|)
      (fun x => ((x - a) ^ 2 + (b - x) ^ 2) / 2) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact integral_abs_sub hx.1 hx.2
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => ((t - a) ^ 3 - (b - t) ^ 3) / 6)
        (((x - a) ^ 2 + (b - x) ^ 2) / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t => t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun t => b - t) (-1) x := (hasDerivAt_id x).const_sub b
    have h3 := ((h1.pow 3).sub (h2.pow 3)).div_const 6
    have heq : ((x - a) ^ 2 + (b - x) ^ 2) / 2 =
        (((3 : ℕ) : ℝ) * (x - a) ^ (3 - 1) * 1 - ((3 : ℕ) : ℝ) * (b - x) ^ (3 - 1) * (-1)) / 6 := by
      norm_num; ring
    rw [heq]
    exact h3
  have hcont : Continuous (fun x => ((x - a) ^ 2 + (b - x) ^ 2) / 2) := by fun_prop
  have hint : IntervalIntegrable (fun x => ((x - a) ^ 2 + (b - x) ^ 2) / 2)
      MeasureTheory.volume a b := hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma poincare_Linf_step {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    {v v' : ℝ → ℝ} (hv : Continuous v) (hv' : Continuous v')
    (hderiv : ∀ t, HasDerivAt v (v' t) t)
    (hzero : ∫ y in a..b, v y = 0)
    (hbound : ∀ t ∈ Set.Icc a b, |v' t| ≤ M) :
    ∀ x ∈ Set.Icc a b, |v x| ≤ (b - a) / 2 * M := by
  intro x hx
  rw [avg_diff_identity hab hv hzero x, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hab)]
  have hle1 : |∫ y in a..b, (v x - v y)| ≤ ∫ y in a..b, |v x - v y| :=
    intervalIntegral.abs_integral_le_integral_abs (le_of_lt hab)
  have hdiff_bound : ∀ y ∈ Set.Icc a b, |v x - v y| ≤ |x - y| * M := by
    intro y hy
    have hftc : ∫ t in y..x, v' t = v x - v y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hv'.intervalIntegrable y x)
    rw [← hftc]
    have hsub : Set.uIcc y x ⊆ Set.Icc a b :=
      Set.uIcc_subset_Icc hy hx
    have hnorm : ∀ t ∈ Set.uIcc y x, ‖v' t‖ ≤ M := fun t ht => by
      simpa [Real.norm_eq_abs] using hbound t (hsub ht)
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (f := v') (C := M) (fun t ht => hnorm t (Set.uIoc_subset_uIcc ht))
    simpa [Real.norm_eq_abs, mul_comm] using hnb
  have hle2 : ∫ y in a..b, |v x - v y| ≤ ∫ y in a..b, |x - y| * M := by
    apply intervalIntegral.integral_mono_on (le_of_lt hab)
    · exact (continuous_abs.comp (continuous_const.sub hv)).intervalIntegrable a b
    · exact ((continuous_abs.comp (continuous_const.sub continuous_id)).mul
        continuous_const).intervalIntegrable a b
    · exact hdiff_bound
  have hle3 : ∫ y in a..b, |x - y| * M = ((x - a) ^ 2 + (b - x) ^ 2) / 2 * M := by
    rw [intervalIntegral.integral_mul_const, integral_abs_sub hx.1 hx.2]
  have hquad : ((x - a) ^ 2 + (b - x) ^ 2) / 2 ≤ (b - a) ^ 2 / 2 := by
    have hnn : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    linarith [hnn, show (b - a) ^ 2 - ((x - a) ^ 2 + (b - x) ^ 2) = 2 * ((x - a) * (b - x)) by ring]
  have hle4 : (b - a)⁻¹ * |∫ y in a..b, (v x - v y)| ≤
      (b - a)⁻¹ * ((b - a) ^ 2 / 2 * M) := by
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt (sub_pos.mpr hab)))
    calc |∫ y in a..b, (v x - v y)| ≤ ∫ y in a..b, |v x - v y| := hle1
      _ ≤ ∫ y in a..b, |x - y| * M := hle2
      _ = ((x - a) ^ 2 + (b - x) ^ 2) / 2 * M := hle3
      _ ≤ (b - a) ^ 2 / 2 * M := mul_le_mul_of_nonneg_right hquad hM
  have hsimp : (b - a)⁻¹ * ((b - a) ^ 2 / 2 * M) = (b - a) / 2 * M := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    field_simp [hne]
  linarith

private lemma part1_bound (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ) (M : ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hmom : HasZeroMoments m a b u)
    (hM : 0 ≤ M) (hbound : ∀ x ∈ Set.Icc a b, |iteratedDeriv m u x| ≤ M) :
    ∀ j ≤ m, ∀ x ∈ Set.Icc a b,
      |iteratedDeriv j u x| ≤ ((b - a) / 2) ^ (m - j) * M := by
  suffices ∀ d : ℕ, ∀ j : ℕ, j ≤ m → m - j = d →
      ∀ x ∈ Set.Icc a b, |iteratedDeriv j u x| ≤ ((b - a) / 2) ^ d * M by
    intro j hj x hx
    exact this (m - j) j hj rfl x hx
  intro d
  induction d with
  | zero =>
    intro j hj hdj x hx
    have hjm : j = m := by omega
    subst hjm
    simpa using hbound x hx
  | succ d ih =>
    intro j hj hdj x hx
    have hjm : j < m := by omega
    have hj1 : j + 1 ≤ m := by omega
    have hdj1 : m - (j + 1) = d := by omega
    have hprev : ∀ t ∈ Set.Icc a b,
        |iteratedDeriv (j + 1) u t| ≤ ((b - a) / 2) ^ d * M :=
      ih (j + 1) hj1 hdj1
    have hM' : 0 ≤ ((b - a) / 2) ^ d * M :=
      mul_nonneg (pow_nonneg (div_nonneg (le_of_lt (sub_pos.mpr hab)) (by norm_num)) d) hM
    have hstep := poincare_Linf_step hab hM'
      (contDiff_continuous_iteratedDeriv hu hj)
      (contDiff_continuous_iteratedDeriv hu hj1)
      (contDiff_hasDerivAt_iteratedDeriv hu hjm)
      (hmom j hjm) hprev x hx
    calc |iteratedDeriv j u x| ≤ (b - a) / 2 * (((b - a) / 2) ^ d * M) := hstep
      _ = ((b - a) / 2) ^ (d + 1) * M := by rw [pow_succ']; ring

private lemma part1_sharp (a b : ℝ) (hab : a < b) :
    let v : ℝ → ℝ := fun x => x - (a + b) / 2
    ContDiff ℝ (1 : ℕ) v ∧ HasZeroMoments 1 a b v ∧
    (∀ x ∈ Set.Icc a b, |iteratedDeriv 1 v x| ≤ 1) ∧
    |iteratedDeriv 0 v b| = (b - a) / 2 := by
  intro v
  have hv_cd : ContDiff ℝ (1 : ℕ) v := contDiff_id.sub contDiff_const
  have hv_d1 : ∀ x, iteratedDeriv 1 v x = 1 := by
    intro x
    rw [iteratedDeriv_one]
    have h : HasDerivAt v 1 x := (hasDerivAt_id x).sub_const ((a + b) / 2)
    exact h.deriv
  refine ⟨hv_cd, ?_, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [iteratedDeriv_zero]
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => (t - (a + b) / 2) ^ 2 / 2) (v x) x := by
      intro x _
      have h1 : HasDerivAt (fun t => t - (a + b) / 2) 1 x :=
        (hasDerivAt_id x).sub_const ((a + b) / 2)
      have h2 := (h1.pow 2).div_const 2
      have heq : v x = (((2 : ℕ) : ℝ) * (x - (a + b) / 2) ^ (2 - 1) * 1) / 2 := by
        dsimp only [v]; norm_num
      rw [heq]
      exact h2
    have hint : IntervalIntegrable v MeasureTheory.volume a b :=
      (continuous_id.sub continuous_const).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  · intro x _
    rw [hv_d1 x, abs_one]
  · simp only [iteratedDeriv_zero, v]
    have hval : b - (a + b) / 2 = (b - a) / 2 := by ring
    rw [hval, abs_of_pos (div_pos (sub_pos.mpr hab) (by norm_num))]

private lemma cs_intervalIntegral {p q : ℝ} (hpq : p ≤ q) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in p..q, f t) ^ 2 ≤ (q - p) * ∫ t in p..q, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · have hpos : 0 < q - p := sub_pos.mpr hlt
    let I1 : ℝ := ∫ t in p..q, f t
    let I2 : ℝ := ∫ t in p..q, (f t) ^ 2
    let c : ℝ := I1 / (q - p)
    have hnn : 0 ≤ ∫ t in p..q, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hpq (fun t _ => sq_nonneg _)
    have hexp : ∫ t in p..q, (f t - c) ^ 2 = I2 - 2 * c * I1 + c ^ 2 * (q - p) := by
      have hfun : (fun t => (f t - c) ^ 2) = fun t => ((f t) ^ 2 - 2 * c * f t) + c ^ 2 := by
        ext t; ring
      rw [hfun]
      have h1 : IntervalIntegrable (fun t => (f t) ^ 2) MeasureTheory.volume p q :=
        (hf.pow 2).intervalIntegrable p q
      have h2 : IntervalIntegrable (fun t => 2 * c * f t) MeasureTheory.volume p q :=
        (continuous_const.mul hf).intervalIntegrable p q
      have h3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) MeasureTheory.volume p q :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [I1, I2]
      ring
    rw [hexp] at hnn
    have hmul : 0 ≤ (q - p) * (I2 - 2 * c * I1 + c ^ 2 * (q - p)) :=
      mul_nonneg (le_of_lt hpos) hnn
    have hsimp : (q - p) * (I2 - 2 * c * I1 + c ^ 2 * (q - p)) = (q - p) * I2 - I1 ^ 2 := by
      dsimp only [c]
      have hne : q - p ≠ 0 := ne_of_gt hpos
      field_simp [hne]
      ring
    linarith

private lemma integral_sq_subinterval {a b p q : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hap : a ≤ p) (_hpq : p ≤ q) (hqb : q ≤ b) :
    ∫ t in p..q, (f t) ^ 2 ≤ ∫ t in a..b, (f t) ^ 2 := by
  have h1 : IntervalIntegrable (fun t => (f t) ^ 2) MeasureTheory.volume a p :=
    (hf.pow 2).intervalIntegrable a p
  have h2 : IntervalIntegrable (fun t => (f t) ^ 2) MeasureTheory.volume p q :=
    (hf.pow 2).intervalIntegrable p q
  have h3 : IntervalIntegrable (fun t => (f t) ^ 2) MeasureTheory.volume q b :=
    (hf.pow 2).intervalIntegrable q b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  have ha_nn : 0 ≤ ∫ t in a..p, (f t) ^ 2 :=
    intervalIntegral.integral_nonneg hap (fun t _ => sq_nonneg _)
  have hb_nn : 0 ≤ ∫ t in q..b, (f t) ^ 2 :=
    intervalIntegral.integral_nonneg hqb (fun t _ => sq_nonneg _)
  linarith

private lemma poincare_L2_step {a b : ℝ} (hab : a < b)
    {v v' : ℝ → ℝ} (hv : Continuous v) (hv' : Continuous v')
    (hderiv : ∀ t, HasDerivAt v (v' t) t)
    (hzero : ∫ y in a..b, v y = 0) :
    ∫ x in a..b, (v x) ^ 2 ≤ ((b - a) ^ 2 / 6) * ∫ t in a..b, (v' t) ^ 2 := by
  set J : ℝ := ∫ t in a..b, (v' t) ^ 2
  have hpt : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, (v x - v y) ^ 2 ≤ |x - y| * J := by
    intro x hx y hy
    have hftc : ∫ t in y..x, v' t = v x - v y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hv'.intervalIntegrable y x)
    rcases le_total y x with hyx | hxy
    · rw [← hftc, abs_of_nonneg (sub_nonneg.mpr hyx)]
      calc (∫ t in y..x, v' t) ^ 2 ≤ (x - y) * ∫ t in y..x, (v' t) ^ 2 :=
            cs_intervalIntegral hyx hv'
        _ ≤ (x - y) * J :=
            mul_le_mul_of_nonneg_left (integral_sq_subinterval hv' hy.1 hyx hx.2)
              (sub_nonneg.mpr hyx)
    · have hftc' : ∫ t in x..y, v' t = v y - v x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hderiv t) (hv'.intervalIntegrable x y)
      rw [show (v x - v y) ^ 2 = (v y - v x) ^ 2 by ring, ← hftc',
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      calc (∫ t in x..y, v' t) ^ 2 ≤ (y - x) * ∫ t in x..y, (v' t) ^ 2 :=
            cs_intervalIntegral hxy hv'
        _ ≤ (y - x) * J :=
            mul_le_mul_of_nonneg_left (integral_sq_subinterval hv' hx.1 hxy hy.2)
              (sub_nonneg.mpr hxy)
  have hinner : ∀ x ∈ Set.Icc a b,
      (b - a) * (v x) ^ 2 + ∫ y in a..b, (v y) ^ 2 ≤ (∫ y in a..b, |x - y|) * J := by
    intro x hx
    have hle : ∫ y in a..b, (v x - v y) ^ 2 ≤ ∫ y in a..b, |x - y| * J := by
      apply intervalIntegral.integral_mono_on (le_of_lt hab)
      · exact ((continuous_const.sub hv).pow 2).intervalIntegrable a b
      · exact ((continuous_abs.comp (continuous_const.sub continuous_id)).mul
          continuous_const).intervalIntegrable a b
      · exact hpt x hx
    have hlhs : ∫ y in a..b, (v x - v y) ^ 2 =
        (b - a) * (v x) ^ 2 + ∫ y in a..b, (v y) ^ 2 := by
      have hfun : (fun y => (v x - v y) ^ 2) =
          fun y => ((v x) ^ 2 - 2 * v x * v y) + (v y) ^ 2 := by
        ext y; ring
      rw [hfun]
      have h1 : IntervalIntegrable (fun _ : ℝ => (v x) ^ 2) MeasureTheory.volume a b :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable (fun y => 2 * v x * v y) MeasureTheory.volume a b :=
        (continuous_const.mul hv).intervalIntegrable a b
      have h3 : IntervalIntegrable (fun y => (v y) ^ 2) MeasureTheory.volume a b :=
        (hv.pow 2).intervalIntegrable a b
      rw [intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero]
    rw [hlhs, intervalIntegral.integral_mul_const] at hle
    exact hle
  have houter : ∫ x in a..b, ((b - a) * (v x) ^ 2 + ∫ y in a..b, (v y) ^ 2) ≤
      ∫ x in a..b, (∫ y in a..b, |x - y|) * J := by
    apply intervalIntegral.integral_mono_on (le_of_lt hab)
    · exact ((continuous_const.mul (hv.pow 2)).add continuous_const).intervalIntegrable a b
    · have hcont_abs : ContinuousOn (fun x => (∫ y in a..b, |x - y|) * J) (Set.Icc a b) := by
        have hcont_poly : ContinuousOn (fun x => (((x - a) ^ 2 + (b - x) ^ 2) / 2) * J)
            (Set.Icc a b) := by fun_prop
        apply hcont_poly.congr
        intro x hx
        dsimp only
        rw [integral_abs_sub hx.1 hx.2]
      exact hcont_abs.intervalIntegrable_of_Icc (le_of_lt hab)
    · exact hinner
  have hlhs_outer : ∫ x in a..b, ((b - a) * (v x) ^ 2 + ∫ y in a..b, (v y) ^ 2) =
      2 * (b - a) * ∫ x in a..b, (v x) ^ 2 := by
    have h1 : IntervalIntegrable (fun x => (b - a) * (v x) ^ 2) MeasureTheory.volume a b :=
      (continuous_const.mul (hv.pow 2)).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun _ : ℝ => ∫ y in a..b, (v y) ^ 2) MeasureTheory.volume a b :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrhs_outer : ∫ x in a..b, (∫ y in a..b, |x - y|) * J = (b - a) ^ 3 / 3 * J := by
    rw [intervalIntegral.integral_mul_const, double_integral_abs_sub (le_of_lt hab)]
  rw [hlhs_outer, hrhs_outer] at houter
  have hpos : 0 < 2 * (b - a) := by linarith
  have hdiv : 2 * (b - a) * (∫ x in a..b, (v x) ^ 2) ≤
      2 * (b - a) * (((b - a) ^ 2 / 6) * J) := by
    calc 2 * (b - a) * (∫ x in a..b, (v x) ^ 2) ≤ (b - a) ^ 3 / 3 * J := houter
      _ = 2 * (b - a) * (((b - a) ^ 2 / 6) * J) := by ring
  exact le_of_mul_le_mul_left hdiv hpos

private lemma part2 (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hmom : HasZeroMoments m a b u) :
    ∀ j ≤ m,
      sobolevL2SeminormSq j a b u ≤
        ((b - a) ^ 2 / 6) ^ (m - j) * sobolevL2SeminormSq m a b u := by
  suffices ∀ d : ℕ, ∀ j : ℕ, j ≤ m → m - j = d →
      sobolevL2SeminormSq j a b u ≤
        ((b - a) ^ 2 / 6) ^ d * sobolevL2SeminormSq m a b u by
    intro j hj
    exact this (m - j) j hj rfl
  intro d
  induction d with
  | zero =>
    intro j hj hdj
    have hjm : j = m := by omega
    subst hjm
    simp
  | succ d ih =>
    intro j hj hdj
    have hjm : j < m := by omega
    have hj1 : j + 1 ≤ m := by omega
    have hdj1 : m - (j + 1) = d := by omega
    have hstep : sobolevL2SeminormSq j a b u ≤
        ((b - a) ^ 2 / 6) * sobolevL2SeminormSq (j + 1) a b u :=
      poincare_L2_step hab
        (contDiff_continuous_iteratedDeriv hu hj)
        (contDiff_continuous_iteratedDeriv hu hj1)
        (contDiff_hasDerivAt_iteratedDeriv hu hjm)
        (hmom j hjm)
    have hprev := ih (j + 1) hj1 hdj1
    have hfac_nn : 0 ≤ (b - a) ^ 2 / 6 := div_nonneg (sq_nonneg _) (by norm_num)
    calc sobolevL2SeminormSq j a b u
        ≤ ((b - a) ^ 2 / 6) * sobolevL2SeminormSq (j + 1) a b u := hstep
      _ ≤ ((b - a) ^ 2 / 6) * (((b - a) ^ 2 / 6) ^ d * sobolevL2SeminormSq m a b u) :=
          mul_le_mul_of_nonneg_left hprev hfac_nn
      _ = ((b - a) ^ 2 / 6) ^ (d + 1) * sobolevL2SeminormSq m a b u := by rw [pow_succ']; ring

private lemma integral_abs_subinterval {a b p q : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hap : a ≤ p) (_hpq : p ≤ q) (hqb : q ≤ b) :
    ∫ t in p..q, |f t| ≤ ∫ t in a..b, |f t| := by
  have h1 : IntervalIntegrable (fun t => |f t|) MeasureTheory.volume a p :=
    (continuous_abs.comp hf).intervalIntegrable a p
  have h2 : IntervalIntegrable (fun t => |f t|) MeasureTheory.volume p q :=
    (continuous_abs.comp hf).intervalIntegrable p q
  have h3 : IntervalIntegrable (fun t => |f t|) MeasureTheory.volume q b :=
    (continuous_abs.comp hf).intervalIntegrable q b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  have ha_nn : 0 ≤ ∫ t in a..p, |f t| :=
    intervalIntegral.integral_nonneg hap (fun t _ => abs_nonneg _)
  have hb_nn : 0 ≤ ∫ t in q..b, |f t| :=
    intervalIntegral.integral_nonneg hqb (fun t _ => abs_nonneg _)
  linarith

private lemma poincare_L1_step {a b : ℝ} (hab : a < b)
    {v v' : ℝ → ℝ} (hv : Continuous v) (hv' : Continuous v')
    (hderiv : ∀ t, HasDerivAt v (v' t) t)
    (hzero : ∫ y in a..b, v y = 0) :
    ∫ x in a..b, |v x| ≤ (b - a) * ∫ t in a..b, |v' t| := by
  set L : ℝ := ∫ t in a..b, |v' t|
  have hpt : ∀ x ∈ Set.Icc a b, |v x| ≤ L := by
    intro x hx
    rw [avg_diff_identity hab hv hzero x, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hab)]
    have hle1 : |∫ y in a..b, (v x - v y)| ≤ ∫ y in a..b, |v x - v y| :=
      intervalIntegral.abs_integral_le_integral_abs (le_of_lt hab)
    have hdiff : ∀ y ∈ Set.Icc a b, |v x - v y| ≤ L := by
      intro y hy
      rcases le_total y x with hyx | hxy
      · have hftc : ∫ t in y..x, v' t = v x - v y :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hderiv t) (hv'.intervalIntegrable y x)
        rw [← hftc]
        calc |∫ t in y..x, v' t| ≤ ∫ t in y..x, |v' t| :=
              intervalIntegral.abs_integral_le_integral_abs hyx
          _ ≤ L := integral_abs_subinterval hv' hy.1 hyx hx.2
      · have hftc : ∫ t in x..y, v' t = v y - v x :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hderiv t) (hv'.intervalIntegrable x y)
        rw [abs_sub_comm, ← hftc]
        calc |∫ t in x..y, v' t| ≤ ∫ t in x..y, |v' t| :=
              intervalIntegral.abs_integral_le_integral_abs hxy
          _ ≤ L := integral_abs_subinterval hv' hx.1 hxy hy.2
    have hle2 : ∫ y in a..b, |v x - v y| ≤ ∫ _ in a..b, L := by
      apply intervalIntegral.integral_mono_on (le_of_lt hab)
      · exact (continuous_abs.comp (continuous_const.sub hv)).intervalIntegrable a b
      · exact intervalIntegrable_const
      · exact hdiff
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
    have hle3 : (b - a)⁻¹ * |∫ y in a..b, (v x - v y)| ≤ (b - a)⁻¹ * ((b - a) * L) :=
      mul_le_mul_of_nonneg_left (le_trans hle1 hle2) (inv_nonneg.mpr (le_of_lt (sub_pos.mpr hab)))
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have hsimp : (b - a)⁻¹ * ((b - a) * L) = L := by field_simp [hne]
    linarith
  calc ∫ x in a..b, |v x| ≤ ∫ _ in a..b, L := by
        apply intervalIntegral.integral_mono_on (le_of_lt hab)
        · exact (continuous_abs.comp hv).intervalIntegrable a b
        · exact intervalIntegrable_const
        · exact hpt
    _ = (b - a) * L := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma part3 (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (m : ℕ) u) (hmom : HasZeroMoments m a b u) :
    ∀ j ≤ m,
      sobolevL1Seminorm j a b u ≤
        (b - a) ^ (m - j) * sobolevL1Seminorm m a b u := by
  suffices ∀ d : ℕ, ∀ j : ℕ, j ≤ m → m - j = d →
      sobolevL1Seminorm j a b u ≤
        (b - a) ^ d * sobolevL1Seminorm m a b u by
    intro j hj
    exact this (m - j) j hj rfl
  intro d
  induction d with
  | zero =>
    intro j hj hdj
    have hjm : j = m := by omega
    subst hjm
    simp
  | succ d ih =>
    intro j hj hdj
    have hjm : j < m := by omega
    have hj1 : j + 1 ≤ m := by omega
    have hdj1 : m - (j + 1) = d := by omega
    have hstep : sobolevL1Seminorm j a b u ≤
        (b - a) * sobolevL1Seminorm (j + 1) a b u :=
      poincare_L1_step hab
        (contDiff_continuous_iteratedDeriv hu hj)
        (contDiff_continuous_iteratedDeriv hu hj1)
        (contDiff_hasDerivAt_iteratedDeriv hu hjm)
        (hmom j hjm)
    have hprev := ih (j + 1) hj1 hdj1
    calc sobolevL1Seminorm j a b u
        ≤ (b - a) * sobolevL1Seminorm (j + 1) a b u := hstep
      _ ≤ (b - a) * ((b - a) ^ d * sobolevL1Seminorm m a b u) :=
          mul_le_mul_of_nonneg_left hprev (le_of_lt (sub_pos.mpr hab))
      _ = (b - a) ^ (d + 1) * sobolevL1Seminorm m a b u := by rw [pow_succ']; ring

private lemma part4 (d m : ℕ) (hm : 1 ≤ m) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (G : Set (Fin d → ℝ))
    (hdiam : ∀ x ∈ G, ∀ y ∈ G, euclidDistSq x y ≤ R ^ 2)
    (u : (Fin d → ℝ) → ℝ)
    (hu : ∀ x ∈ G, ∀ y ∈ G,
      ContDiffOn ℝ (m : ℕ) (fun t => u (lineSegment y x t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv m (fun s => u (lineSegment y x s)) t| ≤
          M * (Real.sqrt (euclidDistSq x y)) ^ m) :
    ∀ x ∈ G, ∀ y ∈ G,
      |u x - taylorWithinEval (fun t => u (lineSegment y x t))
          (m - 1) (Set.Icc 0 1) 0 1| ≤
        M * R ^ m / (m.factorial : ℝ) := by
  intro x hx y hy
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hseg1 : lineSegment y x 1 = x := by
    ext i; simp [lineSegment]
  set g : ℝ → ℝ := fun t => u (lineSegment y x t)
  have hg_cd : ContDiffOn ℝ ((n : ℕ) + 1 : ℕ) g (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hu x hx y hy).1
  have hrem := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := 1) (x₀ := 0) (n := n)
    (by norm_num) (by exact_mod_cast hg_cd)
  rcases hrem with ⟨t', ht', heq⟩
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at heq
  rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht'
  have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht'.1, le_of_lt ht'.2⟩
  have hg1 : g 1 = u x := by dsimp only [g]; rw [hseg1]
  rw [hg1] at heq
  have hsub_eq : u x - taylorWithinEval g (n + 1 - 1) (Set.Icc 0 1) 0 1 =
      iteratedDeriv (n + 1) g t' / ((n + 1).factorial : ℝ) := by
    simpa using heq
  have hfac_abs : |((n + 1).factorial : ℝ)| = ((n + 1).factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
  rw [hsub_eq, abs_div, hfac_abs]
  have hdist : Real.sqrt (euclidDistSq x y) ≤ R := by
    have hsq : Real.sqrt (euclidDistSq x y) ≤ Real.sqrt (R ^ 2) :=
      Real.sqrt_le_sqrt (hdiam x hx y hy)
    simpa [Real.sqrt_sq hR] using hsq
  have hpow : (Real.sqrt (euclidDistSq x y)) ^ (n + 1) ≤ R ^ (n + 1) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist (n + 1)
  have hnum : |iteratedDeriv (n + 1) g t'| ≤ M * R ^ (n + 1) :=
    le_trans ((hu x hx y hy).2 t' ht'_Icc) (mul_le_mul_of_nonneg_left hpow hM)
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

private lemma iteratedDeriv_sub_of_contDiff : ∀ (n : ℕ) (f g : ℝ → ℝ),
    ContDiff ℝ (n : ℕ) f → ContDiff ℝ (n : ℕ) g →
    ∀ x : ℝ, iteratedDeriv n (fun y => f y - g y) x =
      iteratedDeriv n f x - iteratedDeriv n g x := by
  intro n
  induction n with
  | zero => intro f g _ _ x; simp
  | succ n ih =>
    intro f g hf hg x
    have hf' : ContDiff ℝ (n : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hg' : ContDiff ℝ (n : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_succ n)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y => f y - g y) =
        fun y => iteratedDeriv n f y - iteratedDeriv n g y :=
      funext (ih f g hf' hg')
    rw [heq]
    have h1 : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) x) x :=
      ((hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) x).hasDerivAt
    have h2 : HasDerivAt (iteratedDeriv n g) (deriv (iteratedDeriv n g) x) x :=
      ((hg.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) x).hasDerivAt
    exact (h1.sub h2).deriv

private lemma iteratedDeriv_add_of_contDiff : ∀ (n : ℕ) (f g : ℝ → ℝ),
    ContDiff ℝ (n : ℕ) f → ContDiff ℝ (n : ℕ) g →
    ∀ x : ℝ, iteratedDeriv n (fun y => f y + g y) x =
      iteratedDeriv n f x + iteratedDeriv n g x := by
  intro n
  induction n with
  | zero => intro f g _ _ x; simp
  | succ n ih =>
    intro f g hf hg x
    have hf' : ContDiff ℝ (n : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hg' : ContDiff ℝ (n : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_succ n)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y => f y + g y) =
        fun y => iteratedDeriv n f y + iteratedDeriv n g y :=
      funext (ih f g hf' hg')
    rw [heq]
    have h1 : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) x) x :=
      ((hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) x).hasDerivAt
    have h2 : HasDerivAt (iteratedDeriv n g) (deriv (iteratedDeriv n g) x) x :=
      ((hg.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) x).hasDerivAt
    exact (h1.add h2).deriv

private lemma iteratedDeriv_finset_sum {ι : Type*} [DecidableEq ι] (n : ℕ)
    (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ (n : ℕ) (f i)) :
    ∀ x : ℝ, iteratedDeriv n (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, iteratedDeriv n (f i) x := by
  induction s using Finset.induction_on with
  | empty =>
    intro x
    simp only [Finset.sum_empty]
    exact iteratedDeriv_const_zero
  | insert a s ha ih =>
    intro x
    have hfun : (fun y => ∑ i ∈ insert a s, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have hfa : ContDiff ℝ (n : ℕ) (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ (n : ℕ) (fun y => ∑ i ∈ s, f i y) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [iteratedDeriv_add_of_contDiff n (f a) (fun y => ∑ i ∈ s, f i y) hfa hfs x]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) x]

private lemma contDiff_monomial (c : ℝ) (r : ℕ) :
    ContDiff ℝ ⊤ (fun x : ℝ => c * x ^ r) :=
  contDiff_const.mul (contDiff_id.pow r)

private lemma iteratedDeriv_monomial_eq (c : ℝ) (r : ℕ) :
    ∀ x : ℝ, iteratedDeriv r (fun y : ℝ => c * y ^ r) x = c * (r.factorial : ℝ) := by
  induction r generalizing c with
  | zero =>
    intro x; simp
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ']
    have hd : deriv (fun y : ℝ => c * y ^ (r + 1)) =
        fun y : ℝ => (c * ((r + 1 : ℕ) : ℝ)) * y ^ r := by
      ext y
      have h1 : HasDerivAt (fun t : ℝ => c * t ^ (r + 1))
          (c * (((r + 1 : ℕ) : ℝ) * y ^ r)) y := by
        simpa using (hasDerivAt_pow (r + 1) y).const_mul c
      rw [h1.deriv]
      ring
    rw [hd, ih (c * ((r + 1 : ℕ) : ℝ)) x, Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma iteratedDeriv_monomial_gt (c : ℝ) (r k : ℕ) (h : r < k) :
    ∀ x : ℝ, iteratedDeriv k (fun y : ℝ => c * y ^ r) x = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = r + 1 + d := ⟨k - r - 1, by omega⟩
  clear h
  induction d with
  | zero =>
    intro x
    rw [add_zero, iteratedDeriv_succ]
    have hconst : iteratedDeriv r (fun y : ℝ => c * y ^ r) =
        fun _ : ℝ => c * (r.factorial : ℝ) := by
      ext y; exact iteratedDeriv_monomial_eq c r y
    rw [hconst, deriv_const]
  | succ d ih =>
    intro x
    rw [show r + 1 + (d + 1) = (r + 1 + d) + 1 by omega, iteratedDeriv_succ]
    have h0 : iteratedDeriv (r + 1 + d) (fun y : ℝ => c * y ^ r) = fun _ => 0 := by
      ext y; exact ih y
    rw [h0, deriv_const]

private lemma isPolyDegLt_contDiff {m : ℕ} {q : ℝ → ℝ} (hq : IsPolyDegLt m q) :
    ContDiff ℝ ⊤ q := by
  rcases hq with ⟨c, hq⟩
  have hfun : q = fun x : ℝ => ∑ i : Fin m, c i * x ^ (i : ℕ) := funext hq
  rw [hfun]
  exact ContDiff.sum fun i _ => contDiff_monomial (c i) (i : ℕ)

private lemma isPolyDegLt_iteratedDeriv_zero {m : ℕ} {q : ℝ → ℝ} (hq : IsPolyDegLt m q)
    {k : ℕ} (hk : m ≤ k) (x : ℝ) :
    iteratedDeriv k q x = 0 := by
  rcases hq with ⟨c, hq⟩
  have hfun : q = fun y : ℝ => ∑ i : Fin m, c i * y ^ (i : ℕ) := funext hq
  rw [hfun]
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ContDiff ℝ (k : ℕ) (fun y : ℝ => c i * y ^ (i : ℕ)) := fun i _ =>
    (contDiff_monomial (c i) (i : ℕ)).of_le le_top
  rw [iteratedDeriv_finset_sum k Finset.univ (fun i y => c i * y ^ (i : ℕ)) hcd x]
  apply Finset.sum_eq_zero
  intro i _
  exact iteratedDeriv_monomial_gt (c i) (i : ℕ) k (lt_of_lt_of_le i.isLt hk) x

private lemma isPolyDegLt_add_monomial {m : ℕ} {q : ℝ → ℝ} (hq : IsPolyDegLt m q) (c_top : ℝ) :
    IsPolyDegLt (m + 1) (fun x => c_top * x ^ m + q x) := by
  rcases hq with ⟨c, hq⟩
  refine ⟨Fin.snoc c c_top, ?_⟩
  intro x
  dsimp only
  rw [Fin.sum_univ_castSucc, hq x]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
  ring

private lemma morrey_projection_exists (a b : ℝ) (hab : a < b) :
    ∀ (m : ℕ) (u : ℝ → ℝ), ContDiff ℝ (m : ℕ) u →
      ∃ q : ℝ → ℝ, IsPolyDegLt m q ∧
        ContDiff ℝ (m : ℕ) (fun x => u x - q x) ∧
        HasZeroMoments m a b (fun x => u x - q x) ∧
        ∀ x : ℝ, iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x := by
  intro m
  induction m with
  | zero =>
    intro u hu
    refine ⟨fun _ => 0, ⟨fun i => Fin.elim0 i, fun _ => by simp⟩, ?_, ?_, ?_⟩
    · simpa using hu
    · intro k hk; omega
    · intro x; simp
  | succ m ih =>
    intro u hu
    let c_top : ℝ := (∫ x in a..b, iteratedDeriv m u x) / ((b - a) * (m.factorial : ℝ))
    let p_top : ℝ → ℝ := fun x => c_top * x ^ m
    let w : ℝ → ℝ := fun x => u x - p_top x
    have hp_cd : ContDiff ℝ ⊤ p_top := contDiff_monomial c_top m
    have hw_cd_succ : ContDiff ℝ ((m + 1 : ℕ) : ℕ) w :=
      hu.sub (hp_cd.of_le le_top)
    have hw_cd : ContDiff ℝ (m : ℕ) w :=
      hw_cd_succ.of_le (by exact_mod_cast Nat.le_succ m)
    obtain ⟨q0, hq0_poly, _, hq0_mom, _⟩ := ih w hw_cd
    let q : ℝ → ℝ := fun x => p_top x + q0 x
    have hq_poly : IsPolyDegLt (m + 1) q := isPolyDegLt_add_monomial hq0_poly c_top
    have hq_cd : ContDiff ℝ ⊤ q := isPolyDegLt_contDiff hq_poly
    have huq_eq : (fun x => u x - q x) = fun x => w x - q0 x := by
      ext x; dsimp only [w, q]; ring
    have huq_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ) (fun x => u x - q x) :=
      hu.sub (hq_cd.of_le le_top)
    have hq0_cd : ContDiff ℝ ⊤ q0 := isPolyDegLt_contDiff hq0_poly
    refine ⟨q, hq_poly, huq_cd, ?_, ?_⟩
    · intro k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | hkeq
      · rw [huq_eq]
        exact hq0_mom k hkm
      · rw [hkeq]
        have hderiv_m : ∀ x : ℝ, iteratedDeriv m (fun y => u y - q y) x =
            iteratedDeriv m u x - c_top * (m.factorial : ℝ) := by
          intro x
          rw [huq_eq]
          have h1 : iteratedDeriv m (fun y => w y - q0 y) x =
              iteratedDeriv m w x - iteratedDeriv m q0 x :=
            iteratedDeriv_sub_of_contDiff m w q0 hw_cd (hq0_cd.of_le le_top) x
          have h2 : iteratedDeriv m w x =
              iteratedDeriv m u x - iteratedDeriv m p_top x :=
            iteratedDeriv_sub_of_contDiff m u p_top
              (hu.of_le (by exact_mod_cast Nat.le_succ m)) (hp_cd.of_le le_top) x
          rw [h1, h2, isPolyDegLt_iteratedDeriv_zero hq0_poly le_rfl x, sub_zero,
            iteratedDeriv_monomial_eq c_top m x]
        have hcongr : ∫ x in a..b, iteratedDeriv m (fun y => u y - q y) x =
            ∫ x in a..b, (iteratedDeriv m u x - c_top * (m.factorial : ℝ)) := by
          apply intervalIntegral.integral_congr
          intro x _; exact hderiv_m x
        rw [hcongr]
        have hint_u : IntervalIntegrable (iteratedDeriv m u) MeasureTheory.volume a b :=
          (contDiff_continuous_iteratedDeriv hu (Nat.le_succ m)).intervalIntegrable a b
        rw [intervalIntegral.integral_sub hint_u intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [c_top]
        have hne1 : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
        have hne2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hne1, hne2]
        ring
    · intro x
      have h1 : iteratedDeriv (m + 1) (fun y => u y - q y) x =
          iteratedDeriv (m + 1) u x - iteratedDeriv (m + 1) q x :=
        iteratedDeriv_sub_of_contDiff (m + 1) u q hu (hq_cd.of_le le_top) x
      rw [h1, isPolyDegLt_iteratedDeriv_zero hq_poly le_rfl x, sub_zero]

private lemma part5 (a b : ℝ) (hab : a < b) (m : ℕ) (u : ℝ → ℝ) (hu : ContDiff ℝ (m : ℕ) u) :
    (∃ q : ℝ → ℝ, IsPolyDegLt m q ∧
      ContDiff ℝ (m : ℕ) (fun x => u x - q x) ∧
      HasZeroMoments m a b (fun x => u x - q x) ∧
      ∀ x : ℝ,
        iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x) ∧
    (∀ (F : (ℝ → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
      (∀ (v q : ℝ → ℝ), IsPolyDegLt m q → F (fun x => v x - q x) = F v) →
      (∀ v : ℝ → ℝ, ContDiff ℝ (m : ℕ) v →
        |F v| ≤ K * ∑ j ∈ Finset.range (m + 1),
          Real.sqrt (sobolevL2SeminormSq j a b v)) →
      |F u| ≤ K *
        (∑ j ∈ Finset.range (m + 1),
          Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j))) *
        Real.sqrt (sobolevL2SeminormSq m a b u)) := by
  have hproj := morrey_projection_exists a b hab m u hu
  refine ⟨hproj, ?_⟩
  intro F K hK hvan hbd
  rcases hproj with ⟨q, hq_poly, huq_cd, huq_mom, huq_top⟩
  rw [← hvan u q hq_poly]
  have hstep1 := hbd (fun x => u x - q x) huq_cd
  have htop_eq : sobolevL2SeminormSq m a b (fun x => u x - q x) = sobolevL2SeminormSq m a b u := by
    unfold sobolevL2SeminormSq
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [huq_top x]
  have hsum_le :
      (∑ j ∈ Finset.range (m + 1), Real.sqrt (sobolevL2SeminormSq j a b (fun x => u x - q x))) ≤
      (∑ j ∈ Finset.range (m + 1), Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j))) *
        Real.sqrt (sobolevL2SeminormSq m a b u) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hL2 := part2 a b hab m (fun x => u x - q x) huq_cd huq_mom j hjm
    rw [htop_eq] at hL2
    have hfac_nn : 0 ≤ ((b - a) ^ 2 / 6) ^ (m - j) :=
      pow_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (m - j)
    calc Real.sqrt (sobolevL2SeminormSq j a b (fun x => u x - q x))
        ≤ Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j) * sobolevL2SeminormSq m a b u) :=
          Real.sqrt_le_sqrt hL2
      _ = Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j)) * Real.sqrt (sobolevL2SeminormSq m a b u) :=
          Real.sqrt_mul hfac_nn _
  calc |F (fun x => u x - q x)|
      ≤ K * ∑ j ∈ Finset.range (m + 1),
          Real.sqrt (sobolevL2SeminormSq j a b (fun x => u x - q x)) := hstep1
    _ ≤ K * ((∑ j ∈ Finset.range (m + 1),
          Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j))) *
          Real.sqrt (sobolevL2SeminormSq m a b u)) :=
        mul_le_mul_of_nonneg_left hsum_le hK
    _ = K * (∑ j ∈ Finset.range (m + 1),
          Real.sqrt (((b - a) ^ 2 / 6) ^ (m - j))) *
          Real.sqrt (sobolevL2SeminormSq m a b u) := by ring

private theorem main_proved : type_of% @OMA.S_mo_206512.main :=
  ⟨⟨part1_bound, part1_sharp⟩, part2, part3, part4, part5⟩

end

end OMA.P_mo_206512

theorem OMA.solution : type_of% @OMA.S_mo_206512.main :=
  OMA.P_mo_206512.main_proved
