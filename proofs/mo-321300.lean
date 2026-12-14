import OMAStatements.S_mo_321300

/- Crux. For every real a with 0 ≤ 1 + a and every real z with 0 < z < 1,
  sqrt(1 - z) * ordinaryHypergeometric (1/2) (1+a) (3/2) (1-z)
    = ∫ t in 0..sqrt(1-z), (1-t²)^(-1-a).
  This is the Euler integral in Zhou's answer, before substituting v = 1-t². -/

open Filter Asymptotics Set MeasureTheory
open scoped Topology Interval

namespace Mo321300

private noncomputable def coeff (a : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval a / (n.factorial : ℝ)

private theorem coeff_eq_multichoose (a : ℝ) (n : ℕ) :
    coeff a n = Ring.multichoose a n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  simp only [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rw [coeff, ← h]
  field_simp

private theorem coeff_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ coeff a n := by
  apply div_nonneg _ (by positivity)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private theorem binomial_hasSum (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => coeff a n * x ^ n) ((1 - x) ^ (-a)) := by
  have hm : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm,
      ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    simpa using hx
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ← Ring.multichoose_eq, ← coeff_eq_multichoose, sub_zero, Real.rpow_neg
      (sub_nonneg.mpr ((le_abs_self x).trans hx.le)), one_div] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hm

private theorem integral_hasSum_nonneg {a b : ℝ} (hab : a ≤ b)
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, Measurable (F n)) (hfi : IntervalIntegrable f volume a b)
    (hpos : ∀ n x, x ∈ Ioo a b → 0 ≤ F n x)
    (hs : ∀ x ∈ Ioo a b, HasSum (fun n => F n x) (f x)) :
    HasSum (fun n => ∫ x in a..b, F n x) (∫ x in a..b, f x) := by
  have hI : ∀ᵐ x : ℝ, x ∈ Ι a b → x ∈ Ioo a b := by
    rw [uIoc_of_le hab]
    have hb : ∀ᵐ x : ℝ, x ∉ ({b} : Set ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hb] with x hxb hx
    simp only [mem_singleton_iff] at hxb
    exact ⟨hx.1, hx.2.lt_of_ne hxb⟩
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n x => F n x)
    (fun n => (hF n).aestronglyMeasurable)
  · exact fun n => hI.mono fun x hx hx' => le_of_eq (Real.norm_of_nonneg (hpos n x (hx hx')))
  · exact hI.mono fun x hx hx' => (hs x (hx hx')).summable
  · apply hfi.congr_uIoo
    rw [uIoo_of_le hab]
    exact fun x hx => (hs x hx).tsum_eq.symm
  · exact hI.mono fun x hx hx' => hs x (hx hx')

private theorem poch_ratio (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) * (2 * (n : ℝ) + 1) =
      (ascPochhammer ℝ n).eval (3 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← ih, Nat.cast_succ]
    ring

private theorem euler_integral (a : ℝ) (ha : 0 ≤ 1 + a) {z : ℝ}
    (hz : 0 < z) (hz' : z < 1) :
    Real.sqrt (1 - z) * ordinaryHypergeometric (1 / 2 : ℝ) (1 + a) (3 / 2) (1 - z) =
      ∫ t in 0..Real.sqrt (1 - z), (1 - t ^ (2 : ℕ)) ^ (-1 - a) := by
  let u := Real.sqrt (1 - z)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have hut : ∀ t ∈ Icc 0 u, |t ^ (2 : ℕ)| < 1 := by
    intro t ht
    rw [abs_of_nonneg (sq_nonneg _)]
    calc
      t ^ (2 : ℕ) ≤ u ^ 2 := pow_le_pow_left₀ ht.1 ht.2 _
      _ < 1 := by rw [hu2]; linarith
  have hf : ContinuousOn (fun t : ℝ => (1 - t ^ (2 : ℕ)) ^ (-1 - a)) (Icc 0 u) := by
    refine (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const ?_
    intro t ht
    exact Or.inl (sub_ne_zero.mpr (ne_of_gt ((le_abs_self _).trans_lt (hut t ht))))
  have hs := integral_hasSum_nonneg (a := 0) (b := u) hu
    (F := fun n t => coeff (1 + a) n * (t ^ (2 : ℕ)) ^ n)
    (fun n => by fun_prop)
    (hf.intervalIntegrable_of_Icc hu)
    (fun n t _ => mul_nonneg (coeff_nonneg ha n) (by positivity))
    (fun t ht => by
      simpa only [show -1 - a = -(1 + a) by ring] using
        binomial_hasSum (1 + a) (hut t ⟨ht.1.le, ht.2.le⟩))
  rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left, ← hs.tsum_eq]
  apply tsum_congr
  intro n
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul, ← pow_mul]
  rw [integral_pow]
  simp only [zero_pow (show 2 * n + 1 ≠ 0 by omega), sub_zero, pow_succ, pow_mul, hu2,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← poch_ratio]
  have hp : (ascPochhammer ℝ n).eval (1 / 2) ≠ 0 := by
    apply (not_congr (ascPochhammer_eval_eq_zero_iff n (1 / 2 : ℝ))).mpr
    push_neg
    intro k hk
    have : 0 ≤ (k : ℝ) := by positivity
    linarith
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hm : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [coeff]
  field_simp
  <;> ring

private noncomputable def weighted (a : ℝ) (n : ℕ) : ℝ :=
  coeff (1 / 2) n / ((n : ℝ) - a)

private noncomputable def resonance (a : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) = a then coeff (1 / 2) n else 0

/- Multiply the binomial series at v = 1 - t² by t * v^(-1-a).
   Each monomial then integrates by the substitution v = 1 - t². -/
private theorem euler_series (a : ℝ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum
      (fun n => weighted a n * (1 - z ^ ((n : ℝ) - a)) - resonance a n * Real.log z)
      (2 * ∫ t in 0..Real.sqrt (1 - z), (1 - t ^ (2 : ℕ)) ^ (-1 - a)) := by
  let u := Real.sqrt (1 - z)
  let v := fun t : ℝ => 1 - t ^ (2 : ℕ)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have hv : ∀ t ∈ Icc 0 u, z ≤ v t := by
    intro t ht
    have ht2 := pow_le_pow_left₀ ht.1 ht.2 2
    dsimp [v]
    linarith
  have hf : ContinuousOn (fun t : ℝ => v t ^ (-1 - a)) (Icc 0 u) := by
    refine (show Continuous v by dsimp [v]; fun_prop).continuousOn.rpow_const ?_
    intro t ht
    exact Or.inl (hz.trans_le (hv t ht)).ne'
  let F := fun (n : ℕ) (t : ℝ) => coeff (1 / 2) n * t * v t ^ ((n : ℝ) - 1 - a)
  have hs : ∀ t ∈ Ioo 0 u, HasSum (fun n => F n t) (v t ^ (-1 - a)) := by
    intro t ht
    have hvp := hz.trans_le (hv t ⟨ht.1.le, ht.2.le⟩)
    have hv1 : v t < 1 := by
      dsimp [v]
      have := sq_pos_of_pos ht.1
      linarith
    have H := (binomial_hasSum (1 / 2) (show |v t| < 1 by rwa [abs_of_pos hvp])).mul_left
      (t * v t ^ (-1 - a))
    have hroot : (1 - v t) ^ (-(1 / 2) : ℝ) = t⁻¹ := by
      dsimp [v]
      rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
      norm_num [Real.rpow_neg_one]
    rw [hroot, mul_right_comm, mul_inv_cancel₀ ht.1.ne', one_mul] at H
    have heq : (fun n : ℕ => F n t) =
        (fun n : ℕ => (t * v t ^ (-1 - a)) * (coeff (1 / 2) n * v t ^ n)) := by
      funext n
      dsimp [F]
      rw [show (n : ℝ) - 1 - a = (n : ℝ) + (-1 - a) by ring,
        Real.rpow_add hvp, Real.rpow_natCast]
      ring
    rw [heq]
    exact H
  have HI := (integral_hasSum_nonneg (a := 0) (b := u) hu (F := F)
    (fun n => by dsimp [F, v]; fun_prop)
    (hf.intervalIntegrable_of_Icc hu)
    (fun n t ht =>
      mul_nonneg (mul_nonneg (coeff_nonneg (by norm_num) _) ht.1.le)
        (Real.rpow_nonneg (hz.le.trans (hv t ⟨ht.1.le, ht.2.le⟩)) _))
    hs).mul_left 2
  suffices hterm : ∀ n : ℕ,
      weighted a n * (1 - z ^ ((n : ℝ) - a)) - resonance a n * Real.log z =
        2 * ∫ t in 0..u, F n t by
    simpa only [hterm, v, u] using HI
  intro n
  let g := fun x : ℝ => x ^ ((n : ℝ) - 1 - a)
  have hc : (∫ t in 0..u, (-2 * t) * g (v t)) = ∫ x in 1..z, g x := by
    have H := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := u)
      (f := v) (f' := fun t : ℝ => -2 * t) (g := g)
      (fun t _ => by
        dsimp [v]
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2) using 1 <;> first | rfl | simp | ring)
      (by fun_prop)
      (by
        apply continuousOn_id.rpow_const
        rintro _ ⟨t, ht, rfl⟩
        rw [uIcc_of_le hu] at ht
        exact Or.inl (hz.trans_le (hv t ht)).ne')
    simpa only [smul_eq_mul, Function.comp_apply, show v 0 = 1 by simp [v],
      show v u = z by dsimp [v]; rw [hu2]; ring] using H
  have hi : 2 * (∫ t in 0..u, F n t) = coeff (1 / 2) n * ∫ x in z..1, g x := by
    calc
      _ = -coeff (1 / 2) n * (∫ t in 0..u, (-2 * t) * g (v t)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1
        ext t
        dsimp [F, g]
        ring
      _ = _ := by rw [hc, intervalIntegral.integral_symm (a := z) (b := 1)]; ring
  rw [hi]
  by_cases he : (n : ℝ) = a
  · have he' : (n : ℝ) - 1 - a = -1 := by linarith
    have hg : g = (fun x : ℝ => x⁻¹) := by
      funext x
      dsimp [g]
      rw [he', Real.rpow_neg_one]
    simp only [hg, weighted, resonance, if_pos he, if_true, he, sub_self, div_zero, zero_mul,
      zero_sub, integral_inv_of_pos hz zero_lt_one, Real.log_div one_ne_zero hz.ne', Real.log_one]
    ring
  · have hn : (n : ℝ) - 1 - a ≠ -1 := by intro h; apply he; linarith
    have hzero : (0 : ℝ) ∉ [[z, 1]] := by
      rw [uIcc_of_le hz'.le]
      exact fun hx => hz.not_ge hx.1
    simp only [weighted, resonance, if_neg he, zero_mul, sub_zero, g]
    rw [integral_rpow (Or.inr ⟨hn, hzero⟩), Real.one_rpow,
      show (n : ℝ) - 1 - a + 1 = (n : ℝ) - a by ring]
    ring

private theorem weighted_summable (a : ℝ) : Summable (weighted a) := by
  have H := (euler_series a (z := 1 / 2) (by norm_num) (by norm_num)).summable.mul_left 2
  refine H.of_norm_bounded_eventually_nat ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (a + 1)] with n hn
  have hna : 1 ≤ (n : ℝ) - a := by linarith
  have he : (n : ℝ) ≠ a := by intro h; linarith
  have hw : 0 ≤ weighted a n := div_nonneg (coeff_nonneg (by norm_num) n) (by linarith)
  have hp : (1 / 2 : ℝ) ^ ((n : ℝ) - a) ≤ 1 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hna
  rw [Real.norm_of_nonneg hw, resonance, if_neg he, zero_mul, sub_zero]
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hp)]

private theorem resonance_summable (a : ℝ) : Summable (resonance a) := by
  by_cases he : ∃ n : ℕ, (n : ℝ) = a
  · obtain ⟨n, rfl⟩ := he
    refine summable_of_ne_finset_zero (s := {n}) fun k hk => ?_
    have hkn : k ≠ n := by simpa using hk
    simp [resonance, hkn]
  · have hzero : resonance a = 0 := by
      funext n
      exact if_neg (fun hn => he ⟨n, hn⟩)
    rw [hzero]
    exact summable_zero

private theorem resonance_nat (m : ℕ) :
    (∑' n, resonance (m : ℝ) n) = coeff (1 / 2) m := by
  rw [tsum_eq_single m]
  · simp [resonance]
  · intro n hn
    simp [resonance, hn]

private theorem resonance_zero {a : ℝ} (h : ∀ n : ℕ, (n : ℝ) ≠ a) :
    (∑' n, resonance a n) = 0 := by
  simp [resonance, h]

private noncomputable def powerTail (a : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, weighted a (n + m) * z ^ (((n + m : ℕ) : ℝ) - a)

private theorem powerTail_summable_bound (a : ℝ) (m : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    Summable (fun n : ℕ => weighted a (n + m) * z ^ (((n + m : ℕ) : ℝ) - a)) ∧
      ‖powerTail a m z‖ ≤ (∑' n : ℕ, ‖weighted a (n + m)‖) * z ^ ((m : ℝ) - a) := by
  have hS : Summable (fun n : ℕ => ‖weighted a (n + m)‖) :=
    ((summable_nat_add_iff m).2 (weighted_summable a)).norm
  have hM := hS.mul_right (z ^ ((m : ℝ) - a))
  have hle (n : ℕ) :
      ‖weighted a (n + m) * z ^ (((n + m : ℕ) : ℝ) - a)‖ ≤
        ‖weighted a (n + m)‖ * z ^ ((m : ℝ) - a) := by
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_ge hz hz'
    simp only [Nat.cast_add]
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  have hsn : Summable (fun n : ℕ => ‖weighted a (n + m) * z ^ (((n + m : ℕ) : ℝ) - a)‖) :=
    hM.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hsn.of_norm, (norm_tsum_le_tsum_norm hsn).trans ?_⟩
  rw [← tsum_mul_right]
  exact hsn.tsum_le_tsum hle hM

private theorem euler_truncated (a : ℝ) (m : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    2 * (∫ t in 0..Real.sqrt (1 - z), (1 - t ^ (2 : ℕ)) ^ (-1 - a)) =
      (∑' n, weighted a n) - (∑' n, resonance a n) * Real.log z -
        (∑ k ∈ Finset.range m, weighted a k * z ^ ((k : ℝ) - a)) - powerTail a m z := by
  have hs : Summable (fun n : ℕ => weighted a n * z ^ ((n : ℝ) - a)) := by
    simpa only [Nat.add_zero] using (powerTail_summable_bound a 0 hz hz'.le).1
  have hsplit :
      (∑ k ∈ Finset.range m, weighted a k * z ^ ((k : ℝ) - a)) + powerTail a m z =
        (∑' n, weighted a n * z ^ ((n : ℝ) - a)) :=
    hs.sum_add_tsum_nat_add m
  have H := ((weighted_summable a).hasSum.sub hs.hasSum).sub
    ((resonance_summable a).hasSum.mul_right (Real.log z))
  have heq :
      (fun n : ℕ => weighted a n - weighted a n * z ^ ((n : ℝ) - a) -
          resonance a n * Real.log z) =
        (fun n : ℕ => weighted a n * (1 - z ^ ((n : ℝ) - a)) - resonance a n * Real.log z) := by
    funext n
    ring
  have H' := H
  rw [heq] at H'
  rw [← hsplit] at H'
  rw [(euler_series a hz hz').unique H']
  ring

private theorem coeff_succ (a : ℝ) (n : ℕ) :
    coeff a (n + 1) = coeff a n * (a + n) / (n + 1 : ℝ) := by
  rw [coeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, coeff]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem half_coeff_sq_bound (n : ℕ) :
    coeff (1 / 2) n ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hp : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
    rw [coeff_succ, Nat.cast_succ, div_pow, div_mul_eq_mul_div, div_le_iff₀ hp]
    have h : ((1 / 2 : ℝ) + n) ^ 2 * ((n : ℝ) + 1 + 1) ≤ ((n : ℝ) + 1) ^ 3 := by
      nlinarith
    calc
      (coeff (1 / 2) n * (1 / 2 + n)) ^ 2 * ((n : ℝ) + 1 + 1) =
          coeff (1 / 2) n ^ 2 * (((1 / 2 : ℝ) + n) ^ 2 * ((n : ℝ) + 1 + 1)) := by ring
      _ ≤ coeff (1 / 2) n ^ 2 * ((n : ℝ) + 1) ^ 3 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (coeff (1 / 2) n ^ 2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ 1 * ((n : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right ih (sq_nonneg _)

private theorem half_coeff_tendsto : Tendsto (coeff (1 / 2)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  have hL := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hN
  refine squeeze_zero (coeff_nonneg (by norm_num)) ?_ hL
  intro n
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs := half_coeff_sq_bound n
  have hsq : (coeff (1 / 2) n * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
    rwa [mul_pow, Real.sq_sqrt hn.le]
  have hprod : coeff (1 / 2) n * Real.sqrt ((n : ℝ) + 1) ≤ 1 := by
    nlinarith
  change coeff (1 / 2) n ≤ ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)
  rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, ← one_div]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hn)).2 hprod

private theorem nat_ne_half (n : ℕ) : (n : ℝ) ≠ 1 / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    simp only [Nat.cast_succ]
    have : 0 ≤ (n : ℝ) := by positivity
    linarith

private theorem nat_ne_threehalves (n : ℕ) : (n : ℝ) ≠ 3 / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    simpa [Nat.cast_succ, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num] using nat_ne_half n

/- The finite sums telescope at a = 1/2 and a = 3/2.
   Their boundary terms tend to zero, giving both exceptional cancellations. -/
private theorem half_partialSum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), weighted (1 / 2) k) = -2 * coeff (1 / 2) n := by
  induction n with
  | zero => norm_num [weighted, coeff]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, weighted, coeff_succ, Nat.cast_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnp : 0 ≤ (n : ℝ) := by positivity
    have hp : (n : ℝ) + 1 - 1 / 2 ≠ 0 := by linarith
    have hp' : 1 + (n : ℝ) * 2 ≠ 0 := by linarith
    field_simp [hn, hp]
    <;> ring_nf
    <;> field_simp [hp']
    <;> ring

private theorem threehalves_partialSum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), weighted (3 / 2) k) =
      -2 * coeff (1 / 2) n - (2 / 3) * weighted (1 / 2) n := by
  induction n with
  | zero => norm_num [weighted, coeff]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [weighted, coeff_succ, Nat.cast_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnp : 0 ≤ (n : ℝ) := by positivity
    have hm : (n : ℝ) - 1 / 2 ≠ 0 := sub_ne_zero.mpr (nat_ne_half n)
    rw [show (n : ℝ) + 1 - 3 / 2 = (n : ℝ) - 1 / 2 by ring,
      show (n : ℝ) + 1 - 1 / 2 = 1 / 2 + n by ring]
    have hp : (1 / 2 : ℝ) + n ≠ 0 := by linarith
    have hm' : -1 + (n : ℝ) * 2 ≠ 0 := by intro h; apply hm; linarith
    have hcancel := mul_inv_cancel₀ hm'
    field_simp [hn, hm, hp]
    <;> ring
    linear_combination coeff (1 / 2) n * hcancel

private theorem weighted_half_zero : (∑' n, weighted (1 / 2) n) = 0 := by
  have H := (weighted_summable (1 / 2)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h0 := half_coeff_tendsto.const_mul (-2)
  exact tendsto_nhds_unique H (by
    simpa only [mul_zero, Function.comp_def] using h0.congr (fun n => (half_partialSum n).symm))

private theorem weighted_threehalves_zero : (∑' n, weighted (3 / 2) n) = 0 := by
  have H := (weighted_summable (3 / 2)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hw : Tendsto (weighted (1 / 2)) atTop (𝓝 0) :=
    (weighted_summable (1 / 2)).tendsto_atTop_zero
  have h0 := (half_coeff_tendsto.const_mul (-2)).sub (hw.const_mul (2 / 3))
  exact tendsto_nhds_unique H (by
    simpa only [mul_zero, sub_zero, Function.comp_def] using h0.congr (fun n => (threehalves_partialSum n).symm))

open OMA.S_mo_321300

private noncomputable def alpha (q : ℝ) : ℝ := (1 - q)⁻¹

private noncomputable def zeta (b q r : ℝ) : ℝ := (b / r) ^ (1 - q)

private noncomputable def logCoeff (q : ℝ) : ℝ := ∑' n, resonance (alpha q) n

private noncomputable def powerTerm (b q r : ℝ) (n : ℕ) : ℝ :=
  b ^ ((1 - q) * (n : ℝ)) * coeff (1 / 2) n / (1 - (1 - q) * (n : ℝ)) *
    r ^ (1 - (1 - q) * (n : ℝ))

private theorem zeta_rpow {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (q e : ℝ) :
    zeta b q r ^ e = b ^ ((1 - q) * e) * r ^ (-((1 - q) * e)) := by
  rw [zeta, ← Real.rpow_mul (div_nonneg hb.le hr.le), Real.div_rpow hb.le hr.le,
    Real.rpow_neg hr.le, div_eq_mul_inv]

private theorem alpha_mul_sub {q : ℝ} (hq : q < 1) (n : ℕ) :
    (1 - q) * ((n : ℝ) - alpha q) = (1 - q) * (n : ℝ) - 1 := by
  rw [alpha, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hq.ne')]

private theorem weighted_scale {q : ℝ} (hq : q < 1) (n : ℕ) :
    (1 / (1 - q)) * weighted (alpha q) n =
      coeff (1 / 2) n / ((1 - q) * (n : ℝ) - 1) := by
  rw [weighted, div_mul_div_comm, one_mul, alpha_mul_sub hq]

private theorem constant_scale (b : ℝ) {q : ℝ} (hq : q < 1) :
    (b / (1 - q)) * (∑' n, weighted (alpha q) n) = constantTerm b q := by
  rw [constantTerm, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [show b / (1 - q) = b * (1 / (1 - q)) by ring, mul_assoc, weighted_scale hq,
    coeff, div_div]

private theorem power_scale {b q r : ℝ} (hb : 0 < b) (hq : q < 1) (hr : 0 < r) (n : ℕ) :
    -(b / (1 - q)) * (weighted (alpha q) n * zeta b q r ^ ((n : ℝ) - alpha q)) =
      powerTerm b q r n := by
  rw [zeta_rpow hb hr, alpha_mul_sub hq, neg_sub]
  have hbpow : b * b ^ ((1 - q) * (n : ℝ) - 1) = b ^ ((1 - q) * (n : ℝ)) := by
    calc
      _ = b ^ (1 : ℝ) * b ^ ((1 - q) * (n : ℝ) - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb]; congr 1; ring
  have hneg : -(1 / (1 - q) * weighted (alpha q) n) =
      coeff (1 / 2) n / (1 - (1 - q) * (n : ℝ)) := by
    rw [weighted_scale hq, ← neg_sub ((1 - q) * (n : ℝ)) 1, div_neg]
  calc
    _ = -(1 / (1 - q) * weighted (alpha q) n) *
        (b * b ^ ((1 - q) * (n : ℝ) - 1)) * r ^ (1 - (1 - q) * (n : ℝ)) := by ring
    _ = _ := by rw [hbpow, hneg, powerTerm]; ring

private theorem rho_truncated {b q r : ℝ} (hb : 0 < b) (hq : q < 1) (hr : b < r) (m : ℕ) :
    rho b q r = ((∑ n ∈ Finset.range m, powerTerm b q r n) + constantTerm b q +
      b * logCoeff q * Real.log (r / b)) -
      (b / (1 - q)) * powerTail (alpha q) m (zeta b q r) := by
  let z := zeta b q r
  have hr0 : 0 < r := hb.trans hr
  have hz : 0 < z := Real.rpow_pos_of_pos (div_pos hb hr0) _
  have hz' : z < 1 := Real.rpow_lt_one (div_nonneg hb.le hr0.le)
    ((div_lt_one hr0).2 hr) (sub_pos.2 hq)
  have ha : 0 ≤ 1 + alpha q := by unfold alpha; positivity
  have hparam : 1 - 1 / (q - 1) = 1 + alpha q := by
    rw [alpha, show q - 1 = -(1 - q) by ring, div_neg, one_div, sub_neg_eq_add]
  have hlog : Real.log z = -(1 - q) * Real.log (r / b) := by
    change Real.log ((b / r) ^ (1 - q)) = _
    rw [Real.log_rpow (div_pos hb hr0),
      Real.log_div hb.ne' hr0.ne', Real.log_div hr0.ne' hb.ne']
    ring
  have hsum :
      (∑ n ∈ Finset.range m, powerTerm b q r n) = -(b / (1 - q)) *
        (∑ n ∈ Finset.range m, weighted (alpha q) n * z ^ ((n : ℝ) - alpha q)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => (power_scale hb hq hr0 n).symm)
  calc
    rho b q r = (b / (1 - q)) *
        (2 * ∫ t in 0..Real.sqrt (1 - z), (1 - t ^ (2 : ℕ)) ^ (-1 - alpha q)) := by
      unfold rho
      rw [hparam]
      change 2 * b / (1 - q) * Real.sqrt (1 - z) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + alpha q) (3 / 2) (1 - z) = _
      rw [mul_assoc, euler_integral _ ha hz hz']
      ring
    _ = _ := by
      rw [euler_truncated (alpha q) m hz hz', hsum, ← constant_scale b hq, hlog, logCoeff]
      field_simp [sub_ne_zero.mpr hq.ne']
      <;> ring

/- The same tail bound applies for every truncation index, including at resonance,
   where the zero denominator is handled by the separate logarithmic term. -/
private theorem rho_approx {b q : ℝ} (hb : 0 < b) (hq : q < 1) (m : ℕ) :
    (fun r : ℝ => rho b q r -
      ((∑ n ∈ Finset.range m, powerTerm b q r n) + constantTerm b q +
        b * logCoeff q * Real.log (r / b)))
      =O[atTop] (fun r : ℝ => r ^ (1 - (1 - q) * (m : ℝ))) := by
  let C := (∑' n : ℕ, ‖weighted (alpha q) (n + m)‖)
  have hbq : 0 ≤ b / (1 - q) := div_nonneg hb.le (sub_nonneg.2 hq.le)
  refine isBigO_iff.2 ⟨b / (1 - q) * C * b ^ ((1 - q) * (m : ℝ) - 1), ?_⟩
  filter_upwards [eventually_gt_atTop b] with r hr
  have hr0 := hb.trans hr
  have hz : 0 < zeta b q r := Real.rpow_pos_of_pos (div_pos hb hr0) _
  have hz' : zeta b q r ≤ 1 := (Real.rpow_lt_one (div_nonneg hb.le hr0.le)
    ((div_lt_one hr0).2 hr) (sub_pos.2 hq)).le
  have H := (powerTail_summable_bound (alpha q) m hz hz').2
  rw [zeta_rpow hb hr0, alpha_mul_sub hq, neg_sub] at H
  simp only [rho_truncated hb hq hr m, sub_sub_cancel_left, norm_neg, norm_mul,
    Real.norm_of_nonneg hbq, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  exact (mul_le_mul_of_nonneg_left H hbq).trans_eq (by dsimp [C]; ring)

private theorem coeff_half_one : coeff (1 / 2) 1 = 1 / 2 := by
  norm_num [coeff, ascPochhammer_one]

private theorem coeff_half_two : coeff (1 / 2) 2 = 3 / 8 := by
  norm_num [coeff, show (2 : ℕ) = Nat.succ 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_one]

private theorem powerTerm_zero (b q r : ℝ) : powerTerm b q r 0 = r := by
  simp [powerTerm, coeff]

private theorem powerTerm_one (b q r : ℝ) : powerTerm b q r 1 = firstPowerTerm b q r := by
  rw [powerTerm, firstPowerTerm, coeff_half_one, Nat.cast_one, mul_one,
    show 1 - (1 - q) = q by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem powerTerm_two (b q r : ℝ) :
    powerTerm b q r 2 =
      (3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))) * r ^ (2 * q - 1) := by
  rw [powerTerm, coeff_half_two, Nat.cast_ofNat, show (1 - q) * 2 = 2 * (1 - q) by ring,
    show 1 - 2 * (1 - q) = 2 * q - 1 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem rho_approx_two {b q : ℝ} (hb : 0 < b) (hq : q < 1) :
    (fun r : ℝ => rho b q r -
      (r + firstPowerTerm b q r + constantTerm b q + b * logCoeff q * Real.log (r / b)))
      =O[atTop] (fun r : ℝ => r ^ (2 * q - 1)) := by
  refine (rho_approx hb hq 2).congr (fun r => ?_) (fun r => ?_)
  · simp [Finset.sum_range_succ, powerTerm_zero, powerTerm_one]
  · rw [Nat.cast_ofNat, show 1 - (1 - q) * 2 = 2 * q - 1 by ring]

private theorem rho_approx_three {b q : ℝ} (hb : 0 < b) (hq : q < 1) :
    (fun r : ℝ => rho b q r -
      (r + firstPowerTerm b q r + powerTerm b q r 2 + constantTerm b q +
        b * logCoeff q * Real.log (r / b)))
      =O[atTop] (fun r : ℝ => r ^ (3 * q - 2)) := by
  refine (rho_approx hb hq 3).congr (fun r => ?_) (fun r => ?_)
  · simp [Finset.sum_range_succ, powerTerm_zero, powerTerm_one]
  · rw [Nat.cast_ofNat, show 1 - (1 - q) * 3 = 3 * q - 2 by ring]

private theorem logCoeff_small {q : ℝ} (hq2 : q < 1 / 2) (hq0 : q ≠ 0) : logCoeff q = 0 := by
  have hq : q < 1 := by linarith
  have ha : 0 < alpha q := inv_pos.mpr (sub_pos.mpr hq)
  have ha2 : alpha q < 2 := by
    rw [alpha, ← one_div, div_lt_iff₀ (sub_pos.mpr hq)]
    linarith
  have ha1 : alpha q ≠ 1 := by
    have H : (1 - q) * alpha q = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hq.ne')
    intro he
    rw [he, mul_one] at H
    exact hq0 (by linarith)
  apply resonance_zero
  intro n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by rw [hn]; exact ha
  have hn2 : (n : ℝ) < 2 := by rw [hn]; exact ha2
  have h0 : 0 < n := by exact_mod_cast hn0
  have h2 : n < 2 := by exact_mod_cast hn2
  apply ha1
  rw [← hn, show n = 1 by omega, Nat.cast_one]

private theorem logCoeff_zero : logCoeff 0 = 1 / 2 := by
  rw [logCoeff, show alpha 0 = (1 : ℕ) by norm_num [alpha], resonance_nat, coeff_half_one]

private theorem logCoeff_half : logCoeff (1 / 2) = 3 / 8 := by
  rw [logCoeff, show alpha (1 / 2) = (2 : ℕ) by norm_num [alpha],
    resonance_nat, coeff_half_two]

private theorem constant_neg_one (b : ℝ) : constantTerm b (-1) = 0 := by
  rw [← constant_scale b (show (-1 : ℝ) < 1 by norm_num),
    show alpha (-1) = 1 / 2 by norm_num [alpha], weighted_half_zero, mul_zero]

private theorem constant_third (b : ℝ) : constantTerm b (1 / 3) = 0 := by
  rw [← constant_scale b (show (1 / 3 : ℝ) < 1 by norm_num),
    show alpha (1 / 3) = 3 / 2 by norm_num [alpha], weighted_threehalves_zero, mul_zero]

private theorem rpow_littleO {s t : ℝ} (hst : s < t) :
    (fun r : ℝ => r ^ s) =o[atTop] (fun r : ℝ => r ^ t) := by
  have hn : ∀ᶠ r : ℝ in atTop, r ^ t = 0 → r ^ s = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hzero
    exact ((Real.rpow_pos_of_pos hr t).ne' hzero).elim
  refine (isLittleO_iff_tendsto' hn).2 ((tendsto_rpow_neg_atTop (sub_pos.mpr hst)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change r ^ (-(t - s)) = r ^ s / r ^ t
  rw [← Real.rpow_sub hr, neg_sub]

private theorem rpow_littleO_one {s : ℝ} (hs : s < 0) :
    (fun r : ℝ => r ^ s) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  simpa only [Real.rpow_zero] using rpow_littleO hs

private theorem const_littleO_rpow (c : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun _ : ℝ => c) =o[atTop] (fun r : ℝ => r ^ s) := by
  simpa only [Real.rpow_zero, mul_one] using (rpow_littleO hs).const_mul_left c

private theorem div_tendsto_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun r : ℝ => r / b) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [eventually_ge_atTop (x * b)] with r hr
  exact (le_div_iff₀ hb).2 hr

private theorem log_div_littleO_rpow {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (fun r : ℝ => Real.log (r / b)) =o[atTop] (fun r : ℝ => r ^ s) := by
  refine ((isLittleO_log_rpow_atTop hs).sub (const_littleO_rpow (Real.log b) hs)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (Real.log_div hr.ne' hb.ne').symm


end Mo321300

open Mo321300 OMA.S_mo_321300

theorem OMA.solution : type_of% @OMA.S_mo_321300.main := by
  intro b q hb hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hneg _
    have hl := logCoeff_small (q := q) (by linarith) hneg.ne
    refine (rho_approx_two hb hq).congr_left fun r => ?_
    rw [hl]
    ring
  · rintro rfl
    have hl := logCoeff_small (q := -1) (by norm_num) (by norm_num)
    have H := (rho_approx_three hb hq).trans_isLittleO
      (rpow_littleO (show 3 * (-1 : ℝ) - 2 < -3 by norm_num))
    refine H.congr_left fun r => ?_
    rw [constant_neg_one, hl, powerTerm_two]
    norm_num [show b ^ (4 : ℝ) = b ^ (4 : ℕ) by exact Real.rpow_natCast b 4]
    <;> ring
  · rintro rfl
    have H := (rho_approx_two hb hq).trans_isLittleO (rpow_littleO_one (by norm_num))
    refine H.congr_left fun r => ?_
    rw [logCoeff_zero]
    simp only [firstPowerTerm, mul_zero, div_zero, zero_mul]
    ring
  · intro hpos hhalf _
    have H := (rho_approx_two hb hq).trans_isLittleO (rpow_littleO_one (by linarith))
    refine H.congr_left fun r => ?_
    rw [logCoeff_small hhalf hpos.ne']
    ring
  · rintro rfl
    have hl := logCoeff_small (q := 1 / 3) (by norm_num) (by norm_num)
    have H := (rho_approx_three hb hq).trans_isLittleO
      (rpow_littleO (show 3 * (1 / 3 : ℝ) - 2 < -1 / 3 by norm_num))
    refine H.congr_left fun r => ?_
    rw [constant_third, hl, powerTerm_two,
      show 2 * (1 - (1 / 3 : ℝ)) = 4 / 3 by norm_num,
      show 2 * (1 / 3 : ℝ) - 1 = -1 / 3 by norm_num]
    ring
  · rintro rfl
    have hScale : (fun r : ℝ => r ^ (3 * (1 / 2 : ℝ) - 2)) =o[atTop]
        (fun r : ℝ => Real.log (r / b)) :=
      (rpow_littleO_one (by norm_num)).trans
        ((Real.isLittleO_const_log_atTop (c := 1)).comp_tendsto (div_tendsto_atTop hb))
    have hC := (Real.isLittleO_const_log_atTop (c := constantTerm b (1 / 2))).comp_tendsto
      (div_tendsto_atTop hb)
    refine ((rho_approx_three hb hq).trans_isLittleO hScale |>.add hC).congr_left fun r => ?_
    rw [logCoeff_half, powerTerm_two]
    norm_num
    <;> ring
  · intro hhalf
    have hp : 0 < 2 * q - 1 := by linarith
    have he : 3 * q - 2 < 2 * q - 1 := by linarith
    have H := (rho_approx_three hb hq).trans_isLittleO (rpow_littleO he)
    have hC := const_littleO_rpow (constantTerm b q) hp
    have hL := (log_div_littleO_rpow hb hp).const_mul_left (b * logCoeff q)
    refine ((H.add hC).add hL).congr_left fun r => ?_
    rw [powerTerm_two]
    ring
