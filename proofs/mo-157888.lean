import OMAStatements.S_mo_157888

open MeasureTheory Set Filter
open scoped Topology Real

namespace Task

noncomputable def k (n : ℕ) (u : ℝ) : ℝ := max (1 - u ^ n) 0
noncomputable def a (t : ℝ) : ℝ := Real.sin (max (Real.log t) 0) / t

lemma k_zero {n : ℕ} {u : ℝ} (hu : 1 ≤ u) : k n u = 0 := by
  unfold k
  exact max_eq_right (sub_nonpos.mpr (one_le_pow₀ hu))

lemma a_zero {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : a t = 0 := by
  simp [a, max_eq_right (Real.log_nonpos ht.le ht')]

lemma a_large {t : ℝ} (ht : 1 ≤ t) : a t = Real.sin (Real.log t) / t := by
  simp [a, max_eq_left (Real.log_nonneg ht)]

lemma a_cont : ContinuousOn a (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun t ht => ne_of_gt ht
  have hmax : ContinuousOn (fun t => max (Real.log t) 0) (Ioi 0) :=
    continuous_max.comp_continuousOn (hlog.prodMk continuousOn_const)
  unfold a
  exact (Real.continuous_sin.comp_continuousOn hmax).div continuousOn_id fun t ht => ne_of_gt ht

lemma k_cont (n : ℕ) : Continuous (k n) :=
  (continuous_const.sub (continuous_pow n)).max continuous_const

lemma k_kernel {n : ℕ} (hn : n ≠ 0) : OMA.S_mo_157888.IsKernel (k n) := by
  refine ⟨(k_cont n).continuousOn, ?_, fun _ _ => le_max_right _ _, by simp [k, hn], ?_⟩
  · intro u hu v _ huv
    exact max_le_max (sub_le_sub_left (pow_le_pow_left₀ hu huv n) 1) le_rfl
  · have hi : IntegrableOn (k n) (Icc (0 : ℝ) 1) :=
      (k_cont n).continuousOn.integrableOn_compact isCompact_Icc
    apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
    intro u hu
    exact k_zero (le_of_not_ge fun h => hu.2 ⟨(show 0 < u from hu.1).le, h⟩)

lemma a_has (n : ℕ) : OMA.S_mo_157888.HasTransform (k n) a := by
  intro x hx
  let B := max 1 (1 / x)
  have hc : ContinuousOn (fun t => k n (x * t) * a t) (Icc 1 B) :=
    ((k_cont n).comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (a_cont.mono fun t ht => zero_lt_one.trans_le ht.1)
  have hi : IntegrableOn (fun t => k n (x * t) * a t) (Icc 1 B) volume :=
    hc.integrableOn_compact isCompact_Icc
  apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro t ht
  by_cases h : t ≤ 1
  · rw [a_zero ht.1 h, mul_zero]
  · have htB : B < t := lt_of_not_ge fun hB => ht.2 ⟨le_of_not_ge h, hB⟩
    have hxt : 1 ≤ x * t := ((div_lt_iff₀' hx).mp (lt_of_le_of_lt (le_max_right _ _) htB)).le
    rw [k_zero hxt, zero_mul]

noncomputable def P (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n * ((n : ℝ) * Real.sin (Real.log t) - Real.cos (Real.log t)) / ((n : ℝ) ^ 2 + 1)

lemma P_deriv (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (P n) (t ^ n * (Real.sin (Real.log t) / t)) t := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ n) ((n : ℝ) * t ^ n / t) t := by
    apply (hasDerivAt_pow n t).congr_deriv
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp
  have hlog := Real.hasDerivAt_log ht
  have hd := (hpow.mul ((hlog.sin.const_mul (n : ℝ)).sub hlog.cos)).div_const ((n : ℝ) ^ 2 + 1)
  apply hd.congr_deriv
  have hn : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  dsimp only [Pi.sub_apply]
  field_simp
  ring

lemma P_cont (n : ℕ) : ContinuousOn (P n) (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono fun _ ht => ne_of_gt ht
  unfold P
  exact ((continuous_pow n).continuousOn.mul
    ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hlog)).sub
      (Real.continuous_cos.comp_continuousOn hlog))).div_const _

open OMA.S_mo_157888 (transform)

lemma value_large (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : transform (k n) a x = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases h : t ≤ 1
  · rw [a_zero ht h, mul_zero]
  · have hxt : 1 ≤ x * t := one_le_mul_of_one_le_of_one_le hx (le_of_not_ge h)
    rw [k_zero hxt, zero_mul]

lemma value_small (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    transform (k n) a x =
      1 - (((n : ℝ) ^ 2 * Real.cos (-Real.log x) + (n : ℝ) * Real.sin (-Real.log x)) + x ^ n) /
        ((n : ℝ) ^ 2 + 1) := by
  have hX : 1 ≤ 1 / x := (le_div_iff₀ hx).2 (by simpa using hx')
  have hmul : x * (1 / x) = 1 := by field_simp
  have hsub : Ioo (1 : ℝ) (1 / x) ⊆ Ioi 0 := fun _ ht => zero_lt_one.trans ht.1
  have hsplit : transform (k n) a x = ∫ t in Ioo 1 (1 / x), k n (x * t) * a t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    intro t ht
    by_cases h : t ≤ 1
    · rw [a_zero ht.1 h, mul_zero]
    · have htx : 1 / x ≤ t := le_of_not_gt fun htx => ht.2 ⟨lt_of_not_ge h, htx⟩
      rw [k_zero ((div_le_iff₀' hx).mp htx), zero_mul]
  let Q := fun t : ℝ => P 0 t - x ^ n * P n t
  have hc : ContinuousOn Q (Icc 1 (1 / x)) :=
    ((P_cont 0).sub (continuousOn_const.mul (P_cont n))).mono fun _ ht => zero_lt_one.trans_le ht.1
  have hd : ∀ t ∈ Ioo 1 (1 / x), HasDerivAt Q (k n (x * t) * a t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
    have h := (P_deriv 0 ht0).sub ((P_deriv n ht0).const_mul (x ^ n))
    apply h.congr_deriv
    have hxt : x * t ≤ 1 := ((le_div_iff₀' hx).mp ht.2.le)
    have hp : (x * t) ^ n ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg hx.le (zero_lt_one.trans ht.1).le) hxt n
    rw [k, max_eq_left (sub_nonneg.mpr hp), a_large ht.1.le, mul_pow, pow_zero]
    ring
  have hc' : ContinuousOn (fun t => k n (x * t) * a t) (Icc 1 (1 / x)) :=
    ((k_cont n).comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (a_cont.mono fun t ht => zero_lt_one.trans_le ht.1)
  rw [hsplit, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX hc hd (hc'.intervalIntegrable_of_Icc hX)]
  have hpow : x ^ n * (1 / x) ^ n = 1 := by rw [← mul_pow, hmul, one_pow]
  have hlog : Real.log (1 / x) = -Real.log x := by rw [Real.log_div one_ne_zero hx.ne', Real.log_one, zero_sub]
  dsimp only [Q]
  simp only [P, Nat.cast_zero, pow_zero, zero_mul, zero_sub, one_mul,
    one_pow, Real.log_one, Real.sin_zero, Real.cos_zero, hlog]
  rw [← hlog]
  rw [mul_div_assoc, ← mul_assoc, hpow, one_mul, hlog]
  have hn : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma value_bound (n : ℕ) : ∃ C : ℝ, ∀ x : ℝ, 0 < x → |transform (k n) a x| ≤ C := by
  let r : ℝ := n
  refine ⟨1 + (r ^ 2 + r + 1) / (r ^ 2 + 1), ?_⟩
  intro x hx
  have hr : 0 ≤ r := by dsimp [r]; positivity
  by_cases h : x ≤ 1
  · have hpow : |x ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hx.le _)]
      simpa using pow_le_pow_left₀ hx.le h n
    have hc : |r ^ 2 * Real.cos (-Real.log x)| ≤ r ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
    have hs : |r * Real.sin (-Real.log x)| ≤ r := by
      rw [abs_mul, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr (Real.abs_sin_le_one _)
    have hb := (abs_add_le _ (x ^ n)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hc hs)) hpow)
    rw [value_small n hx h]
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_div, abs_of_pos (show 0 < r ^ 2 + 1 by positivity)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hb (show 0 ≤ r ^ 2 + 1 by positivity))
  · rw [value_large n (le_of_not_ge h), abs_zero]
    positivity

lemma first_lower : ∀ᶠ x in 𝓝[>] (0 : ℝ), (9 / 40 : ℝ) ≤ transform (k 1) a x := by
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < (1 / 20 : ℝ) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with x hx hx'
  have hx0 : 0 < x := hx
  have hx1 : x ≤ 1 := by linarith
  let z := -Real.log x
  have hc : Real.cos z + Real.sin z ≤ 3 / 2 := by
    by_contra! hb
    nlinarith [Real.sin_sq_add_cos_sq z, sq_nonneg (Real.cos z - Real.sin z),
      sq_nonneg (Real.cos z + Real.sin z - 3 / 2)]
  rw [value_small 1 hx0 hx1]
  simp only [Nat.cast_one, one_pow, one_mul, pow_one, show (1 : ℝ) + 1 = 2 by norm_num]
  change (9 / 40 : ℝ) ≤ 1 - (Real.cos z + Real.sin z + x) / 2
  linarith

lemma second_upper : ∃ᶠ x in 𝓝[>] (0 : ℝ), transform (k 2) a x ≤ (1 / 5 : ℝ) := by
  let xs : ℕ → ℝ := fun m => Real.exp (-((m : ℝ) * (2 * Real.pi)))
  have ht : Tendsto xs atTop (𝓝[>] (0 : ℝ)) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos two_pos Real.pi_pos))
    apply Real.tendsto_exp_atBot_nhdsGT.comp
    convert h2 using 1
    ext m
    ring
  apply ht.frequently
  apply Eventually.frequently
  apply Eventually.of_forall
  intro m
  have hpos : 0 < xs m := Real.exp_pos _
  have hle : xs m ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hlog : -Real.log (xs m) = (m : ℝ) * (2 * Real.pi) := by simp [xs]
  have hsin : Real.sin (m * (2 * Real.pi)) = 0 :=
    (Real.sin_periodic.nat_mul_eq m).trans Real.sin_zero
  rw [value_small 2 hpos hle, hlog, Real.cos_nat_mul_two_pi, hsin]
  norm_num <;> nlinarith [sq_nonneg (xs m)]

end Task

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157888.main) := by
  intro h
  open Task in
  have heq := h (k 1) (k 2) a (k_kernel (by norm_num)) (k_kernel (by norm_num))
    a_cont (a_cont.locallyIntegrableOn measurableSet_Ioi) (a_has 1) (a_has 2)
    (value_bound 1) (value_bound 2)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  obtain ⟨C, hC⟩ := Task.value_bound 1
  have h1bdd : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) (OMA.S_mo_157888.transform (Task.k 1) Task.a) := by
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (abs_le.mp (hC x hx)).2
  obtain ⟨D, hD⟩ := Task.value_bound 2
  have h2bdd : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (OMA.S_mo_157888.transform (Task.k 2) Task.a) := by
    apply isBoundedUnder_of_eventually_ge (a := -D)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (abs_le.mp (hD x hx)).1
  have hlow := le_liminf_of_le h1bdd.isCoboundedUnder_ge Task.first_lower
  have hupp := liminf_le_of_frequently_le Task.second_upper h2bdd
  linarith