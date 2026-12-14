import OMAStatements.S_mo_487088

-- Problem: $\displaystyle\sum_{n\leq x} \mu(n)/n^\rho = \cdots$
-- Upstream: formal-conjectures statements/mo-487088.lean:0 (declaration OMA.S_mo_487088.main)
-- Credit: @elisemory (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_487088

namespace OMA.P_mo_487088

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-! ### Part 1: Elementary real/complex bounds and improper integrals on `(1, ∞)` -/

private lemma log_le_rpow_div {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Real.log t ≤ t ^ α / α := by
  have h1 : Real.log (t ^ α) ≤ t ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht α)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma integrableOn_Ioi_log_mul_rpow {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.log t * t ^ (-(a + 1))) (Ioi 1) volume := by
  have hbase : IntegrableOn (fun t : ℝ => (2 / a) * t ^ (-(a / 2 + 1))) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / a)
  refine hbase.mono' ?_ ?_
  · exact (Real.measurable_log.mul (measurable_id.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have hpow_nn : 0 ≤ t ^ (-(a + 1)) := Real.rpow_nonneg (le_of_lt ht0) _
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn hpow_nn)]
    have hlog_bd : Real.log t ≤ t ^ (a / 2) / (a / 2) := log_le_rpow_div (half_pos ha) ht0
    calc Real.log t * t ^ (-(a + 1))
        ≤ (t ^ (a / 2) / (a / 2)) * t ^ (-(a + 1)) :=
          mul_le_mul_of_nonneg_right hlog_bd hpow_nn
      _ = (2 / a) * (t ^ (a / 2) * t ^ (-(a + 1))) := by ring
      _ = (2 / a) * t ^ (-(a / 2 + 1)) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

private lemma integrableOn_Ioi_log_sq_mul_rpow {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.log t ^ 2 * t ^ (-(a + 1))) (Ioi 1) volume := by
  have hbase : IntegrableOn (fun t : ℝ => (4 / a) ^ 2 * t ^ (-(a / 2 + 1))) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul ((4 / a) ^ 2)
  refine hbase.mono' ?_ ?_
  · exact ((Real.measurable_log.pow_const 2).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have hpow_nn : 0 ≤ t ^ (-(a + 1)) := Real.rpow_nonneg (le_of_lt ht0) _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hpow_nn)]
    have hlog_bd : Real.log t ≤ t ^ (a / 4) / (a / 4) := log_le_rpow_div (by positivity) ht0
    have hsq_bd : Real.log t ^ 2 ≤ (4 / a) ^ 2 * t ^ (a / 2) := by
      have h1 : Real.log t ^ 2 ≤ (t ^ (a / 4) / (a / 4)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_bd 2
      have h2 : (t ^ (a / 4) / (a / 4)) ^ 2 = (4 / a) ^ 2 * (t ^ (a / 4) * t ^ (a / 4)) := by
        ring
      rw [h2, ← Real.rpow_add ht0] at h1
      have h3 : a / 4 + a / 4 = a / 2 := by ring
      rwa [h3] at h1
    calc Real.log t ^ 2 * t ^ (-(a + 1))
        ≤ ((4 / a) ^ 2 * t ^ (a / 2)) * t ^ (-(a + 1)) :=
          mul_le_mul_of_nonneg_right hsq_bd hpow_nn
      _ = (4 / a) ^ 2 * (t ^ (a / 2) * t ^ (-(a + 1))) := by ring
      _ = (4 / a) ^ 2 * t ^ (-(a / 2 + 1)) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

private lemma tendsto_log_mul_rpow_neg {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ => Real.log t * t ^ (-σ)) atTop (𝓝 0) := by
  have hlo := (isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero
  refine hlo.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_neg (le_of_lt ht), div_eq_mul_inv]

private lemma integral_Ioi_rpow_neg {σ : ℝ} (hσ : 0 < σ) :
    (∫ t in Ioi (1 : ℝ), t ^ (-(σ + 1))) = 1 / σ := by
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => -(t ^ (-σ)) / σ) (x ^ (-(σ + 1))) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0)
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ (-σ)) / σ) (-((-σ) * x ^ (-σ - 1)) / σ) x :=
      (h1.neg).div_const σ
    convert h2 using 1
    have hne : σ ≠ 0 := ne_of_gt hσ
    have hexp : -σ - 1 = -(σ + 1) := by ring
    rw [hexp]; field_simp [hne]
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(σ + 1))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have htend : Tendsto (fun t : ℝ => -(t ^ (-σ)) / σ) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop hσ).neg.div_const σ
    simpa using h0
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [Real.one_rpow, zero_sub, neg_div, neg_neg, one_div]

private lemma integral_Ioi_log_mul_rpow_neg {σ : ℝ} (hσ : 0 < σ) :
    (∫ t in Ioi (1 : ℝ), Real.log t * t ^ (-(σ + 1))) = 1 / σ ^ 2 := by
  let F : ℝ → ℝ := fun t => -(t ^ (-σ)) * (Real.log t / σ + 1 / σ ^ 2)
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt F (Real.log x * x ^ (-(σ + 1))) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ (-σ))) (-((-σ) * x ^ (-σ - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx0)).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.log t / σ + 1 / σ ^ 2) (x⁻¹ / σ) x :=
      ((Real.hasDerivAt_log hx0).div_const σ).add_const (1 / σ ^ 2)
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    have hne : σ ≠ 0 := ne_of_gt hσ
    have hpow : x ^ (-σ) * x⁻¹ = x ^ (-(σ + 1)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
      congr 1; ring
    have hexp : -σ - 1 = -(σ + 1) := by ring
    rw [hexp]
    calc -((-σ) * x ^ (-(σ + 1))) * (Real.log x / σ + 1 / σ ^ 2) +
            -(x ^ (-σ)) * (x⁻¹ / σ)
        = (σ * x ^ (-(σ + 1))) * (Real.log x / σ + 1 / σ ^ 2) - (x ^ (-σ) * x⁻¹) / σ := by ring
      _ = (σ * x ^ (-(σ + 1))) * (Real.log x / σ + 1 / σ ^ 2) - x ^ (-(σ + 1)) / σ := by rw [hpow]
      _ = Real.log x * x ^ (-(σ + 1)) := by field_simp [hne]; ring
  have hint : IntegrableOn (fun t : ℝ => Real.log t * t ^ (-(σ + 1))) (Ioi 1) volume :=
    integrableOn_Ioi_log_mul_rpow hσ
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(Real.log t * t ^ (-σ)) / σ) atTop (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_neg hσ).neg.div_const σ
    have h2 : Tendsto (fun t : ℝ => -(t ^ (-σ)) / σ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hσ).neg.div_const (σ ^ 2)
    have h3 : Tendsto (fun t : ℝ => -(Real.log t * t ^ (-σ)) / σ + -(t ^ (-σ)) / σ ^ 2)
        atTop (𝓝 0) := by simpa using h1.add h2
    refine h3.congr fun t => ?_
    simp only [F]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [F, Real.log_one, Real.one_rpow]

/-! ### Part 2: Möbius Dirichlet series and `RiemannHypothesis` reduction -/

private lemma norm_moebius_le_one (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma LSeries_moebius_mul_riemannZeta {w : ℂ} (hw : 1 < w.re) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) w * riemannZeta w = 1 := by
  let μc : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hsum_μ : LSeriesSummable μc w :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_moebius_le_one n) hw
  have hsum_1 : LSeriesSummable (1 : ℕ → ℂ) w :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hw
  have hconv : LSeries.convolution μc 1 = LSeries.delta := by
    ext n
    unfold LSeries.convolution
    have h1 : (toArithmeticFunction μc) =
        (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
      ext k
      cases k with
      | zero => simp [toArithmeticFunction]
      | succ k => simp [toArithmeticFunction, μc]
    have h2 : (toArithmeticFunction (1 : ℕ → ℂ)) =
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
      ext k
      cases k with
      | zero => simp [toArithmeticFunction]
      | succ k => simp [toArithmeticFunction, ArithmeticFunction.zeta_apply]
    rw [h1, h2]
    have hmul : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
      ext k
      have hZ := congrArg (fun f : ArithmeticFunction ℤ => (f k : ℂ))
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul,
        ArithmeticFunction.one_apply] at hZ ⊢
      have hlhs : (∑ x ∈ k.divisorsAntidiagonal,
            ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.1) *
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.2)) =
          ∑ x ∈ k.divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℂ) *
              (((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 : ℤ) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [ArithmeticFunction.zeta_apply]
      rw [hlhs, hZ]
      split_ifs <;> simp
    rw [hmul]
    cases n with
    | zero => simp [LSeries.delta]
    | succ k =>
      cases k with
      | zero => simp [LSeries.delta]
      | succ k => simp [LSeries.delta]
  have hprod := LSeries_convolution' hsum_μ hsum_1
  rw [hconv, LSeries_delta, LSeries_one_eq_riemannZeta hw] at hprod
  exact hprod.symm

private lemma riemannHypothesis_of_no_zeros_re_gt_half
    (h : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0) :
    RiemannHypothesis := by
  intro s hs hntriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, riemannZeta_zero] at hs
      norm_num at hs
    have hG : s.Gammaℝ ≠ 0 := by
      rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
      rintro ⟨n, rfl⟩
      cases n with
      | zero => exact hs0 (by simp)
      | succ k =>
        apply hntriv
        refine ⟨k, ?_⟩
        push_cast; ring
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hs
    have hcomp : completedRiemannZeta s = 0 := hs.resolve_right hG
    have hcomp1 : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub, hcomp]
    have hre1 : 1 / 2 < (1 - s).re := by simp; linarith
    have hne0 : 1 - s ≠ 0 := by
      intro h0
      have : (1 - s).re = 0 := by rw [h0]; simp
      linarith
    have hne1 : 1 - s ≠ 1 := by
      intro h1
      exact hs0 (sub_eq_self.mp h1)
    have hζ1 : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero hne0, hcomp1, zero_div]
    exact h (1 - s) hre1 hne1 hζ1
  · exact h s hgt hs1 hs

/-! ### Part 3: Step function, Abel summation, and integral identity for `1 / 2 < s.re` -/

private noncomputable def stepFun (ρ : ℂ) (t : ℝ) : ℂ :=
  twistedSum ρ ⌊t⌋₊

private lemma measurable_stepFun (ρ : ℂ) : Measurable (stepFun ρ) :=
  (measurable_of_countable (twistedSum ρ)).comp Nat.measurable_floor

private lemma stepFun_bound {ρ : ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x : ℕ, 1 ≤ x → ‖twistedSum ρ x‖ ≤ C₀ * (1 + Real.log x))
    {t : ℝ} (ht : 1 ≤ t) :
    ‖stepFun ρ t‖ ≤ C₀ * (1 + Real.log t) := by
  have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have h1 := hbd ⌊t⌋₊ hfl
  have hpos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hfl)
  have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_trans zero_le_one ht)
  have hlog : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log hpos hle
  calc ‖stepFun ρ t‖ = ‖twistedSum ρ ⌊t⌋₊‖ := rfl
    _ ≤ C₀ * (1 + Real.log (⌊t⌋₊ : ℝ)) := h1
    _ ≤ C₀ * (1 + Real.log t) := mul_le_mul_of_nonneg_left (by linarith) hC₀

private lemma integrableOn_stepFun_mul_cpow {ρ : ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x : ℕ, 1 ≤ x → ‖twistedSum ρ x‖ ≤ C₀ * (1 + Real.log x))
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) volume := by
  have h1 : IntegrableOn (fun t : ℝ => C₀ * (t ^ (-(s.re + 1)) + Real.log t * t ^ (-(s.re + 1))))
      (Ioi 1) volume :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).add
      (integrableOn_Ioi_log_mul_rpow hs)).const_mul C₀
  refine h1.mono' ?_ ?_
  · have hm2 : Measurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) :=
      (Complex.measurable_ofReal.pow_const _)
    exact ((measurable_stepFun ρ).mul hm2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hsf := stepFun_bound hC₀ hbd (le_of_lt ht1)
    have hpow_nn : 0 ≤ t ^ (-(s.re + 1)) := Real.rpow_nonneg (le_of_lt ht0) _
    calc ‖stepFun ρ t‖ * t ^ (-(s.re + 1))
        ≤ (C₀ * (1 + Real.log t)) * t ^ (-(s.re + 1)) :=
          mul_le_mul_of_nonneg_right hsf hpow_nn
      _ = C₀ * (t ^ (-(s.re + 1)) + Real.log t * t ^ (-(s.re + 1))) := by ring

private lemma hasDerivAt_cpow_neg_div {s : ℂ} (hs : s ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s)) / s) ((t : ℂ) ^ (-(s + 1))) t := by
  have hlog : HasDerivAt (fun x : ℝ => ((Real.log x : ℂ) * (-s))) (((t : ℂ)⁻¹) * (-s)) t := by
    simpa [Complex.ofReal_inv] using ((Real.hasDerivAt_log (ne_of_gt ht)).ofReal_comp).mul_const (-s)
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (-s)))
      (Complex.exp ((Real.log t : ℂ) * (-s)) * ((t : ℂ)⁻¹ * (-s))) t := hlog.cexp
  have hcpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s))
      ((t : ℂ) ^ (-s) * ((t : ℂ)⁻¹ * (-s))) t := by
    have heq : (fun x : ℝ => (x : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (-s))) := by
      filter_upwards [eventually_gt_nhds ht] with x hx
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)),
        Complex.ofReal_log (le_of_lt hx)]
    refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)),
      Complex.ofReal_log (le_of_lt ht)]
  have hdiv := (hcpow.neg).div_const s
  refine hdiv.congr_deriv ?_
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have h1 : (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) * (t : ℂ)⁻¹ := by
    rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ htne,
      Complex.cpow_neg_one]
  rw [h1]
  field_simp [hs]

private lemma integral_Ioc_cpow_step (s : ℂ) (hs : s ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    s * (∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1))) =
      (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  rw [← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ x ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => -((t : ℂ) ^ (-s)) / s) ((x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
    exact hasDerivAt_cpow_neg_div hs (lt_of_lt_of_le hnpos hx.1)
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [uIcc_of_le hle]
    intro x hx
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
    have hxpos : 0 < x := lt_of_lt_of_le hnpos hx.1
    exact ((Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr (ne_of_gt hxpos)))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hne : s ≠ 0 := hs
  field_simp [hne]
  simp only [Complex.ofReal_natCast]
  ring

private lemma integral_Ioc_nat_stepFun (ρ s : ℂ) (hs : s ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    s * (∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1))) =
      twistedSum ρ n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-(s + 1)))
      (fun t : ℝ => twistedSum ρ n * (t : ℂ) ^ (-(s + 1))) (Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro t ht
    have hfl : ⌊t⌋₊ = n := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) (le_of_lt ht.1)) |>.mpr
      ⟨le_of_lt ht.1, by simpa using ht.2⟩
    simp only [stepFun, hfl]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_const_mul,
    ← mul_assoc, mul_comm s (twistedSum ρ n), mul_assoc, integral_Ioc_cpow_step s hs n hn]

private lemma integrableOn_Ioc_stepFun_mul_cpow (ρ s : ℂ) (a b : ℕ) (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-(s + 1))) (Ioc (a : ℝ) (b : ℝ)) volume := by
  by_cases hab : a ≤ b
  · have hM : ∃ B : ℝ, ∀ t ∈ Ioc (a : ℝ) (b : ℝ), ‖stepFun ρ t‖ ≤ B := by
      refine ⟨∑ k ∈ Finset.range (b + 1), ‖twistedSum ρ k‖, fun t ht => ?_⟩
      have hfl : ⌊t⌋₊ ∈ Finset.range (b + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ht.2))
      exact Finset.single_le_sum (fun k _ => norm_nonneg _) hfl
    obtain ⟨B, hB⟩ := hM
    have hP : ∃ P : ℝ, ∀ t ∈ Ioc (a : ℝ) (b : ℝ), ‖(t : ℂ) ^ (-(s + 1))‖ ≤ P := by
      have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ha)
      have hcont : ContinuousOn (fun t : ℝ => ‖(t : ℂ) ^ (-(s + 1))‖) (Icc (a : ℝ) (b : ℝ)) := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hapos hx.1
        exact (Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr (ne_of_gt hxpos))).norm.continuousWithinAt
      obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨P, fun t ht => le_trans (le_abs_self _) (hP t ⟨le_of_lt ht.1, ht.2⟩)⟩
    obtain ⟨P, hP⟩ := hP
    have hPnn : 0 ≤ max P 0 := le_max_right _ _
    have hBnn : 0 ≤ max B 0 := le_max_right _ _
    refine (integrableOn_const (C := max B 0 * max P 0) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · exact ((measurable_stepFun ρ).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      exact mul_le_mul (le_trans (hB t ht) (le_max_left _ _))
        (le_trans (hP t ht) (le_max_left _ _)) (norm_nonneg _) hBnn
  · have hemp : Ioc (a : ℝ) (b : ℝ) = ∅ := Set.Ioc_eq_empty (by
      push Not at hab ⊢; exact_mod_cast le_of_lt hab)
    rw [hemp]; exact integrableOn_empty

private lemma integral_Ioc_one_add_eq (ρ s : ℂ) (hs : s ≠ 0) (N : ℕ) :
    s * (∫ t in Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1))) =
      (∑ n ∈ Finset.Icc 1 N, LSeries.term (fun m => (ArithmeticFunction.moebius m : ℂ)) (s + ρ) n) -
        twistedSum ρ N * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
  induction N with
  | zero =>
    simp [twistedSum]
  | succ N ih =>
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
    have hunion : Ioc (1 : ℝ) ((N + 2 : ℕ) : ℝ) =
        Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ) ∪ Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc h1 h2).symm
    have hdisj : Disjoint (Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ)) (Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
    have hint1 : IntegrableOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-(s + 1)))
        (Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ)) volume := by
      simpa using integrableOn_Ioc_stepFun_mul_cpow ρ s 1 (N + 1) le_rfl
    have hint2 : IntegrableOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-(s + 1)))
        (Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ)) volume :=
      integrableOn_Ioc_stepFun_mul_cpow ρ s (N + 1) (N + 2) (Nat.succ_pos N)
    rw [show N + 1 + 1 = N + 2 from rfl, hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
      mul_add, ih, integral_Ioc_nat_stepFun ρ s hs (N + 1) (Nat.succ_pos N)]
    have htw : twistedSum ρ (N + 1) =
        twistedSum ρ N + (ArithmeticFunction.moebius (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ ρ := by
      unfold twistedSum
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos N)]
    have hsum : (∑ n ∈ Finset.Icc 1 (N + 1),
        LSeries.term (fun m => (ArithmeticFunction.moebius m : ℂ)) (s + ρ) n) =
        (∑ n ∈ Finset.Icc 1 N,
          LSeries.term (fun m => (ArithmeticFunction.moebius m : ℂ)) (s + ρ) n) +
        LSeries.term (fun m => (ArithmeticFunction.moebius m : ℂ)) (s + ρ) (N + 1) :=
      Finset.sum_Icc_succ_top (f := fun n => LSeries.term (fun m => (ArithmeticFunction.moebius m : ℂ)) (s + ρ) n)
        (Nat.succ_pos N)
    have hterm : LSeries.term (fun m => (ArithmeticFunction.moebius m : ℂ)) (s + ρ) (N + 1) =
        ((ArithmeticFunction.moebius (N + 1) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ ρ) *
          ((N + 1 : ℕ) : ℂ) ^ (-s) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero N)]
      have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      rw [Complex.cpow_add _ _ hne, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv,
        mul_inv, mul_assoc, mul_comm (((N + 1 : ℕ) : ℂ) ^ s)⁻¹]
    rw [hsum, htw, hterm]
    ring

private lemma abel_identity_half_plane {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x : ℕ, 1 ≤ x → ‖twistedSum ρ x‖ ≤ C₀ * (1 + Real.log x))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta (s + ρ) *
        (s * ∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1))) = 1 := by
  have hs_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h => by rw [h] at hs_pos; simp at hs_pos
  have hw : 1 < (s + ρ).re := by simp [hρ_re]; linarith
  have hint : IntegrableOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) volume :=
    integrableOn_stepFun_mul_cpow hC₀ hbd hs_pos
  -- LHS integral converges as N → ∞
  have hunion : (⋃ N : ℕ, Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ)) = Ioi (1 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨N, h1, _⟩; exact h1
    · intro h1
      obtain ⟨N, hN⟩ := exists_nat_gt t
      exact ⟨N, h1, by push_cast; linarith⟩
  have hmono : Monotone (fun N : ℕ => Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ)) := by
    intro a b hab
    exact Set.Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hab 1)
  have htend_int : Tendsto
      (fun N : ℕ => s * ∫ t in Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
        stepFun ρ t * (t : ℂ) ^ (-(s + 1)))
      atTop
      (𝓝 (s * ∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1)))) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (fun _ => measurableSet_Ioc) hmono (hunion.symm ▸ hint)
    rw [hunion] at h
    exact h.const_mul s
  -- Boundary term tends to 0
  have htend_bdry : Tendsto
      (fun N : ℕ => twistedSum ρ N * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun N : ℕ =>
        C₀ * (((N + 1 : ℕ) : ℝ) ^ (-s.re) + Real.log ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)))
        atTop (𝓝 0) := by
      have hcast : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h1 := (tendsto_rpow_neg_atTop hs_pos).comp hcast
      have h2 := (tendsto_log_mul_rpow_neg hs_pos).comp hcast
      simpa using (h1.add h2).const_mul C₀
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    rw [show (((N + 1 : ℕ) : ℂ)) = ((((N + 1 : ℕ) : ℝ) : ℂ)) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hN1pos]
    simp only [Complex.neg_re]
    have hlog : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)) (by exact_mod_cast Nat.le_succ N)
    have h1 : ‖twistedSum ρ N‖ ≤ C₀ * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
      le_trans (hbd N hN) (mul_le_mul_of_nonneg_left (by linarith) hC₀)
    have hpow_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-s.re) := Real.rpow_nonneg (le_of_lt hN1pos) _
    calc ‖twistedSum ρ N‖ * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ (C₀ * (1 + Real.log ((N + 1 : ℕ) : ℝ))) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right h1 hpow_nn
      _ = C₀ * (((N + 1 : ℕ) : ℝ) ^ (-s.re) +
            Real.log ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) := by ring
  -- Partial sum tends to LSeries μ (s + ρ)
  let μc : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hsum : LSeriesSummable μc (s + ρ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_moebius_le_one n) hw
  have htend_sum : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, LSeries.term μc (s + ρ) n)
      atTop (𝓝 (LSeries μc (s + ρ))) := by
    have h1 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    change (∑ n ∈ Finset.range (N + 1), LSeries.term μc (s + ρ) n) = _
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), LSeries.term_zero, zero_add]
    rfl
  have htend_rhs : Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, LSeries.term μc (s + ρ) n) -
        twistedSum ρ N * ((N + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (LSeries μc (s + ρ))) := by
    simpa using htend_sum.sub htend_bdry
  have hident : s * (∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1))) =
      LSeries μc (s + ρ) :=
    tendsto_nhds_unique (htend_int.congr (fun N => integral_Ioc_one_add_eq ρ s hs_ne N)) htend_rhs
  rw [hident, mul_comm]
  exact LSeries_moebius_mul_riemannZeta hw

/-! ### Part 4: Holomorphy of the Abel integral and analytic continuation to `{Re(s) > 0} \ {1 - ρ}` -/

private lemma differentiableOn_abelIntegral {ρ : ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x : ℕ, 1 ≤ x → ‖twistedSum ρ x‖ ≤ C₀ * (1 + Real.log x)) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  let δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := half_pos hre0
  let B : Set ℂ := Metric.ball s₀ δ
  have hB_nhds : B ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hB_re : ∀ s ∈ B, δ ≤ s.re := by
    intro s hs
    have hdist : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa using Complex.abs_re_le_norm (s - s₀)
    have h1 := (abs_le.mp (le_trans hre (le_of_lt hdist))).1
    dsimp only [δ] at h1 ⊢
    linarith
  let F : ℂ → ℝ → ℂ := fun s t => stepFun ρ t * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    stepFun ρ t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))
  let bound : ℝ → ℝ := fun t =>
    C₀ * (Real.log t * t ^ (-(δ + 1)) + Real.log t ^ 2 * t ^ (-(δ + 1)))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi 1)) := by
    filter_upwards with s
    exact ((measurable_stepFun ρ).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) (volume.restrict (Ioi 1)) :=
    integrableOn_stepFun_mul_cpow hC₀ hbd hre0
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 1)) := by
    have hm1 : Measurable (fun t : ℝ => -(Real.log t : ℂ)) :=
      (Complex.measurable_ofReal.comp Real.measurable_log).neg
    have hm2 : Measurable (fun t : ℝ => (t : ℂ) ^ (-(s₀ + 1))) :=
      Complex.measurable_ofReal.pow_const _
    exact ((measurable_stepFun ρ).mul (hm1.mul hm2)).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi 1)) :=
    ((integrableOn_Ioi_log_mul_rpow hδ).add (integrableOn_Ioi_log_sq_mul_rpow hδ)).const_mul C₀
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi 1)), ∀ s ∈ B, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have hre_le : -(s.re + 1) ≤ -(δ + 1) := by linarith [hB_re s hs]
    have hpow_le : t ^ (-(s.re + 1)) ≤ t ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) hre_le
    have hpow_nn : 0 ≤ t ^ (-(δ + 1)) := Real.rpow_nonneg (le_of_lt ht0) _
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_eq : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre_eq]
    have hsf := stepFun_bound hC₀ hbd (le_of_lt ht1)
    calc ‖stepFun ρ t‖ * (Real.log t * t ^ (-(s.re + 1)))
        ≤ (C₀ * (1 + Real.log t)) * (Real.log t * t ^ (-(δ + 1))) :=
          mul_le_mul hsf (mul_le_mul_of_nonneg_left hpow_le hlog_nn)
            (mul_nonneg hlog_nn (Real.rpow_nonneg (le_of_lt ht0) _))
            (mul_nonneg hC₀ (by linarith))
      _ = C₀ * (Real.log t * t ^ (-(δ + 1)) + Real.log t ^ 2 * t ^ (-(δ + 1))) := by ring
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioi 1)), ∀ s ∈ B, HasDerivAt (fun z => F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have h1 : HasDerivAt (fun z : ℂ => (Real.log t : ℂ) * (-(z + 1)))
        ((Real.log t : ℂ) * (-1)) s :=
      (((hasDerivAt_id s).add_const (1 : ℂ)).neg).const_mul (Real.log t : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp ((Real.log t : ℂ) * (-(z + 1))))
        (Complex.exp ((Real.log t : ℂ) * (-(s + 1))) * ((Real.log t : ℂ) * (-1))) s := h1.cexp
    have h3 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))) s := by
      have heq : (fun z : ℂ => (t : ℂ) ^ (-(z + 1))) =
          (fun z : ℂ => Complex.exp ((Real.log t : ℂ) * (-(z + 1)))) := by
        funext z
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)),
          Complex.ofReal_log (le_of_lt ht0)]
      rw [heq]
      refine h2.congr_deriv ?_
      rw [← congrFun heq s]; ring
    exact h3.const_mul (stepFun ρ t)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hB_nhds hF_meas hF_int hF'_meas
    hbound hbound_int hderiv
  exact hres.2.differentiableAt.differentiableWithinAt

private lemma pos_comb_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h1 : a * (x - c) + b * (y - c) > 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; linarith
    · nlinarith
  have h2 : a * (x - c) + b * (y - c) = a * x + b * y - c := by linear_combination -c * hab
  linarith

private lemma pos_comb_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  have h1 : a * (c - x) + b * (c - y) > 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; linarith
    · nlinarith
  have h2 : a * (c - x) + b * (c - y) = c - (a * x + b * y) := by linear_combination c * hab
  linarith

private lemma isPreconnected_rightHalfPlane_diff_singleton (p : ℂ) (hp : 0 < p.re) :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {p}) := by
  let S₁ : Set ℂ := {s | 0 < s.re ∧ p.im < s.im}
  let S₂ : Set ℂ := {s | 0 < s.re ∧ s.im < p.im}
  let S₃ : Set ℂ := {s | 0 < s.re ∧ s.re < p.re}
  let S₄ : Set ℂ := {s | p.re < s.re}
  have hS₁ : IsPreconnected S₁ := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using pos_comb_lt ha hb hab hx.1 hy.1,
      by simpa using pos_comb_lt ha hb hab hx.2 hy.2⟩
  have hS₂ : IsPreconnected S₂ := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using pos_comb_lt ha hb hab hx.1 hy.1,
      by simpa using pos_comb_gt ha hb hab hx.2 hy.2⟩
  have hS₃ : IsPreconnected S₃ := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using pos_comb_lt ha hb hab hx.1 hy.1,
      by simpa using pos_comb_gt ha hb hab hx.2 hy.2⟩
  have hS₄ : IsPreconnected S₄ := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    change p.re < (a • x + b • y).re
    simpa using pos_comb_lt ha hb hab hx hy
  have h13 : IsPreconnected (S₁ ∪ S₃) :=
    hS₁.union ⟨p.re / 2, p.im + 1⟩
      ⟨by simp; linarith, by simp⟩ ⟨by simp; linarith, by simp; linarith⟩ hS₃
  have h132 : IsPreconnected ((S₁ ∪ S₃) ∪ S₂) :=
    h13.union ⟨p.re / 2, p.im - 1⟩
      (Or.inr ⟨by simp; linarith, by simp; linarith⟩) ⟨by simp; linarith, by simp⟩ hS₂
  have h1324 : IsPreconnected (((S₁ ∪ S₃) ∪ S₂) ∪ S₄) :=
    h132.union ⟨p.re + 1, p.im + 1⟩
      (Or.inl (Or.inl ⟨by simp; linarith, by simp⟩)) (by change p.re < p.re + 1; linarith) hS₄
  have heq : (((S₁ ∪ S₃) ∪ S₂) ∪ S₄) = {s : ℂ | 0 < s.re} \ {p} := by
    ext s
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      S₁, S₂, S₃, S₄]
    constructor
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1)
      · exact ⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩
      · exact ⟨lt_trans hp h1, fun h => by rw [h] at h1; exact lt_irrefl _ h1⟩
    · rintro ⟨hre, hne⟩
      by_cases h1 : s.re = p.re
      · have h2 : s.im ≠ p.im := fun hi => hne (Complex.ext h1 hi)
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · exact Or.inl (Or.inr ⟨hre, hlt⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hre, hgt⟩))
      · rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hlt⟩))
        · exact Or.inr hgt
  rwa [heq] at h1324

private lemma master_identity {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x : ℕ, 1 ≤ x → ‖twistedSum ρ x‖ ≤ C₀ * (1 + Real.log x)) :
    (∀ s : ℂ, 0 < s.re → s + ρ ≠ 1 →
      riemannZeta (s + ρ) *
        (s * ∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1))) = 1) ∧
    RiemannHypothesis := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {1 - ρ}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU_preconn : IsPreconnected U :=
    isPreconnected_rightHalfPlane_diff_singleton (1 - ρ) (by simp [hρ_re]; norm_num)
  let F : ℂ → ℂ := fun s => ∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-(s + 1))
  let G : ℂ → ℂ := fun s => riemannZeta (s + ρ) * (s * F s)
  have hF_diff : DifferentiableOn ℂ F U :=
    (differentiableOn_abelIntegral hC₀ hbd).mono Set.sdiff_subset
  have hζ_diff : DifferentiableOn ℂ (fun s => riemannZeta (s + ρ)) U := by
    intro s hs
    have hne : s + ρ ≠ 1 := by
      intro h
      exact hs.2 (eq_sub_of_add_eq h)
    exact ((differentiableAt_riemannZeta hne).comp s ((differentiableAt_id).add_const ρ)).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U :=
    hζ_diff.mul (differentiableOn_id.mul hF_diff)
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have h1_an : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have hz₀ : (2 : ℂ) ∈ U := by
    refine ⟨by simp, fun h => ?_⟩
    have := congrArg Complex.re h
    simp [hρ_re] at this
    norm_num at this
  have hev : G =ᶠ[𝓝 (2 : ℂ)] (fun _ : ℂ => (1 : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) zero_lt_one] with s hs
    have hre : 1 / 2 < s.re := by
      have hdist : ‖s - 2‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      have h1 : |s.re - 2| ≤ ‖s - 2‖ := by simpa using Complex.abs_re_le_norm (s - 2)
      linarith [(abs_le.mp (le_trans h1 (le_of_lt hdist))).1]
    exact abel_identity_half_plane hρ_re hC₀ hbd hre
  have hEqOn : Set.EqOn G (fun _ : ℂ => (1 : ℂ)) U :=
    hG_an.eqOn_of_preconnected_of_eventuallyEq h1_an hU_preconn hz₀ hev
  have hmain : ∀ s : ℂ, 0 < s.re → s + ρ ≠ 1 → G s = 1 := by
    intro s hs hne
    exact hEqOn ⟨hs, fun h => hne (by rw [h]; ring)⟩
  refine ⟨hmain, riemannHypothesis_of_no_zeros_re_gt_half fun w hw hw1 => ?_⟩
  have hs : 0 < (w - ρ).re := by simp [hρ_re]; linarith
  have hsρ : (w - ρ) + ρ = w := sub_add_cancel w ρ
  have h1 := hmain (w - ρ) hs (hsρ.symm ▸ hw1)
  rw [show G (w - ρ) = riemannZeta w * ((w - ρ) * F (w - ρ)) by simp [G, hsρ]] at h1
  intro h0
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-! ### Part 5: Boundary limit `σ → 0⁺` and the three conjuncts of `OMA.S_mo_487088.main` -/

private lemma exists_global_bound_of_eventually {ρ : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hev : ∀ᶠ x : ℕ in atTop, ‖twistedSum ρ x‖ ≤ C * Real.log x) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℕ, 1 ≤ x → ‖twistedSum ρ x‖ ≤ C₀ * (1 + Real.log x) := by
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let B : ℝ := ∑ k ∈ Finset.range N, ‖twistedSum ρ k‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C + B, add_nonneg hC hB, fun x hx => ?_⟩
  have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  by_cases hxN : N ≤ x
  · calc ‖twistedSum ρ x‖ ≤ C * Real.log x := hN x hxN
      _ ≤ (C + B) * (1 + Real.log x) := by nlinarith
  · push Not at hxN
    have hleB : ‖twistedSum ρ x‖ ≤ B :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hxN)
    nlinarith

private lemma tendsto_div_riemannZeta_nhdsWithin_zero {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    (hζ : riemannZeta ρ = 0) (hζ' : deriv riemannZeta ρ ≠ 0) :
    Tendsto (fun σ : ℝ => (σ : ℂ) / riemannZeta ((σ : ℂ) + ρ)) (𝓝[>] 0)
      (𝓝 ((deriv riemannZeta ρ)⁻¹)) := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at hρ_re; simp at hρ_re
  have hderiv : HasDerivAt riemannZeta (deriv riemannZeta ρ) ρ :=
    (differentiableAt_riemannZeta hρ1).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hcoe : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
  have hq : Tendsto (fun σ : ℝ => riemannZeta ((σ : ℂ) + ρ) / (σ : ℂ)) (𝓝[>] 0)
      (𝓝 (deriv riemannZeta ρ)) := by
    have h1 := hslope.comp hcoe
    refine h1.congr fun σ => ?_
    simp only [Function.comp_apply, smul_eq_mul, hζ, sub_zero, add_comm, div_eq_inv_mul]
  have hinv := hq.inv₀ hζ'
  refine hinv.congr fun σ => ?_
  rw [inv_div]

private lemma real_sigma_identity {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x : ℕ, 1 ≤ x → ‖twistedSum ρ x‖ ≤ C₀ * (1 + Real.log x))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ4 : σ < 1 / 4) :
    (σ : ℂ) / riemannZeta ((σ : ℂ) + ρ) =
      ((σ : ℂ) ^ 2) * ∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1)) := by
  have hne1 : (σ : ℂ) + ρ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hρ_re] at this
    linarith
  have h1 := (master_identity hρ_re hC₀ hbd).1 (σ : ℂ) (by simpa using hσ0) hne1
  have hζne : riemannZeta ((σ : ℂ) + ρ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  rw [div_eq_iff hζne]
  calc (σ : ℂ) = (σ : ℂ) * 1 := (mul_one _).symm
    _ = (σ : ℂ) * (riemannZeta ((σ : ℂ) + ρ) *
          ((σ : ℂ) * ∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1)))) := by
        rw [h1]
    _ = ((σ : ℂ) ^ 2) * (∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))) *
          riemannZeta ((σ : ℂ) + ρ) := by ring

private lemma conjunct1 {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    (hζ : riemannZeta ρ = 0) (hζ' : deriv riemannZeta ρ ≠ 0) :
    ∀ C : ℝ, 0 ≤ C → C < ‖(deriv riemannZeta ρ)⁻¹‖ →
      ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ 1 < x ∧ C * Real.log x < ‖twistedSum ρ x‖ := by
  intro C hC hClt N
  by_contra hno
  push Not at hno
  let N₀ : ℕ := max N 2
  have hN₀_ge_N : N ≤ N₀ := le_max_left N 2
  have hN₀_ge_2 : 2 ≤ N₀ := le_max_right N 2
  have hle_N₀ : ∀ x : ℕ, N₀ ≤ x → ‖twistedSum ρ x‖ ≤ C * Real.log x := fun x hx =>
    hno x (le_trans hN₀_ge_N hx) (lt_of_lt_of_le (by decide : 1 < 2) (le_trans hN₀_ge_2 hx))
  obtain ⟨C₀, hC₀, hbd⟩ :=
    exists_global_bound_of_eventually hC (Filter.eventually_atTop.mpr ⟨N₀, hle_N₀⟩)
  let B : ℝ := ∑ k ∈ Finset.range (N₀ + 1), ‖twistedSum ρ k‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound_σ : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ),
      ‖(σ : ℂ) / riemannZeta ((σ : ℂ) + ρ)‖ ≤ σ ^ 2 * (B * (N₀ : ℝ)) + C := by
    have hIoo : Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with σ ⟨hσ0, hσ4⟩
    rw [real_sigma_identity hρ_re hC₀ hbd hσ0 hσ4, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hσ0)]
    have h1leN₀ : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN₀_ge_2
    have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) (N₀ : ℝ) ∪ Ioi (N₀ : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi h1leN₀).symm
    have hdisj : Disjoint (Ioc (1 : ℝ) (N₀ : ℝ)) (Ioi (N₀ : ℝ)) :=
      Set.Ioc_disjoint_Ioi_same
    have hint_all := integrableOn_stepFun_mul_cpow hC₀ hbd (s := (σ : ℂ)) (by simpa using hσ0)
    have hint1 : IntegrableOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1)))
        (Ioc (1 : ℝ) (N₀ : ℝ)) volume :=
      hint_all.mono_set (hunion ▸ Set.subset_union_left)
    have hint2 : IntegrableOn (fun t : ℝ => stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1)))
        (Ioi (N₀ : ℝ)) volume :=
      hint_all.mono_set (hunion ▸ Set.subset_union_right)
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    have hnorm1 : ‖∫ t in Ioc (1 : ℝ) (N₀ : ℝ),
        stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤ B * (N₀ : ℝ) := by
      calc ‖∫ t in Ioc (1 : ℝ) (N₀ : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))‖
          ≤ ∫ t in Ioc (1 : ℝ) (N₀ : ℝ), ‖stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc (1 : ℝ) (N₀ : ℝ), B := by
            refine setIntegral_mono_on hint1.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun t ht => ?_
            have ht0 : 0 < t := lt_trans zero_lt_one ht.1
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-((σ : ℂ) + 1)).re = -(σ + 1) := by simp
            rw [hre]
            have hfl : ⌊t⌋₊ ∈ Finset.range (N₀ + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ht.2))
            have hstep_le : ‖stepFun ρ t‖ ≤ B :=
              Finset.single_le_sum (fun _ _ => norm_nonneg _) hfl
            have hpow_le : t ^ (-(σ + 1)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht.1) (by linarith)
            calc ‖stepFun ρ t‖ * t ^ (-(σ + 1)) ≤ B * 1 :=
                  mul_le_mul hstep_le hpow_le (Real.rpow_nonneg (le_of_lt ht0) _) hB
              _ = B := mul_one B
        _ = volume.real (Ioc (1 : ℝ) (N₀ : ℝ)) * B := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ (N₀ : ℝ) * B := by
            rw [Real.volume_real_Ioc_of_le h1leN₀]
            exact mul_le_mul_of_nonneg_right (by linarith) hB
        _ = B * (N₀ : ℝ) := mul_comm _ _
    have hnorm2 : ‖∫ t in Ioi (N₀ : ℝ),
        stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤ C / σ ^ 2 := by
      have hint_dom : IntegrableOn (fun t : ℝ => C * (Real.log t * t ^ (-(σ + 1)))) (Ioi 1) volume :=
        (integrableOn_Ioi_log_mul_rpow hσ0).const_mul C
      calc ‖∫ t in Ioi (N₀ : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))‖
          ≤ ∫ t in Ioi (N₀ : ℝ), ‖stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (N₀ : ℝ), C * (Real.log t * t ^ (-(σ + 1))) := by
            refine setIntegral_mono_on hint2.norm (hint_dom.mono_set (Ioi_subset_Ioi h1leN₀))
              measurableSet_Ioi fun t ht => ?_
            have htN₀ : (N₀ : ℝ) < t := ht
            have ht1 : (1 : ℝ) < t := lt_of_le_of_lt h1leN₀ htN₀
            have ht0 : 0 < t := lt_trans zero_lt_one ht1
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-((σ : ℂ) + 1)).re = -(σ + 1) := by simp
            rw [hre]
            have hfl : N₀ ≤ ⌊t⌋₊ := Nat.le_floor (le_of_lt htN₀)
            have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) :=
              Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (le_trans hN₀_ge_2 hfl))
            have hlog_le : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
              Real.log_le_log hfl_pos (Nat.floor_le (le_of_lt ht0))
            have hstep_le : ‖stepFun ρ t‖ ≤ C * Real.log t :=
              le_trans (hle_N₀ ⌊t⌋₊ hfl) (mul_le_mul_of_nonneg_left hlog_le hC)
            calc ‖stepFun ρ t‖ * t ^ (-(σ + 1))
                ≤ (C * Real.log t) * t ^ (-(σ + 1)) :=
                  mul_le_mul_of_nonneg_right hstep_le (Real.rpow_nonneg (le_of_lt ht0) _)
              _ = C * (Real.log t * t ^ (-(σ + 1))) := by ring
        _ ≤ ∫ t in Ioi (1 : ℝ), C * (Real.log t * t ^ (-(σ + 1))) := by
            refine setIntegral_mono_set hint_dom ?_ (Eventually.of_forall (Ioi_subset_Ioi h1leN₀))
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg hC (mul_nonneg (Real.log_nonneg (le_of_lt ht))
              (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _))
        _ = C * (1 / σ ^ 2) := by
            rw [integral_const_mul, integral_Ioi_log_mul_rpow_neg hσ0]
        _ = C / σ ^ 2 := by ring
    have htri := norm_add_le
      (∫ t in Ioc (1 : ℝ) (N₀ : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1)))
      (∫ t in Ioi (N₀ : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1)))
    have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσ0)
    calc σ ^ 2 * ‖(∫ t in Ioc (1 : ℝ) (N₀ : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))) +
            (∫ t in Ioi (N₀ : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1)))‖
        ≤ σ ^ 2 * (B * (N₀ : ℝ) + C / σ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hnorm1 hnorm2)) (sq_nonneg σ)
      _ = σ ^ 2 * (B * (N₀ : ℝ)) + C := by field_simp [hσ2_ne]
  have htend_lhs : Tendsto (fun σ : ℝ => ‖(σ : ℂ) / riemannZeta ((σ : ℂ) + ρ)‖) (𝓝[>] 0)
      (𝓝 ‖(deriv riemannZeta ρ)⁻¹‖) :=
    (tendsto_div_riemannZeta_nhdsWithin_zero hρ_re hζ hζ').norm
  have htend_rhs : Tendsto (fun σ : ℝ => σ ^ 2 * (B * (N₀ : ℝ)) + C) (𝓝[>] 0) (𝓝 C) := by
    have hcont : Continuous (fun σ : ℝ => σ ^ 2 * (B * (N₀ : ℝ)) + C) :=
      ((continuous_pow 2).mul continuous_const).add continuous_const
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hle : ‖(deriv riemannZeta ρ)⁻¹‖ ≤ C :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hbound_σ
  linarith

private lemma conjunct2 {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop, ‖twistedSum ρ x‖ ≤ C * Real.log x) →
      RiemannHypothesis := by
  rintro ⟨C, hC, hev⟩
  obtain ⟨C₀, hC₀, hbd⟩ := exists_global_bound_of_eventually hC hev
  exact (master_identity hρ_re hC₀ hbd).2

private lemma conjunct3 {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    (hζ : riemannZeta ρ = 0) (hζ' : deriv riemannZeta ρ ≠ 0) :
    ∀ L : ℂ, Tendsto (fun x : ℕ => twistedSum ρ x / (Real.log x : ℂ)) atTop (𝓝 L) →
      L = (deriv riemannZeta ρ)⁻¹ := by
  intro L hL
  -- Deduce O(log x) bound from convergence
  have hev_bd : ∀ᶠ x : ℕ in atTop, ‖twistedSum ρ x‖ ≤ (‖L‖ + 1) * Real.log x := by
    have h1 := Metric.tendsto_atTop.mp hL 1 zero_lt_one
    obtain ⟨N, hN⟩ := h1
    filter_upwards [eventually_ge_atTop (max N 2)] with x hx
    have hxN : N ≤ x := le_trans (le_max_left N 2) hx
    have hx2 : 2 ≤ x := le_trans (le_max_right N 2) hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx2)
    have hd : ‖twistedSum ρ x / (Real.log x : ℂ) - L‖ < 1 := by
      simpa [dist_eq_norm] using hN x hxN
    have hnorm_q : ‖twistedSum ρ x / (Real.log x : ℂ)‖ ≤ ‖L‖ + 1 := by
      have htri := norm_add_le (twistedSum ρ x / (Real.log x : ℂ) - L) L
      simp only [sub_add_cancel] at htri
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlog_pos),
      div_le_iff₀ hlog_pos] at hnorm_q
    exact hnorm_q
  obtain ⟨C₀, hC₀, hbd⟩ := exists_global_bound_of_eventually (by positivity) hev_bd
  -- Show (σ / ζ(σ + ρ)) → L as σ → 0⁺
  have htend_L : Tendsto (fun σ : ℝ => (σ : ℂ) / riemannZeta ((σ : ℂ) + ρ)) (𝓝[>] 0) (𝓝 L) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    let N₀ : ℕ := max N 2
    have hN₀_ge_N : N ≤ N₀ := le_max_left N 2
    have hN₀_ge_2 : 2 ≤ N₀ := le_max_right N 2
    have h1leN₀ : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN₀_ge_2
    let B : ℝ := (∑ k ∈ Finset.range (N₀ + 1), ‖twistedSum ρ k‖) + ‖L‖ * Real.log (N₀ : ℝ)
    have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (norm_nonneg L) (Real.log_nonneg h1leN₀))
    let K₁ : ℝ := B * (N₀ : ℝ)
    let K₂ : ℝ := ‖L‖ * Real.log 2
    have hK₁ : 0 ≤ K₁ := mul_nonneg hB (Nat.cast_nonneg N₀)
    have hK₂ : 0 ≤ K₂ := mul_nonneg (norm_nonneg L) (Real.log_nonneg (by norm_num))
    -- Pick δ > 0 small enough that δ < 1/4 and δ^2 * K₁ + δ * K₂ < ε / 2
    let δ : ℝ := min (1 / 8) (min (ε / (4 * (K₁ + 1))) (ε / (4 * (K₂ + 1))))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ_pos, fun σ hσ_mem hσ_dist => ?_⟩
    have hσ0 : 0 < σ := hσ_mem
    have hσ_lt : σ < δ := by
      have : |σ| < δ := by simpa [Real.dist_eq] using hσ_dist
      rwa [abs_of_pos hσ0] at this
    have hσ4 : σ < 1 / 4 := lt_trans hσ_lt (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hσ1 : σ < 1 := lt_trans hσ4 (by norm_num)
    rw [dist_eq_norm, real_sigma_identity hρ_re hC₀ hbd hσ0 hσ4]
    -- Write L = σ^2 * ∫_{Ioi 1} (L * log t) * t^{-(σ+1)} dt
    have hL_int : L = ((σ : ℂ) ^ 2) *
        ∫ t in Ioi (1 : ℝ), (L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)) := by
      have hcongr : EqOn
          (fun t : ℝ => (L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)))
          (fun t : ℝ => L * ((Real.log t * t ^ (-(σ + 1)) : ℝ) : ℂ)) (Ioi 1) := by
        intro t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have hcpow : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
          rw [show (-((σ : ℂ) + 1)) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_cpow (le_of_lt ht0)]
        dsimp only
        rw [hcpow, Complex.ofReal_mul, mul_assoc]
      have hof : (∫ a in Ioi (1 : ℝ), ((Real.log a * a ^ (-(σ + 1)) : ℝ) : ℂ)) =
          ((∫ a in Ioi (1 : ℝ), Real.log a * a ^ (-(σ + 1)) : ℝ) : ℂ) := integral_ofReal
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_const_mul, hof, integral_Ioi_log_mul_rpow_neg hσ0]
      have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ0)
      push_cast
      field_simp [hσ_ne]
    have hint_step := integrableOn_stepFun_mul_cpow hC₀ hbd (s := (σ : ℂ)) (by simpa using hσ0)
    have hint_L : IntegrableOn
        (fun t : ℝ => (L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))) (Ioi 1) volume := by
      have hbase := (integrableOn_Ioi_log_mul_rpow hσ0).const_mul ‖L‖
      refine hbase.mono' ?_ ?_
      · exact ((measurable_const.mul (Complex.measurable_ofReal.comp Real.measurable_log)).mul
          (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (le_of_lt ht)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (-((σ : ℂ) + 1)).re = -(σ + 1) := by simp
        rw [hre, mul_assoc]
    have hdiff_eq : ((σ : ℂ) ^ 2) *
        (∫ t in Ioi (1 : ℝ), stepFun ρ t * (t : ℂ) ^ (-((σ : ℂ) + 1))) - L =
        ((σ : ℂ) ^ 2) *
          ∫ t in Ioi (1 : ℝ), (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)) := by
      conv_lhs => rw [hL_int]
      rw [← mul_sub, ← integral_sub hint_step hint_L]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring
    rw [hdiff_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ0)]
    have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) (N₀ : ℝ) ∪ Ioi (N₀ : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi h1leN₀).symm
    have hdisj : Disjoint (Ioc (1 : ℝ) (N₀ : ℝ)) (Ioi (N₀ : ℝ)) :=
      Set.Ioc_disjoint_Ioi_same
    have hint_diff : IntegrableOn
        (fun t : ℝ => (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)))
        (Ioi 1) volume := by
      refine (hint_step.sub hint_L).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring)
        measurableSet_Ioi
    have hint1 := hint_diff.mono_set (hunion ▸ Set.subset_union_left)
    have hint2 := hint_diff.mono_set (hunion ▸ Set.subset_union_right)
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    have hnorm1 : ‖∫ t in Ioc (1 : ℝ) (N₀ : ℝ),
        (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤ K₁ := by
      calc ‖∫ t in Ioc (1 : ℝ) (N₀ : ℝ),
            (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖
          ≤ ∫ t in Ioc (1 : ℝ) (N₀ : ℝ),
              ‖(stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc (1 : ℝ) (N₀ : ℝ), B := by
            refine setIntegral_mono_on hint1.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun t ht => ?_
            have ht0 : 0 < t := lt_trans zero_lt_one ht.1
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-((σ : ℂ) + 1)).re = -(σ + 1) := by simp
            rw [hre]
            have hfl : ⌊t⌋₊ ∈ Finset.range (N₀ + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ht.2))
            have hstep_le : ‖stepFun ρ t‖ ≤ ∑ k ∈ Finset.range (N₀ + 1), ‖twistedSum ρ k‖ :=
              Finset.single_le_sum (fun _ _ => norm_nonneg _) hfl
            have hlog_le : Real.log t ≤ Real.log (N₀ : ℝ) := Real.log_le_log ht0 ht.2
            have hsub_le : ‖stepFun ρ t - L * (Real.log t : ℂ)‖ ≤ B := by
              calc ‖stepFun ρ t - L * (Real.log t : ℂ)‖
                  ≤ ‖stepFun ρ t‖ + ‖L * (Real.log t : ℂ)‖ := norm_sub_le _ _
                _ = ‖stepFun ρ t‖ + ‖L‖ * Real.log t := by
                    rw [norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (Real.log_nonneg (le_of_lt ht.1))]
                _ ≤ B := add_le_add hstep_le (mul_le_mul_of_nonneg_left hlog_le (norm_nonneg L))
            have hpow_le : t ^ (-(σ + 1)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht.1) (by linarith)
            calc ‖stepFun ρ t - L * (Real.log t : ℂ)‖ * t ^ (-(σ + 1))
                ≤ B * 1 := mul_le_mul hsub_le hpow_le (Real.rpow_nonneg (le_of_lt ht0) _) hB
              _ = B := mul_one B
        _ = volume.real (Ioc (1 : ℝ) (N₀ : ℝ)) * B := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ K₁ := by
            rw [Real.volume_real_Ioc_of_le h1leN₀]
            dsimp [K₁]
            nlinarith
    have hnorm2 : ‖∫ t in Ioi (N₀ : ℝ),
        (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤
        (ε / 2) / σ ^ 2 + K₂ / σ := by
      have hint_dom : IntegrableOn
          (fun t : ℝ => (ε / 2) * (Real.log t * t ^ (-(σ + 1))) + K₂ * t ^ (-(σ + 1)))
          (Ioi 1) volume :=
        ((integrableOn_Ioi_log_mul_rpow hσ0).const_mul (ε / 2)).add
          ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul K₂)
      calc ‖∫ t in Ioi (N₀ : ℝ),
            (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖
          ≤ ∫ t in Ioi (N₀ : ℝ),
              ‖(stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (N₀ : ℝ),
              ((ε / 2) * (Real.log t * t ^ (-(σ + 1))) + K₂ * t ^ (-(σ + 1))) := by
            refine setIntegral_mono_on hint2.norm (hint_dom.mono_set (Ioi_subset_Ioi h1leN₀))
              measurableSet_Ioi fun t ht => ?_
            have htN₀ : (N₀ : ℝ) < t := ht
            have ht1 : (1 : ℝ) < t := lt_of_le_of_lt h1leN₀ htN₀
            have ht0 : 0 < t := lt_trans zero_lt_one ht1
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            have hre : (-((σ : ℂ) + 1)).re = -(σ + 1) := by simp
            rw [hre]
            have hfl : N₀ ≤ ⌊t⌋₊ := Nat.le_floor (le_of_lt htN₀)
            have hfl_ge2 : 2 ≤ ⌊t⌋₊ := le_trans hN₀_ge_2 hfl
            have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) :=
              Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hfl_ge2)
            have hlog_fl_pos : 0 < Real.log (⌊t⌋₊ : ℝ) :=
              Real.log_pos (by exact_mod_cast hfl_ge2)
            have hfl_le_t : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
            have hlog_fl_le : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
              Real.log_le_log hfl_pos hfl_le_t
            have hstep1 : ‖twistedSum ρ ⌊t⌋₊ - L * (Real.log (⌊t⌋₊ : ℝ) : ℂ)‖ ≤
                (ε / 2) * Real.log (⌊t⌋₊ : ℝ) := by
              have hd := hN ⌊t⌋₊ (le_trans hN₀_ge_N hfl)
              rw [dist_eq_norm] at hd
              have hne : ((Real.log (⌊t⌋₊ : ℝ) : ℂ)) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt hlog_fl_pos)
              have hfac : twistedSum ρ ⌊t⌋₊ - L * (Real.log (⌊t⌋₊ : ℝ) : ℂ) =
                  (twistedSum ρ ⌊t⌋₊ / (Real.log (⌊t⌋₊ : ℝ) : ℂ) - L) *
                    (Real.log (⌊t⌋₊ : ℝ) : ℂ) := by
                field_simp [hne]
              rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlog_fl_pos)]
              exact mul_le_mul_of_nonneg_right (le_of_lt hd) (le_of_lt hlog_fl_pos)
            have hlog_gap : Real.log t - Real.log (⌊t⌋₊ : ℝ) ≤ Real.log 2 := by
              rw [← Real.log_div (ne_of_gt ht0) (ne_of_gt hfl_pos)]
              refine Real.log_le_log (div_pos ht0 hfl_pos) ?_
              rw [div_le_iff₀ hfl_pos]
              have hlt_succ : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
              have h1_le : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hfl_ge2
              linarith
            have hstep2 : ‖L * ((Real.log (⌊t⌋₊ : ℝ) : ℂ) - (Real.log t : ℂ))‖ ≤ K₂ := by
              rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonpos (by linarith : Real.log (⌊t⌋₊ : ℝ) - Real.log t ≤ 0), neg_sub]
              exact mul_le_mul_of_nonneg_left hlog_gap (norm_nonneg L)
            have hsub_le : ‖stepFun ρ t - L * (Real.log t : ℂ)‖ ≤ (ε / 2) * Real.log t + K₂ := by
              have hsplit : stepFun ρ t - L * (Real.log t : ℂ) =
                  (twistedSum ρ ⌊t⌋₊ - L * (Real.log (⌊t⌋₊ : ℝ) : ℂ)) +
                  L * ((Real.log (⌊t⌋₊ : ℝ) : ℂ) - (Real.log t : ℂ)) := by
                simp only [stepFun]; ring
              rw [hsplit]
              calc ‖(twistedSum ρ ⌊t⌋₊ - L * (Real.log (⌊t⌋₊ : ℝ) : ℂ)) +
                      L * ((Real.log (⌊t⌋₊ : ℝ) : ℂ) - (Real.log t : ℂ))‖
                  ≤ ‖twistedSum ρ ⌊t⌋₊ - L * (Real.log (⌊t⌋₊ : ℝ) : ℂ)‖ +
                      ‖L * ((Real.log (⌊t⌋₊ : ℝ) : ℂ) - (Real.log t : ℂ))‖ := norm_add_le _ _
                _ ≤ (ε / 2) * Real.log (⌊t⌋₊ : ℝ) + K₂ := add_le_add hstep1 hstep2
                _ ≤ (ε / 2) * Real.log t + K₂ := by
                    nlinarith [half_pos hε]
            calc ‖stepFun ρ t - L * (Real.log t : ℂ)‖ * t ^ (-(σ + 1))
                ≤ ((ε / 2) * Real.log t + K₂) * t ^ (-(σ + 1)) :=
                  mul_le_mul_of_nonneg_right hsub_le (Real.rpow_nonneg (le_of_lt ht0) _)
              _ = (ε / 2) * (Real.log t * t ^ (-(σ + 1))) + K₂ * t ^ (-(σ + 1)) := by ring
        _ ≤ ∫ t in Ioi (1 : ℝ),
              ((ε / 2) * (Real.log t * t ^ (-(σ + 1))) + K₂ * t ^ (-(σ + 1))) := by
            refine setIntegral_mono_set hint_dom ?_ (Eventually.of_forall (Ioi_subset_Ioi h1leN₀))
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := lt_trans zero_lt_one ht
            exact add_nonneg
              (mul_nonneg (le_of_lt (half_pos hε))
                (mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.rpow_nonneg (le_of_lt ht0) _)))
              (mul_nonneg hK₂ (Real.rpow_nonneg (le_of_lt ht0) _))
        _ = (ε / 2) / σ ^ 2 + K₂ / σ := by
            rw [integral_add ((integrableOn_Ioi_log_mul_rpow hσ0).const_mul (ε / 2))
                ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul K₂),
              integral_const_mul, integral_const_mul,
              integral_Ioi_log_mul_rpow_neg hσ0, integral_Ioi_rpow_neg hσ0]
            ring
    have htri := norm_add_le
      (∫ t in Ioc (1 : ℝ) (N₀ : ℝ), (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)))
      (∫ t in Ioi (N₀ : ℝ), (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)))
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ0
    have hstep_all : σ ^ 2 * ‖(∫ t in Ioc (1 : ℝ) (N₀ : ℝ),
          (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))) +
        (∫ t in Ioi (N₀ : ℝ),
          (stepFun ρ t - L * (Real.log t : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)))‖ ≤
        σ ^ 2 * K₁ + σ * K₂ + ε / 2 := by
      calc σ ^ 2 * ‖_ + _‖
          ≤ σ ^ 2 * (K₁ + ((ε / 2) / σ ^ 2 + K₂ / σ)) :=
            mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hnorm1 hnorm2)) (sq_nonneg σ)
        _ = σ ^ 2 * K₁ + σ * K₂ + ε / 2 := by field_simp [hσ_ne]; ring
    have h1 : σ ^ 2 * K₁ < ε / 4 := by
      have hσ_k1 : σ < ε / (4 * (K₁ + 1)) :=
        lt_of_lt_of_le hσ_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      have hsq_lt : σ ^ 2 < σ := by nlinarith
      have hpos : (0 : ℝ) < 4 * (K₁ + 1) := by positivity
      have hmul : σ * (4 * (K₁ + 1)) < ε := (lt_div_iff₀ hpos).mp hσ_k1
      nlinarith
    have h2 : σ * K₂ < ε / 4 := by
      have hσ_k2 : σ < ε / (4 * (K₂ + 1)) :=
        lt_of_lt_of_le hσ_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      have hpos : (0 : ℝ) < 4 * (K₂ + 1) := by positivity
      have hmul : σ * (4 * (K₂ + 1)) < ε := (lt_div_iff₀ hpos).mp hσ_k2
      nlinarith
    linarith
  exact tendsto_nhds_unique htend_L (tendsto_div_riemannZeta_nhdsWithin_zero hρ_re hζ hζ')

end OMA.P_mo_487088

theorem OMA.solution : type_of% @OMA.S_mo_487088.main :=
  fun _ hρ_re hζ hζ' =>
    ⟨OMA.P_mo_487088.conjunct1 hρ_re hζ hζ',
     OMA.P_mo_487088.conjunct2 hρ_re,
     OMA.P_mo_487088.conjunct3 hρ_re hζ hζ'⟩
