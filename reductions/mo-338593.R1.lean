import OMAStatements.S_mo_338593

/-!
# mo-338593: π(x) − Li(x) versus θ(x) − x, under the Riemann hypothesis

* `H1`: the Riemann hypothesis (Mathlib's `RiemannHypothesis`).
* `H2`: the explicit conditional Chebyshev bound `|θ(x) − x| ≤ √x (log x)^2` for
  `x ≥ 2521008887^3` (von Koch 1901; weaker by a factor `8π` than Schoenfeld 1976, Theorem 10).
  This is the text of `Mills.mem_Ioo.R1.H2`, word for word.

`main` (unconditional glue). Below `2521008887^3` the trivial bound `|θ(t) − t| ≤ t` holds, so
`|θ(t) − t| ≤ K √t (log t)^2` for every `t ≥ 2`, with an explicit `K`. Abel summation
(Mathlib's `Chebyshev.primeCounting_eq_theta_div_log_add_integral`) gives
`π(x) = θ(x)/log x + ∫₂ˣ θ(t)/(t log² t) dt`, and integrating `d(t/log t) = (1/log t − 1/log² t) dt`
gives `Li(x) = x/log x − 2/log 2 + ∫₂ˣ dt/log² t`. Hence
`(π(x) − Li(x)) − (θ(x) − x) = (θ(x) − x)(1/log x − 1) + 2/log 2 + ∫₂ˣ (θ(t) − t)/(t log² t) dt`,
and the integral is at most `∫₂ˣ K/√t dt ≤ 2K√x`. So the difference is at most
`(3K + 3) √x (log x)^2` for `x ≥ 3`.
-/

namespace OMA.R_mo_338593_R1

open Real

/-- The Riemann hypothesis. -/
def H1 : Prop :=
  RiemannHypothesis

/-- Explicit conditional Chebyshev error bound `|θ(x) - x| ≤ √x (log x)^2` for `x ≥ 2521008887^3` (weaker by `8π` than Schoenfeld 1976, Theorem 10). -/
def H2 : Prop :=
  RiemannHypothesis → ∀ x : ℝ, (2521008887 : ℝ) ^ 3 ≤ x →
    |∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p - x| ≤
      Real.sqrt x * (Real.log x) ^ 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f2ee65c12cd6ff63e1a45f455e84158d32a1d9f/proofs/Mills.mem_Ioo.R1.H2.lean
-- (the set rewrite in its final theorem, by RiverMint)
/-- The prime sum of `H2` is Mathlib's `Chebyshev.theta`. -/
lemma sum_log_primes_eq_theta (x : ℝ) :
    (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p) = Chebyshev.theta x := by
  unfold Chebyshev.theta
  have hset : (Finset.Iic ⌊x⌋₊).filter Nat.Prime = (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
    exact ⟨fun ⟨hp, hprime⟩ => ⟨⟨hprime.pos, hp⟩, hprime⟩,
      fun ⟨⟨_, hp⟩, hprime⟩ => ⟨hp, hprime⟩⟩
  rw [hset]

lemma half_lt_log_of_two_le {t : ℝ} (ht : 2 ≤ t) : 1 / 2 < Real.log t := by
  have h2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  linarith [Real.log_two_gt_d9]

/-- A bound `|θ(t) − t| ≤ K √t (log t)^2` for every `t ≥ 2`, from the bound above `X₀`. -/
lemma theta_bound_all {X₀ : ℝ} (hX₀ : 1 ≤ X₀)
    (h : ∀ x : ℝ, X₀ ≤ x → |Chebyshev.theta x - x| ≤ Real.sqrt x * Real.log x ^ 2)
    {t : ℝ} (ht : 2 ≤ t) :
    |Chebyshev.theta t - t| ≤ (4 * X₀) * (Real.sqrt t * Real.log t ^ 2) := by
  have hL := half_lt_log_of_two_le ht
  have hsq0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hprod0 : 0 ≤ Real.sqrt t * Real.log t ^ 2 := by positivity
  rcases le_or_gt X₀ t with hXt | hXt
  · calc |Chebyshev.theta t - t| ≤ Real.sqrt t * Real.log t ^ 2 := h t hXt
      _ = 1 * (Real.sqrt t * Real.log t ^ 2) := (one_mul _).symm
      _ ≤ (4 * X₀) * (Real.sqrt t * Real.log t ^ 2) := by gcongr; linarith
  · -- trivial range: `0 ≤ θ t ≤ log 4 · t ≤ 2t`, so `|θ t − t| ≤ t`
    have hθ0 := Chebyshev.theta_nonneg t
    have hθ4 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ t by linarith)
    have hlog4 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_two_lt_d9]
    have habs : |Chebyshev.theta t - t| ≤ t := by
      rw [abs_le]; constructor <;> nlinarith
    have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
    have hsX : Real.sqrt t ≤ X₀ := by nlinarith
    have hL2 : 1 ≤ 4 * Real.log t ^ 2 := by nlinarith
    calc |Chebyshev.theta t - t| ≤ t := habs
      _ = Real.sqrt t * Real.sqrt t := hs.symm
      _ ≤ Real.sqrt t * X₀ := by gcongr
      _ ≤ Real.sqrt t * X₀ * (4 * Real.log t ^ 2) := by
          have : 0 ≤ Real.sqrt t * X₀ := by positivity
          nlinarith
      _ = (4 * X₀) * (Real.sqrt t * Real.log t ^ 2) := by ring

lemma log_ne_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : Real.log t ≠ 0 :=
  (lt_trans (by norm_num) (half_lt_log_of_two_le ht)).ne'

/-- `Li x = x / log x − 2 / log 2 + ∫₂ˣ dt / log² t`, by integrating `d(t / log t)`. -/
lemma Li_eq {x : ℝ} (hx : 2 ≤ x) :
    OMA.S_mo_338593.Li x =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have hmem : ∀ t ∈ Set.uIcc (2 : ℝ) x, 2 ≤ t := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht; exact ht.1
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun y : ℝ => y / Real.log y) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    have h2 := hmem t ht
    have hlog := log_ne_zero_of_two_le h2
    have ht0 : t ≠ 0 := by linarith
    have hd : HasDerivAt (fun y : ℝ => y / Real.log y)
        ((1 * Real.log t - t * t⁻¹) / Real.log t ^ 2) t :=
      (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hlog
    convert hd using 1
    field_simp
  have hc1 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
    intro t ht
    have h2 := hmem t ht
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (log_ne_zero_of_two_le h2)).continuousWithinAt
  have hc2 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.uIcc 2 x) := by
    intro t ht
    have h2 := hmem t ht
    exact (continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2)
      (pow_ne_zero 2 (log_ne_zero_of_two_le h2))).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc1.sub hc2).intervalIntegrable)
  rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable] at hFTC
  unfold OMA.S_mo_338593.Li
  linarith

/-- `∫₂ˣ K/√t dt ≤ 2K√x`, by the antiderivative `2K√t`. -/
lemma integral_inv_sqrt_le {x K : ℝ} (hx : 2 ≤ x) (hK : 0 ≤ K) :
    ∫ t in (2 : ℝ)..x, 2 * K * (1 / (2 * Real.sqrt t)) ≤ 2 * K * Real.sqrt x := by
  have hmem : ∀ t ∈ Set.uIcc (2 : ℝ) x, 2 ≤ t := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht; exact ht.1
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun y : ℝ => 2 * K * Real.sqrt y) (2 * K * (1 / (2 * Real.sqrt t))) t := by
    intro t ht
    have h2 := hmem t ht
    exact (Real.hasDerivAt_sqrt (by linarith)).const_mul (2 * K)
  have hc : ContinuousOn (fun t : ℝ => 2 * K * (1 / (2 * Real.sqrt t))) (Set.uIcc 2 x) := by
    intro t ht
    have h2 := hmem t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    exact (continuousAt_const.mul (continuousAt_const.div
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
        (mul_pos two_pos hs).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
  have : 0 ≤ 2 * K * Real.sqrt 2 := by positivity
  linarith

/-- RH and the explicit Chebyshev bound give the statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_338593.main := by
  intro hRH h2
  set X₀ : ℝ := (2521008887 : ℝ) ^ 3 with hX₀def
  have hX₀ : 1 ≤ X₀ := by rw [hX₀def]; norm_num
  have hθ : ∀ x : ℝ, X₀ ≤ x → |Chebyshev.theta x - x| ≤ Real.sqrt x * Real.log x ^ 2 := by
    intro x hx
    rw [← sum_log_primes_eq_theta x]
    exact h2 hRH x hx
  set K : ℝ := 4 * X₀ with hKdef
  have hK : 1 ≤ K := by rw [hKdef]; linarith
  refine ⟨3 * K + 3, 3, fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := by linarith
  -- Abel summation for `π` and integration by parts for `Li`
  have hπ := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hLi := Li_eq hx2
  have hmem : ∀ t ∈ Set.uIcc (2 : ℝ) x, 2 ≤ t := fun t ht => by
    rw [Set.uIcc_of_le hx2] at ht; exact ht.1
  have hI1 : IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hI2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hJ : (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) -
      (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) =
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_sub hI1 hI2]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h2 := hmem t ht
    have ht0 : t ≠ 0 := by linarith
    have hl := log_ne_zero_of_two_le h2
    field_simp
  have hIJ : IntervalIntegrable
      (fun t : ℝ => (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) MeasureTheory.volume 2 x := by
    refine (hI1.sub hI2).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hx2] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl := log_ne_zero_of_two_le (by linarith [ht.1] : (2 : ℝ) ≤ t)
    field_simp
  -- the integral of `(θ − id)/(t log² t)` is at most `2K√x`
  have hJbound : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)| ≤
      2 * K * Real.sqrt x := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx2).trans ?_
    refine le_trans ?_ (integral_inv_sqrt_le hx2 (by linarith))
    have hcg : ContinuousOn (fun t : ℝ => 2 * K * (1 / (2 * Real.sqrt t))) (Set.Icc 2 x) := by
      intro t ht
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith [ht.1])
      exact (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
          (mul_pos two_pos hs).ne')).continuousWithinAt
    refine intervalIntegral.integral_mono_on hx2 hIJ.abs
      (hcg.intervalIntegrable_of_Icc hx2) fun t ht => ?_
    have h2 : 2 ≤ t := ht.1
    have hb := theta_bound_all hX₀ hθ h2
    have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
    have hsp : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hl := log_ne_zero_of_two_le h2
    have hden : 0 < t * Real.log t ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have : 2 * K * (1 / (2 * Real.sqrt t)) * (t * Real.log t ^ 2) =
        (4 * X₀) * (Real.sqrt t * Real.log t ^ 2) := by
      have e : 2 * K * (1 / (2 * Real.sqrt t)) * (t * Real.log t ^ 2) =
          K * (t / Real.sqrt t) * Real.log t ^ 2 := by field_simp
      rw [e, Real.div_sqrt, hKdef]; ring
    rw [this]; exact hb
  -- assemble
  have hlogx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hsqx : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hL : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hSL : 1 ≤ Real.sqrt x * Real.log x ^ 2 := by nlinarith
  have hθx := theta_bound_all hX₀ hθ hx2
  have hlog2 : 2 / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9]
  have hlog2' : 0 ≤ 2 / Real.log 2 := by positivity
  have hinv : |1 / Real.log x - 1| ≤ 1 := by
    have h1 : 0 < 1 / Real.log x := by positivity
    have h2 : 1 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; exact hlogx
    rw [abs_le]; constructor <;> linarith
  generalize hJdef : (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) = J
    at hJ hJbound
  have hkey : ((Nat.primeCounting ⌊x⌋₊ : ℝ) - OMA.S_mo_338593.Li x) -
      (Chebyshev.theta x - x) =
      (Chebyshev.theta x - x) * (1 / Real.log x - 1) + 2 / Real.log 2 + J := by
    rw [hπ, hLi, ← hJ]; ring
  rw [hkey]
  generalize Chebyshev.theta x - x = E at hθx ⊢
  have hEa : |E * (1 / Real.log x - 1)| ≤ K * (Real.sqrt x * Real.log x ^ 2) := by
    rw [abs_mul, hKdef]
    calc |E| * |1 / Real.log x - 1| ≤ |E| * 1 := by gcongr
      _ = |E| := mul_one _
      _ ≤ _ := hθx
  have hJ' : |J| ≤ 2 * K * (Real.sqrt x * Real.log x ^ 2) := by
    refine hJbound.trans ?_
    have : 0 ≤ 2 * K * Real.sqrt x := by positivity
    nlinarith
  calc |E * (1 / Real.log x - 1) + 2 / Real.log 2 + J|
      ≤ |E * (1 / Real.log x - 1)| + |2 / Real.log 2| + |J| := abs_add_three _ _ _
    _ ≤ K * (Real.sqrt x * Real.log x ^ 2) + 3 * (Real.sqrt x * Real.log x ^ 2) +
          2 * K * (Real.sqrt x * Real.log x ^ 2) := by
        rw [abs_of_nonneg hlog2']; linarith
    _ = (3 * K + 3) * Real.sqrt x * Real.log x ^ 2 := by ring

end OMA.R_mo_338593_R1
