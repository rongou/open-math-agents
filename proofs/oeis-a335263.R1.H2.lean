import OMAReductions.R_oeis_a335263_R1
import Mathlib

/-!
# Unconditional analytic inputs for `oeis-a335263.R1` (step `H2`)

1. `ZetaHalfLogDeriv.zeta_half_part`: `Re ζ(1/2) < 0` (Dirichlet eta argument) and
   `Re (ζ'(1/2)/ζ(1/2)) = π/4 + γ/2 + log(8π)/2`, from `Λ(1-s) = Λ(s)` (so `Λ'(1/2) = 0`),
   `ζ = Λ / Gammaℝ`, and the log-derivative of `Gammaℝ` at `1/2` obtained by differentiating
   `Gammaℝ (1-s) Gammaℝ (1+s) = 1 / cos (π s / 2)` and `Gammaℝ s Gammaℝ (s+1) = Gammaℂ s`.
2. `ZetaPolyGrowth.norm_riemannZeta_le_sq`: `‖ζ s‖ ≤ 2 (1 + ‖s‖)^2` on `1/2 ≤ Re s`, `1 ≤ ‖s - 1‖`,
   via the first-order Euler–Maclaurin formula.
3. `ZetaLogL1.log_L1_part`: uniform local `L¹` bound for `log ‖ζ‖`.
-/

-- Source (Euler–Maclaurin section, reused verbatim except `norm_riemannZeta_le_two`, `norm_riemannZeta_le_sq`,
-- `norm_riemannZeta_le_of_re_ge`): https://github.com/lefttosolve2/open-math-agents/blob/56085b25e5636d1e261abfb5b10a3f6bf842b463/proofs/wp-lindelof-hypothesis-that-for-all-varepsilon-0-zeta-1-2-it-o-t-varepsilon.R1.H2.lean
namespace ZetaPolyGrowth

open Real Complex Set MeasureTheory Filter
open scoped Topology

/-- The Euler–Maclaurin remainder integral `∫_{1}^{∞} (1 - {x}) x^{-(s+1)} dx`. -/
private noncomputable def emIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

/-- The Euler–Maclaurin analytic continuation `1 / (s - 1) + s * emIntegral s`. -/
private noncomputable def emZeta (s : ℂ) : ℂ :=
  1 / (s - 1) + s * emIntegral s

private lemma measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (Int.cast_mono.comp Int.floor_mono).measurable
  exact measurable_id.sub hfl

private lemma measurable_emIntegrand (s : ℂ) :
    Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
  have h1 : Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract_real)
  have h2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) := by fun_prop
  exact h1.mul h2

/-- Integrability of `x ↦ (1 - {x}) * x^{-(s+1)}` on `Ioi 1` for `0 < s.re`. -/
private lemma integrableOn_emIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Ioi (1 : ℝ)) volume := by
  have hdom : IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1))) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)
  refine hdom.mono' (measurable_emIntegrand s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  rw [abs_of_nonneg (by linarith)]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  nlinarith [Real.rpow_pos_of_pos hx0 (-(s.re + 1))]

/-- Step identity on `[n, n + 1]` for `n ≥ 1`:
`(n : ℂ) ^ (-s) = ∫ x in n..(n+1), x^(-s) + s * ∫ x in n..(n+1), (1 - fract x) * x^(-(s+1))`. -/
private lemma euler_maclaurin_step (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) : ℂ) ^ (-s) =
      (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) +
      s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  let g : ℝ → ℂ := fun x => ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s)
  let g' : ℝ → ℂ := fun x =>
    -(x : ℂ) ^ (-s) - s * (((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
  have hderiv : ∀ x ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) (-1) x := by
      have hr : HasDerivAt (fun t : ℝ => ((n + 1 : ℕ) : ℝ) - t) (0 - 1) x :=
        (hasDerivAt_const x ((n + 1 : ℕ) : ℝ)).sub (hasDerivAt_id x)
      exact (hr.ofReal_comp).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := -s)).comp_ofReal
      exact hc.congr_deriv (by simp only [id_eq]; ring)
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    dsimp only [g']
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp]
    ring
  have hcont_g' : IntervalIntegrable g' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have hc1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s)) x :=
      Complex.continuousAt_ofReal_cpow_const x (-s) (Or.inr hx_pos.ne')
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr hx_pos.ne')
    have hc3 : ContinuousAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) x := by fun_prop
    exact (hc1.neg.sub (continuousAt_const.mul (hc3.mul hc2))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g'
  have hg_hi : g ((n + 1 : ℕ) : ℝ) = 0 := by simp [g]
  have hg_lo : g (n : ℝ) = ((n : ℝ) : ℂ) ^ (-s) := by
    simp [g, Nat.cast_add, Nat.cast_one]
  rw [hg_hi, hg_lo, zero_sub] at hftc
  have hcont1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x (-s)
      (Or.inr (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
  have hcont2 : IntervalIntegrable
      (fun x : ℝ => ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1))
        (Or.inr (lt_of_lt_of_le hn_pos hx.1).ne')
    have hc3 : ContinuousAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) x := by fun_prop
    exact (hc3.mul hc2).continuousWithinAt
  have hcont1_neg : IntervalIntegrable (fun x : ℝ => -(x : ℂ) ^ (-s)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    hcont1.neg
  have hsplit : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' x =
      -(∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) -
      s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    dsimp only [g']
    rw [intervalIntegral.integral_sub hcont1_neg (hcont2.const_mul s),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hfract : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hfl : ⌊x⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hx.1.le, by push_cast at hx ⊢; linarith [hx.2]⟩
    have hfr : Int.fract x = x - (n : ℝ) := by
      rw [Int.fract, hfl]; norm_cast
    rw [hfr]
    congr 2; push_cast; ring
  rw [hsplit, hfract] at hftc
  linear_combination hftc

/-- For `1 < s.re`, `riemannZeta s = emZeta s`. -/
private lemma riemannZeta_eq_emZeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = emZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have h1s_ne : 1 - s ≠ 0 := by intro h0; apply hs1; linear_combination -h0
  have hsum_step : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s) =
        (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simpa using euler_maclaurin_step s 1 le_rfl
      · rw [Finset.sum_range_succ, ih hNpos]
        have hstep := euler_maclaurin_step s (N + 1) (by omega)
        have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
        have hint_p1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le h1]
          intro x hx
          exact (Complex.continuousAt_ofReal_cpow_const x (-s)
            (Or.inr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1).ne')).continuousWithinAt
        have hint_p2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le h2]
          intro x hx
          exact (Complex.continuousAt_ofReal_cpow_const x (-s)
            (Or.inr (lt_of_lt_of_le (by linarith : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)) hx.1).ne')).continuousWithinAt
        have hint_em1 : IntervalIntegrable
            (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
            volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
            ((integrableOn_emIntegrand hs0).mono_set Ioc_subset_Ioi_self)
        have hint_em2 : IntervalIntegrable
            (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
            volume ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
            ((integrableOn_emIntegrand hs0).mono_set (fun x hx => lt_of_le_of_lt h1 hx.1))
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint_p1 hint_p2
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals hint_em1 hint_em2
        rw [show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by norm_cast, hstep]
        linear_combination hadd1 + s * hadd2
  have hpow_int : ∀ N : ℕ, 1 ≤ N →
      (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
        (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) := by
    intro N _
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hderiv : ∀ x ∈ uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      intro x hx
      rw [Set.uIcc_of_le h1] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hc := (((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := 1 - s)).comp_ofReal).div_const (1 - s)
      refine hc.congr_deriv ?_
      have hexp : 1 - s - 1 = -s := by ring
      rw [hexp, mul_one, mul_div_cancel_left₀ _ h1s_ne]
      rfl
    have hcont : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le h1]
      intro x hx
      exact (Complex.continuousAt_ofReal_cpow_const x (-s)
        (Or.inr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp [hs1, h1s_ne]
    ring
  have hlhs : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum : Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ s) := by
      have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
      refine Summable.of_norm ?_
      refine h1.congr fun k => ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hk, one_div]
      norm_cast
    refine hsum.hasSum.tendsto_sum_nat.congr fun N => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one, Complex.cpow_neg, one_div]
  have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hrhs1 : Tendsto (fun N : ℕ => (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
      atTop (𝓝 (1 / (s - 1))) := by
    have hpow0 : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hr : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      refine (hr.comp hnat).congr fun N => ?_
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hre_eq : -(s.re - 1) = (1 - s).re := by simp
      rw [Function.comp_apply, hre_eq, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hsub : Tendsto (fun N : ℕ => (1 : ℂ) - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow0
    exact hsub.div_const (s - 1)
  have hrhs2 : Tendsto (fun N : ℕ =>
      ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) atTop
      (𝓝 (emIntegral s)) := by
    dsimp only [emIntegral]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (E := ℂ) (μ := volume) (b := fun N : ℕ => ((N + 1 : ℕ) : ℝ))
      (f := fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (1 : ℝ) (integrableOn_emIntegrand hs0) hnat
  have hrhs : Tendsto (fun N : ℕ =>
      (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (emZeta s)) := by
    dsimp only [emZeta]
    exact hrhs1.add (hrhs2.const_mul s)
  have hev : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hsum_step N hN, hpow_int N hN]
  exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)

/-- `emIntegral` is complex-differentiable at every `s` with `0 < s.re`. -/
private lemma differentiableAt_emIntegral {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ emIntegral s₀ := by
  let ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by positivity
  let F : ℂ → ℝ → ℂ := fun s x => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    -((1 - Int.fract x : ℝ) : ℂ) * (Real.log x : ℂ) * (x : ℂ) ^ (-(s + 1))
  let bound : ℝ → ℝ := fun x => (2 / ε) * x ^ (-(1 + ε / 2))
  have hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul (2 / ε)
  have hhasDeriv : HasDerivAt (fun s => ∫ x in Ioi (1 : ℝ), F s x)
      (∫ x in Ioi (1 : ℝ), F' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (μ := volume.restrict (Ioi (1 : ℝ)))
      (Metric.ball_mem_nhds s₀ hε)
      ?_ (integrableOn_emIntegrand hs₀) ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun s => (measurable_emIntegrand s).aestronglyMeasurable
    · have h1 : Measurable (fun x : ℝ => -((1 - Int.fract x : ℝ) : ℂ) * (Real.log x : ℂ)) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract_real)).neg.mul
          (Complex.continuous_ofReal.measurable.comp Real.measurable_log)
      exact (h1.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := lt_trans (by norm_num) hx1
      have hs_re : ε ≤ s.re := by
        have hdist : ‖s - s₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa using Complex.abs_re_le_norm (s - s₀)
        have := (abs_le.mp (le_trans hre hdist.le)).1
        dsimp only [ε] at this ⊢
        linarith
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
      have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg hx1.le)]
      have hlog_le : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
        have h1 : Real.log (x ^ (ε / 2)) ≤ x ^ (ε / 2) :=
          le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)) (by linarith)
        rw [Real.log_rpow hx0] at h1
        calc Real.log x = (2 / ε) * ((ε / 2) * Real.log x) := by field_simp [hε.ne']
          _ ≤ (2 / ε) * x ^ (ε / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpow_le : x ^ (-(s + 1)).re ≤ x ^ (-(1 + ε)) := by
        have hre_eq : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre_eq]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      have hcomb : x ^ (ε / 2) * x ^ (-(1 + ε)) = x ^ (-(1 + ε / 2)) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hstep1 : (1 - Int.fract x) * Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
        calc (1 - Int.fract x) * Real.log x
            ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hx1.le)
          _ = Real.log x := one_mul _
          _ ≤ (2 / ε) * x ^ (ε / 2) := hlog_le
      calc (1 - Int.fract x) * Real.log x * x ^ (-(s + 1)).re
          ≤ ((2 / ε) * x ^ (ε / 2)) * x ^ (-(1 + ε)) :=
            mul_le_mul hstep1 hpow_le (Real.rpow_pos_of_pos hx0 _).le (by positivity)
        _ = (2 / ε) * (x ^ (ε / 2) * x ^ (-(1 + ε))) := by ring
        _ = (2 / ε) * x ^ (-(1 + ε / 2)) := by rw [hcomb]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hx0 : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
      dsimp only [F, F']
      have h1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).neg
      have hcpow := h1.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
      have hmul := hcpow.const_mul ((1 - Int.fract x : ℝ) : ℂ)
      refine hmul.congr_deriv ?_
      rw [← Complex.ofReal_log hx0.le]
      ring
  exact hhasDeriv.differentiableAt

/-- Analytic continuation of `riemannZeta = emZeta` to `{s | 0 < s.re ∧ s.im ≠ 0}`. -/
private lemma riemannZeta_eq_emZeta_of_im_ne_zero {s : ℂ} (hs : 0 < s.re) (him : s.im ≠ 0) :
    riemannZeta s = emZeta s := by
  have hdiff_on : ∀ U : Set ℂ, IsOpen U → (∀ z ∈ U, 0 < z.re ∧ z ≠ 1) →
      AnalyticOnNhd ℂ riemannZeta U ∧ AnalyticOnNhd ℂ emZeta U := by
    intro U hUopen hU
    constructor
    · refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro z hz
      exact (differentiableAt_riemannZeta (hU z hz).2).differentiableWithinAt
    · refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro z hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) z :=
        (differentiableAt_const _).div ((differentiableAt_id).sub_const 1)
          (sub_ne_zero.mpr (hU z hz).2)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => w * emIntegral w) z :=
        differentiableAt_id.mul (differentiableAt_emIntegral (hU z hz).1)
      exact (h1.add h2).differentiableWithinAt
  rcases lt_or_gt_of_ne him with hneg | hpos
  · let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.im < 0}
    have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hUconv : Convex ℝ U :=
      (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
    have hUsub : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1 := fun z hz =>
      ⟨hz.1, fun h1 => by have h2 := hz.2; rw [h1, Complex.one_im] at h2; linarith⟩
    obtain ⟨hA1, hA2⟩ := hdiff_on U hUopen hUsub
    let z₀ : ℂ := ⟨2, -1⟩
    have hz₀_mem : z₀ ∈ U := by simp [U, z₀]
    have hev : riemannZeta =ᶠ[𝓝 z₀] emZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by simp [z₀])] with z hz
      exact riemannZeta_eq_emZeta_of_one_lt hz
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUconv.isPreconnected hz₀_mem hev ⟨hs, hneg⟩
  · let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
    have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
    have hUconv : Convex ℝ U :=
      (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
    have hUsub : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1 := fun z hz =>
      ⟨hz.1, fun h1 => by have h2 := hz.2; rw [h1, Complex.one_im] at h2; linarith⟩
    obtain ⟨hA1, hA2⟩ := hdiff_on U hUopen hUsub
    let z₀ : ℂ := ⟨2, 1⟩
    have hz₀_mem : z₀ ∈ U := by simp [U, z₀]
    have hev : riemannZeta =ᶠ[𝓝 z₀] emZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by simp [z₀])] with z hz
      exact riemannZeta_eq_emZeta_of_one_lt hz
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUconv.isPreconnected hz₀_mem hev ⟨hs, hpos⟩

/-- `‖ζ s‖ ≤ 2` on `2 ≤ Re s`. -/
theorem norm_riemannZeta_le_two {s : ℂ} (hre2 : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum_norm : Summable (fun k : ℕ => ‖1 / ((k : ℂ) + 1) ^ s‖) := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs1)
    refine h1.congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hk, one_div]
    norm_cast
  have hsq2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  have hle_sum : ‖∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ s‖ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    calc ‖∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ s‖
        ≤ ∑' k : ℕ, ‖1 / ((k : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
          refine Summable.tsum_le_tsum (fun k => ?_) hsum_norm hsq2
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
          rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos hk0]
          have hpow : ((k : ℝ) + 1) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ s.re := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num; linarith)
          exact one_div_le_one_div_of_le (by positivity) hpow
  have htele : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [hsq2.tsum_eq_zero_add]
    have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    have htail : ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
      calc ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2
          ≤ ∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
            refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 1).mpr hsq2) htel.summable
            have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have hsub : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
                1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
            rw [hsub]
            push_cast
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = 1 := htel.tsum_eq
    have h0_eq : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    linarith
  linarith

/-- Polynomial bound `‖ζ(s)‖ ≤ 2 (1 + ‖s‖)^2` on `1/2 ≤ Re s`, `1 ≤ ‖s - 1‖`. -/
theorem norm_riemannZeta_le_sq :
    ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ 2 * (1 + ‖s‖) ^ 2 := by
  intro s hre hs1
  have hsq : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
  by_cases hre2 : 2 ≤ s.re
  · have h2 := norm_riemannZeta_le_two hre2
    have h1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
    linarith
  · push Not at hre2
    have him_ne : s.im ≠ 0 := by
      intro h0
      have hre1 : ‖s - 1‖ = |s.re - 1| := by
        rw [show s - 1 = ((s.re - 1 : ℝ) : ℂ) by
          apply Complex.ext <;> simp [h0], Complex.norm_real, Real.norm_eq_abs]
      rw [hre1] at hs1
      have : |s.re - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    rw [riemannZeta_eq_emZeta_of_im_ne_zero (by linarith) him_ne, emZeta]
    have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact (div_le_one (by linarith)).mpr hs1
    have hint_norm : ‖emIntegral s‖ ≤ 2 := by
      have hdom : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)
      have hle : ‖emIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) := by
        calc ‖emIntegral s‖
            ≤ ∫ x in Ioi (1 : ℝ), ‖((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) := by
              refine setIntegral_mono_on (integrableOn_emIntegrand (by linarith)).norm hdom
                measurableSet_Ioi fun x hx => ?_
              have hx1 : 1 < x := Set.mem_Ioi.mp hx
              have hx0 : 0 < x := lt_trans (by norm_num) hx1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_cpow_eq_rpow_re_of_pos hx0]
              have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
              have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
              rw [abs_of_nonneg (by linarith)]
              have hpow : x ^ (-(s + 1)).re ≤ x ^ (-(3 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hx1.le (by simp; linarith)
              nlinarith [Real.rpow_pos_of_pos hx0 (-(s + 1)).re]
      have heval : ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) = 2 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
        norm_num
      linarith
    calc ‖(1 : ℂ) / (s - 1) + s * emIntegral s‖
        ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖s * emIntegral s‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) / (s - 1)‖ + ‖s‖ * ‖emIntegral s‖ := by rw [norm_mul]
      _ ≤ 1 + ‖s‖ * 2 := by
          have := mul_le_mul_of_nonneg_left hint_norm (norm_nonneg s)
          linarith
      _ ≤ 2 * (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]

/-- Euler–Maclaurin growth bound on `1/10 ≤ Re s`, `Im s ≠ 0`. -/
theorem norm_riemannZeta_le_of_re_ge {s : ℂ} (hre : 1 / 10 ≤ s.re) (him : s.im ≠ 0) :
    ‖riemannZeta s‖ ≤ 1 / |s.im| + 10 * ‖s‖ := by
  rw [riemannZeta_eq_emZeta_of_im_ne_zero (by linarith) him, emZeta]
  have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / |s.im| := by
    rw [norm_div, norm_one]
    have hge : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    exact one_div_le_one_div_of_le (abs_pos.mpr him) hge
  have hint_norm : ‖emIntegral s‖ ≤ 10 := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(11 / 10 : ℝ))) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)
    have hle : ‖emIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(11 / 10 : ℝ)) := by
      calc ‖emIntegral s‖
          ≤ ∫ x in Ioi (1 : ℝ), ‖((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(11 / 10 : ℝ)) := by
            refine setIntegral_mono_on (integrableOn_emIntegrand (by linarith)).norm hdom
              measurableSet_Ioi fun x hx => ?_
            have hx1 : 1 < x := Set.mem_Ioi.mp hx
            have hx0 : 0 < x := lt_trans (by norm_num) hx1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
            have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
            rw [abs_of_nonneg (by linarith)]
            have hpow : x ^ (-(s + 1)).re ≤ x ^ (-(11 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le (by simp; linarith)
            nlinarith [Real.rpow_pos_of_pos hx0 (-(s + 1)).re]
    have heval : ∫ x in Ioi (1 : ℝ), x ^ (-(11 / 10 : ℝ)) = 10 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(11 / 10 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
      norm_num
    linarith
  calc ‖(1 : ℂ) / (s - 1) + s * emIntegral s‖
      ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖s * emIntegral s‖ := norm_add_le _ _
    _ = ‖(1 : ℂ) / (s - 1)‖ + ‖s‖ * ‖emIntegral s‖ := by rw [norm_mul]
    _ ≤ 1 / |s.im| + 10 * ‖s‖ := by
        have := mul_le_mul_of_nonneg_left hint_norm (norm_nonneg s)
        linarith

end ZetaPolyGrowth


namespace ZetaHalfLogDeriv

open Complex Real Filter Topology

/-- Log-derivative identities for `Gammaℝ` at `1/2`. -/
theorem logDeriv_Gammaℝ_half :
    deriv Gammaℝ (1 / 2) / Gammaℝ (1 / 2) =
      ((-(Real.log (2 * π)) - eulerMascheroniConstant - 2 * Real.log 2 - π / 2) / 2 : ℝ) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hdiffG : ∀ s : ℂ, Gammaℝ s ≠ 0 → DifferentiableAt ℂ Gammaℝ s := by
    intro s hs
    have h : DifferentiableAt ℂ (fun y => ((Gammaℝ y)⁻¹)⁻¹) s :=
      (differentiable_Gammaℝ_inv s).inv (inv_ne_zero hs)
    simp only [inv_inv] at h
    exact h
  have hg1ne : Gammaℝ (1 / 2) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hg3ne : Gammaℝ (3 / 2) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  set g1 := Gammaℝ (1 / 2) with hg1
  set g3 := Gammaℝ (3 / 2) with hg3
  set d1 := deriv Gammaℝ (1 / 2) with hd1
  set d3 := deriv Gammaℝ (3 / 2) with hd3
  have hD1 : HasDerivAt Gammaℝ d1 (1 / 2) := (hdiffG _ hg1ne).hasDerivAt
  have hD3 : HasDerivAt Gammaℝ d3 (3 / 2) := (hdiffG _ hg3ne).hasDerivAt
  -- reflection: Gammaℝ (1 - s) * Gammaℝ (1 + s) = (cos (π s / 2))⁻¹
  set cs := Complex.cos (π * (1 / 2) / 2) with hcs
  set sn := Complex.sin (π * (1 / 2) / 2) with hsn
  have hcs_eq : cs = ((√2 / 2 : ℝ) : ℂ) := by
    rw [hcs, show (π : ℂ) * (1 / 2) / 2 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_pi_div_four]
  have hsn_eq : sn = ((√2 / 2 : ℝ) : ℂ) := by
    rw [hsn, show (π : ℂ) * (1 / 2) / 2 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin,
      Real.sin_pi_div_four]
  have hcs_ne : cs ≠ 0 := by
    rw [hcs_eq, ofReal_ne_zero]; positivity
  have hEqI : -d1 * g3 + g1 * d3 = -(-sn * (π / 2)) / cs ^ 2 := by
    have hL1 : HasDerivAt (fun s : ℂ => Gammaℝ (1 - s)) (d1 * (-1)) (1 / 2) := by
      have h1 : HasDerivAt Gammaℝ d1 (1 - 1 / 2) := by
        convert hD1 using 2; norm_num
      exact h1.comp (1 / 2 : ℂ) (((hasDerivAt_id (1 / 2 : ℂ)).const_sub (1 : ℂ)).congr_deriv (by simp))
    have hL3 : HasDerivAt (fun s : ℂ => Gammaℝ (1 + s)) (d3 * 1) (1 / 2) := by
      have h1 : HasDerivAt Gammaℝ d3 (1 + 1 / 2) := by
        convert hD3 using 2; norm_num
      exact h1.comp (1 / 2 : ℂ) ((hasDerivAt_id (1 / 2 : ℂ)).const_add (1 : ℂ))
    have hL : HasDerivAt (fun s : ℂ => Gammaℝ (1 - s) * Gammaℝ (1 + s))
        (d1 * (-1) * Gammaℝ (1 + 1 / 2) + Gammaℝ (1 - 1 / 2) * (d3 * 1)) (1 / 2) := hL1.mul hL3
    have hc : HasDerivAt (fun s : ℂ => Complex.cos (π * s / 2)) (-sn * (π / 2)) (1 / 2) := by
      have h0 : HasDerivAt (fun s : ℂ => (π : ℂ) * s / 2) (π / 2) (1 / 2) := by
        simpa using ((hasDerivAt_id (1 / 2 : ℂ)).const_mul (π : ℂ)).div_const 2
      have := (Complex.hasDerivAt_cos (π * (1 / 2) / 2)).comp (1 / 2 : ℂ) h0
      rw [hsn]; exact this
    have hR := hc.inv (by simpa [hcs] using hcs_ne)
    have hfun : (fun s : ℂ => Gammaℝ (1 - s) * Gammaℝ (1 + s)) =
        fun s : ℂ => (Complex.cos (π * s / 2))⁻¹ := by
      funext s; exact Gammaℝ_one_sub_mul_Gammaℝ_one_add s
    rw [hfun] at hL
    have := hL.unique hR
    have e1 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
    have e2 : (1 : ℂ) + 1 / 2 = 3 / 2 := by norm_num
    simp only [e1, e2] at this
    rw [← hcs] at this
    linear_combination this
  have hEqP1 : g1 * g3 = cs⁻¹ := by
    have := Gammaℝ_one_sub_mul_Gammaℝ_one_add (1 / 2)
    have e1 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
    have e2 : (1 : ℂ) + 1 / 2 = 3 / 2 := by norm_num
    rw [e1, e2] at this
    rw [this]
  -- duplication: Gammaℝ s * Gammaℝ (s + 1) = Gammaℂ s
  set L : ℂ := ((-(Real.log (2 * π)) - eulerMascheroniConstant - 2 * Real.log 2 : ℝ) : ℂ) with hL
  have hEqII : d1 * g3 + g1 * d3 = Gammaℂ (1 / 2) * L := by
    have hL3 : HasDerivAt (fun s : ℂ => Gammaℝ (s + 1)) (d3 * 1) (1 / 2) := by
      have h1 : HasDerivAt Gammaℝ d3 (1 / 2 + 1) := by
        convert hD3 using 2; norm_num
      exact h1.comp (1 / 2 : ℂ) ((hasDerivAt_id (1 / 2 : ℂ)).add_const (1 : ℂ))
    have hL' : HasDerivAt (fun s : ℂ => Gammaℝ s * Gammaℝ (s + 1))
        (d1 * Gammaℝ (1 / 2 + 1) + Gammaℝ (1 / 2) * (d3 * 1)) (1 / 2) := hD1.mul hL3
    have hfun : (fun s : ℂ => Gammaℝ s * Gammaℝ (s + 1)) = Gammaℂ := by
      funext s; exact Gammaℝ_mul_Gammaℝ_add_one s
    have hL'' : HasDerivAt Gammaℂ (d1 * Gammaℝ (1 / 2 + 1) + Gammaℝ (1 / 2) * (d3 * 1)) (1 / 2) := by
      have := hL'
      rw [show (fun y : ℂ => Gammaℝ y * Gammaℝ (y + 1)) = Gammaℂ from hfun] at this
      exact this
    -- derivative of Gammaℂ at 1/2
    have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
    have hf : HasDerivAt (fun s : ℂ => 2 * (2 * (π : ℂ)) ^ (-s))
        (2 * ((2 * (π : ℂ)) ^ (-(1 / 2 : ℂ)) * Complex.log (2 * π) * (-1))) (1 / 2) :=
      ((hasDerivAt_neg' (1 / 2 : ℂ)).const_cpow (c := 2 * π) (Or.inl h2pi)).const_mul 2
    have aux : (π : ℂ) ^ (1 / 2 : ℂ) = ↑√π := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le, ofReal_div, ofReal_one, ofReal_ofNat]
    have hsq : (√π : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
    have hG := Complex.hasDerivAt_Gamma_one_half
    have hGv : Complex.Gamma (1 / 2) = ↑√π := by rw [Complex.Gamma_one_half_eq, aux]
    have hprod : HasDerivAt (fun s : ℂ => 2 * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s)
        (2 * ((2 * (π : ℂ)) ^ (-(1 / 2 : ℂ)) * Complex.log (2 * π) * (-1)) * Complex.Gamma (1 / 2) +
          2 * (2 * (π : ℂ)) ^ (-(1 / 2 : ℂ)) * (-↑√π * (eulerMascheroniConstant + 2 * Complex.log 2)))
        (1 / 2) := hf.mul hG
    have hfun2 : (fun s : ℂ => 2 * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s) = Gammaℂ := by
      funext s; rfl
    rw [hfun2] at hprod
    have hu := hL''.unique hprod
    have e2 : (1 : ℂ) / 2 + 1 = 3 / 2 := by norm_num
    rw [e2] at hu
    rw [← hg3, ← hg1] at hu
    have hGc : Gammaℂ (1 / 2) = 2 * (2 * (π : ℂ)) ^ (-(1 / 2 : ℂ)) * ↑√π := by
      rw [Gammaℂ_def, hGv]
    have hlog : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
      rw [ofReal_log (by positivity)]; push_cast; rfl
    have hlog2 : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
      rw [ofReal_log (by norm_num)]; norm_num
    rw [hGc, hL]
    rw [mul_one] at hu
    rw [hu, hGv, hlog]
    push_cast
    rw [hlog2]
    field_simp
    ring
  have hEqP2 : g1 * g3 = Gammaℂ (1 / 2) := by
    have := Gammaℝ_mul_Gammaℝ_add_one (1 / 2)
    rw [show (1 : ℂ) / 2 + 1 = 3 / 2 by norm_num] at this
    exact this
  -- solve
  have hsn_cs : sn = cs := by rw [hsn_eq, hcs_eq]
  rw [hsn_cs] at hEqI
  have key : 2 * d1 * g3 = (L - π / 2) * (g1 * g3) := by
    have h1 : -d1 * g3 + g1 * d3 = (π / 2) * (g1 * g3) := by
      rw [hEqI, hEqP1]; field_simp
    rw [hEqP2] at h1 ⊢
    linear_combination hEqII - h1
  have key2 : 2 * d1 = (L - π / 2) * g1 :=
    mul_right_cancel₀ hg3ne (by linear_combination key)
  have hfin : d1 / g1 = (L - π / 2) / 2 := by
    rw [div_eq_iff hg1ne]
    linear_combination key2 / 2
  rw [hfin, hL]
  push_cast
  ring

-- Source (`norm_cpow_neg_sub_le`, `summable_nat_add_one_rpow_neg`, `riemannZeta_neg_of_Ioo`): https://github.com/lefttosolve2/open-math-agents/blob/56085b25e5636d1e261abfb5b10a3f6bf842b463/proofs/mo-501319.R1.H2.lean
/-- Mean value bound on `((n+1):ℂ)^(-s) - ((n+2):ℂ)^(-s)`. -/
lemma norm_cpow_neg_sub_le (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hsne : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdiff : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    have h1 := hasDerivAt_ofReal_cpow_const (x := t) htpos.ne' (r := -s) hsne
    simpa [f, mul_comm] using h1
  have hbound : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [sub_re, neg_re, one_re]
    have hexp : -s.re - 1 = -(s.re + 1) := by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
    (Set.left_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
  have h1 : f (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by simp [f]
  have h2 : f (n + 2 : ℝ) = ((n + 2 : ℕ) : ℂ) ^ (-s) := by simp [f]
  rw [h1, h2] at hmvt
  have hdist : ‖(n + 1 : ℝ) - (n + 2 : ℝ)‖ = 1 := by
    rw [show (n + 1 : ℝ) - (n + 2 : ℝ) = -1 by ring, norm_neg, norm_one]
  rw [hdist, mul_one] at hmvt
  exact hmvt

/-- Helper: `∑ (n + 1 : ℝ)^(-p)` is summable for `p > 1`. -/
lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) := by
    rw [Real.summable_nat_rpow]; linarith
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

/-- `riemannZeta x` is real and negative for `0 < x < 1`. -/
lemma riemannZeta_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ)).re < 0 := by
  let Φ : ZMod 2 → ℂ := fun j => if j = 0 then -1 else 1
  have hsumΦ : ∑ j : ZMod 2, Φ j = 0 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [Φ]
  have hdiffΦ : Differentiable ℂ (ZMod.LFunction Φ) := fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr hsumΦ)
  have hrel : ∀ s : ℂ, 1 < s.re → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs, ← LSeries_one_eq_riemannZeta hs]
    have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun k : ℕ => Φ k) s n =
        LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, Φ]
        by_cases h2 : 2 ∣ n
        · have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2, hz]; ring
        · have hz : (n : ZMod 2) ≠ 0 := fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2, hz]
    have heven_sum : ∑' n : ℕ, (if 2 ∣ n then LSeries.term 1 s n else 0) =
        (2 : ℂ) ^ (-s) * LSeries 1 s := by
      have heq : (∑' n : ℕ, if 2 ∣ n then LSeries.term 1 s n else 0) =
          ∑' m : ℕ, LSeries.term 1 s (2 * m) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.1) ?_ ?_ ?_
        · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          by_cases h2 : 2 ∣ n
          · obtain ⟨m, rfl⟩ := h2
            have hm : LSeries.term 1 s (2 * m) ≠ 0 := by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m, hm⟩, rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [heq, LSeries, ← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
        have hcpow : ((2 : ℂ) * (m : ℂ)) ^ s = (2 : ℂ) ^ s * (m : ℂ) ^ s := by
          have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (m : ℝ)) (by norm_num) (by positivity) (r := s)
          simpa using this
        rw [hcpow, cpow_neg]
        ring
    have hsum_if : Summable (fun n : ℕ => if 2 ∣ n then LSeries.term 1 s n else 0) :=
      Summable.of_norm_bounded hsum1.norm (fun n => by split_ifs <;> simp)
    rw [LSeries, show (fun n => LSeries.term (fun k : ℕ => Φ k) s n) =
        (fun n => LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0)) from funext hterm_eq,
      hsum1.tsum_sub (hsum_if.mul_left 2), tsum_mul_left, heven_sum]
    have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), cpow_one]
    rw [h2pow, LSeries]; ring
  have hrel_all : ∀ s : ℂ, s ≠ 1 → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    let U : Set ℂ := {s : ℂ | s ≠ 1}
    have hUopen : IsOpen U := isOpen_ne
    have hUconn : IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hAn1 : AnalyticOnNhd ℂ (ZMod.LFunction Φ) U := hdiffΦ.differentiableOn.analyticOnNhd hUopen
    have hAn2 : AnalyticOnNhd ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2 : ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hEqOn : Set.EqOn (ZMod.LFunction Φ) (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hUconn (show (2 : ℂ) ≠ 1 by norm_num) ?_
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with z hz
      exact hrel z hz
    exact fun s hs => hEqOn hs
  have heta_pos : (ZMod.LFunction Φ (x : ℂ)).im = 0 ∧ 0 < (ZMod.LFunction Φ (x : ℂ)).re := by
    let g : ℂ → ℂ := fun z => ∑' m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))
    let V : Set ℂ := {z : ℂ | 0 < z.re}
    have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hterm_b : ∀ (m : ℕ) (z : ℂ), 0 < z.re →
        ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖ ≤
          ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := fun m z hz => by
      simpa [Nat.cast_add, Nat.cast_mul] using norm_cpow_neg_sub_le (2 * m) z hz
    have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ m ∈ Finset.range N,
        (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))) g atTop V := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hVopen]
      intro K hKV hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      set δ := z₀.re
      have hδ : 0 < δ := hKV hz₀K
      have hMsum : Summable (fun m : ℕ => ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat hMsum fun m z hzK => ?_
      calc ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖
          ≤ ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := hterm_b m z (lt_of_lt_of_le hδ (hz₀min hzK))
        _ ≤ ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1))) := by
            refine mul_le_mul (hz₁max hzK) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m + 1 : ℝ) ^ (-(z.re + 1)))
                ≤ ((2 * m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
                    (by have hle : z₀.re ≤ z.re := hz₀min hzK; dsimp only [δ]; linarith)
              _ ≤ ((m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hdiffg : DifferentiableOn ℂ g V := by
      refine hUnif.differentiableOn (Eventually.of_forall fun N => ?_) hVopen
      refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 1 : ℕ) : ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 2 : ℕ) : ℂ)).re))).differentiableWithinAt
    have heq_gt : ∀ z : ℂ, 1 < z.re → ZMod.LFunction Φ z = g z := by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have hsumL := ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k)
          atTop (𝓝 (LSeries (fun n : ℕ => Φ n) z)) :=
        (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id)
      have hsumG : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ‖z‖) ?_
        intro m
        refine (hterm_b m z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpair : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k =
          ∑ m ∈ Finset.range N, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1) = ((2 * N + 1 : ℕ) : ℂ) ^ (-z) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have hz1 : ((2 * N + 1 : ℕ) : ZMod 2) ≠ 0 := by
              rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_neg hz1, cpow_neg, one_div]
          have h2 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1 + 1) = -((2 * N + 2 : ℕ) : ℂ) ^ (-z) := by
            rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega, LSeries.term_of_ne_zero (by omega)]
            have hz2 : ((2 * N + 2 : ℕ) : ZMod 2) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_pos hz2, cpow_neg, neg_div, one_div]
          rw [h1, h2]; ring
      simp_rw [hpair] at hlimL
      exact tendsto_nhds_unique hlimL hsumG.hasSum.tendsto_sum_nat
    have hVconn : IsPreconnected V := Convex.isPreconnected fun a ha b hb u v hu hv huv => by
      simp only [V, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with hu' | rfl <;> nlinarith
    have hEqV : ZMod.LFunction Φ (x : ℂ) = g (x : ℂ) := by
      have hEqOn := (hdiffΦ.differentiableOn.analyticOnNhd hVopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiffg.analyticOnNhd hVopen) hVconn (show (2 : ℂ) ∈ V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
          fun z hz => heq_gt z hz)
      exact hEqOn (show (x : ℂ) ∈ V by simpa [V] using hx0)
    rw [hEqV]
    have hsumx : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) := by
      refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ‖(x : ℂ)‖) ?_
      intro m
      refine (hterm_b m (x : ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hreal_m : ∀ m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) =
        ((((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x) : ℝ)) : ℂ) := by
      intro m
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity), ← ofReal_sub]
      push_cast; rfl
    have hre_pos_m : ∀ m : ℕ, 0 < ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum hsumx]
      simp_rw [hreal_m, ofReal_im]
      simp
    · rw [Complex.re_tsum hsumx]
      have hsum_re : Summable (fun m : ℕ => ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x))) := by
        have := Complex.reCLM.summable hsumx
        simp_rw [Complex.reCLM_apply, hreal_m, ofReal_re] at this
        exact this
      have htsum : (∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))).re) =
          ∑' m : ℕ, ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
        congr 1; ext m; rw [hreal_m, ofReal_re]
      rw [htsum]
      exact hsum_re.tsum_pos (fun m => (hre_pos_m m).le) 0 (hre_pos_m 0)
  have hxne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have heq := hrel_all (x : ℂ) hxne
  have hfac : (1 - (2 : ℂ) ^ (1 - (x : ℂ))) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_sub, ofReal_one]
  have hfac_neg : 1 - (2 : ℝ) ^ (1 - x) < 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [hfac] at heq
  have him_eq := congrArg Complex.im heq
  have hre_eq := congrArg Complex.re heq
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re, sub_zero] at him_eq hre_eq
  rw [heta_pos.1] at him_eq
  have hzim : (riemannZeta (x : ℂ)).im = 0 := by
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · linarith
    · exact h
  have hzre : (riemannZeta (x : ℂ)).re < 0 := by nlinarith [heta_pos.2]
  exact ⟨hzim, hzre⟩

/-- Part 1 of `H2`. -/
theorem zeta_half_part :
    (riemannZeta (1 / 2 : ℂ)).re < 0 ∧
    (deriv riemannZeta (1 / 2 : ℂ) / riemannZeta (1 / 2 : ℂ)).re =
      Real.pi / 4 + Real.eulerMascheroniConstant / 2 + Real.log (8 * Real.pi) / 2 := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have hneg : (riemannZeta (1 / 2 : ℂ)).re < 0 := by
    have := (riemannZeta_neg_of_Ioo (x := 1 / 2) (by norm_num) (by norm_num)).2
    rwa [hcast] at this
  refine ⟨hneg, ?_⟩
  have hz0 : riemannZeta (1 / 2 : ℂ) ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hneg; exact lt_irrefl _ hneg
  set Λ := completedRiemannZeta with hΛdef
  have hΛd : DifferentiableAt ℂ Λ (1 / 2) := differentiableAt_completedZeta (by norm_num) (by norm_num)
  set D := deriv Λ (1 / 2) with hD
  have hΛD : HasDerivAt Λ D (1 / 2) := hΛd.hasDerivAt
  have hD0 : D = 0 := by
    have h1 : HasDerivAt Λ D (1 - 1 / 2) := by convert hΛD using 2; norm_num
    have h2 : HasDerivAt (fun s : ℂ => Λ (1 - s)) (D * (-1)) (1 / 2) :=
      h1.comp (1 / 2 : ℂ) (((hasDerivAt_id (1 / 2 : ℂ)).const_sub (1 : ℂ)).congr_deriv (by simp))
    have hfun : (fun s : ℂ => Λ (1 - s)) = Λ := by
      funext s; exact completedRiemannZeta_one_sub s
    rw [hfun] at h2
    have := h2.unique hΛD
    linear_combination -this / 2
  have hg1ne : Gammaℝ (1 / 2) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hdiffG : DifferentiableAt ℂ Gammaℝ (1 / 2) := by
    have h : DifferentiableAt ℂ (fun y => ((Gammaℝ y)⁻¹)⁻¹) (1 / 2 : ℂ) :=
      (differentiable_Gammaℝ_inv (1 / 2 : ℂ)).inv (inv_ne_zero hg1ne)
    simp only [inv_inv] at h
    exact h
  have hquot : HasDerivAt (fun s : ℂ => Λ s / Gammaℝ s)
      ((D * Gammaℝ (1 / 2) - Λ (1 / 2) * deriv Gammaℝ (1 / 2)) / Gammaℝ (1 / 2) ^ 2) (1 / 2) :=
    hΛD.div hdiffG.hasDerivAt hg1ne
  have hev : riemannZeta =ᶠ[𝓝 (1 / 2 : ℂ)] fun s : ℂ => Λ s / Gammaℝ s := by
    filter_upwards [eventually_ne_nhds (show (1 / 2 : ℂ) ≠ 0 by norm_num)] with s hs
    exact riemannZeta_def_of_ne_zero hs
  have hderiv : deriv riemannZeta (1 / 2 : ℂ) =
      (D * Gammaℝ (1 / 2) - Λ (1 / 2) * deriv Gammaℝ (1 / 2)) / Gammaℝ (1 / 2) ^ 2 := by
    rw [hev.deriv_eq]; exact hquot.deriv
  have hval : riemannZeta (1 / 2 : ℂ) = Λ (1 / 2) / Gammaℝ (1 / 2) :=
    riemannZeta_def_of_ne_zero (by norm_num)
  have hΛne : Λ (1 / 2) ≠ 0 := by
    intro h; apply hz0; rw [hval, h, zero_div]
  have hratio : deriv riemannZeta (1 / 2 : ℂ) / riemannZeta (1 / 2 : ℂ) =
      -(deriv Gammaℝ (1 / 2) / Gammaℝ (1 / 2)) := by
    rw [hderiv, hval, hD0]
    field_simp
    ring
  rw [hratio, logDeriv_Gammaℝ_half]
  rw [Complex.neg_re, Complex.ofReal_re]
  have h8 : Real.log (8 * Real.pi) = Real.log (2 * Real.pi) + 2 * Real.log 2 := by
    rw [show (8 : ℝ) * Real.pi = 2 * 2 * (2 * Real.pi) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [h8]
  ring

end ZetaHalfLogDeriv

namespace ZetaLogL1

open MeasureTheory Filter Metric Set Topology Complex MeromorphicOn

-- Source (adapted: `continuousOn_poissonKernel`, extraction/Poisson steps of
-- `log_norm_le_circleAverage_poissonKernel_log_norm`): https://github.com/lefttosolve2/open-math-agents/blob/56085b25e5636d1e261abfb5b10a3f6bf842b463/proofs/mo-235692.lean
/-- Continuity of the Poisson kernel on the circle (from `proofs/mo-235692.lean`). -/
private lemma continuousOn_poissonKernel' {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c |R|) := by
  have hR : 0 < R := pos_of_mem_ball hw
  rw [abs_of_pos hR]
  intro z hz
  have hne : (z - c) - (w - c) ≠ 0 := by
    intro h0
    have heq : z = w := by linear_combination h0
    have h1 := mem_sphere_iff_norm.mp hz
    have h2 := mem_ball_iff_norm.mp hw
    rw [heq] at h1
    linarith
  apply ContinuousAt.continuousWithinAt
  unfold poissonKernel
  fun_prop (disch := exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

private lemma circleIntegrable_poissonKernel_mul {f : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hw : w ∈ ball c R) :
    CircleIntegrable (fun z ↦ poissonKernel c w z * f z) c R :=
  (hf.mul_continuousOn (continuousOn_poissonKernel' hw)).congr (fun _ _ ↦ mul_comm _ _)

private lemma poissonKernel_bounds {c w z : ℂ} {R : ℝ} (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    0 ≤ poissonKernel c w z ∧ poissonKernel c w z ≤ (R + ‖w - c‖) / (R - ‖w - c‖) := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hwc : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
  have hP : poissonKernel c w z = ((z - c + (w - c)) / ((z - c) - (w - c))).re := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]; rfl
  rw [hP]
  refine ⟨le_trans ?_ (le_re_herglotzRieszKernel hz hw), re_herglotzRieszKernel_le hz hw⟩
  exact div_nonneg (by linarith) (by linarith [norm_nonneg (w - c)])

/-- Poisson–Jensen lower bound. -/
theorem poissonJensen_lower {F : ℂ → ℂ} {c : ℂ} {r R R' M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRR' : R < R') (hR1 : 1 ≤ R) (hF : AnalyticOnNhd ℂ F (closedBall c R')) (hM : 1 ≤ M)
    (hbd : ∀ z ∈ closedBall c R', ‖F z‖ ≤ M) (hc : F c ≠ 0) :
    ∃ S : Finset ℂ, ∃ n : ℂ → ℝ, (∀ u, 0 ≤ n u) ∧ (∀ u ∈ S, ‖u - c‖ ≤ R) ∧
      (∑ u ∈ S, n u) ≤ Real.log (M / ‖F c‖) / Real.log (R' / R) ∧
      ∀ w : ℂ, ‖w - c‖ ≤ r → F w ≠ 0 →
        (∑ u ∈ S, n u * Real.log ‖w - u‖) + Real.log M
          - (R + r) / (R - r) * (Real.log M - Real.log ‖F c‖)
          - (∑ u ∈ S, n u) * Real.log (2 * R) ≤ Real.log ‖F w‖ := by
  have hR : 0 < R := by linarith
  have hR' : 0 < R' := by linarith
  let CB := closedBall c |R|
  have hCB : CB = closedBall c R := by simp [CB, abs_of_pos hR]
  have hF_an : AnalyticOnNhd ℂ F CB := hF.mono (by
    rw [hCB]; exact closedBall_subset_closedBall hRR'.le)
  have hF_mer : MeromorphicOn F CB := hF_an.meromorphicOn
  have hc_CB : c ∈ CB := by rw [hCB]; exact mem_closedBall_self hR.le
  have hF_ne_top : ∀ u : CB, meromorphicOrderAt F u ≠ ⊤ := by
    intro ⟨u, hu⟩
    have hconn : IsPreconnected CB := (convex_closedBall c |R|).isPreconnected
    exact (hF_mer.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨c, hc_CB⟩, hconn⟩).mp
      ⟨⟨c, hc_CB⟩, by
        rw [(hF_an c hc_CB).meromorphicOrderAt_eq, (hF_an c hc_CB).analyticOrderAt_eq_zero.mpr hc]
        simp⟩ ⟨u, hu⟩
  have hfin : (divisor F CB).support.Finite :=
    (divisor F CB).finiteSupport (isCompact_closedBall c |R|)
  obtain ⟨g, h₁g, h₂g, h₃g⟩ := hF_mer.extract_zeros_poles hF_ne_top hfin
  have h₄g := MeromorphicOn.extract_zeros_poles_log h₂g h₃g
  set S := hfin.toFinset with hS
  set n : ℂ → ℝ := fun u => (divisor F CB u : ℝ) with hn_def
  have hn : ∀ u, 0 ≤ n u := fun u => by
    simp only [hn_def]; exact_mod_cast hF_an.divisor_nonneg u
  have hSc : ∀ u ∈ S, ‖u - c‖ ≤ R := by
    intro u hu
    have hu_supp : u ∈ (divisor F CB).support := hfin.mem_toFinset.mp hu
    have := (divisor F CB).supportWithinDomain hu_supp
    rw [hCB, mem_closedBall, dist_eq_norm] at this
    exact this
  -- Jensen count
  have hN : (∑ u ∈ S, n u) ≤ Real.log (M / ‖F c‖) / Real.log (R' / R) := by
    have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := R) (R := R') (M := M) (f := F)
      (by rw [abs_of_pos hR]; exact hR) (by rw [abs_of_pos hR, abs_of_pos hR']; exact hRR') hM
      (by rw [abs_of_pos hR']; exact hF) hc
      (fun z hz => hbd z (by rw [abs_of_pos hR'] at hz; exact sphere_subset_closedBall hz))
    have heq : ((∑ᶠ u, divisor F (closedBall c |R|) u : ℤ) : ℝ) = ∑ u ∈ S, n u := by
      rw [finsum_eq_sum_of_support_subset (s := S) _ (fun u hu => by
        rw [hS, Finset.mem_coe, Set.Finite.mem_toFinset]; exact hu)]
      push_cast
      rfl
    rw [← heq]
    exact hJ
  refine ⟨S, n, hn, hSc, hN, fun w hw hFw => ?_⟩
  have hw_ball : w ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  have hw_CB : w ∈ CB := by rw [hCB]; exact ball_subset_closedBall hw_ball
  -- decomposition of log ‖F w‖
  have hlog_Fw : Real.log ‖F w‖ =
      (∑ u ∈ S, n u * Real.log ‖w - u‖) + Real.log ‖g w‖ := by
    have ht1 : AccPt w (𝓟 CB) := by
      apply accPt_iff_frequently_nhdsNE.mpr
      apply compl_notMem
      apply mem_nhdsWithin.mpr
      refine ⟨ball c |R|, isOpen_ball, by rwa [abs_of_pos hR], fun z ⟨hz, _⟩ ↦ ball_subset_closedBall hz⟩
    have htrail := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt_extract_zeros_poles
      hfin hw_CB ht1 (hF_mer w hw_CB) (h₁g w hw_CB) (h₂g ⟨w, hw_CB⟩) h₃g
    rw [(hF_an w hw_CB).meromorphicTrailingCoeffAt_of_ne_zero hFw] at htrail
    have hsum_eq : ∑ᶠ u, (divisor F CB u : ℝ) * Real.log ‖w - u‖ =
        ∑ u ∈ S, n u * Real.log ‖w - u‖ := by
      rw [finsum_eq_sum_of_support_subset (s := S) _ (fun u hu ↦ by
        rw [hS, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Function.mem_support.mpr (fun h0 ↦ hu (by simp [h0])))]
    linarith
  -- Poisson decomposition of the circle average
  have hpk_int_log : ∀ u : ℂ,
      CircleIntegrable (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R := by
    intro u
    refine circleIntegrable_poissonKernel_mul ?_ hw_ball
    exact MeromorphicOn.circleIntegrable_log_norm (f := fun z => z - u)
      (fun z _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
  have hlogF_int : CircleIntegrable (fun z ↦ Real.log ‖F z‖) c R :=
    MeromorphicOn.circleIntegrable_log_norm (hF_mer.mono_set (by
      rw [abs_of_pos hR]; exact sphere_subset_closedBall.trans (by rw [hCB])))
  have hPF_int : CircleIntegrable (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) c R :=
    circleIntegrable_poissonKernel_mul hlogF_int hw_ball
  have hg_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖g z‖) (closedBall c R) :=
    fun z hz ↦ (h₁g z (hCB ▸ hz)).harmonicAt_log_norm (h₂g ⟨z, hCB ▸ hz⟩)
  have havg_eq :
      Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) c R =
        (∑ u ∈ S, n u *
          Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R) +
        Real.log ‖g w‖ := by
    have hcongr : (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) =ᶠ[codiscreteWithin (sphere c |R|)]
        ((∑ u ∈ S, fun z ↦
            n u * (poissonKernel c w z * Real.log ‖z - u‖)) +
          fun z ↦ poissonKernel c w z * Real.log ‖g z‖) := by
      filter_upwards [codiscreteWithin_mono sphere_subset_closedBall h₄g] with z hz
      simp only [Pi.add_apply] at hz ⊢
      rw [hz, mul_add]
      congr 1
      rw [finsum_eq_sum_of_support_subset (s := S) _ (fun u hu ↦ by
        rw [hS, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Function.mem_support.mpr (fun h0 ↦ hu (by funext _; simp [h0])))]
      simp only [Finset.sum_apply, Finset.mul_sum, hn_def]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [Real.circleAverage_congr_codiscreteWithin hcongr hR.ne']
    have hsum_int : CircleIntegrable
        (∑ u ∈ S, fun z ↦ n u * (poissonKernel c w z * Real.log ‖z - u‖)) c R :=
      CircleIntegrable.sum S (fun u _ ↦ (hpk_int_log u).const_mul _)
    have hg_int : CircleIntegrable (fun z ↦ poissonKernel c w z * Real.log ‖g z‖) c R := by
      have hg_cont : ContinuousOn (fun z ↦ Real.log ‖g z‖) (sphere c |R|) := by
        intro z hz
        have hz' : z ∈ CB := sphere_subset_closedBall hz
        have hzg : g z ≠ 0 := h₂g ⟨z, hz'⟩
        have hza : ContinuousAt g z := (h₁g z hz').continuousAt
        exact (hza.norm.log (norm_ne_zero_iff.mpr hzg)).continuousWithinAt
      exact circleIntegrable_poissonKernel_mul (hg_cont.circleIntegrable') hw_ball
    rw [Real.circleAverage_add hsum_int hg_int,
      Real.circleAverage_sum (f := fun u z ↦ n u * (poissonKernel c w z * Real.log ‖z - u‖))
        (fun u _ ↦ (hpk_int_log u).const_mul _)]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := n u)
        (f := fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) (c := c) (R := R)
    · rw [← hg_harm.circleAverage_poissonKernel_smul hw_ball]
      congr 1
  -- bounds
  set K : ℝ := (R + ‖w - c‖) / (R - ‖w - c‖) with hK_def
  have hwc_lt : ‖w - c‖ < R := by linarith
  have hK_le : K ≤ (R + r) / (R - r) := by
    rw [hK_def, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [norm_nonneg (w - c)]
  have hK_nn : 0 ≤ K := div_nonneg (by linarith [norm_nonneg (w - c)]) (by linarith)
  have hsphere : ∀ z ∈ sphere c |R|, z ∈ sphere c R := fun z hz => by rwa [abs_of_pos hR] at hz
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  -- average of the kernel is one
  have hP1 : Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log M) c R = Real.log M := by
    have := (InnerProductSpace.harmonicOnNhd_const (Real.log M) (s := closedBall c R)).circleAverage_poissonKernel_smul
      (f := fun _ : ℂ => Real.log M) hw_ball
    exact this
  -- (i) kernel average of log ‖· - u‖
  have hi : ∀ u ∈ S, Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R ≤
      Real.log (2 * R) := by
    intro u hu
    have hconst : Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log (2 * R)) c R =
        Real.log (2 * R) := by
      have := (InnerProductSpace.harmonicOnNhd_const (Real.log (2 * R))
        (s := closedBall c R)).circleAverage_poissonKernel_smul (f := fun _ : ℂ => Real.log (2 * R)) hw_ball
      exact this
    rw [← hconst]
    refine Real.circleAverage_mono (hpk_int_log u) ?_ fun z hz => ?_
    · exact circleIntegrable_poissonKernel_mul (circleIntegrable_const (Real.log (2 * R)) c R) hw_ball
    · have hz' := hsphere z hz
      obtain ⟨hP0, -⟩ := poissonKernel_bounds hz' hw_ball
      refine mul_le_mul_of_nonneg_left ?_ hP0
      rcases eq_or_ne z u with hzu | hzu
      · rw [hzu, sub_self, norm_zero, Real.log_zero]; exact Real.log_nonneg (by linarith)
      · refine Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hzu)) ?_
        have h1 : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz'
        have h2 := hSc u hu
        calc ‖z - u‖ = ‖(z - c) - (u - c)‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖u - c‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith
  -- (ii) kernel average of log ‖F‖
  have hii : K * Real.circleAverage (fun z ↦ Real.log ‖F z‖) c R - K * Real.log M + Real.log M ≤
      Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) c R := by
    have hA1 : CircleIntegrable (fun z ↦ K * Real.log ‖F z‖) c R := hlogF_int.const_mul K
    have hA0 : CircleIntegrable (fun _ : ℂ ↦ K * Real.log M) c R := circleIntegrable_const _ c R
    have hA2 : CircleIntegrable (fun z ↦ K * Real.log ‖F z‖ - K * Real.log M) c R := hA1.sub hA0
    have hA3 : CircleIntegrable (fun z ↦ poissonKernel c w z * Real.log M) c R :=
      circleIntegrable_poissonKernel_mul (circleIntegrable_const (Real.log M) c R) hw_ball
    have hlow_int : CircleIntegrable
        (fun z ↦ K * Real.log ‖F z‖ - K * Real.log M + poissonKernel c w z * Real.log M) c R :=
      hA2.add hA3
    have hmono := Real.circleAverage_mono hlow_int hPF_int (fun z hz => by
      have hz' := hsphere z hz
      obtain ⟨hP0, hPK⟩ := poissonKernel_bounds hz' hw_ball
      have hzmem : z ∈ closedBall c R' :=
        closedBall_subset_closedBall hRR'.le (sphere_subset_closedBall hz')
      have hlogle : Real.log ‖F z‖ ≤ Real.log M := by
        rcases eq_or_ne (F z) 0 with h0 | h0
        · rw [h0, norm_zero, Real.log_zero]; exact hlogM_nn
        · exact Real.log_le_log (norm_pos_iff.mpr h0) (hbd z hzmem)
      have : (poissonKernel c w z - K) * (Real.log ‖F z‖ - Real.log M) ≥ 0 :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith)
    rw [Real.circleAverage_fun_add hA2 hA3, Real.circleAverage_fun_sub hA1 hA0,
      hP1, Real.circleAverage_const] at hmono
    have hKmul : Real.circleAverage (fun z ↦ K * Real.log ‖F z‖) c R =
        K * Real.circleAverage (fun z ↦ Real.log ‖F z‖) c R := by
      simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := K)
        (f := fun z ↦ Real.log ‖F z‖) (c := c) (R := R)
    rw [hKmul] at hmono
    exact hmono
  -- (iii) Jensen: circle average ≥ log ‖F c‖
  have hiii : Real.log ‖F c‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖F z‖) c R := by
    rw [AnalyticOnNhd.circleAverage_log_norm hR.ne' hF_an hc]
    have : 0 ≤ ∑ᶠ u, (divisor F (closedBall c |R|) u : ℝ) * Real.log (R * ‖c - u‖⁻¹) := by
      apply finsum_nonneg
      intro u
      by_cases hu : u ∈ (divisor F (closedBall c |R|)).support
      · have hu_mem := (divisor F (closedBall c |R|)).supportWithinDomain hu
        rw [mem_closedBall, dist_eq_norm, abs_of_pos hR] at hu_mem
        refine mul_nonneg (by exact_mod_cast hF_an.divisor_nonneg u) ?_
        rcases eq_or_ne u c with huc | huc
        · rw [huc, sub_self, norm_zero, inv_zero, mul_zero, Real.log_zero]
        · apply Real.log_nonneg
          rw [norm_sub_rev] at hu_mem
          rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr huc.symm))]
          linarith
      · rw [Function.notMem_support.mp hu]; simp
    linarith
  -- combine
  have hFc_le : Real.log ‖F c‖ ≤ Real.log M :=
    Real.log_le_log (norm_pos_iff.mpr hc) (hbd c (mem_closedBall_self hR'.le))
  have hsum_i : ∑ u ∈ S, n u * Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R
      ≤ (∑ u ∈ S, n u) * Real.log (2 * R) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hi u hu) (hn u)
  have hg_low : Real.log M - K * (Real.log M - Real.log ‖F c‖) - (∑ u ∈ S, n u) * Real.log (2 * R)
      ≤ Real.log ‖g w‖ := by
    have h1 : K * Real.log ‖F c‖ ≤ K * Real.circleAverage (fun z ↦ Real.log ‖F z‖) c R :=
      mul_le_mul_of_nonneg_left hiii hK_nn
    linarith
  have hKr : (R + r) / (R - r) * (Real.log M - Real.log ‖F c‖) ≥
      K * (Real.log M - Real.log ‖F c‖) :=
    mul_le_mul_of_nonneg_right hK_le (by linarith)
  rw [hlog_Fw]
  linarith

end ZetaLogL1

namespace ZetaLogL1

open Complex Real Filter Topology MeasureTheory Set Metric

/-- Termwise tail bound used for `‖ζ s‖ ≥ 1/2` on `Re s ≥ 3`. -/
theorem cube_tail_le (k : ℕ) (x : ℝ) (hx : 3 ≤ x) :
    1 / (((k + 1 : ℕ) : ℝ) + 1) ^ x ≤ (1 / 2) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
  have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : (((k + 1 : ℕ) : ℝ) + 1) ^ (3 : ℕ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h1 : 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ x ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ (3 : ℕ) :=
    one_div_le_one_div_of_le (by positivity) hpow
  refine h1.trans ?_
  push_cast
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsub : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp; ring
  rw [hsub, show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

/-- `‖ζ s‖ ≥ 1/2` on `Re s ≥ 3`. -/
theorem half_le_norm_riemannZeta {s : ℂ} (hre : 3 ≤ s.re) : 1 / 2 ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by linarith
  set f : ℕ → ℂ := fun k => 1 / ((k : ℂ) + 1) ^ s with hf
  have hζ : riemannZeta s = ∑' k : ℕ, f k := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hnorm : ∀ k : ℕ, ‖f k‖ = 1 / ((k : ℝ) + 1) ^ s.re := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [hf]; dsimp only
    rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hk]
  have hsum_norm : Summable (fun k : ℕ => ‖f k‖) := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs1)
    refine h1.congr fun k => ?_
    rw [hnorm k, one_div]; push_cast; rfl
  have hsum : Summable f := hsum_norm.of_norm
  have hsplit : ∑' k : ℕ, f k = f 0 + ∑' k : ℕ, f (k + 1) := hsum.tsum_eq_zero_add
  have hf0 : f 0 = 1 := by simp [hf]
  -- tail bound
  have hbound : ∀ k : ℕ, ‖f (k + 1)‖ ≤ (1 / 2) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro k
    rw [hnorm (k + 1)]
    exact cube_tail_le k s.re hre
  have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hpart]
    have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  have htail : ‖∑' k : ℕ, f (k + 1)‖ ≤ 1 / 2 := by
    have hs2 : Summable (fun k : ℕ => ‖f (k + 1)‖) := (summable_nat_add_iff 1).mpr hsum_norm
    calc ‖∑' k : ℕ, f (k + 1)‖ ≤ ∑' k : ℕ, ‖f (k + 1)‖ := norm_tsum_le_tsum_norm hs2
      _ ≤ ∑' k : ℕ, (1 / 2) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
          Summable.tsum_le_tsum hbound hs2 (htel.summable.mul_left _)
      _ = 1 / 2 := by rw [tsum_mul_left, htel.tsum_eq]; norm_num
  rw [hζ, hsplit, hf0]
  have := norm_sub_norm_le (1 : ℂ) (-∑' k : ℕ, f (k + 1))
  rw [sub_neg_eq_add, norm_neg, norm_one] at this
  linarith

/-- `∫_a^{a+1} log x dx ≥ -3` for every real `a` (with `log x = log |x|`). -/
theorem integral_log_unit_ge (a : ℝ) : -3 ≤ ∫ x in a..(a + 1), Real.log x := by
  rw [integral_log]
  have key : -2 ≤ (a + 1) * Real.log (a + 1) - a * Real.log a := by
    have hxlog : ∀ x : ℝ, 0 < x → -1 ≤ x * Real.log x := by
      intro x hx
      have := Real.one_sub_inv_le_log_of_pos hx
      have h2 : x * (1 - x⁻¹) ≤ x * Real.log x := mul_le_mul_of_nonneg_left this hx.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at h2
      linarith
    have hmono : ∀ x : ℝ, 0 ≤ x → x * Real.log x ≤ (x + 1) * Real.log (x + 1) := by
      intro x hx
      rcases eq_or_lt_of_le hx with h0 | hpos
      · rw [← h0]; simp
      · have h1 : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hpos (by linarith)
        have h2 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
        nlinarith
    rcases le_or_gt 0 a with ha | ha
    · linarith [hmono a ha]
    rcases le_or_gt a (-1) with ha1 | ha1
    · -- a ≤ -1: substitute b = -a - 1 ≥ 0
      have hb := hmono (-a - 1) (by linarith)
      have e1 : Real.log (-a - 1) = Real.log (a + 1) := by
        rw [show -a - 1 = -(a + 1) by ring, Real.log_neg_eq_log]
      have e2 : Real.log (-a - 1 + 1) = Real.log a := by
        rw [show -a - 1 + 1 = -a by ring, Real.log_neg_eq_log]
      rw [e1, e2] at hb
      nlinarith
    · -- -1 < a < 0
      have h1 := hxlog (a + 1) (by linarith)
      have h2 := hxlog (-a) (by linarith)
      rw [Real.log_neg_eq_log] at h2
      nlinarith
  linarith

/-- Unit-interval integral of `log ‖σ + t i - u‖`. -/
theorem integral_log_norm_line_ge (σ T : ℝ) (u : ℂ) :
    IntegrableOn (fun t : ℝ => Real.log ‖(σ : ℂ) + (t : ℂ) * I - u‖) (Icc T (T + 1)) ∧
      -3 ≤ ∫ t in Icc T (T + 1), Real.log ‖(σ : ℂ) + (t : ℂ) * I - u‖ := by
  have hTT : T ≤ T + 1 := by linarith
  have han : AnalyticOnNhd ℝ (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I - u) (uIcc T (T + 1)) := by
    intro t _
    have h1 : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) t := Complex.ofRealCLM.analyticAt t
    exact ((analyticAt_const.add (h1.mul analyticAt_const)).sub analyticAt_const)
  have hII := han.meromorphicOn.intervalIntegrable_log_norm
  have hint : IntegrableOn (fun t : ℝ => Real.log ‖(σ : ℂ) + (t : ℂ) * I - u‖) (Icc T (T + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hTT).mp hII
  refine ⟨hint, ?_⟩
  set b := u.im
  have hlow_int : IntegrableOn (fun t : ℝ => Real.log (t - b)) (Icc T (T + 1)) := by
    have : IntervalIntegrable (fun t : ℝ => Real.log (t - b)) volume T (T + 1) := by
      have := (intervalIntegral.intervalIntegrable_log' (a := T - b) (b := T + 1 - b)).comp_sub_right b
      simpa using this
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hTT).mp this
  have hae : ∀ᵐ t ∂(volume.restrict (Icc T (T + 1))),
      Real.log (t - b) ≤ Real.log ‖(σ : ℂ) + (t : ℂ) * I - u‖ := by
    refine ae_restrict_of_ae ?_
    filter_upwards [Measure.ae_ne volume b] with t ht
    have hpos : 0 < |t - b| := abs_pos.mpr (sub_ne_zero.mpr ht)
    rw [← Real.log_abs]
    refine Real.log_le_log hpos ?_
    have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I - u)
    simpa [b] using this
  have hmono := integral_mono_ae hlow_int hint hae
  have hval : ∫ t in Icc T (T + 1), Real.log (t - b) = ∫ x in (T - b)..(T - b + 1), Real.log x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTT,
      intervalIntegral.integral_comp_sub_right (fun x => Real.log x) b]
    ring_nf
  have := integral_log_unit_ge (T - b)
  linarith

/-- Integrability of `|log ‖ζ(σ + t i)‖|` on `[T, T + 1]`, `T > 0`. -/
theorem integrableOn_abs_log_norm_zeta (σ T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖|)
      (Icc T (T + 1)) volume := by
  have hTT : T ≤ T + 1 := by linarith
  have han : AnalyticOnNhd ℝ (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) (uIcc T (T + 1)) := by
    intro t ht
    rw [uIcc_of_le hTT] at ht
    have hne : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [ht.1]
    have hz : AnalyticAt ℝ riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
      (analyticOn_riemannZeta _ hne).restrictScalars
    have h1 : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) t := Complex.ofRealCLM.analyticAt t
    have hg : AnalyticAt ℝ (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) t :=
      analyticAt_const.add (h1.mul analyticAt_const)
    exact AnalyticAt.comp (g := riemannZeta) hz hg
  have hII := han.meromorphicOn.intervalIntegrable_log_norm.abs
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hTT).mp hII

end ZetaLogL1

namespace ZetaLogL1

open Complex Real Filter Topology MeasureTheory Set Metric

theorem log_ratio_ge : 2 / 29 ≤ Real.log (29 / 10 / (27 / 10)) := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 29 / 10 / (27 / 10) by norm_num)
  norm_num at this ⊢; linarith

theorem log_two_R_le : Real.log (2 * (27 / 10)) ≤ 2 := by
  have : (2 : ℝ) * (27 / 10) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    nlinarith
  calc Real.log (2 * (27 / 10)) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
    _ = 2 := Real.log_exp 2

/-- The segment `σ + i[T, T+1]` lies within `13/5` of `3 + i(T + 1/2)`. -/
theorem seg_close (σ T t : ℝ) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) (ht : t ∈ Icc T (T + 1)) :
    ‖(σ : ℂ) + (t : ℂ) * I - (3 + ((T + 1 / 2 : ℝ) : ℂ) * I)‖ ≤ 13 / 5 := by
  have hsq : ‖(σ : ℂ) + (t : ℂ) * I - (3 + ((T + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 =
      (σ - 3) ^ 2 + (t - (T + 1 / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have h1 : (σ - 3) ^ 2 + (t - (T + 1 / 2)) ^ 2 ≤ (13 / 5) ^ 2 := by
    nlinarith [ht.1, ht.2]
  rw [← hsq] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h1

/-- Part 3 of `H2`. -/
theorem log_L1_part :
    ∃ C > 0, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ T : ℝ, 4 ≤ T →
      IntegrableOn (fun t : ℝ => |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖|)
        (Set.Icc T (T + 1)) volume ∧
      ∫ t in Set.Icc T (T + 1), |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤ C * Real.log T := by
  refine ⟨1000, by norm_num, fun σ hσ1 hσ2 T hT => ⟨integrableOn_abs_log_norm_zeta σ T (by linarith), ?_⟩⟩
  set c : ℂ := 3 + ((T + 1 / 2 : ℝ) : ℂ) * I with hc_def
  set M : ℝ := 4 * T ^ 3 with hM_def
  have hlogT : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlog2 : Real.log 2 ≤ Real.log T :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans hlogT
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTpos : 0 < T := by linarith
  have hM1 : 1 ≤ M := by rw [hM_def]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hT 3]
  have hMpos : 0 < M := by linarith
  have hlogM : Real.log M = Real.log 4 + 3 * Real.log T := by
    rw [hM_def, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  -- geometry
  have hcre : c.re = 3 := by simp [hc_def]
  have hcim : c.im = T + 1 / 2 := by simp [hc_def]
  have hre_close : ∀ z : ℂ, |z.re - c.re| ≤ ‖z - c‖ := fun z => by
    simpa using Complex.abs_re_le_norm (z - c)
  have him_close : ∀ z : ℂ, |z.im - c.im| ≤ ‖z - c‖ := fun z => by
    simpa using Complex.abs_im_le_norm (z - c)
  have hc_norm : ‖c‖ ≤ T + 7 / 2 := by
    have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
    rw [hcre, hcim, abs_of_pos (by norm_num), abs_of_pos (by linarith)] at h1
    linarith
  have hball_props : ∀ z ∈ closedBall c (29 / 10), 1 / 10 ≤ z.re ∧ 1 ≤ z.im ∧ ‖z‖ ≤ T + 7 / 2 + 29 / 10 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := hre_close z
    have h2 := him_close z
    rw [hcre] at h1; rw [hcim] at h2
    refine ⟨by linarith [(abs_le.mp (h1.trans hz)).1], by linarith [(abs_le.mp (h2.trans hz)).1], ?_⟩
    calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ T + 7 / 2 + 29 / 10 := by linarith
  have hne1 : ∀ z ∈ closedBall c (29 / 10), z ≠ 1 := by
    intro z hz h1
    have := (hball_props z hz).2.1
    rw [h1, Complex.one_im] at this; linarith
  have hF : AnalyticOnNhd ℂ riemannZeta (closedBall c (29 / 10)) := by
    intro z hz
    exact differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds (hne1 z hz))
  have hbd : ∀ z ∈ closedBall c (29 / 10), ‖riemannZeta z‖ ≤ M := by
    intro z hz
    obtain ⟨hre, him, hnorm⟩ := hball_props z hz
    have h1 := ZetaPolyGrowth.norm_riemannZeta_le_of_re_ge hre (by linarith)
    have h2 : 1 / |z.im| ≤ 1 := by
      rw [abs_of_pos (by linarith)]; exact (div_le_one (by linarith)).mpr him
    have hT2 : 16 ≤ T ^ 2 := by nlinarith
    have hT3 : 64 * T ≤ 4 * T ^ 3 := by nlinarith
    rw [hM_def]
    linarith
  have hcmem : c ∈ closedBall c (29 / 10) := mem_closedBall_self (by norm_num)
  have hζc : 1 / 2 ≤ ‖riemannZeta c‖ := half_le_norm_riemannZeta (by rw [hcre])
  have hζc_ne : riemannZeta c ≠ 0 := by
    intro h; rw [h, norm_zero] at hζc; norm_num at hζc
  have hζc_le : ‖riemannZeta c‖ ≤ M := hbd c hcmem
  obtain ⟨S, n, hn, hSc, hN, hPJ⟩ := poissonJensen_lower (r := 13 / 5) (R := 27 / 10) (R' := 29 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hM1 hbd hζc_ne
  set N : ℝ := ∑ u ∈ S, n u with hN_def
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun u _ => hn u
  set K : ℝ := (27 / 10 + 13 / 5) / (27 / 10 - 13 / 5) with hK_def
  have hK : K = 53 := by rw [hK_def]; norm_num
  set L2R : ℝ := Real.log (2 * (27 / 10)) with hL2R
  have hL2R_nn : 0 ≤ L2R := Real.log_nonneg (by norm_num)
  have hL2R_le : L2R ≤ 2 := by rw [hL2R]; exact log_two_R_le
  set A : ℝ := Real.log M - K * (Real.log M - Real.log ‖riemannZeta c‖) - N * L2R with hA_def
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℝ → ℝ, φ = fun (u : ℂ) (t : ℝ) => Real.log ‖(σ : ℂ) + (t : ℂ) * I - u‖ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun t => 2 * Real.log M - A - ∑ u ∈ S, n u * φ u t := ⟨_, rfl⟩
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlogζc_le : Real.log ‖riemannZeta c‖ ≤ Real.log M :=
    Real.log_le_log (by positivity) hζc_le
  -- pointwise bound
  have hpt : ∀ t ∈ Icc T (T + 1),
      |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤ h t := by
    intro t ht
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (σ : ℂ) + (t : ℂ) * I := ⟨_, rfl⟩
    rw [← hw]
    have hwc : ‖w - c‖ ≤ 13 / 5 := by
      rw [hw, hc_def]; exact seg_close σ T t hσ1 hσ2 ht
    have hwmem : w ∈ closedBall c (29 / 10) := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hsum_le : ∑ u ∈ S, n u * φ u t ≤ N * L2R := by
      rw [hN_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hn u)
      rw [hφ]
      show Real.log ‖(σ : ℂ) + (t : ℂ) * I - u‖ ≤ L2R
      rw [← hw]
      rcases eq_or_ne w u with hwu | hwu
      · rw [hwu, sub_self, norm_zero, Real.log_zero]; exact hL2R_nn
      · refine Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hwu)) ?_
        have := hSc u hu
        calc ‖w - u‖ = ‖(w - c) - (u - c)‖ := by ring_nf
          _ ≤ ‖w - c‖ + ‖u - c‖ := norm_sub_le _ _
          _ ≤ 2 * (27 / 10) := by linarith
    have hx_le : Real.log ‖riemannZeta w‖ ≤ Real.log M := by
      rcases eq_or_ne (riemannZeta w) 0 with h0 | h0
      · rw [h0, norm_zero, Real.log_zero]; exact hlogM_nn
      · exact Real.log_le_log (norm_pos_iff.mpr h0) (hbd w hwmem)
    rcases eq_or_ne (riemannZeta w) 0 with h0 | h0
    · rw [h0, norm_zero, Real.log_zero, abs_zero, hh]
      show 0 ≤ 2 * Real.log M - A - ∑ u ∈ S, n u * φ u t
      rw [hA_def]
      have hKprod : 0 ≤ K * (Real.log M - Real.log ‖riemannZeta c‖) :=
        mul_nonneg (by rw [hK]; norm_num) (by linarith)
      linarith
    · have hlow := hPJ w hwc h0
      have hsum_eq : ∑ u ∈ S, n u * Real.log ‖w - u‖ = ∑ u ∈ S, n u * φ u t := by
        subst hw; rw [hφ]
      rw [hsum_eq] at hlow
      rw [abs_le, hh]
      show _ ∧ _ ≤ 2 * Real.log M - A - ∑ u ∈ S, n u * φ u t
      rw [hA_def]
      constructor <;> linarith
  -- integrals
  have hφint : ∀ u, IntegrableOn (φ u) (Icc T (T + 1)) := fun u => by
    rw [hφ]; exact (integral_log_norm_line_ge σ T u).1
  have hφge : ∀ u, -3 ≤ ∫ t in Icc T (T + 1), φ u t := fun u => by
    rw [hφ]; exact (integral_log_norm_line_ge σ T u).2
  have hvol : volume.real (Icc T (T + 1)) = 1 := by
    simp [Measure.real, Real.volume_Icc]
  have hsum_int : IntegrableOn (fun t => ∑ u ∈ S, n u * φ u t) (Icc T (T + 1)) :=
    integrable_finsetSum S fun u _ => (hφint u).const_mul (n u)
  have hconst : IntegrableOn (fun _ : ℝ => 2 * Real.log M - A) (Icc T (T + 1)) :=
    continuous_const.integrableOn_Icc
  have hh_int : IntegrableOn h (Icc T (T + 1)) := by
    rw [hh]; exact hconst.sub hsum_int
  have hint_h : ∫ t in Icc T (T + 1), h t ≤ 2 * Real.log M - A + 3 * N := by
    have e1 : ∫ t in Icc T (T + 1), h t =
        (2 * Real.log M - A) - ∑ u ∈ S, n u * ∫ t in Icc T (T + 1), φ u t := by
      rw [hh]
      rw [integral_sub hconst hsum_int,
        integral_finsetSum S fun u _ => (hφint u).const_mul (n u)]
      rw [setIntegral_const, hvol, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_const_mul]
    rw [e1]
    have : -(3 * N) ≤ ∑ u ∈ S, n u * ∫ t in Icc T (T + 1), φ u t := by
      rw [hN_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun u _ => by nlinarith [hφge u, hn u]
    linarith
  have hmain : ∫ t in Icc T (T + 1), |Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| ≤
      2 * Real.log M - A + 3 * N :=
    (setIntegral_mono_on (integrableOn_abs_log_norm_zeta σ T hTpos) hh_int measurableSet_Icc hpt).trans
      hint_h
  -- final arithmetic
  have hlog_ratio : Real.log (2 / 29) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hlogR : 2 / 29 ≤ Real.log (29 / 10 / (27 / 10)) := log_ratio_ge
  have hlog2M : Real.log (M / ‖riemannZeta c‖) ≤ 2 * Real.log 2 + Real.log 2 + 3 * Real.log T := by
    have h1 : M / ‖riemannZeta c‖ ≤ 2 * M := by
      rw [div_le_iff₀ (by linarith)]
      calc M = 2 * M * (1 / 2) := by ring
        _ ≤ 2 * M * ‖riemannZeta c‖ := by gcongr
    calc Real.log (M / ‖riemannZeta c‖) ≤ Real.log (2 * M) :=
          Real.log_le_log (div_pos hMpos (by linarith)) h1
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hMpos.ne'
      _ = _ := by rw [hlogM, hlog4]; ring
  have hNb : N ≤ 29 / 2 * (3 * Real.log 2 + 3 * Real.log T) := by
    have hpos : 0 < Real.log (29 / 10 / (27 / 10)) := by linarith
    have h1 : N ≤ Real.log (M / ‖riemannZeta c‖) / Real.log (29 / 10 / (27 / 10)) := hN
    rw [le_div_iff₀ hpos] at h1
    have h3 : N * (2 / 29) ≤ N * Real.log (29 / 10 / (27 / 10)) :=
      mul_le_mul_of_nonneg_left hlogR hN0
    linarith
  have hlogζc_ge : -Real.log 2 ≤ Real.log ‖riemannZeta c‖ := by
    have := Real.log_le_log (by norm_num) hζc
    rw [one_div, Real.log_inv] at this; linarith
  rw [hA_def, hK] at hmain
  have hNL : N * L2R ≤ N * 2 := mul_le_mul_of_nonneg_left hL2R_le hN0
  linarith

end ZetaLogL1

theorem OMA.solution : OMA.R_oeis_a335263_R1.H2 :=
  ⟨ZetaHalfLogDeriv.zeta_half_part, ⟨2, by norm_num, ZetaPolyGrowth.norm_riemannZeta_le_sq⟩,
    ZetaLogL1.log_L1_part⟩
