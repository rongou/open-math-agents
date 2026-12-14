import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1
import Mathlib

/-!
# Analytic continuation of the Dirichlet eta series and low-height nonvanishing of `riemannZeta`

This reduction of `ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H2` proves unconditionally:
1. Termwise integral bounds and analytic continuation of the paired Dirichlet eta series
   `etaSeries s = ∑' k, ((2 * k + 1 : ℂ) ^ (-s) - (2 * k + 2 : ℂ) ^ (-s))` on `{s : ℂ | 0 < s.re}`.
2. The identity `etaSeries s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s` on `{s : ℂ | 0 < s.re} \ {1}`.
3. Unconditional nonvanishing of `riemannZeta s` on the entire lower half-strip `s.im < 0`
   (by Schwarz reflection `riemannZeta_conj`) and on the full 2D rectangle
   `1 / 2 < s.re < 1 ∧ 0 ≤ s.im ≤ 1 / 3` (via sign positivity of the first 25 paired eta terms
   and an exact telescoping tail bound `∑' k, (2 * (k + 25) + 1 : ℝ) ^ (-3 / 2) ≤ 1 / 7`).

The remaining upper half-strip `1 / 3 < s.im` is split into the finite low-height band
`1 / 3 < s.im ≤ 14` (`H1`, below the first critical zero) and the high-height open core
`14 < s.im` (`H2`).
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1

open Filter Topology Complex Real

private noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

private noncomputable def etaTermDeriv (k : ℕ) (s : ℂ) : ℂ :=
  -((Real.log (2 * k + 1 : ℝ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) +
    (Real.log (2 * k + 2 : ℝ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

private noncomputable def etaSeries (s : ℂ) : ℂ :=
  ∑' k : ℕ, etaTerm k s

private lemma norm_nat_cpow_neg (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ‖((m : ℂ) ^ (-s))‖ = (m : ℝ) ^ (-s.re) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hm', Complex.neg_re]

private lemma norm_ofReal_cpow (x : ℝ) (hx : 0 < x) (w : ℂ) :
    ‖((x : ℂ) ^ w)‖ = x ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx w

private lemma hasDerivAt_ofReal_cpow (x : ℝ) (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (x : ℂ) ^ (w - 1)) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simp [hx]))
  simpa using h1.comp_ofReal

private lemma etaTerm_eq_integral (k : ℕ) (s : ℂ) :
    etaTerm k s = s * ∫ x in (2 * k + 1 : ℝ)..(2 * k + 2 : ℝ), (x : ℂ) ^ (-s - 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    exact hasDerivAt_ofReal_cpow x hxpos (-s)
  have hcont : ContinuousOn (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1))
      (Set.uIcc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith)]
    refine continuousOn_const.mul ?_
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hdiff := (hasDerivAt_ofReal_cpow x hxpos (-s - 1)).continuousAt
    exact hdiff.continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hint
  have hcast1 : ((2 * k + 1 : ℕ) : ℂ) = (((2 * k + 1 : ℝ)) : ℂ) := by push_cast; rfl
  have hcast2 : ((2 * k + 2 : ℕ) : ℂ) = (((2 * k + 2 : ℝ)) : ℂ) := by push_cast; rfl
  unfold etaTerm
  rw [hcast1, hcast2]
  have hint' : -(s * ∫ x in (2 * k + 1 : ℝ)..(2 * k + 2 : ℝ), (x : ℂ) ^ (-s - 1)) =
      (((2 * k + 2 : ℝ) : ℂ) ^ (-s)) - (((2 * k + 1 : ℝ) : ℂ) ^ (-s)) := by
    simpa [neg_mul] using hint
  have hneg := congrArg Neg.neg hint'
  simpa [neg_sub] using hneg.symm

private lemma norm_etaTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * (2 * k + 1 : ℝ) ^ (-s.re - 1) := by
  rw [etaTerm_eq_integral, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hle : (2 * k + 1 : ℝ) ≤ (2 * k + 2 : ℝ) := by linarith
  have hbound : ∀ x ∈ Set.uIoc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ),
      ‖(x : ℂ) ^ (-s - 1)‖ ≤ (2 * k + 1 : ℝ) ^ (-s.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    have hx1 : (2 * k + 1 : ℝ) ≤ x := hx.1.le
    have h2k1 : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
    have hxpos : 0 < x := lt_of_lt_of_le h2k1 hx1
    rw [norm_ofReal_cpow x hxpos (-s - 1)]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos h2k1 hx1 (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hdist : |(2 * k + 2 : ℝ) - (2 * k + 1 : ℝ)| = 1 := by norm_num
  rw [hdist, mul_one] at hint
  exact hint

private lemma etaTerm_hasDerivAt (k : ℕ) (s : ℂ) :
    HasDerivAt (fun z => etaTerm k z) (etaTermDeriv k s) s := by
  unfold etaTerm etaTermDeriv
  have h1 : HasDerivAt (fun z : ℂ => ((2 * k + 1 : ℕ) : ℂ) ^ (-z))
      (-((Real.log (2 * k + 1 : ℝ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s))) s := by
    have hne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id s).neg
    have hcp := hneg.const_cpow (Or.inl hne)
    have hlog : Complex.log ((2 * k + 1 : ℕ) : ℂ) = (Real.log (2 * k + 1 : ℝ) : ℂ) := by
      rw [show ((2 * k + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℝ) : ℂ) by push_cast; rfl]
      exact (Complex.ofReal_log (by positivity)).symm
    rw [hlog] at hcp
    convert hcp using 1
    ring
  have h2 : HasDerivAt (fun z : ℂ => ((2 * k + 2 : ℕ) : ℂ) ^ (-z))
      (-((Real.log (2 * k + 2 : ℝ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ) ^ (-s))) s := by
    have hne : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id s).neg
    have hcp := hneg.const_cpow (Or.inl hne)
    have hlog : Complex.log ((2 * k + 2 : ℕ) : ℂ) = (Real.log (2 * k + 2 : ℝ) : ℂ) := by
      rw [show ((2 * k + 2 : ℕ) : ℂ) = ((2 * k + 2 : ℝ) : ℂ) by push_cast; rfl]
      exact (Complex.ofReal_log (by positivity)).symm
    rw [hlog] at hcp
    convert hcp using 1
    ring
  have hsub := h1.sub h2
  have heq : -((Real.log (2 * k + 1 : ℝ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) -
      -((Real.log (2 * k + 2 : ℝ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) =
      -((Real.log (2 * k + 1 : ℝ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) +
        (Real.log (2 * k + 2 : ℝ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ) ^ (-s) := by ring
  rwa [heq] at hsub

private lemma etaTermDeriv_eq_integral (k : ℕ) (s : ℂ) :
    etaTermDeriv k s =
      ∫ x in (2 * k + 1 : ℝ)..(2 * k + 2 : ℝ),
        ((1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) := by
  have hderiv : ∀ x ∈ Set.uIcc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ),
      HasDerivAt (fun t : ℝ => (Real.log t : ℂ) * (t : ℂ) ^ (-s))
        ((1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x : ℂ)⁻¹) x := by
      simpa using (Real.hasDerivAt_log hxpos.ne').ofReal_comp
    have hpow := hasDerivAt_ofReal_cpow x hxpos (-s)
    have hmul : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) * (t : ℂ) ^ (-s))
        ((x : ℂ)⁻¹ * (x : ℂ) ^ (-s) + (Real.log x : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1))) x :=
      hlog.mul hpow
    have hinv : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) := by
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hxne, Complex.cpow_neg_one, mul_comm]
    have hval : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) + (Real.log x : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) =
        (1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1) := by
      rw [hinv]; ring
    rwa [hval] at hmul
  have hcont : ContinuousOn (fun x : ℝ => (1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1))
      (Set.uIcc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.sub (continuousOn_const.mul ?_)
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      exact (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log hxpos.ne')).continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      exact (hasDerivAt_ofReal_cpow x hxpos (-s - 1)).continuousAt.continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hcast1 : ((2 * k + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hcast2 : ((2 * k + 2 : ℕ) : ℂ) = ((2 * k + 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold etaTermDeriv
  rw [hcast1, hcast2, hint]
  ring

private lemma log_le_div_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
  have hxpos : 0 < x := by linarith
  have hpow : 0 < x ^ (δ / 2) := Real.rpow_pos_of_pos hxpos _
  have h1 : Real.log (x ^ (δ / 2)) ≤ x ^ (δ / 2) - 1 := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hxpos] at h1
  have h2 : (δ / 2) * Real.log x ≤ x ^ (δ / 2) := by linarith
  have h3 : (2 / δ) * ((δ / 2) * Real.log x) ≤ (2 / δ) * x ^ (δ / 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcancel : (2 / δ) * ((δ / 2) * Real.log x) = Real.log x := by field_simp
  linarith

private lemma norm_etaTermDeriv_le (k : ℕ) {s : ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hre : δ ≤ s.re) (hM : ‖s‖ ≤ M) :
    ‖etaTermDeriv k s‖ ≤
      (1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)) * (2 * k + 1 : ℝ) ^ (-(δ / 2) - 1) := by
  rw [etaTermDeriv_eq_integral]
  have hle : (2 * k + 1 : ℝ) ≤ (2 * k + 2 : ℝ) := by linarith
  have hbound : ∀ x ∈ Set.uIoc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ),
      ‖(1 - s * (Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)‖ ≤
        (1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)) * (2 * k + 1 : ℝ) ^ (-(δ / 2) - 1) := by
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    have hx1 : (2 * k + 1 : ℝ) ≤ x := hx.1.le
    have hx2 : x ≤ (2 * k + 2 : ℝ) := hx.2
    have h1x : 1 ≤ x := by linarith
    have hxpos : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg h1x
    have hlog : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := log_le_div_rpow h1x hδ
    have hx_le_two : x ≤ 2 * (2 * k + 1 : ℝ) := by linarith
    have hpow_le : x ^ (δ / 2) ≤ (2 : ℝ) ^ (δ / 2) * (2 * k + 1 : ℝ) ^ (δ / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow hxpos.le hx_le_two (by positivity)
    have hfactor : ‖1 - s * (Real.log x : ℂ)‖ ≤
        (1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)) * (2 * k + 1 : ℝ) ^ (δ / 2) := by
      have h1_le : (1 : ℝ) ≤ (2 * k + 1 : ℝ) ^ (δ / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      calc ‖1 - s * (Real.log x : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖s * (Real.log x : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ * |Real.log x| := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = 1 + ‖s‖ * Real.log x := by rw [abs_of_nonneg hlog0]
        _ ≤ 1 + M * ((2 / δ) * x ^ (δ / 2)) := by
            gcongr
            exact hM.trans' (norm_nonneg s)
        _ ≤ 1 + M * ((2 / δ) * ((2 : ℝ) ^ (δ / 2) * (2 * k + 1 : ℝ) ^ (δ / 2))) := by
            have hM0 : 0 ≤ M := (norm_nonneg s).trans hM
            gcongr
        _ ≤ (2 * k + 1 : ℝ) ^ (δ / 2) +
            M * (2 / δ) * (2 : ℝ) ^ (δ / 2) * (2 * k + 1 : ℝ) ^ (δ / 2) := by
            nlinarith
        _ = (1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)) * (2 * k + 1 : ℝ) ^ (δ / 2) := by ring
    have hpow2 : ‖(x : ℂ) ^ (-s - 1)‖ ≤ (2 * k + 1 : ℝ) ^ (-δ - 1) := by
      rw [norm_ofReal_cpow x hxpos (-s - 1)]
      have hre' : (-s - 1 : ℂ).re = -s.re - 1 := by simp
      rw [hre']
      calc x ^ (-s.re - 1) ≤ (2 * k + 1 : ℝ) ^ (-s.re - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hx1 (by linarith)
        _ ≤ (2 * k + 1 : ℝ) ^ (-δ - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [norm_mul]
    calc ‖1 - s * (Real.log x : ℂ)‖ * ‖(x : ℂ) ^ (-s - 1)‖
        ≤ ((1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)) * (2 * k + 1 : ℝ) ^ (δ / 2)) *
            (2 * k + 1 : ℝ) ^ (-δ - 1) :=
          mul_le_mul hfactor hpow2 (norm_nonneg _) (by
            have hM0 : 0 ≤ M := (norm_nonneg s).trans hM
            positivity)
      _ = (1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)) *
            ((2 * k + 1 : ℝ) ^ (δ / 2) * (2 * k + 1 : ℝ) ^ (-δ - 1)) := by ring
      _ = (1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)) * (2 * k + 1 : ℝ) ^ (-(δ / 2) - 1) := by
          rw [← Real.rpow_add (by positivity)]
          congr 2; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hdist : |(2 * k + 2 : ℝ) - (2 * k + 1 : ℝ)| = 1 := by norm_num
  rw [hdist, mul_one] at hint
  exact hint

private lemma summable_odd_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => (2 * k + 1 : ℝ) ^ (-p)) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    hbase.comp_injective (fun _ _ h => Nat.succ.inj h)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hshift
  rw [Real.rpow_neg (by positivity)]
  apply inv_anti₀ (by positivity)
  have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 * k + 1 : ℝ) := by push_cast; linarith
  exact Real.rpow_le_rpow (by positivity) hle (by linarith)

private lemma summable_etaTerm {s : ℂ} (hs : 0 < s.re) : Summable (fun k : ℕ => etaTerm k s) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ * (2 * k + 1 : ℝ) ^ (-s.re - 1)) ?_ ?_
  · have h := (summable_odd_rpow (p := s.re + 1) (by linarith)).mul_left ‖s‖
    simpa [show -s.re - 1 = -(s.re + 1) by ring] using h
  · intro k
    exact norm_etaTerm_le k hs

private lemma etaSeries_differentiableOn :
    DifferentiableOn ℂ etaSeries {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hs₀
  let δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := hr
  let M : ℝ := ‖s₀‖ + r
  let C : ℝ := 1 + M * (2 / δ) * (2 : ℝ) ^ (δ / 2)
  have hu : Summable (fun k : ℕ => C * (2 * k + 1 : ℝ) ^ (-(δ / 2) - 1)) := by
    have h := (summable_odd_rpow (p := δ / 2 + 1) (by linarith)).mul_left C
    simpa [show -(δ / 2) - 1 = -(δ / 2 + 1) by ring] using h
  have hderiv : HasDerivAt etaSeries (∑' k : ℕ, etaTermDeriv k s₀) s₀ := by
    refine hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball s₀ r).isPreconnected (fun k y _ => etaTerm_hasDerivAt k y) ?_
      (Metric.mem_ball_self hr) (summable_etaTerm hs₀) (Metric.mem_ball_self hr)
    intro k y hy
    have hdist : ‖y - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
    have hre : δ ≤ y.re := by
      have habs : |y.re - s₀.re| ≤ ‖y - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (y - s₀)
      have := (abs_le.mp (habs.trans hdist.le)).1
      dsimp [δ, r] at *
      linarith
    have hnorm : ‖y‖ ≤ M := by
      calc ‖y‖ = ‖(y - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖y - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ r + ‖s₀‖ := by linarith
        _ = M := by dsimp [M]; ring
    exact norm_etaTermDeriv_le k hδ hre hnorm
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma etaSeries_eq_on_right {s : ℂ} (hs : 1 < s.re) :
    etaSeries s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsum_all : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h1 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have h2 := Real.summable_nat_rpow_inv.mpr hs
      have h3 := h2.comp_injective (fun _ _ h => Nat.succ.inj h)
      refine Summable.of_norm_bounded h3 fun n => ?_
      rw [one_div, norm_inv]
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl]
      rw [norm_ofReal_cpow _ hpos s]
      rfl
    refine h1.congr fun n => ?_
    rw [one_div, Complex.cpow_neg]
    push_cast; rfl
  have hsum_odd : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun _ _ h => by omega)
  have hsum_even : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) +
      (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) = riemannZeta s := by
    have hte := tsum_even_add_odd (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s))
      (hsum_all.comp_injective (fun _ _ h => by omega))
      (hsum_all.comp_injective (fun _ _ h => by omega))
    have hconv : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s)) = riemannZeta s := by
      rw [hzeta]
      refine tsum_congr fun n => ?_
      rw [one_div, Complex.cpow_neg]
      push_cast; rfl
    rw [← hconv, ← hte]
  have heven : (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    have hconv : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s)) = riemannZeta s := by
      rw [hzeta]
      refine tsum_congr fun n => ?_
      rw [one_div, Complex.cpow_neg]
      push_cast; rfl
    rw [← hconv, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h2 : ((2 * k + 2 : ℕ) : ℂ) = (((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [h2, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    norm_cast
  have heta : etaSeries s = (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) -
      (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := hsum_odd.tsum_sub hsum_even
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [heta, h2pow]
  linear_combination hsplit - 2 * heven

private lemma joinedIn_of_segment {U : Set ℂ} {x y : ℂ} (hseg : Set.Subset (segment ℝ x y) U) :
    JoinedIn U x y := by
  refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • x + (t : ℝ) • y
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp }, ?_⟩
  intro t
  exact hseg ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩

private lemma halfPlane_sdiff_singleton_preconnected :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have hjoin : ∀ z ∈ U, JoinedIn U (2 : ℂ) z := by
    intro z hz
    rcases ne_or_eq z.im 0 with him | him
    · have hseg : Set.Subset (segment ℝ (2 : ℂ) z) U := by
        intro w hw
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hwre : 0 < (a • (2 : ℂ) + b • z).re := by
          have hzr : 0 < z.re := hz.1
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
          rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
        refine ⟨hwre, ?_⟩
        intro hw1
        have hwim : (a • (2 : ℂ) + b • z).im = 0 := by
          rw [hw1]; simp
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero,
          zero_add] at hwim
        have hb0 : b = 0 := (mul_eq_zero.mp hwim).resolve_right him
        have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero] at hw1
        norm_num at hw1
      exact joinedIn_of_segment hseg
    · let p : ℂ := ⟨1, 1⟩
      have hseg1 : Set.Subset (segment ℝ (2 : ℂ) p) U := by
        intro w hw
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_⟩
        · have : (a • (2 : ℂ) + b • p).re = 2 * a + b := by
            simp [p]; ring
          change 0 < (a • (2 : ℂ) + b • p).re
          linarith
        · intro hw1
          have hwim : (a • (2 : ℂ) + b • p).im = 0 := by rw [hw1]; simp
          have hb0 : b = 0 := by simpa [p] using hwim
          have ha1 : a = 1 := by linarith
          rw [ha1, hb0, one_smul, zero_smul, add_zero] at hw1
          norm_num at hw1
      have hseg2 : Set.Subset (segment ℝ p z) U := by
        intro w hw
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_⟩
        · have hzr : 0 < z.re := hz.1
          have hre_eq : (a • p + b • z).re = a + b * z.re := by simp [p]
          change 0 < (a • p + b • z).re
          rw [hre_eq]
          rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
        · intro hw1
          have hwim : (a • p + b • z).im = 0 := by rw [hw1]; simp
          have ha0 : a = 0 := by simpa [p, him] using hwim
          have hb1 : b = 1 := by linarith
          rw [ha0, hb1, zero_smul, one_smul, zero_add] at hw1
          exact hz.2 (Set.mem_singleton_iff.mpr hw1)
      exact (joinedIn_of_segment hseg1).trans (joinedIn_of_segment hseg2)
  have hpath : IsPathConnected U :=
    ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, hjoin⟩
  exact hpath.isConnected.isPreconnected

private lemma etaSeries_eq_factor_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    etaSeries s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf : AnalyticOnNhd ℂ etaSeries U :=
    (etaSeries_differentiableOn.mono Set.sdiff_subset).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUopen
    intro z hz
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (1 - w)) z :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl (by norm_num))
    have hfac : DifferentiableAt ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) z :=
      (differentiableAt_const (1 : ℂ)).sub hpow
    have hz1 : z ≠ 1 := fun h => hz.2 (Set.mem_singleton_iff.mpr h)
    exact (hfac.mul (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hgerm : etaSeries =ᶠ[𝓝 (2 : ℂ)] (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) := by
    have hre : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hre] with z hz
    exact etaSeries_eq_on_right hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg halfPlane_sdiff_singleton_preconnected h2U hgerm
  exact heq ⟨hs, fun h => hs1 (Set.mem_singleton_iff.mp h)⟩

private lemma real_log_50_lt_four : Real.log 50 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (2.7 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4 ⊢
  linarith

private lemma re_etaTerm_nonneg_of_small_im (k : ℕ) (hk : k < 25)
    {s : ℂ} (hre : 0 < s.re) (him0 : 0 ≤ s.im) (him : s.im ≤ 1 / 3) :
    0 ≤ (etaTerm k s).re := by
  let f : ℝ → ℝ := fun x => x ^ (-s.re) * Real.cos (s.im * Real.log x)
  have hf_val : ∀ (m : ℕ), 0 < m → (((m : ℂ) ^ (-s)).re) = f (m : ℝ) := by
    intro m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hmpos.ne')]
    rw [← Complex.ofReal_log hmpos.le, Complex.exp_re]
    have hmul_re : ((Real.log (m : ℝ) : ℂ) * (-s)).re = Real.log (m : ℝ) * (-s.re) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, sub_zero]
    have hmul_im : ((Real.log (m : ℝ) : ℂ) * (-s)).im = -(s.im * Real.log (m : ℝ)) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, add_zero]
      ring
    rw [hmul_re, hmul_im, Real.cos_neg, ← Real.rpow_def_of_pos hmpos]
  have hre_eq : (etaTerm k s).re = f (2 * k + 1 : ℝ) - f (2 * k + 2 : ℝ) := by
    unfold etaTerm
    rw [Complex.sub_re, hf_val (2 * k + 1) (by omega), hf_val (2 * k + 2) (by omega)]
    push_cast; rfl
  rw [hre_eq, sub_nonneg]
  have hanti : AntitoneOn f (Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · intro x hx
        exact (Real.continuousAt_rpow_const x (-s.re) (Or.inl (by linarith [hx.1]))).continuousWithinAt
      · intro x hx
        have hxpos : 0 < x := by linarith [hx.1]
        exact (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul (Real.continuousAt_log hxpos.ne'))).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := by linarith [hx.1]
      have h1 : DifferentiableAt ℝ (fun t => t ^ (-s.re)) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).differentiableAt
      have h2 : DifferentiableAt ℝ (fun t => Real.cos (s.im * Real.log t)) x :=
        ((Real.hasDerivAt_log hxpos.ne').const_mul s.im).cos.differentiableAt
      exact (h1.mul h2).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have hxpos : 0 < x := by linarith
      have hx50 : x ≤ 50 := by
        have hk24 : (k : ℝ) ≤ 24 := by exact_mod_cast (show k ≤ 24 by omega)
        linarith [hx.2]
      have h1 : HasDerivAt (fun t => t ^ (-s.re)) ((-s.re) * x ^ (-s.re - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      have h2 : HasDerivAt (fun t => Real.cos (s.im * Real.log t))
          (-Real.sin (s.im * Real.log x) * (s.im * x⁻¹)) x :=
        ((Real.hasDerivAt_log hxpos.ne').const_mul s.im).cos
      have hf' : HasDerivAt f
          ((-s.re) * x ^ (-s.re - 1) * Real.cos (s.im * Real.log x) +
            x ^ (-s.re) * (-Real.sin (s.im * Real.log x) * (s.im * x⁻¹))) x :=
        h1.mul h2
      rw [hf'.deriv]
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hlog_lt : Real.log x < 4 :=
        lt_of_le_of_lt (Real.log_le_log hxpos hx50) real_log_50_lt_four
      have harg0 : 0 ≤ s.im * Real.log x := mul_nonneg him0 hlog0
      have harg_le : s.im * Real.log x ≤ Real.pi / 2 := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith
      have hcos : 0 ≤ Real.cos (s.im * Real.log x) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le⟩
      have hsin : 0 ≤ Real.sin (s.im * Real.log x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
      have hpow1 : 0 ≤ x ^ (-s.re - 1) := by positivity
      have hpow2 : 0 ≤ x ^ (-s.re) := by positivity
      have hxinv : 0 ≤ x⁻¹ := by positivity
      have ht1 : 0 ≤ s.re * x ^ (-s.re - 1) * Real.cos (s.im * Real.log x) := by positivity
      have ht2 : 0 ≤ x ^ (-s.re) * (Real.sin (s.im * Real.log x) * (s.im * x⁻¹)) := by positivity
      linarith
  exact hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)

private lemma re_etaTerm_zero_gt_quarter {s : ℂ} (hre : 1 / 2 < s.re) :
    (1 / 4 : ℝ) < (etaTerm 0 s).re := by
  unfold etaTerm
  simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat, Complex.one_cpow, Complex.sub_re,
    Complex.one_re]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2re : ((2 : ℂ) ^ (-s)).re = (2 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2pos.ne')]
    rw [← Complex.ofReal_log h2pos.le, Complex.exp_re]
    have hmul_re : ((Real.log 2 : ℂ) * (-s)).re = Real.log 2 * (-s.re) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, sub_zero]
    have hmul_im : ((Real.log 2 : ℂ) * (-s)).im = -(s.im * Real.log 2) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, zero_mul, add_zero]
      ring
    rw [hmul_re, hmul_im, Real.cos_neg, ← Real.rpow_def_of_pos h2pos]
  rw [h2re]
  have hcos : Real.cos (s.im * Real.log 2) ≤ 1 := Real.cos_le_one _
  have hpow_lt : (2 : ℝ) ^ (-s.re) < (3 / 4 : ℝ) := by
    have h1 : (2 : ℝ) ^ (-s.re) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (3 / 4 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      have hsq : (2 : ℝ)⁻¹ < ((3 / 4 : ℝ)) ^ 2 := by norm_num
      have hsqrt : Real.sqrt (2 : ℝ)⁻¹ < 3 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        exact hsq
      rwa [Real.sqrt_inv] at hsqrt
    exact h1.trans h2
  have hmul : (2 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) ≤ (2 : ℝ) ^ (-s.re) :=
    mul_le_of_le_one_right (by positivity) hcos
  linarith

private lemma odd_rpow_le_telescope (m : ℕ) (hm : 1 ≤ m) :
    (2 * m + 1 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (Real.sqrt (2 * m - 1 : ℝ))⁻¹ - (Real.sqrt (2 * m + 1 : ℝ))⁻¹ := by
  have h1 : (0 : ℝ) < 2 * m - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith
  have h2 : (0 : ℝ) < 2 * m + 1 := by positivity
  have hs1 : 0 < Real.sqrt (2 * m - 1 : ℝ) := Real.sqrt_pos.mpr h1
  have hs2 : 0 < Real.sqrt (2 * m + 1 : ℝ) := Real.sqrt_pos.mpr h2
  have hsle : Real.sqrt (2 * m - 1 : ℝ) ≤ Real.sqrt (2 * m + 1 : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hpow : (2 * m + 1 : ℝ) ^ (-(3 / 2 : ℝ)) =
      ((2 * m + 1 : ℝ) * Real.sqrt (2 * m + 1 : ℝ))⁻¹ := by
    rw [Real.rpow_neg h2.le]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h2, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow]
  have hdiff : (Real.sqrt (2 * m - 1 : ℝ))⁻¹ - (Real.sqrt (2 * m + 1 : ℝ))⁻¹ =
      2 / (Real.sqrt (2 * m - 1 : ℝ) * Real.sqrt (2 * m + 1 : ℝ) *
        (Real.sqrt (2 * m - 1 : ℝ) + Real.sqrt (2 * m + 1 : ℝ))) := by
    have hsq : Real.sqrt (2 * m + 1 : ℝ) ^ 2 - Real.sqrt (2 * m - 1 : ℝ) ^ 2 = 2 := by
      rw [Real.sq_sqrt h2.le, Real.sq_sqrt h1.le]; ring
    field_simp [hs1.ne', hs2.ne', (add_pos hs1 hs2).ne']
    nlinarith
  rw [hdiff, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : Real.sqrt (2 * m - 1 : ℝ) * Real.sqrt (2 * m + 1 : ℝ) ≤ (2 * m + 1 : ℝ) := by
    calc Real.sqrt (2 * m - 1 : ℝ) * Real.sqrt (2 * m + 1 : ℝ)
        ≤ Real.sqrt (2 * m + 1 : ℝ) * Real.sqrt (2 * m + 1 : ℝ) :=
          mul_le_mul_of_nonneg_right hsle hs2.le
      _ = 2 * m + 1 := Real.mul_self_sqrt h2.le
  have hsum : Real.sqrt (2 * m - 1 : ℝ) + Real.sqrt (2 * m + 1 : ℝ) ≤
      2 * Real.sqrt (2 * m + 1 : ℝ) := by linarith
  have hmul := mul_le_mul hprod hsum (by positivity) (by positivity)
  linarith

private lemma tail_sum_le_one_seventh :
    ∑' k : ℕ, (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤ (1 / 7 : ℝ) := by
  have hsum : Summable (fun k : ℕ => (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    (summable_odd_rpow (p := 3 / 2) (by norm_num)).comp_injective (add_left_injective 25)
  refine hsum.tsum_le_of_sum_le fun s => ?_
  let N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have h1 : ∑ k ∈ s, (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      ∑ k ∈ Finset.range N, (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
  let g : ℕ → ℝ := fun k => (Real.sqrt (2 * ((k + 25 : ℕ) : ℝ) - 1))⁻¹
  have h2 : ∑ k ∈ Finset.range N, (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      ∑ k ∈ Finset.range N, (g k - g (k + 1)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have ht := odd_rpow_le_telescope (k + 25) (by omega)
    have harg : (2 * (((k + 1) + 25 : ℕ) : ℝ) - 1) = (2 * ((k + 25 : ℕ) : ℝ) + 1) := by
      push_cast; ring
    dsimp [g]
    rw [harg]
    exact ht
  have htel : ∑ k ∈ Finset.range N, (g k - g (k + 1)) = g 0 - g N := by
    simpa using (Finset.sum_range_sub' g N)
  have hg0 : g 0 = 1 / 7 := by
    dsimp [g]
    rw [show (2 * (25 : ℝ) - 1) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hgN : 0 ≤ g N := by dsimp [g]; positivity
  calc ∑ k ∈ s, (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))
      ≤ ∑ k ∈ Finset.range N, (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := h1
    _ ≤ ∑ k ∈ Finset.range N, (g k - g (k + 1)) := h2
    _ = g 0 - g N := htel
    _ ≤ 1 / 7 := by linarith

private lemma riemannZeta_ne_zero_of_box {s : ℂ}
    (hre1 : 1 / 2 < s.re) (hre2 : s.re < 1) (him0 : 0 ≤ s.im) (him : s.im ≤ 1 / 3) :
    riemannZeta s ≠ 0 := by
  have hsre0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hre2; norm_num at hre2
  have hsum := summable_etaTerm hsre0
  have hsplit := hsum.sum_add_tsum_nat_add 25
  have hre_split : (etaSeries s).re =
      (∑ k ∈ Finset.range 25, (etaTerm k s).re) +
        (∑' k : ℕ, etaTerm (k + 25) s).re := by
    unfold etaSeries
    rw [← hsplit, Complex.add_re, Complex.re_sum]
  have hhead : (1 / 4 : ℝ) < ∑ k ∈ Finset.range 25, (etaTerm k s).re := by
    have h0 : 0 ∈ Finset.range 25 := by decide
    have hsub := Finset.add_sum_erase (Finset.range 25) (fun k => (etaTerm k s).re) h0
    have hrest : 0 ≤ ∑ k ∈ (Finset.range 25).erase 0, (etaTerm k s).re := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hk25 : k < 25 := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
      exact re_etaTerm_nonneg_of_small_im k hk25 hsre0 him0 him
    linarith [re_etaTerm_zero_gt_quarter hre1]
  have hsnorm : ‖s‖ ≤ 5 / 4 := by
    have hsq : ‖s‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg s]
  have htail_sum : Summable (fun k : ℕ => (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    (summable_odd_rpow (p := 3 / 2) (by norm_num)).comp_injective (add_left_injective 25)
  have htail_norm : ‖∑' k : ℕ, etaTerm (k + 25) s‖ ≤ (5 / 28 : ℝ) := by
    have hbound : ∀ k : ℕ, ‖etaTerm (k + 25) s‖ ≤
        (5 / 4 : ℝ) * (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      intro k
      calc ‖etaTerm (k + 25) s‖
          ≤ ‖s‖ * (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-s.re - 1) := norm_etaTerm_le (k + 25) hsre0
        _ ≤ (5 / 4 : ℝ) * (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right hsnorm (by positivity)
        _ ≤ (5 / 4 : ℝ) * (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsum_shift : Summable (fun k : ℕ => ‖etaTerm (k + 25) s‖) :=
      (hsum.comp_injective (add_left_injective 25)).norm
    calc ‖∑' k : ℕ, etaTerm (k + 25) s‖
        ≤ ∑' k : ℕ, ‖etaTerm (k + 25) s‖ := norm_tsum_le_tsum_norm hsum_shift
      _ ≤ ∑' k : ℕ, (5 / 4 : ℝ) * (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
          Summable.tsum_le_tsum hbound hsum_shift (htail_sum.mul_left _)
      _ = (5 / 4 : ℝ) * ∑' k : ℕ, (2 * ((k + 25 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ (5 / 4 : ℝ) * (1 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_left tail_sum_le_one_seventh (by norm_num)
      _ = 5 / 28 := by norm_num
  have htail_re : -(5 / 28 : ℝ) ≤ (∑' k : ℕ, etaTerm (k + 25) s).re := by
    have habs : |(∑' k : ℕ, etaTerm (k + 25) s).re| ≤ ‖∑' k : ℕ, etaTerm (k + 25) s‖ :=
      Complex.abs_re_le_norm _
    linarith [(abs_le.mp (habs.trans htail_norm)).1]
  have heta_pos : 0 < (etaSeries s).re := by linarith
  have heta_ne : etaSeries s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at heta_pos; linarith
  rw [etaSeries_eq_factor_mul_zeta hsre0 hs1] at heta_ne
  exact right_ne_zero_of_mul heta_ne

/-- Low-height upper right half-strip nonvanishing (`1 / 3 < Im s ≤ 14`, below the first zero). -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 1 / 3 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0

/-- High-height upper right half-strip nonvanishing (`14 < Im s`). -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 14 < s.im → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 s hre1 hre2
  have hupper : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → 0 ≤ z.im → riemannZeta z ≠ 0 := by
    intro z hz1 hz2 hzim
    rcases le_or_gt z.im (1 / 3 : ℝ) with hbox | hgt1
    · exact riemannZeta_ne_zero_of_box hz1 hz2 hzim hbox
    · rcases le_or_gt z.im 14 with hlow | hhigh
      · exact h1 z hz1 hz2 hgt1 hlow
      · exact h2 z hz1 hz2 hhigh
  rcases le_or_gt 0 s.im with him0 | him_neg
  · exact hupper s hre1 hre2 him0
  · intro hz
    have hconj : riemannZeta (starRingEnd ℂ s) = 0 := by
      rw [riemannZeta_conj, hz, map_zero]
    exact hupper (starRingEnd ℂ s) (by simpa using hre1) (by simpa using hre2)
      (by simp; linarith) hconj

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1
