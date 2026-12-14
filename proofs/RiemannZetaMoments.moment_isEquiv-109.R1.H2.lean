import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Cancellation of the pure cubic divisor-polynomial term

The Euler summation formula and the Fourier series of the periodized second
Bernoulli polynomial approximate zeta uniformly by a Dirichlet sum of length
proportional to height. The local mean square is bounded on windows of size
`X^(1/3)`. In a block with lower index of size `L`, the first-difference test
handles shifts at most `L^2/(2X)`. The remaining shifts use the second-difference
test with the additional Gaussian factor `exp(-c(L/X^(2/3))^2)`.

A Cauchy integral transfers the local mean square to the right of the critical
line by `1/log X`. The Gaussian Perron contour at height `sqrt X` then gives
an `O(X log^8 X)` bound on every dyadic interval, with the original moving
cutoff retained in the approximation. This implies the requested limit.
-/

-- Credit: @zainhash

section

open Complex MeasureTheory Set

namespace CubicGaussian

theorem shifted_gaussian {X : ℝ} (hX : 0 < X) (C q : ℝ) :
    (∫ u : ℝ, Complex.exp ((((C : ℂ) + I * u) ^ 2) / X + ((C : ℂ) + I * u) * q)) =
      (Real.sqrt (Real.pi * X) : ℂ) * Complex.exp ((-X * q ^ 2 / 4 : ℝ) : ℂ) := by
  let b : ℂ := -1 / (X : ℂ)
  let c : ℂ := I * (2 * C / X + q)
  let d : ℂ := (C : ℂ) ^ 2 / X + C * q
  have hX₀ : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hbr : b.re < 0 := by
    change ((-1 / (X : ℂ)) : ℂ).re < 0
    rw [div_ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) hX
  have he (u : ℝ) : (((C : ℂ) + I * u) ^ 2) / X + ((C : ℂ) + I * u) * q =
      b * (u : ℂ) ^ 2 + c * u + d := by
    dsimp [b, c, d]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic hbr c d]
  have hfac : (Real.pi : ℂ) / -b = (Real.pi * X : ℝ) := by
    dsimp [b]
    push_cast
    field_simp
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  have hcast := Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi * X) (1 / 2 : ℝ)
  rw [hhalf, ← Real.sqrt_eq_rpow] at hcast
  rw [hfac, ← hcast]
  have hd : d - c ^ 2 / (4 * b) = ((-X * q ^ 2 / 4 : ℝ) : ℂ) := by
    dsimp [b, c, d]
    push_cast
    have hI : I ^ 2 = -1 := I_sq
    field_simp
    ring_nf
    rw [hI]
    ring
  rw [hd]

theorem gaussian_perron {X C : ℝ} (hX : 0 < X) (hC : 0 < C) (q : ℝ) :
    (∫ u : ℝ, Complex.exp ((((C : ℂ) + I * u) ^ 2) / X + ((C : ℂ) + I * u) * q) /
      ((C : ℂ) + I * u)) =
    (Real.sqrt (Real.pi * X) : ℂ) *
      (∫ v : ℝ in Ioi 0, Complex.exp ((-X * (q - v) ^ 2 / 4 : ℝ) : ℂ)) := by
  let w (u : ℝ) : ℂ := C + I * u
  let g (u v : ℝ) := Complex.exp (w u ^ 2 / X + w u * q) * Complex.exp (-w u * v)
  let ν := volume.restrict (Ioi (0 : ℝ))
  let k := Real.exp (C ^ 2 / X + C * q)
  let G (u v : ℝ) := k * Real.exp (-u ^ 2 / X) * Real.exp (-C * v)
  have hw (u : ℝ) : (w u).re = C := by simp [w, mul_re]
  have hwim (u : ℝ) : (w u).im = u := by simp [w, mul_im]
  have hn (u v : ℝ) : ‖g u v‖ = G u v := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.add_re, Complex.div_ofReal_re]
    have he : ((w u)^2).re = C^2 - u^2 := by simp [pow_two, mul_re, hw, hwim]
    rw [he]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_re, hw]
    dsimp [G, k]
    simp_rw [← Real.exp_add]
    congr 1
    ring
  have hG₁ : Integrable (fun u : ℝ => k * Real.exp (-u ^ 2 / X)) := by
    have hh := (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX)).const_mul k
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have hG₂ : Integrable (fun v : ℝ => Real.exp (-C * v)) ν :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hC) 0
  have hg : Integrable (Function.uncurry g) (volume.prod ν) := by
    have hmaj := hG₁.mul_prod hG₂
    apply hmaj.mono'
    · exact (by unfold Function.uncurry g w; fun_prop : Continuous (Function.uncurry g)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => (hn p.1 p.2).le
  have hLap (u : ℝ) : (∫ v : ℝ in Ioi 0, Complex.exp (-w u * v)) = (w u)⁻¹ := by
    have hwu : (-w u).re < 0 := by simpa [hw] using hC
    have he := integral_exp_mul_complex_Ioi hwu 0
    simpa [one_div] using he
  change (∫ u : ℝ, Complex.exp (w u ^ 2 / X + w u * q) / w u) = _
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ, g u v ∂ν := by
      apply integral_congr_ae
      filter_upwards with u
      dsimp [g, ν]
      rw [MeasureTheory.integral_const_mul, hLap, div_eq_mul_inv]
    _ = ∫ v : ℝ, (∫ u : ℝ, g u v) ∂ν := integral_integral_swap hg
    _ = _ := by
      have hen (u v : ℝ) : g u v = Complex.exp (w u ^ 2 / X + w u * (q - v)) := by
        dsimp [g]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hshift (v : ℝ) : (∫ u : ℝ, g u v) =
          (Real.sqrt (Real.pi * X) : ℂ) * Complex.exp ((-X * (q - v) ^ 2 / 4 : ℝ) : ℂ) := by
        simp_rw [hen]
        simpa only [Complex.ofReal_sub, w] using shifted_gaussian hX C (q - v)
      simp_rw [hshift]
      rw [MeasureTheory.integral_const_mul]

theorem smoothing_error {a : ℝ} (ha : 0 < a) (q : ℝ) :
    |Real.sqrt (a / Real.pi) * (∫ v : ℝ in Ioi 0, Real.exp (-a * (q - v) ^ 2)) -
      (if 0 ≤ q then 1 else 0)| ≤ Real.exp (-a * q ^ 2) / 2 := by
  let f (q v : ℝ) := Real.exp (-a * (q - v) ^ 2)
  let c := Real.sqrt (a / Real.pi)
  let G (q : ℝ) := c * ∫ v : ℝ in Ioi 0, f q v
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hf (q : ℝ) : Integrable (f q) := by
    let e := Real.exp (a * q ^ 2)
    have hi := (integrable_exp_neg_mul_sq (b := a / 2) (by positivity)).const_mul e
    apply hi.mono' (by dsimp [f]; fun_prop)
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    dsimp [f, e]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg ha.le (sq_nonneg (v - 2*q))]
  have hpos (q : ℝ) : 0 ≤ G q := by
    apply mul_nonneg hc
    exact MeasureTheory.integral_nonneg (fun _ => Real.exp_nonneg _)
  have hnorm : c * Real.sqrt (Real.pi / a) = 1 := by
    dsimp [c]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a / Real.pi)]
    have he : (a / Real.pi) * (Real.pi / a) = 1 := by
      rw [div_mul_div_comm, mul_comm Real.pi a, div_self (mul_ne_zero ha.ne' Real.pi_pos.ne')]
    rw [he, Real.sqrt_one]
  have htot (q : ℝ) : G q + G (-q) = 1 := by
    have hcI : (∫ v : ℝ in Iic 0, f q v) = ∫ v : ℝ in Ioi 0, f (-q) v := by
      have he := integral_comp_neg_Ioi (0 : ℝ) (f q)
      rw [neg_zero] at he
      rw [← he]
      apply integral_congr_ae
      filter_upwards with v
      dsimp [f]
      congr 1
      ring
    have hfull (q : ℝ) : (∫ v : ℝ, f q v) = Real.sqrt (Real.pi / a) := by
      have he (v : ℝ) : f q v = Real.exp (-a * (v + (-q)) ^ 2) := by
        dsimp [f]
        congr 1
        ring
      simp_rw [he]
      rw [integral_add_right_eq_self (fun v : ℝ => Real.exp (-a * v ^ 2)) (-q)]
      exact integral_gaussian a
    change c * (∫ v : ℝ in Ioi 0, f q v) + c * (∫ v : ℝ in Ioi 0, f (-q) v) = 1
    rw [← hcI, ← mul_add, ← compl_Ioi, integral_add_compl measurableSet_Ioi (hf q), hfull, hnorm]
  have hneg (q : ℝ) (hq : q ≤ 0) : G q ≤ Real.exp (-a * q ^ 2) / 2 := by
    have hg : (∫ v : ℝ in Ioi 0, f q v) ≤ ∫ v : ℝ in Ioi 0, Real.exp (-a * q ^ 2) * f 0 v := by
      apply setIntegral_mono_on (hf q).integrableOn ((hf 0).const_mul _).integrableOn measurableSet_Ioi
      intro v hv
      have hv₀ : 0 ≤ v := hv.le
      dsimp [f]
      rw [zero_sub, neg_sq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha.le (mul_nonpos_of_nonpos_of_nonneg hq hv₀)])
    have hf0 (v : ℝ) : f 0 v = Real.exp (-a * v^2) := by simp [f]
    simp_rw [hf0] at hg
    rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi] at hg
    calc
      G q ≤ c * (Real.exp (-a * q ^ 2) * (Real.sqrt (Real.pi / a) / 2)) := mul_le_mul_of_nonneg_left hg hc
      _ = _ := by
        calc
          _ = Real.exp (-a * q ^ 2) * (c * Real.sqrt (Real.pi / a)) / 2 := by ring
          _ = _ := by rw [hnorm, mul_one]
  change |G q - (if 0 ≤ q then 1 else 0)| ≤ _
  by_cases hq : 0 ≤ q
  · rw [if_pos hq]
    have hh : G q - 1 = -G (-q) := by linarith only [htot q]
    rw [hh, abs_neg, abs_of_nonneg (hpos (-q))]
    simpa only [neg_sq] using hneg (-q) (neg_nonpos.mpr hq)
  · rw [if_neg hq, sub_zero, abs_of_nonneg (hpos q)]
    exact hneg q (le_of_not_ge hq)

end CubicGaussian

end

section

/-
Ported from an existing public Lean proof; the mathematics and the Lean proof are the original author's.
Original: https://github.com/ChironTheCentaur/rh-lab-zeta-second-moment/blob/02173eb934a76c5ca607a03fbc2eadef816b78fe/ZetaMomentsFC/Main.lean  (theorem RiemannZetaMoments.moment_isEquiv₁)
Original author: Sky (GitHub: ChironTheCentaur)   Licence: Apache-2.0 (LICENSE; Zeta23 parts: LICENSE.zeta23)
Submitted to lefttosolve.com by @senamakel; ported to Lean v4.33.1 / formal-conjectures 9097e2f.
Changes: the import closure of ZetaMomentsFC/Main.lean flattened into one file (each module in its own section) and
pruned to the declarations the result depends on; the copy of formal-conjectures' moment dropped in favour of the
imported one; local notations (ζ, ζ', ζ₀, Λ) expanded, the fun_prop attribute and two set_option lines removed
(one fun_prop call replaced by the explicit lemma), and API drift between Mathlib 56a00585 and the pin fixed
(Real.arctan made explicit in three lemmas, two RectangleIntegral rewrites closed with smul_add and abel).

NOTICE of the original package, retained as Apache-2.0 requires:

  ZetaSecondMoment (standalone package)
  Copyright 2026 Sky (GitHub: ChironTheCentaur)

  The original work in this package (ZetaMomentsFC/, LeanClassics/, ZetaSecondMoment.lean, check.py,
  AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

  The definition moment and the statement of moment_isEquiv₁ in ZetaMomentsFC/Main.lean are copied verbatim
  from google-deepmind/formal-conjectures (FormalConjectures/Paper/RiemannZetaMoments.lean, commit ea8e3e19),
  Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.

  Zeta23/ is a subset of zeta-23-lean, Copyright 2026 Anthropic, PBC, licensed under the Apache License,
  Version 2.0 (LICENSE.zeta23, NOTICE.zeta23), as ported to Lean v4.35.0 / Mathlib 56a005855ea1.

NOTICE.zeta23 of the original package:

  Zeta23 - a Lean 4 formalization of critical-line zero-proportion theorems
  Copyright 2026 Anthropic, PBC

  This product is licensed under the Apache License, Version 2.0 (see LICENSE).

  This product includes software derived from PrimeNumberTheoremAnd
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
  Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
  The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
  (source file, upstream commit, original copyright line) and a description of the local modifications.
  Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
  Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.
-/

-- Extracted from the merged proof of RiemannZetaMoments.moment_isEquiv-77.
-- The original notices above apply to Euler–Maclaurin and continuation.
-- This file places the extract in its own namespace and adds the connector bound.

namespace CubicZetaGrowth

-- ===== Zeta23.FromPNTPlus.Auxiliary =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

/-!
### Auxiliary lemmas
-/


lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

end
-- ===== Zeta23.FromPNTPlus.EulerMaclaurin =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

-- ===== Zeta23.FromPNTPlus.ZetaBounds =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]


-- Main theorem: if functions agree on a punctured set, their derivatives agree there too
/- New two theorems to be proven -/

-- Alternative cleaner proof using more direct approach
/- The set should be open so that f'(p) = O(1) for all p ∈ U -/

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

-- move near `Real.differentiableAt_rpow_const_of_ne`
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ Complex.one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply Complex.cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| Complex.cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    DifferentiableOn ℂ (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
lemma HolomorphicOn_riemannZeta :
    DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

end

end CubicZetaGrowth


open Complex MeasureTheory Set

namespace CubicZetaGrowth

theorem norm_zeta_le_of_half_le {s : ℂ} (hs : 1/2 ≤ s.re) (ht : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ 2 + ‖s‖ := by
  have hs₀ : 0 < s.re := by linarith
  have hne : s ≠ 1 := by
    intro h
    rw [h, one_im] at ht
    norm_num at ht
  rw [← Zeta0EqZeta (N := 1) (by decide) hs₀ hne, riemannZeta0_apply]
  have hn₀ : (0 : ℂ) ≠ s := by
    intro h
    rw [← h, zero_re] at hs
    norm_num at hs
  have hbase : (∑ n ∈ Finset.range (1+1), 1 / (n : ℂ)^s) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Complex.zero_cpow hn₀.symm]
  let f (x : ℝ) : ℂ := (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-(s+1))
  let g (x : ℝ) := (1/2 : ℝ) * x ^ (-s.re-1)
  have hdiff : ‖(1:ℂ)-s‖ ≥ 1 := by
    have h := Complex.abs_im_le_norm (1-s)
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s.im)] at h
    exact ht.trans h
  have hdiv : ‖(-(1:ℂ)) / (1-s)‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_one]
    simpa [one_div] using inv_le_one_of_one_le₀ hdiff
  have hg : IntegrableOn g (Ioi (1:ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1)
      (by norm_num : 0 < (1 : ℝ))).const_mul (1/2 : ℝ))
  have hf : IntegrableOn f (Ioi (1:ℝ)) := by
    simpa [f] using integrableOn_of_Zeta0_fun (N := 1) (by decide) hs₀
  have hfg : (∫ x : ℝ in Ioi 1, ‖f x‖) ≤ ∫ x : ℝ in Ioi 1, g x := by
    apply setIntegral_mono_on hf.norm hg measurableSet_Ioi
    intro x hx
    have hx₀ : 0 < x := by linarith [show 1 < x from hx]
    dsimp [f,g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx₀, Complex.neg_re, Complex.add_re, Complex.one_re,
      show -(s.re + 1) = -s.re - 1 by ring]
    have h := ZetaSum_aux1_3 x
    rw [← Complex.norm_real] at h
    push_cast at h
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hgi : (∫ x : ℝ in Ioi 1, g x) ≤ 1 := by
    dsimp [g]
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1)
      (by norm_num : 0 < (1:ℝ))]
    rw [Real.one_rpow]
    have he : (-s.re-1+1) = -s.re := by ring
    simp only [he, div_neg, neg_div, neg_neg, mul_one_div]
    exact (div_le_iff₀ hs₀).mpr (by nlinarith)
  rw [hbase, Nat.cast_one, Complex.one_cpow, Complex.one_cpow]
  simp only [Nat.cast_one]
  change ‖1+(-1/(1-s) + -1/2 + s * ∫ x : ℝ in Ioi 1, f x)‖ ≤ _
  have hi : ‖∫ x : ℝ in Ioi 1, f x‖ ≤ 1 := (norm_integral_le_integral_norm _).trans (hfg.trans hgi)
  calc
    _ = ‖(1/2:ℂ) + ((-1)/(1-s) + s * ∫ x : ℝ in Ioi 1, f x)‖ := by congr 1 <;> ring
    _ ≤ ‖(1/2:ℂ)‖ + (‖(-1:ℂ)/(1-s)‖ + ‖s * ∫ x : ℝ in Ioi 1, f x‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_mul, norm_div, norm_one]
      norm_num
      have h := mul_le_mul_of_nonneg_left hi (norm_nonneg s)
      rw [mul_one] at h
      have hinv : ‖1-s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdiff
      linarith only [h,hinv]

end CubicZetaGrowth

end

section

-- Credit: @zainhash

open Complex MeasureTheory Set Filter Topology

namespace CubicContour

theorem rectangle_bound {F : ℂ → ℂ} {a b h M L R : ℝ}
    (hab : a ≤ b) (hh : 0 ≤ h)
    (hF : DifferentiableOn ℂ F (Icc a b ×ℂ Icc 0 h))
    (htop : ∀ t ∈ Icc a b, ‖F (t + h * I)‖ ≤ M)
    (hleft : (∫ y : ℝ in 0..h, ‖F (a + y * I)‖) ≤ L)
    (hright : (∫ y : ℝ in 0..h, ‖F (b + y * I)‖) ≤ R) :
    ‖∫ t : ℝ in a..b, F t‖ ≤ (b - a) * M + L + R := by
  let z : ℂ := ⟨a, 0⟩
  let w : ℂ := ⟨b, h⟩
  have hbox : DifferentiableOn ℂ F (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    simpa [z, w, uIcc_of_le hab, uIcc_of_le hh] using hF
  have hct := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hbox
  let Low := ∫ t : ℝ in a..b, F t
  let High := ∫ t : ℝ in a..b, F (t + h * I)
  let Left := ∫ t : ℝ in 0..h, F (a + t * I)
  let Right := ∫ t : ℝ in 0..h, F (b + t * I)
  have hbal : Low - High + I • Right - I • Left = 0 := by
    simpa [z, w, Low, High, Left, Right] using hct
  have hsplit : Low = High + I • Left - I • Right := by
    calc
      Low = (Low - High + I • Right - I • Left) + (High + I • Left - I • Right) := by abel
      _ = _ := by rw [hbal, zero_add]
  have hnormTop : ‖High‖ ≤ (b - a) * M := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => F (t + h * I)) (a := a) (b := b) (C := M)
      (fun t ht => htop t (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using ht)))
    simpa [High, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm M] using hbnd
  have hnormLeft : ‖Left‖ ≤ L :=
    (intervalIntegral.norm_integral_le_integral_norm hh).trans hleft
  have hnormRight : ‖Right‖ ≤ R :=
    (intervalIntegral.norm_integral_le_integral_norm hh).trans hright
  calc
    ‖Low‖ = ‖High + I • Left - I • Right‖ := congrArg norm hsplit
    _ ≤ ‖High + I • Left‖ + ‖I • Right‖ := norm_sub_le _ _
    _ ≤ (‖High‖ + ‖Left‖) + ‖Right‖ := by
      simpa [norm_smul, norm_I] using add_le_add (norm_add_le High (I • Left)) (le_refl ‖Right‖)
    _ ≤ _ := by gcongr

theorem cube_difference {z w : ℂ} {d : ℝ} (h : ‖z - w‖ ≤ d) :
    ‖z ^ 3 - w ^ 3‖ ≤ (3 / 2 : ℝ) * d * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have hd : 0 ≤ d := (norm_nonneg _).trans h
  have hf : z ^ 3 - w ^ 3 = (z - w) * (z ^ 2 + z * w + w ^ 2) := by ring
  have hq : ‖z ^ 2 + z * w + w ^ 2‖ ≤ (3 / 2 : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    have hb := (norm_add_le (z ^ 2 + z * w) (w ^ 2)).trans
      (add_le_add (norm_add_le (z ^ 2) (z * w)) (le_refl ‖w ^ 2‖))
    rw [norm_pow, norm_pow, norm_mul] at hb
    exact hb.trans (by nlinarith [sq_nonneg (‖z‖ - ‖w‖)])
  rw [hf, norm_mul]
  simpa [mul_left_comm, mul_comm, mul_assoc] using
    mul_le_mul h hq (norm_nonneg _) hd

theorem cubic_integral_smoothing {z w : ℝ → ℂ} {a b d : ℝ} (hab : a ≤ b)
    (hz : IntervalIntegrable (fun t => z t ^ 3) volume a b)
    (hw : IntervalIntegrable (fun t => w t ^ 3) volume a b)
    (hz₂ : IntervalIntegrable (fun t => ‖z t‖ ^ 2) volume a b)
    (hw₂ : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume a b)
    (hd : ∀ t ∈ Icc a b, ‖z t - w t‖ ≤ d) :
    ‖(∫ t in a..b, z t ^ 3) - (∫ t in a..b, w t ^ 3)‖ ≤
      ((3 / 2 : ℝ) * d) * ((∫ t in a..b, ‖z t‖ ^ 2) + (∫ t in a..b, ‖w t‖ ^ 2)) := by
  rw [← intervalIntegral.integral_sub hz hw, ← intervalIntegral.integral_add hz₂ hw₂,
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab (hz.sub hw).norm
      ((hz₂.add hw₂).const_mul _) (fun t ht => cube_difference (hd t ht)))

end CubicContour

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace CubicCutoff

theorem integral_cutoff {f : ℝ → ℂ} (hf : Continuous f) {a b r : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, (Ici r).indicator f t) = ∫ t in max a (min b r)..b, f t := by
  rcases le_or_gt r b with hr | hr
  · rw [min_eq_right hr]
    have h₁ : a ≤ max a r := le_max_left _ _
    have h₂ : max a r ≤ b := max_le hab hr
    have hInt (u v : ℝ) (huv : u ≤ v) :
        IntervalIntegrable ((Ici r).indicator f) volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).1
        (hf.intervalIntegrable u v)).indicator measurableSet_Ici
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt a _ h₁) (hInt _ b h₂)]
    have hl : (∫ t in a..max a r, (Ici r).indicator f t) = 0 := by
      apply (intervalIntegral.integral_congr_Ioo_of_le h₁ (g := fun _ => 0) ?_).trans
        intervalIntegral.integral_zero
      intro t ht
      have hrt : t < r := by
        by_contra hn
        exact (not_lt_of_ge (max_le ht.1.le (le_of_not_gt hn))) ht.2
      exact Set.indicator_of_notMem (show t ∉ Ici r from not_le.mpr hrt) _
    have hu : (∫ t in max a r..b, (Ici r).indicator f t) = ∫ t in max a r..b, f t := by
      apply intervalIntegral.integral_congr_Ioo_of_le h₂
      intro t ht
      exact Set.indicator_of_mem (show t ∈ Ici r from (le_max_right _ _).trans ht.1.le) _
    rw [hl, zero_add, hu]
  · rw [min_eq_left hr.le, max_eq_right hab, intervalIntegral.integral_same]
    apply (intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => 0) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    exact Set.indicator_of_notMem (show t ∉ Ici r from not_le.mpr (ht.2.trans hr)) _

theorem oscillatory_integral_bound (d a b : ℝ) (hd : d ≠ 0) :
    ‖∫ t : ℝ in a..b, Complex.exp ((d * I) * t)‖ ≤ 2 / |d| := by
  have hdI : (d : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hd) I_ne_zero
  rw [integral_exp_mul_complex hdI, norm_div, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have hnorm (t : ℝ) : ‖Complex.exp ((d * I) * t)‖ = 1 := by
    rw [show (d : ℂ) * I * t = (((d * t : ℝ) : ℂ) * I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simpa [hnorm, one_add_one_eq_two] using
    norm_sub_le (Complex.exp ((d * I) * b)) (Complex.exp ((d * I) * a))

theorem log_spacing {n m N : ℕ} (hn : n < N) (hm : m < N) :
    |((n : ℝ) - m)| / N ≤ |Real.log (n + 1 : ℝ) - Real.log (m + 1 : ℝ)| := by
  wlog hnm : m ≤ n generalizing m n
  · simpa only [abs_sub_comm (n : ℝ), abs_sub_comm (Real.log (n + 1 : ℝ))]
      using this hm hn (Nat.le_of_lt (Nat.lt_of_not_ge hnm))
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hm1)
  rw [Real.log_div hn1.ne' hm1.ne', inv_div] at hlog
  rw [abs_of_nonneg (sub_nonneg.mpr hmn),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm1 (by linarith)))]
  calc
    ((n : ℝ) - m) / N ≤ ((n : ℝ) - m) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn1 hnN
    _ = 1 - ((m : ℝ) + 1) / ((n : ℝ) + 1) := by field_simp; ring
    _ ≤ _ := hlog

theorem moving_energy {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c : ι → ℂ) (freq cut : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (K : ι → ι → ℝ) (B : ℝ) (hK₀ : ∀ i j, 0 ≤ K i j)
    (hKsymm : ∀ i j, K i j = K j i)
    (hdiag : ∀ i ∈ S, b - a ≤ K i i)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → freq i ≠ freq j ∧ 2 / |freq i - freq j| ≤ K i j)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ B) :
    (∫ t in a..b, ‖∑ i ∈ S, (Ici (cut i)).indicator
      (fun u : ℝ => c i * Complex.exp ((freq i * I) * u)) t‖ ^ 2) ≤
      B * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  let P (t : ℝ) := ∑ i ∈ S, (Ici (cut i)).indicator
    (fun u : ℝ => c i * Complex.exp ((freq i * I) * u)) t
  let E (i j : ι) (t : ℝ) := Complex.exp ((((freq i - freq j : ℝ) : ℂ) * I) * t)
  let A (i j : ι) := c i * conj (c j)
  let Q (i j : ι) (t : ℝ) := (Ici (max (cut i) (cut j))).indicator (fun u => A i j * E i j u) t
  have hpoint (t : ℝ) : ((‖P t‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, Q i j t := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
    simp only [P, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : cut i ≤ t <;> by_cases hj : cut j ≤ t
    · have hw : max (cut i) (cut j) ≤ t := max_le hi hj
      simp only [Q, A, E, Set.indicator_of_mem (show t ∈ Ici (cut i) from hi),
        Set.indicator_of_mem (show t ∈ Ici (cut j) from hj),
        Set.indicator_of_mem (show t ∈ Ici _ from hw), map_mul, ← Complex.exp_conj]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      simp only [Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hj ((le_max_right _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut j) from hj)]
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hi ((le_max_left _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut i) from hi)]
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hi ((le_max_left _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut i) from hi)]
  have hcont (i j : ι) : Continuous fun u : ℝ => A i j * E i j u := by
    dsimp only [E]
    fun_prop
  have hQ (i j : ι) : IntervalIntegrable (Q i j) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      ((hcont i j).intervalIntegrable a b)).indicator measurableSet_Ici
  have hp := IntervalIntegrable.sum S (fun i _ => IntervalIntegrable.sum S (fun j _ => hQ i j))
  have hp' : IntervalIntegrable (fun t => ((‖P t‖ ^ 2 : ℝ) : ℂ)) volume a b := by
    have hfun : (fun t => ((‖P t‖ ^ 2 : ℝ) : ℂ)) = ∑ i ∈ S, ∑ j ∈ S, Q i j := by
      funext t
      simpa only [Finset.sum_apply] using hpoint t
    rw [hfun]
    exact hp
  have hreal : IntervalIntegrable (fun t => ‖P t‖ ^ 2) volume a b := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖P _‖)] using hp'.norm
  have hpair (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      ‖∫ t in a..b, Q i j t‖ ≤ (‖c i‖ * ‖c j‖) * K i j := by
    let u := max a (min b (max (cut i) (cut j)))
    have hu₁ : a ≤ u := le_max_left _ _
    have hu₂ : u ≤ b := max_le hab (min_le_left ..)
    change ‖∫ t in a..b, (Set.Ici (max (cut i) (cut j))).indicator
      (fun v => A i j * E i j v) t‖ ≤ _
    rw [integral_cutoff (hcont i j) hab, intervalIntegral.integral_const_mul, norm_mul]
    have hA : ‖A i j‖ = ‖c i‖ * ‖c j‖ := by simp [A]
    rw [hA]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hij : i = j
    · subst j
      have he : ∫ t in u..b, E i i t = (b - u : ℝ) := by
        simp [E, intervalIntegral.integral_const]
      change ‖∫ t in u..b, E i i t‖ ≤ _
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu₂)]
      exact (sub_le_sub_left hu₁ _).trans (hdiag i hi)
    · exact (oscillatory_integral_bound _ _ _ (sub_ne_zero.mpr (hoff i hi j hj hij).1)).trans
        (hoff i hi j hj hij).2
  change (∫ t in a..b, ‖P t‖ ^ 2) ≤ _
  have hintegral : ((∫ t in a..b, ‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ t in a..b, Q i j t := by
    change Complex.ofRealCLM (∫ t in a..b, ‖P t‖ ^ 2) = _
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hreal]
    simp only [Complex.ofRealCLM_apply, hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => intervalIntegral.integral_finsetSum (fun j _ => hQ i j))
    · intro i _
      have he : (fun t => ∑ j ∈ S, Q i j t) = ∑ j ∈ S, Q i j := by
        funext t
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum S (fun j _ => hQ i j)
  have hnon : 0 ≤ ∫ t in a..b, ‖P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hquad (i j : ι) : ‖c i‖ * ‖c j‖ ≤ (‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
  have hsym : (∑ i ∈ S, ∑ j ∈ S, (‖c j‖ ^ 2) * K i j) =
      ∑ i ∈ S, ∑ j ∈ S, (‖c i‖ ^ 2) * K i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hKsymm j i]
  calc
    (∫ t in a..b, ‖P t‖ ^ 2) = ‖((∫ t in a..b, ‖P t‖ ^ 2 : ℝ) : ℂ)‖ := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖∫ t in a..b, Q i j t‖ := by
      rw [hintegral]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) * K i j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        (hpair i hi j hj).trans (mul_le_mul_of_nonneg_right (hquad i j) (hK₀ i j))
    _ = ∑ i ∈ S, ‖c i‖ ^ 2 * (∑ j ∈ S, K i j) := by
      simp_rw [div_eq_mul_inv, mul_right_comm _ ((2 : ℝ)⁻¹), add_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsym, ← Finset.mul_sum, ← add_mul]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)

theorem reciprocal_row {n N : ℕ} (hn : n < N) :
    (∑ j ∈ Finset.range N, |(n : ℝ) - j|⁻¹) ≤ 2 * (1 + Real.log N) := by
  let S := Finset.range N
  let L := S.filter fun j => j < n
  let R := S.filter fun j => n < j
  let A := Finset.Icc 1 N
  let g (k : ℕ) : ℝ := (k : ℝ)⁻¹
  let f (j : ℕ) : ℝ := |(n : ℝ) - j|⁻¹
  have hpart : L ∪ R = S.erase n := by
    ext j
    by_cases hj : j ∈ S
    · simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, hj, true_and, and_true]
      omega
    · simp [L, R, hj]
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun j hj hj' =>
    (Nat.not_lt_of_ge (Finset.mem_filter.mp hj').2.le) (Finset.mem_filter.mp hj).2
  have ha {F : Finset ℕ} (e : ℕ → ℕ) (he : Set.InjOn e ↑F) (heA : F.image e ⊆ A) :
      (∑ j ∈ F, g (e j)) ≤ ∑ j ∈ A, g j := by
    rw [← Finset.sum_image he]
    exact Finset.sum_le_sum_of_subset_of_nonneg heA fun _ _ _ => by dsimp [g]; positivity
  have hl : (∑ j ∈ L, f j) ≤ ∑ j ∈ A, g j := by
    have he (j : ℕ) (hj : j ∈ L) : f j = g (n - j) := by
      have hjn := (Finset.mem_filter.mp hj).2.le
      have hc : (j : ℝ) ≤ n := by exact_mod_cast hjn
      simp [f, g, Nat.cast_sub hjn, abs_of_nonneg (sub_nonneg.mpr hc)]
    rw [Finset.sum_congr rfl he]
    apply ha (fun j => n - j)
    · intro i hi j hj heq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change n - i = n - j at heq
      omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr (by omega)
  have hr : (∑ j ∈ R, f j) ≤ ∑ j ∈ A, g j := by
    have he (j : ℕ) (hj : j ∈ R) : f j = g (j - n) := by
      have hnj := (Finset.mem_filter.mp hj).2.le
      have hc : (n : ℝ) ≤ j := by exact_mod_cast hnj
      rw [show f j = |(n : ℝ) - j|⁻¹ by rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc)]
      simp [g, Nat.cast_sub hnj]
    rw [Finset.sum_congr rfl he]
    apply ha (fun j => j - n)
    · intro i hi j hj heq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change i - n = j - n at heq
      omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi' := Finset.mem_filter.mp hi
      have hiN := Finset.mem_range.mp hi'.1
      exact Finset.mem_Icc.mpr (by omega)
  have hsum : (∑ j ∈ S, f j) = (∑ j ∈ L, f j) + ∑ j ∈ R, f j := by
    rw [← Finset.sum_union hdis, hpart, ← Finset.sum_erase_add S f (Finset.mem_range.mpr hn)]
    simp [f]
  have hh : (∑ j ∈ A, g j) ≤ 1 + Real.log N := by
    simpa [A, g, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log N
  change (∑ j ∈ S, f j) ≤ _
  rw [hsum]
  linarith

theorem log_frequency_energy (N : ℕ) (c : ℕ → ℂ) (cut : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ‖∑ i ∈ Finset.range N, (Ici (cut i)).indicator
      (fun u : ℝ => c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * u)) t‖ ^ 2) ≤
      (b - a + 4 * N * (1 + Real.log N)) * ∑ i ∈ Finset.range N, ‖c i‖ ^ 2 := by
  let g (i j : ℕ) : ℝ := |(i : ℝ) - j|⁻¹
  let K (i j : ℕ) : ℝ := (if i = j then b - a else 0) + 2 * N * g i j
  refine moving_energy (Finset.range N) c (fun i => -Real.log (i + 1 : ℝ)) cut a b hab K
    (b - a + 4 * N * (1 + Real.log N)) ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h : 0 ≤ if i = j then b - a else (0 : ℝ) := by split <;> linarith
    dsimp only [K, g]
    positivity
  · intro i j
    simp [K, g, eq_comm (a := i), abs_sub_comm (i : ℝ)]
  · intro i _
    simp [K, g]
  · intro i hi j hj hij
    have hiN := Finset.mem_range.mp hi
    have hjN := Finset.mem_range.mp hj
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hiN)
    have hijr : (i : ℝ) ≠ j := by exact_mod_cast hij
    have hd : 0 < |(i : ℝ) - j| := abs_pos.mpr (sub_ne_zero.mpr hijr)
    have hlog := log_spacing hiN hjN
    have hsep : 0 < |Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)| := (div_pos hd hN).trans_le hlog
    have hne : -Real.log (i + 1 : ℝ) ≠ -Real.log (j + 1 : ℝ) := by
      intro he
      have hz : Real.log (i + 1 : ℝ) = Real.log (j + 1 : ℝ) := by linarith
      simp [hz] at hsep
    refine ⟨hne, ?_⟩
    rw [show -Real.log (i + 1 : ℝ) - -Real.log (j + 1 : ℝ) =
      -(Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)) by ring, abs_neg]
    calc
      2 / |Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)| ≤ 2 / (|(i : ℝ) - j| / N) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos hd hN) hlog
      _ = K i j := by simp [K, g, hij, div_eq_mul_inv, mul_assoc]
  · intro i hi
    have hiN := Finset.mem_range.mp hi
    have hh := reciprocal_row hiN
    have he : (∑ j ∈ Finset.range N, if i = j then b - a else (0 : ℝ)) = b - a := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun h => (h hi).elim
    dsimp only [K]
    rw [Finset.sum_add_distrib, he, ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2 : ℝ) * N by positivity)
    dsimp [g]
    linarith only [h]

end CubicCutoff

open ArithmeticFunction

namespace CubicDivisors

theorem prime_power_conv (p e : ℕ) (hp : p.Prime) :
    (sigma 0 (p ^ e)) ^ 2 ≤ (sigma 0 * sigma 0) (p ^ e) := by
  rw [sigma_zero_apply_prime_pow hp, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => sigma 0 a * sigma 0 b),
    Nat.sum_divisors_prime_pow hp]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (e + 1)) :
      e + 1 ≤ sigma 0 (p ^ j) * sigma 0 (p ^ e / p ^ j) := by
    have hje : j ≤ e := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpv : p ^ e / p ^ j = p ^ (e - j) := by
      have he : p ^ e = p ^ (e - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hje]
      rw [he, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    rw [hpv, sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
    have he := Nat.sub_add_cancel hje
    nlinarith [Nat.zero_le (j * (e - j))]
  calc
    (e + 1) ^ 2 = ∑ _ ∈ Finset.range (e + 1), (e + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]
      norm_cast
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_comm]
      exact hterm j hj

theorem divisor_square_conv (n : ℕ) :
    n.divisors.card ^ 2 ≤ (sigma 0 * sigma 0) n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← sigma_zero_apply, ← ppow_apply (by decide : 0 < 2),
    IsMultiplicative.multiplicative_factorization ((sigma 0).ppow 2) isMultiplicative_sigma.ppow hn,
    IsMultiplicative.multiplicative_factorization (sigma 0 * sigma 0)
      (isMultiplicative_sigma.mul isMultiplicative_sigma) hn]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  change ((sigma 0).ppow 2) (p ^ n.factorization p) ≤ (sigma 0 * sigma 0) (p ^ n.factorization p)
  rw [ppow_apply (by decide : 0 < 2)]
  exact prime_power_conv p _ (Nat.prime_of_mem_primeFactors hp)

theorem weighted_conv_bound (f g : ArithmeticFunction ℕ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((f * g) n : ℝ) / n) ≤
      (∑ n ∈ Finset.Icc 1 M, (f n : ℝ) / n) * (∑ n ∈ Finset.Icc 1 M, (g n : ℝ) / n) := by
  let S := Finset.Icc 1 M
  let T (n : ℕ) := n.divisorsAntidiagonal
  let b (d : ℕ × ℕ) : ℝ := ((f d.1 : ℝ) / d.1) * ((g d.2 : ℝ) / d.2)
  have ht (n : ℕ) (d : ℕ × ℕ) (hd : d ∈ T n) : d.1 * d.2 = n :=
    (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℕ) T := by
    intro n _ m _ hnm
    exact Finset.disjoint_left.mpr fun d hd he => hnm ((ht n d hd).symm.trans (ht m d he))
  have hsub : S.biUnion T ⊆ S ×ˢ S := by
    intro d hd
    obtain ⟨n, hn, hd⟩ := Finset.mem_biUnion.mp hd
    have h1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd
    have h2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
    have hnm := (Finset.mem_Icc.mp hn).2
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h1, ?_⟩,
      Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h2, ?_⟩⟩
    · exact (Nat.le_of_dvd hn₀
        ⟨d.2, (ht n d hd).symm⟩).trans hnm
    · exact (Nat.le_of_dvd hn₀
        ⟨d.1, by rw [mul_comm]; exact (ht n d hd).symm⟩).trans hnm
  calc
    (∑ n ∈ S, ((f * g) n : ℝ) / n) = ∑ n ∈ S, ∑ d ∈ T n, b d := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [b, div_mul_div_comm, ← Nat.cast_mul, ht n d hd]
    _ = ∑ d ∈ S.biUnion T, b d := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ d ∈ S ×ˢ S, b d := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
      dsimp [b]
      positivity
    _ = _ := by
      rw [Finset.sum_product]
      simp [b, ← Finset.mul_sum, ← Finset.sum_mul, S]

theorem weighted_divisor_square (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n) ≤
      (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ^ 4 := by
  let S := Finset.Icc 1 M
  let s := ∑ n ∈ S, (n : ℝ)⁻¹
  let d := ∑ n ∈ S, (sigma 0 n : ℝ) / n
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => by positivity
  have hds : d ≤ s ^ 2 := by
    dsimp only [d]
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
    have hz (n : ℕ) (hn : n ∈ S) : ((ArithmeticFunction.zeta n : ℕ) : ℝ) / n = (n : ℝ)⁻¹ := by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      simp [zeta_apply_ne hn0, one_div]
    have hb := weighted_conv_bound ArithmeticFunction.zeta ArithmeticFunction.zeta M
    have he : (∑ n ∈ S, ((ArithmeticFunction.zeta n : ℕ) : ℝ) / n) = s := Finset.sum_congr rfl hz
    change (∑ n ∈ S, ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) n : ℝ) / n) ≤ s ^ 2
    rw [← he, pow_two]
    exact hb
  change (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / n) ≤ s ^ 4
  calc
    (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / n) ≤ ∑ n ∈ S, ((sigma 0 * sigma 0) n : ℝ) / n :=
      Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
        (by exact_mod_cast divisor_square_conv n) (by positivity)
    _ ≤ d * d := weighted_conv_bound (sigma 0) (sigma 0) M
    _ ≤ s ^ 4 := by
      rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
      exact mul_le_mul hds hds hd (sq_nonneg s)

theorem short_divisor_interval (m h : ℕ) :
    (∑ n ∈ Finset.Ioc m (m + h), (n.divisors.card : ℝ)) ≤
      2 * ((h : ℝ) * (1 + Real.log ((m + h).sqrt : ℝ)) + (m + h).sqrt) := by
  let Q := m + h
  let R := Q.sqrt
  let S := Finset.Ioc m Q
  let A := Finset.Icc 1 R
  let pairAt (d : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun j => (d, j), fun _ _ e => congrArg Prod.snd e⟩
  let V (d : ℕ) := (Finset.Ioc (m / d) (Q / d)).map (pairAt d)
  let P := A.biUnion V
  let W := S.biUnion Nat.divisorsAntidiagonal
  let swap : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨Prod.swap, Prod.swap_injective⟩
  have hP (d j : ℕ) (hd : d ∈ A) (hm : m < d*j) (hn : d*j ≤ Q) : (d,j) ∈ P := by
    have hd₀ : 0 < d := (Finset.mem_Icc.mp hd).1
    apply Finset.mem_biUnion.mpr
    refine ⟨d, hd, Finset.mem_map.mpr ⟨j, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hd₀).mpr (by simpa [mul_comm] using hm)
    · exact (Nat.le_div_iff_mul_le hd₀).mpr (by simpa [mul_comm] using hn)
  have hsub : W ⊆ P ∪ P.map swap := by
    rintro ⟨d,j⟩ hp
    obtain ⟨n, hn, hp⟩ := Finset.mem_biUnion.mp hp
    have hn' := Finset.mem_Ioc.mp hn
    have hprod : d*j = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hd : 0 < d := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hj : 0 < j := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    by_cases h : d ≤ R
    · exact Finset.mem_union_left _ (hP d j (Finset.mem_Icc.mpr ⟨hd,h⟩)
        (by simpa only [hprod] using hn'.1) (by simpa only [hprod] using hn'.2))
    · have hjR : j ≤ R := by
        by_contra! hjR
        have h₁ : R + 1 ≤ d := by omega
        have h₂ : R + 1 ≤ j := by omega
        have hmul := Nat.mul_le_mul h₁ h₂
        have hx := Nat.lt_succ_sqrt Q
        exact (not_lt_of_ge ((hmul.trans_eq hprod).trans hn'.2)) hx
      apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨(j,d), hP j d (Finset.mem_Icc.mpr ⟨hj,hjR⟩) ?_ ?_, rfl⟩
      · simpa [Nat.mul_comm j d, hprod] using hn'.1
      · simpa [Nat.mul_comm j d, hprod] using hn'.2
  have hdisjW : Set.PairwiseDisjoint (↑S : Set ℕ) Nat.divisorsAntidiagonal := by
    intro n _ n' _ h
    exact Finset.disjoint_left.mpr fun j hj hj' => h
      ((Nat.mem_divisorsAntidiagonal.mp hj).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj').1)
  have hdisjP : Set.PairwiseDisjoint (↑A : Set ℕ) V := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hv
    obtain ⟨k', _, hk'⟩ := Finset.mem_map.mp hv'
    exact hij (congrArg Prod.fst (hk.trans hk'.symm))
  have hcW : W.card = ∑ n ∈ S, n.divisors.card := by
    rw [Finset.card_biUnion hdisjW]
    refine Finset.sum_congr rfl fun n _ => ?_
    simpa using Nat.sum_divisorsAntidiagonal' (n := n) (fun _ _ => (1 : ℕ))
  have hcP : P.card = ∑ d ∈ A, (Q / d - m / d) := by
    rw [Finset.card_biUnion hdisjP]
    simp [V, Nat.card_Ioc]
  have hcard : W.card ≤ 2 * P.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by simp; omega))
  have hgap (d : ℕ) (hd : d ∈ A) : ((Q / d - m / d : ℕ) : ℝ) ≤ h / (d : ℝ) + 1 := by
    have hd₀ : 0 < d := (Finset.mem_Icc.mp hd).1
    have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
    have hmq : m / d ≤ Q / d := Nat.div_le_div_right (Nat.le_add_right m h)
    have hq : ((Q / d : ℕ) : ℝ) ≤ Q / (d : ℝ) := Nat.cast_div_le
    have hmod : ((m % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt m hd₀
    have hdm : (d : ℝ) * ((m / d : ℕ) : ℝ) + ((m % d : ℕ) : ℝ) = m := by
      exact_mod_cast Nat.div_add_mod m d
    have hm₁ : (m : ℝ) / d ≤ ((m / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdR).2 (by nlinarith)
    rw [Nat.cast_sub hmq]
    have he : (Q : ℝ) / d = m / (d : ℝ) + h / (d : ℝ) := by simp [Q, Nat.cast_add, add_div]
    linarith only [hq, hm₁, he]
  have hsumP : (P.card : ℝ) ≤ (h : ℝ) * (1 + Real.log R) + R := by
    rw [hcP, Nat.cast_sum]
    have hb := Finset.sum_le_sum hgap
    have hharm : (∑ d ∈ A, (d : ℝ)⁻¹) ≤ 1 + Real.log R := by
      simpa [A, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log R
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_one, A, Nat.card_Icc, Nat.add_sub_cancel] at hb
    have hhh := mul_le_mul_of_nonneg_left hharm (show 0 ≤ (h : ℝ) by positivity)
    linarith
  have hw : (W.card : ℝ) ≤ 2 * (P.card : ℝ) := by exact_mod_cast hcard
  rw [hcW, Nat.cast_sum] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left hsumP (by norm_num))

end CubicDivisors

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace CubicSharp

-- The continuity argument uses the same finite-polynomial setup as the merged parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/RiemannZetaMoments.moment_isEquiv-109.R1.lean

theorem truncation_continuous (n : ℕ) : Continuous ((fun (N : ℕ) (t : ℝ) =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range N, ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) n) := by
  have hs : Continuous (fun t : ℝ => (1 / 2 : ℂ) + I * t) := by fun_prop
  have hΓ (t : ℝ) : Gammaℝ ((fun t : ℝ => (1 / 2 : ℂ) + I * t) t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hG : Continuous (fun t => Gammaℝ ((fun t : ℝ => (1 / 2 : ℂ) + I * t) t)) := by
    have hi := differentiable_Gammaℝ_inv.continuous.comp hs
    have hh := hi.inv₀ (fun t => inv_ne_zero (hΓ t))
    change Continuous (fun t => ((Gammaℝ ((fun t : ℝ => (1 / 2 : ℂ) + I * t) t))⁻¹)⁻¹) at hh
    simpa only [inv_inv] using hh
  dsimp only
  apply (hG.div (continuous_conj.comp hG) (fun t => by simpa using hΓ t)).mul
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact hs.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero i))

theorem integrable_composition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t => g ((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)) volume a b := by
  let n := fun t : ℝ => ⌊t / (2 * Real.pi)⌋₊
  let N := n (max a b)
  let S := Finset.range (N + 1)
  let P (j : ℕ) := {t : ℝ | n t = j}.indicator (fun t => g ((fun (N : ℕ) (t : ℝ) =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range N, ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) j t))
  have hn : Measurable n := by dsimp [n]; fun_prop
  have hi (j : ℕ) : IntervalIntegrable (P j) volume a b := by
    rw [intervalIntegrable_iff]
    exact ((intervalIntegrable_iff.mp ((hg.comp (truncation_continuous j)).intervalIntegrable a b))).indicator
      (measurableSet_eq_fun hn measurable_const)
  apply (IntervalIntegrable.sum S (fun j _ => hi j)).congr
  intro t ht
  have ht' : t ≤ max a b := ht.2
  have hle := Nat.floor_mono (div_le_div_of_nonneg_right ht' (by positivity : 0 ≤ 2 * Real.pi))
  have hm : n t ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [Finset.sum_apply, Finset.sum_eq_single (n t)]
  · simp [P, n]
  · intro j _ hj
    simp [P, Ne.symm hj]
  · exact fun h => (h hm).elim

theorem line_power (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(fun t : ℝ => (1 / 2 : ℂ) + I * t) t) = (n : ℂ) ^ (-(1 / 2 : ℂ)) *
      Complex.exp (((-Real.log (n : ℝ) : ℝ) : ℂ) * I * t) := by
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : 0 ≤ (n : ℝ) := by positivity
  rw [neg_add, Complex.cpow_add _ _ hn₀]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hn₀, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR]
  congr 1
  push_cast
  ring

theorem coefficient_sq (n : ℕ) (hn : 0 < n) :
    ‖(n.divisors.card : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ^ 2 =
      (n.divisors.card : ℝ) ^ 2 / n := by
  have hr : (0 : ℝ) ≤ n := by positivity
  rw [norm_mul, norm_natCast, Complex.norm_natCast_cpow_of_pos hn, mul_pow]
  rw [show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by norm_num]
  have hpow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hr, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow, div_eq_mul_inv]

theorem energy {X B : ℝ} (hX : 1 ≤ Real.log X) (hX₀ : 0 < X) (hXB : X ≤ B) (hB : B ≤ 2 * X) :
    (∫ t in X..B, ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ ^ 2) ≤ 144 * X * Real.log X ^ 5 := by
  let N := ⌊B / (2 * Real.pi)⌋₊
  let c (i : ℕ) := ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ))
  let cut (i : ℕ) : ℝ := 2 * Real.pi * (i + 1 : ℕ)
  let P (t : ℝ) := ∑ i ∈ Finset.range N, (Ici (cut i)).indicator
    (fun u : ℝ => c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * u)) t
  have hπ : 0 < 2 * Real.pi := by positivity
  have hW (t : ℝ) (ht : t ∈ Icc X B) : ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ = ‖P t‖ := by
    let m := ⌊t / (2 * Real.pi)⌋₊
    have hmN : m ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hπ.le)
    have ht₀ : 0 ≤ t := hX₀.le.trans ht.1
    have hcut (i : ℕ) : t ∈ Ici (cut i) ↔ i < m := by
      change 2 * Real.pi * ((i + 1 : ℕ) : ℝ) ≤ t ↔ i < m
      rw [mul_comm, ← le_div_iff₀ hπ, ← Nat.le_floor_iff (div_nonneg ht₀ hπ.le), Nat.succ_le_iff]
    have hphase : ‖Gammaℝ (1 / 2 + I * t) / conj (Gammaℝ (1 / 2 + I * t))‖ = 1 := by
      have hnz : Gammaℝ ((2 : ℂ)⁻¹ + I * t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
      simp [one_div, hnz]
    dsimp only
    rw [norm_mul, hphase, one_mul]
    congr 1
    change (∑ i ∈ Finset.range m, _) = P t
    have hsum : (∑ i ∈ Finset.range m, c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * t)) = P t := by
      let p (i : ℕ) (u : ℝ) := c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * u)
      calc
        (∑ i ∈ Finset.range m, p i t) = ∑ i ∈ Finset.range m, (Ici (cut i)).indicator (p i) t := by
          exact Finset.sum_congr rfl fun i hi =>
            (Set.indicator_of_mem ((hcut i).2 (Finset.mem_range.mp hi)) _).symm
        _ = P t := Finset.sum_subset (Finset.range_mono hmN) fun i _ hi =>
          Set.indicator_of_notMem (fun h => hi (Finset.mem_range.mpr ((hcut i).1 h))) _
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [line_power _ (Nat.succ_pos i), ← mul_assoc]
    simp [c]
  have heq : (∫ t in X..B, ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ ^ 2) = ∫ t in X..B, ‖P t‖ ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hXB
    intro t ht
    change ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ ^ 2 = ‖P t‖ ^ 2
    rw [hW t ⟨ht.1.le, ht.2.le⟩]
  have hnX : (N : ℝ) ≤ X := by
    have hfl := Nat.floor_le (div_nonneg (hX₀.le.trans hXB) hπ.le)
    have hπ1 := Real.pi_gt_three
    exact hfl.trans ((div_le_iff₀ hπ).mpr (by nlinarith))
  have hlog : Real.log N ≤ Real.log X := by
    by_cases hn : N = 0
    · simp [hn, show 0 ≤ Real.log X by linarith]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hnX
  have hsum : (∑ i ∈ Finset.range N, ‖c i‖ ^ 2) =
      ∑ i ∈ Finset.Icc 1 N, (i.divisors.card : ℝ) ^ 2 / i := by
    simp_rw [c, coefficient_sq _ (Nat.succ_pos _), Finset.range_eq_Ico]
    rw [Finset.sum_Ico_add' (fun i : ℕ => (i.divisors.card : ℝ) ^ 2 / i) 0 N (c := 1),
      zero_add, Finset.Ico_add_one_right_eq_Icc]
  have hharmonic : (∑ i ∈ Finset.Icc 1 N, (i : ℝ)⁻¹) ≤ 1 + Real.log N := by
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log N
  have hm : (∑ i ∈ Finset.range N, ‖c i‖ ^ 2) ≤ (2 * Real.log X) ^ 4 := by
    rw [hsum]
    exact (CubicDivisors.weighted_divisor_square N).trans <| pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => by positivity) (by linarith) _
  have hbnd : B - X + 4 * N * (1 + Real.log N) ≤ 9 * X * Real.log X := by
    have hh₀ : 0 ≤ 1 + Real.log N := (Finset.sum_nonneg fun _ _ => by positivity).trans hharmonic
    have ht := mul_le_mul hnX (show 1 + Real.log N ≤ 2 * Real.log X by linarith) hh₀ hX₀.le
    nlinarith [mul_le_mul_of_nonneg_left hX hX₀.le]
  rw [heq]
  refine (CubicCutoff.log_frequency_energy N c cut hXB).trans ?_
  calc
    (B - X + 4 * N * (1 + Real.log N)) * ∑ i ∈ Finset.range N, ‖c i‖ ^ 2 ≤
        (9 * X * Real.log X) * (2 * Real.log X) ^ 4 :=
      mul_le_mul hbnd hm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end CubicSharp

open Set MeasureTheory Filter Topology

namespace CubicGrowth

theorem cube_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
  have h : 0 ≤ 3 * (u + v) * (u - v) ^ 2 := by positivity
  linarith only [show 4 * (u ^ 3 + v ^ 3) - (u + v) ^ 3 = 3 * (u + v) * (u - v) ^ 2 by ring, h]

theorem inverse_cube_integral {q h : ℝ} (hq : 0 < q) (hqh : q ≤ h) :
    (∫ y in q..h, (y⁻¹ : ℝ) ^ 3) = 1 / (2 * q ^ 2) - 1 / (2 * h ^ 2) := by
  let F : ℝ → ℝ := fun y => -(1 / (2 * y ^ 2))
  have hD (t : ℝ) (ht : t ∈ Icc q h) : HasDerivAt F (t⁻¹ ^ 3) t := by
    have ht₀ : t ≠ 0 := (hq.trans_le ht.1).ne'
    have hd : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * (2 * t)) t := by
      simpa [id] using ((hasDerivAt_id t).pow 2).const_mul (2 : ℝ)
    have hh := (hd.inv (mul_ne_zero (by norm_num) (pow_ne_zero _ ht₀))).neg
    have hval : - (-(2 * (2 * t)) / (2 * t ^ 2) ^ 2) = t⁻¹ ^ 3 := by
      field_simp
    rw [hval] at hh
    simpa [F, one_div, Pi.neg_def] using hh
  have hint : IntervalIntegrable (fun y : ℝ => (y⁻¹)^3) volume q h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hqh]
    exact (continuousOn_id.inv₀ fun t ht => (hq.trans_le ht.1).ne').pow 3
  calc
    (∫ y in q..h, (y⁻¹ : ℝ) ^ 3) = F h - F q :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hqh] using hD) hint
    _ = _ := by dsimp [F]; ring

theorem side_cube {f : ℝ → ℂ} {h L M A : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hM : 0 < M) (hA : 0 < A)
    (hf : ContinuousOn f (Icc 0 h))
    (hF : ∀ y ∈ Ioo 0 h, ‖f y‖ ≤ L + min M (A / y)) :
    (∫ y in 0..h, ‖f y‖ ^ 3) ≤ 4 * h * L ^ 3 + 6 * A * M ^ 2 := by
  let q := A / M
  have hq : 0 < q := div_pos hA hM
  have hqM : q * M = A := div_mul_cancel₀ A hM.ne'
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
      IntervalIntegrable (fun y => ‖f y‖ ^ 3) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hf.mono fun _ hy => ⟨ha.trans hy.1, hy.2.trans hb⟩).norm.pow 3
  have hinit (b : ℝ) (hb₀ : 0 ≤ b) (hb : b ≤ h) (hbq : b ≤ q) :
      (∫ y in 0..b, ‖f y‖ ^ 3) ≤ 4 * b * L ^ 3 + 4 * A * M ^ 2 := by
    have hh' := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hb₀
      (hint 0 b le_rfl hb₀ hb) (intervalIntegrable_const (c := 4 * (L ^ 3 + M ^ 3)))
      (fun y hy => by
        have hfy := (hF y ⟨hy.1, hy.2.trans_le hb⟩).trans
          (add_le_add (le_refl L) (min_le_left M (A / y)))
        exact (pow_le_pow_left₀ (norm_nonneg _) hfy 3).trans (cube_add_le hL hM.le))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh'
    have hbM : b * M ≤ A := hqM ▸ mul_le_mul_of_nonneg_right hbq hM.le
    nlinarith only [hh', mul_le_mul_of_nonneg_right hbM (sq_nonneg M)]
  by_cases hcase : h ≤ q
  · linarith only [hinit h hh le_rfl hcase, show 0 ≤ 2 * A * M ^ 2 by positivity]
  · have hqh : q ≤ h := (lt_of_not_ge hcase).le
    have hs (y : ℝ) (hy : y ∈ Ioo q h) : ‖f y‖ ^ 3 ≤ 4 * L ^ 3 + 4 * A ^ 3 * y⁻¹ ^ 3 := by
      have hy₀ := hq.trans hy.1
      have hlim := (hF y ⟨hy₀, hy.2⟩).trans (add_le_add (le_refl L) (min_le_right M (A / y)))
      have := (pow_le_pow_left₀ (norm_nonneg _) hlim 3).trans (cube_add_le hL (div_nonneg hA.le hy₀.le))
      simpa [div_eq_mul_inv, mul_pow, mul_add, mul_assoc] using this
    have hc : IntervalIntegrable (fun y : ℝ => y⁻¹ ^ 3) volume q h := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hqh]
      exact (continuousOn_id.inv₀ fun y hy => (hq.trans_le hy.1).ne').pow 3
    have htail := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hqh
      (hint q h hq.le hqh le_rfl) (intervalIntegrable_const.add (hc.const_mul (4 * A ^ 3))) hs
    rw [intervalIntegral.integral_add intervalIntegrable_const (hc.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      inverse_cube_integral hq hqh] at htail
    have hqA : 4 * A ^ 3 * (1 / (2 * q ^ 2)) = 2 * A * M ^ 2 := by
      rw [← hqM]
      field_simp
      ring
    have hdrop : 0 ≤ 4 * A ^ 3 * (1 / (2 * h ^ 2)) := by positivity
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 q le_rfl hq.le hqh) (hint q h hq.le hqh le_rfl)
    have hstart := hinit q hq.le hqh le_rfl
    rw [← hsplit]
    nlinarith only [hstart, htail, hqA, hdrop]

end CubicGrowth

open Set MeasureTheory
open scoped Interval

namespace CubicKernel

theorem inverse_integrals {y R : ℝ} (hy : 0 < y) (hR : 0 ≤ R) :
    (∫ u in 0..R, (y + u)⁻¹) = Real.log ((y + R) / y) ∧
    (∫ u in 0..R, ((y + u) ^ 2)⁻¹) = y⁻¹ - (y + R)⁻¹ := by
  have hyR : 0 < y + R := by positivity
  constructor
  · simp_rw [add_comm y]
    rw [intervalIntegral.integral_comp_add_right, zero_add, integral_inv_of_pos hy (by positivity)]
  · let F : ℝ → ℝ := fun u => -(y + u)⁻¹
    have hF (u : ℝ) (hu : u ∈ [[(0 : ℝ), R]]) : HasDerivAt F (((y + u) ^ 2)⁻¹) u := by
      have hu₀ : 0 ≤ u := (by simpa only [uIcc_of_le hR] using hu : u ∈ Icc 0 R).1
      have huv : y + u ≠ 0 := (by positivity : 0 < y + u).ne'
      have hlin : HasDerivAt (fun u : ℝ => y + u) 1 u := by simpa [id] using (hasDerivAt_id u).const_add y
      simpa [F, neg_div, Pi.neg_def, one_div] using (hlin.inv huv).neg
    have hi : IntervalIntegrable (fun u : ℝ => ((y + u) ^ 2)⁻¹) volume 0 R := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hR]
      apply ((by fun_prop : Continuous fun u : ℝ => (y + u) ^ 2).continuousOn).inv₀
      intro u hu
      exact pow_ne_zero _ (by positivity [hu.1] : 0 < y + u).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
    dsimp [F]
    ring

theorem one_sided_bound {f : ℝ → ℝ} (hf : Continuous f) {y R A B : ℝ}
    (hy : 0 < y) (hR : 0 ≤ R) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmean : ∀ v ∈ Icc 0 R, (∫ u in 0..v, f u) ≤ A + B * v) :
    (∫ u in 0..R, f u / (y + u)) ≤ A / y + B * (1 + Real.log ((y + R) / y)) := by
  let Z (u : ℝ) := ∫ v in 0..u, f v
  let W (u : ℝ) := (y + u)⁻¹
  let W' (u : ℝ) := -((y + u) ^ 2)⁻¹
  have hZd (u : ℝ) : HasDerivAt Z (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hW (u : ℝ) (hu : 0 ≤ u) : HasDerivAt W (W' u) u := by
    have hd : HasDerivAt (fun v : ℝ => y + v) 1 u := by
      simpa [id] using (hasDerivAt_id u).const_add y
    have hv := hd.inv (by positivity : 0 < y + u).ne'
    change HasDerivAt W (-1 / (y + u) ^ 2) u at hv
    simpa [W', neg_div, one_div] using hv
  have hcZ : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hZd u).continuousAt
  have hcW : ContinuousOn W [[(0 : ℝ), R]] := by
    rw [uIcc_of_le hR]
    exact (by fun_prop : Continuous fun u : ℝ => y + u).continuousOn.inv₀
      fun u hu => (by positivity [hu.1] : 0 < y + u).ne'
  have hcv : ContinuousOn (fun u : ℝ => ((y + u) ^ 2)⁻¹) [[(0 : ℝ), R]] := by
    rw [uIcc_of_le hR]
    exact (by fun_prop : Continuous fun u : ℝ => (y + u) ^ 2).continuousOn.inv₀
      fun u hu => pow_ne_zero _ (by positivity [hu.1] : 0 < y + u).ne'
  have hiW' : IntervalIntegrable W' volume 0 R := hcv.neg.intervalIntegrable
  have hp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hcZ.continuousOn hcW
    (fun u _ => hZd u) (fun u hu => hW u (by simpa [min_eq_left hR] using hu.1.le))
    (hf.intervalIntegrable _ _) hiW'
  have hInt₁ : IntervalIntegrable (fun u => f u * W u) volume 0 R :=
    (hf.continuousOn.mul hcW).intervalIntegrable
  have hInt₂ : IntervalIntegrable (fun u => Z u * W' u) volume 0 R :=
    (hcZ.continuousOn.mul hcv.neg).intervalIntegrable
  rw [intervalIntegral.integral_add hInt₁ hInt₂] at hp
  have hform : (∫ u in 0..R, f u / (y + u)) = Z R * W R + ∫ u in 0..R, Z u * ((y + u) ^ 2)⁻¹ := by
    have h0 : Z 0 = 0 := intervalIntegral.integral_same
    have he (u : ℝ) : Z u * W' u = -(Z u * ((y + u) ^ 2)⁻¹) := by simp [W']
    simp_rw [he, intervalIntegral.integral_neg, h0, zero_mul, sub_zero] at hp
    simp_rw [div_eq_mul_inv]
    exact (sub_eq_iff_eq_add.mp hp)
  have hEnd : Z R * W R ≤ A * (y + R)⁻¹ + B := by
    have hZ := hmean R ⟨hR, le_rfl⟩
    have hpos : 0 < y + R := by positivity
    calc
      Z R * W R ≤ (A + B * R) * (y + R)⁻¹ := mul_le_mul_of_nonneg_right hZ (inv_nonneg.mpr hpos.le)
      _ ≤ _ := by
        rw [add_mul, mul_assoc]
        have hR₁ : R * (y + R)⁻¹ ≤ 1 := (div_le_one hpos).mpr (by linarith)
        simpa using add_le_add (le_refl (A * (y + R)⁻¹)) (mul_le_mul_of_nonneg_left hR₁ hB)
  have hMono := intervalIntegral.integral_mono_on (μ := volume) hR
    (hcZ.continuousOn.mul hcv).intervalIntegrable
    ((hcv.const_mul A).add (hcW.const_mul B)).intervalIntegrable
    (fun u (hu : u ∈ Icc 0 R) => by
      have hyu : 0 < y + u := by positivity [hu.1]
      have h1 := mul_le_mul_of_nonneg_right (hmean u hu) (inv_nonneg.mpr (sq_nonneg (y + u)))
      calc
        Z u * ((y + u) ^ 2)⁻¹ ≤ (A + B * u) * ((y + u) ^ 2)⁻¹ := h1
        _ = A * ((y + u) ^ 2)⁻¹ + B * (u * ((y + u) ^ 2)⁻¹) := by ring
        _ ≤ A * ((y + u) ^ 2)⁻¹ + B * W u := by
          gcongr
          dsimp [W]
          calc
            u * ((y + u) ^ 2)⁻¹ ≤ (y + u) * ((y + u) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sq_nonneg _))
            _ = (y + u)⁻¹ := by field_simp)
  change (∫ u in 0..R, Z u * ((y + u) ^ 2)⁻¹) ≤
    ∫ u in 0..R, A * ((y + u) ^ 2)⁻¹ + B * W u at hMono
  rw [intervalIntegral.integral_add (hcv.const_mul A).intervalIntegrable (hcW.const_mul B).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hMono
  change (∫ u in 0..R, Z u * ((y + u) ^ 2)⁻¹) ≤ A * _ + B * (∫ u in 0..R, (y + u)⁻¹) at hMono
  rw [(inverse_integrals hy hR).1, (inverse_integrals hy hR).2] at hMono
  rw [hform, div_eq_mul_inv]
  linarith only [hEnd, hMono]

theorem symmetric_mass_bound {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ u, 0 ≤ f u)
    {y R A B : ℝ} (hy : 0 < y) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmean : ∀ v ∈ Icc 0 R, (∫ u in -v..v, f u) ≤ A + B * v) :
    (∫ u in -R..R, f u / (y + |u|)) ≤ 2 * (A / y + B * (1 + Real.log ((y + R) / y))) := by
  let k : ℝ → ℝ := fun u => f u / (y + |u|)
  have hc : Continuous k := hf.div (by fun_prop) (fun u => by positivity)
  have hright (v : ℝ) (hv : v ∈ Icc 0 R) : (∫ u in 0..v, f u) ≤ A + B * v := by
    have hmono := intervalIntegral.integral_mono_interval (μ := volume) (neg_nonpos.mpr hv.1) hv.1 le_rfl
      (Filter.Eventually.of_forall hn) (hf.intervalIntegrable (-v) v)
    exact hmono.trans (hmean v hv)
  have hleft (v : ℝ) (hv : v ∈ Icc 0 R) : (∫ u in 0..v, f (-u)) ≤ A + B * v := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    exact (intervalIntegral.integral_mono_interval (μ := volume) le_rfl (neg_nonpos.mpr hv.1) hv.1
      (Filter.Eventually.of_forall hn) (hf.intervalIntegrable (-v) v)).trans (hmean v hv)
  have hkr : (∫ u in 0..R, k u) = ∫ u in 0..R, f u / (y + u) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro u hu
    simp [k, abs_of_nonneg hu.1.le]
  have hkl : (∫ u in -R..0, k u) = ∫ u in 0..R, f (-u) / (y + u) := by
    have hneg : (∫ u in 0..R, k (-u)) = ∫ u in -R..0, k u := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    rw [← hneg]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro u hu
    simp [k, abs_of_nonneg hu.1.le]
  change (∫ u in -R..R, k u) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) 0)
    (hc.intervalIntegrable 0 R), hkl, hkr]
  have hl := one_sided_bound (f := fun u => f (-u)) (hf.comp continuous_neg) hy hR hA hB hleft
  linarith only [one_sided_bound hf hy hR hA hB hright, hl]

end CubicKernel

open Complex MeasureTheory Set
open scoped Interval

namespace CubicLocal

theorem approximate_cube {X B P : ℝ} (hX : 0 < X) (hL : 1 ≤ Real.log X)
    (hXB : X ≤ B) (hB : B ≤ 2 * X) (hP : 0 ≤ P) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Icc X B))
    (hclose : ∀ t ∈ Icc X B, ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t - F t‖ ≤ P * Real.log X) :
    ‖(∫ t in X..B, (fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t ^ 3) - (∫ t in X..B, F t ^ 3)‖ ≤
      (P * (648 + 3 * P ^ 2)) * X * Real.log X ^ 6 := by
  let L := Real.log X
  let W := (fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s))
  let d := P * L
  have hF' : ContinuousOn F [[X, B]] := by simpa [uIcc_of_le hXB] using hF
  have hiF : IntervalIntegrable (fun t => (F t)^3) volume X B := hF'.pow 3 |>.intervalIntegrable
  have hiW : IntervalIntegrable (fun t => (W t)^3) volume X B :=
    CubicSharp.integrable_composition (by fun_prop : Continuous fun z : ℂ => z^3) X B
  have hiF₂ : IntervalIntegrable (fun t => ‖F t‖^2) volume X B :=
    hF'.norm.pow 2 |>.intervalIntegrable
  have hiW₂ : IntervalIntegrable (fun t => ‖W t‖^2) volume X B :=
    CubicSharp.integrable_composition (by fun_prop : Continuous fun z : ℂ => ‖z‖^2) X B
  have he := CubicSharp.energy hL hX hXB hB
  have hd : 0 ≤ d := by dsimp [d,L]; positivity
  have heF : (∫ t in X..B, ‖F t‖^2) ≤ (288 + 2 * P^2) * X * L^5 := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hXB hiF₂
      ((hiW₂.const_mul 2).add (intervalIntegrable_const (c := 2 * d^2))) (fun t ht => by
        have hb₀ : ‖F t‖ ≤ ‖W t‖ + d := calc
          ‖F t‖ = ‖W t - (W t - F t)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖W t‖ + ‖W t - F t‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add le_rfl (hclose t ht)
        have hb := pow_le_pow_left₀ (norm_nonneg _) hb₀ 2
        nlinarith only [hb, sq_nonneg (‖W t‖ - d)])
    rw [intervalIntegral.integral_add (hiW₂.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hBW : B - X ≤ X := by linarith
    have hpow : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    have hb := mul_le_mul hBW hpow (sq_nonneg L) hX.le
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (2 : ℝ) * P ^ 2 by positivity)
    change (∫ t in X..B, ‖W t‖^2) ≤ 144 * X * L^5 at he
    dsimp [d] at hmono
    nlinarith only [hmono, he, hb']
  have hs := CubicContour.cubic_integral_smoothing hXB hiW hiF hiW₂ hiF₂ hclose
  change ‖(∫ t in X..B, W t ^ 3) - (∫ t in X..B, F t ^ 3)‖ ≤ _
  refine hs.trans ?_
  have hh := mul_le_mul_of_nonneg_left (add_le_add he heF) (show 0 ≤ (3/2 : ℝ) * d by positivity)
  change (3 / 2 : ℝ) * d * ((∫ t in X..B, ‖W t‖^2) + (∫ t in X..B, ‖F t‖^2)) ≤ _
  dsimp only [d] at hh
  dsimp [d, L] at hh ⊢
  nlinarith only [hh]

theorem contour_cube {X B D U : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (hXB : X ≤ B) (hB : B ≤ 2 * X) (hD : 0 ≤ D) (hU : 0 < U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Icc X B ×ℂ Icc 0 (Real.sqrt X)))
    (hedge : ∀ t ∈ Icc X B, ∀ y ∈ Ioc 0 (Real.sqrt X),
      ‖F (t + y * I)‖ ≤ D * Real.log X ^ 2 +
        min (U * X ^ (1 / 3 : ℝ) * Real.log X^3) (U * X ^ (1 / 3 : ℝ) * Real.log X^2 / y)) :
    ‖∫ t : ℝ in X..B, F t ^ 3‖ ≤
      ((D + U)^3 + 8 * D^3 + 12 * U^3) * X * Real.log X ^ 8 := by
  let H := Real.sqrt X
  let L := Real.log X
  let M := U * X ^ (1 / 3 : ℝ) * L^3
  let A := U * X ^ (1 / 3 : ℝ) * L^2
  have hX₀ : 0 < X := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hH_X : H ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hpowH : A / H ≤ U * L^2 := by
    have hp : X ^ (1 / 3 : ℝ) ≤ H := by
      dsimp [H]
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    apply (div_le_iff₀ hH).2
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ U * L^2 by positivity)]
  have hpowA : A * M ^ 2 = U ^ 3 * X * L^8 := by
    have hp : (X^(1/3:ℝ))^3 = X := by
      rw [← Real.rpow_mul_natCast hX₀.le]
      norm_num
    dsimp [A,M]
    calc
      _ = U^3 * ((X^(1/3:ℝ))^3) * L^8 := by ring
      _ = _ := by rw [hp]
  have hLpow : L^6 ≤ L^8 := pow_le_pow_right₀ hL (by norm_num)
  have htop (t : ℝ) (ht : t ∈ Icc X B) :
      ‖F (t + H * I) ^ 3‖ ≤ (D + U)^3 * L^6 := by
    have h := (hedge t ht H ⟨hH, le_rfl⟩).trans (add_le_add le_rfl (min_le_right _ _))
    have hh : ‖F (t + H * I)‖ ≤ (D + U) * L^2 := by
      change ‖F (t + H * I)‖ ≤ D * L ^ 2 + A / H at h
      nlinarith only [h, hpowH]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 3).trans_eq (by ring)
  have hside (t : ℝ) (ht : t ∈ Icc X B) :
      (∫ y : ℝ in 0..H, ‖F (t + y * I) ^ 3‖) ≤ (4 * D^3 + 6 * U^3) * X * L^8 := by
    have hcont : ContinuousOn (fun y : ℝ => F (t + y * I)) (Icc 0 H) := by
      apply hF.continuousOn.comp (by fun_prop)
      intro y hy
      simpa [Complex.mem_reProdIm, Complex.mul_re, Complex.mul_im] using And.intro ht hy
    have hb := CubicGrowth.side_cube hH.le (show 0 ≤ D * L^2 by positivity) hM hA hcont
      (fun y hy => hedge t ht y ⟨hy.1, hy.2.le⟩)
    simp_rw [norm_pow]
    refine hb.trans ?_
    have hs₁ := mul_le_mul_of_nonneg_right hH_X (show 0 ≤ (D * L ^ 2) ^ 3 by positivity)
    have hs₂ := mul_le_mul_of_nonneg_left hLpow (show 0 ≤ D^3 * X by positivity)
    nlinarith only [hs₁, hs₂, hpowA]
  have hc := CubicContour.rectangle_bound hXB hH.le (hF.pow 3) htop
    (hside X ⟨le_rfl, hXB⟩) (hside B ⟨hXB, le_rfl⟩)
  refine hc.trans ?_
  have hh := mul_le_mul_of_nonneg_right (show B - X ≤ X by linarith)
    (show 0 ≤ (D + U) ^ 3 * L ^ 6 by positivity)
  have hh' := mul_le_mul_of_nonneg_left hLpow (show 0 ≤ (D + U)^3 * X by positivity)
  nlinarith only [hh, hh']

end CubicLocal

open Complex MeasureTheory Set

namespace CubicEdges

theorem zeta_square_continuous (σ t : ℝ) (hσ : σ < 1) :
    Continuous (fun u : ℝ => ‖riemannZeta ((σ : ℂ) + I * (t + u : ℝ))‖ ^ 2) := by
  have hcont : Continuous fun u : ℝ => (σ : ℂ) + I * (t + u : ℝ) := by fun_prop
  have hc : Continuous fun u : ℝ => riemannZeta ((σ : ℂ) + I * (t + u : ℝ)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hne : (σ : ℂ) + I * (t + u : ℝ) ≠ 1 := by
      intro h
      have he := congrArg Complex.re h
      simp at he
      linarith
    exact ((differentiableAt_riemannZeta hne).continuousAt).comp (f := fun u : ℝ => (σ : ℂ) + I * (t + u : ℝ))
      hcont.continuousAt
  exact hc.norm.pow 2

theorem log_kernel {X r : ℝ} (hX : 2 ≤ X) (hL : 0 < Real.log X)
    (hr : (Real.log X)⁻¹ ≤ r) : Real.log ((r + X / 2) / r) ≤ 2 * Real.log X := by
  have hr₀ : 0 < r := (inv_pos.mpr hL).trans_le hr
  have hlogX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos (by linarith : 0 < X)).trans (by linarith)
  have hrL : 1 ≤ r * Real.log X := by
    rw [← inv_mul_cancel₀ hL.ne']
    exact mul_le_mul_of_nonneg_right hr hL.le
  have hb : X / 2 / r ≤ (X / 2) * Real.log X := by
    apply (div_le_iff₀ hr₀).mpr
    have hh := mul_le_mul_of_nonneg_left hrL (show 0 ≤ X / 2 by linarith)
    nlinarith only [hh]
  have hs : (r + X / 2) / r ≤ X ^ 2 := by
    rw [add_div, div_self hr₀.ne']
    nlinarith only [hb, mul_le_mul_of_nonneg_left hlogX (show 0 ≤ X / 2 by linarith), sq_nonneg (X - 2), hX]
  have hs₀ : 0 < (r + X / 2) / r := by positivity
  have h := Real.log_le_log hs₀ hs
  simpa [Real.log_pow] using h

end CubicEdges

open MeasureTheory Set Filter Topology

namespace CubicAsymptotic

theorem dyadic_cutoff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hloc : ∀ a b, A ≤ a → a ≤ b → b ≤ 2 * a →
      ‖∫ t in a..b, f t‖ ≤ C * a * Real.log a ^ 8) :
    ∀ T ≥ A, ‖∫ t in A..T, f t‖ ≤ C * (2 * T - A) * Real.log T ^ 8 := by
  let D (n : ℕ) : ℝ := A * 2 ^ n
  have hD₀ : D 0 = A := by simp [D]
  have hDpos (n : ℕ) : 0 < D n := by dsimp [D]; positivity
  have hDs (n : ℕ) : D (n + 1) = 2 * D n := by simp [D, pow_succ]; ring
  have hDstep (n : ℕ) : D n ≤ D (n + 1) := by linarith [hDs n, hDpos n]
  have hDA (n : ℕ) : A ≤ D n := by
    induction n with
    | zero => rw [hD₀]
    | succ n ih => exact ih.trans (hDstep n)
  have hlogMono {s t : ℝ} (hAs : A ≤ s) (hst : s ≤ t) : Real.log s ^ 8 ≤ Real.log t ^ 8 :=
    pow_le_pow_left₀ (Real.log_nonneg (hA.trans hAs)) (Real.log_le_log (by linarith) hst) 8
  have hdyadic (n : ℕ) : ‖∫ t in A..D n, f t‖ ≤ C * (D n - A) * Real.log (D n) ^ 8 := by
    induction n with
    | zero => simp [hD₀]
    | succ n ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi A (D n)) (hi (D n) (D (n + 1)))]
      have hc₁ : 0 ≤ C * (D n - A) := mul_nonneg hC (sub_nonneg.mpr (hDA n))
      have hc₂ : 0 ≤ C * D n := mul_nonneg hC (hDpos n).le
      have hlog := hlogMono (hDA n) (hDstep n)
      calc
        ‖(∫ t in A..D n, f t) + ∫ t in D n..D (n + 1), f t‖ ≤
            ‖∫ t in A..D n, f t‖ + ‖∫ t in D n..D (n + 1), f t‖ := norm_add_le _ _
        _ ≤ C * (D n - A) * Real.log (D (n + 1)) ^ 8 +
            C * D n * Real.log (D (n + 1)) ^ 8 :=
          add_le_add (ih.trans (mul_le_mul_of_nonneg_left hlog hc₁))
            ((hloc (D n) (D (n + 1)) (hDA n) (hDstep n) (hDs n).le).trans
              (mul_le_mul_of_nonneg_left hlog hc₂))
        _ = _ := by rw [hDs]; ring
  have hpartial (n : ℕ) (T : ℝ) (hAT : A ≤ T) (hTD : T ≤ D n) :
      ‖∫ t in A..T, f t‖ ≤ C * (2 * T - A) * Real.log T ^ 8 := by
    induction n with
    | zero =>
      rw [hD₀] at hTD
      have hTA := le_antisymm hTD hAT
      rw [hTA, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (mul_nonneg hC (by linarith)) (by positivity)
    | succ n ih =>
      by_cases hcase : T ≤ D n
      · exact ih hcase
      have hDnT := (lt_of_not_ge hcase).le
      have hlog := hlogMono (hDA n) hDnT
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi A (D n)) (hi (D n) T)]
      calc
        ‖(∫ t in A..D n, f t) + ∫ t in D n..T, f t‖ ≤
            ‖∫ t in A..D n, f t‖ + ‖∫ t in D n..T, f t‖ := norm_add_le _ _
        _ ≤ C * (D n - A) * Real.log T ^ 8 + C * D n * Real.log T ^ 8 :=
          add_le_add ((hdyadic n).trans (mul_le_mul_of_nonneg_left hlog (by positivity [hDA n])))
            ((hloc _ _ (hDA n) hDnT (hTD.trans_eq (hDs n))).trans
              (mul_le_mul_of_nonneg_left hlog (by positivity [hDpos n])))
        _ = C * (2 * D n - A) * Real.log T ^ 8 := by ring
        _ ≤ _ := by gcongr
  intro T hT
  have hDlim : Tendsto D atTop atTop := by
    exact (tendsto_const_mul_atTop_of_pos (show 0 < A by linarith)).mpr
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (hDlim.eventually_ge_atTop T).exists
  exact hpartial n T hT hn

theorem normalized_integral_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hloc : ∀ a b, A ≤ a → a ≤ b → b ≤ 2 * a →
      ‖∫ t in a..b, f t‖ ≤ C * a * Real.log a ^ 8) :
    Tendsto (fun T : ℝ => (T * Real.log T ^ 9)⁻¹ • (∫ t in 0..T, f t)) atTop (𝓝 0) := by
  let K : ℝ := ‖∫ t in 0..A, f t‖
  have hK : 0 ≤ K := norm_nonneg _
  have hev : ∀ᶠ T : ℝ in atTop,
      ‖(T * Real.log T ^ 9)⁻¹ • (∫ t in 0..T, f t)‖ ≤ (K + 2 * C) * (Real.log T)⁻¹ := by
    filter_upwards [eventually_ge_atTop (max A 1), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T hT hL
    have hTA : A ≤ T := (le_max_left ..).trans hT
    have hT1 : 1 ≤ T := (le_max_right ..).trans hT
    have hden : 0 < T * Real.log T ^ 9 := by positivity
    have hscale : 1 ≤ T * Real.log T ^ 8 := one_le_mul_of_one_le_of_one_le hT1 (one_le_pow₀ hL)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 A) (hi A T)
    have hnum : ‖∫ t in 0..T, f t‖ ≤ (K + 2 * C) * T * Real.log T ^ 8 := by
      rw [← hadd]
      have hb := (norm_add_le (∫ t in 0..A, f t) (∫ t in A..T, f t)).trans
        (add_le_add le_rfl (dyadic_cutoff_bound hA hC hi hloc T hTA))
      have hK' := mul_le_mul_of_nonneg_left hscale hK
      have hC' : C * (2 * T - A) * Real.log T ^ 8 ≤ C * (2 * T) * Real.log T ^ 8 := by
        gcongr
        linarith
      change ‖(∫ t in 0..A, f t) + (∫ t in A..T, f t)‖ ≤ _
      linarith only [hb, hK', hC']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
    calc
      (T * Real.log T ^ 9)⁻¹ * ‖∫ t in 0..T, f t‖ ≤
          (T * Real.log T ^ 9)⁻¹ * ((K + 2 * C) * T * Real.log T ^ 8) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hden.le)
      _ = _ := by field_simp
  apply squeeze_zero_norm' hev
  simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (K + 2 * C)

end CubicAsymptotic

section
open Complex MeasureTheory Set
section
open Complex MeasureTheory Set Filter Topology

namespace CubicGamma

theorem unit_quadrature {g d w : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (hd : Continuous d) (hw : Continuous w) (h : ∀ x, |d x| ≤ w x) (x : ℝ) :
    g x ≤ (∫ v in x..x + 1, g v) + ∫ v in x..x + 1, w v := by
  have hxy : x ≤ x + 1 := by linarith
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hn (t : ℝ) : 0 ≤ w t := (abs_nonneg _).trans (h t)
  have hpoint (t : ℝ) (ht : t ∈ Icc x (x + 1)) :
      g x ≤ g t + ∫ v in x..x + 1, w v := by
    have hft : (∫ v in x..t, d v) = g t - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) (hd.intervalIntegrable _ _)
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.1 ((hd.neg).intervalIntegrable _ _)
      (hw.intervalIntegrable _ _) (fun v _ => (neg_le_abs _).trans (h v))
    change (∫ v in x..t, -d v) ≤ ∫ v in x..t, w v at hm
    rw [intervalIntegral.integral_neg, hft] at hm
    have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall hn) (hw.intervalIntegrable (μ := volume) x (x + 1))
    linarith
  have hcmp := intervalIntegral.integral_mono_on (μ := volume) hxy intervalIntegrable_const
    (hgcont.intervalIntegrable _ _ |>.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hgcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    show x + 1 - x = 1 by ring, one_smul, one_smul] at hcmp
  exact hcmp

theorem sum_quadrature {g d w : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (hd : Continuous d) (hw : Continuous w) (h : ∀ x, |d x| ≤ w x) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, g (x + k)) ≤
      (∫ v in x..x + n, g v) + ∫ v in x..x + n, w v := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x (x + n))
        (hc.intervalIntegrable (x + n) (x + n + 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable x (x + n))
        (hw.intervalIntegrable (x + n) (x + n + 1))]
    linarith only [ih, unit_quadrature hg hd hw h (x + n)]

theorem rational_log_quadrature {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (x + k) / ((x + k) ^ 2 + b ^ 2)) ≤
      (Real.log ((x + n)^2 + b^2) - Real.log (x^2 + b^2)) / 2 + Real.pi / b := by
  let g : ℝ → ℝ := fun t => t / (t ^ 2 + b ^ 2)
  let d : ℝ → ℝ := fun t => (b ^ 2 - t ^ 2) / (t ^ 2 + b ^ 2) ^ 2
  let w : ℝ → ℝ := fun t => (t ^ 2 + b ^ 2)⁻¹
  have hp (t : ℝ) : 0 < t ^ 2 + b ^ 2 := by positivity
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    have ht := (hasDerivAt_id t).div
      (((hasDerivAt_id t).pow 2).add_const (b ^ 2)) (hp t).ne'
    have hv : HasDerivAt (fun v : ℝ => v / (v ^ 2 + b ^ 2))
        (((t ^ 2 + b ^ 2) - t * (2 * t)) / (t ^ 2 + b ^ 2) ^ 2) t := by
      simpa [Pi.div_def, id] using ht
    have he : t ^ 2 + b ^ 2 - t * (2 * t) = b ^ 2 - t ^ 2 := by ring
    rwa [he] at hv
  have hd : Continuous d := by
    dsimp only [d]
    exact (by fun_prop : Continuous fun t : ℝ => b ^ 2 - t ^ 2).div
      (by fun_prop) (fun t => pow_ne_zero _ (hp t).ne')
  have hw : Continuous w := (by fun_prop : Continuous fun t : ℝ => t ^ 2 + b ^ 2).inv₀
    fun t => (hp t).ne'
  have hdom (t : ℝ) : |d t| ≤ w t := by
    dsimp only [d, w]
    rw [abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + b ^ 2) ^ 2)]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      |b ^ 2 - t ^ 2| ≤ t ^ 2 + b ^ 2 := by
        have h := abs_sub (b ^ 2) (t ^ 2)
        rw [abs_of_nonneg (sq_nonneg b), abs_of_nonneg (sq_nonneg t), add_comm] at h
        exact h
      _ = (t ^ 2 + b ^ 2)⁻¹ * (t ^ 2 + b ^ 2) ^ 2 := by
        field_simp
  have hgInt : (∫ v in x..x + n, g v) =
      (Real.log ((x + n) ^ 2 + b ^ 2) - Real.log (x ^ 2 + b ^ 2)) / 2 := by
    let F : ℝ → ℝ := fun v => Real.log (v ^ 2 + b ^ 2) / 2
    have hF (v : ℝ) : HasDerivAt F (g v) v := by
      have hv := (((hasDerivAt_id v).pow 2).add_const (b ^ 2)).log (hp v).ne'
      have he : (2 * v / (v ^ 2 + b ^ 2)) / 2 = g v := by
        dsimp [g]
        ring
      rw [← he]
      simpa [F, id] using hv.div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v)
      ((continuous_iff_continuousAt.mpr fun v => (hg v).continuousAt).intervalIntegrable _ _)]
    dsimp [F]
    ring
  have hwInt : (∫ v in x..x + n, w v) =
      (Real.arctan ((x + n) / b) - Real.arctan (x / b)) / b := by
    let F : ℝ → ℝ := fun v => Real.arctan (v / b) / b
    have hF (v : ℝ) : HasDerivAt F (w v) v := by
      have hv := (Real.hasDerivAt_arctan (v / b)).comp v ((hasDerivAt_id v).div_const b)
      have ht : 0 < 1 + (v / b) ^ 2 := by positivity
      have he : ((1 + (v / b) ^ 2)⁻¹ * (1 / b)) / b = w v := by
        dsimp [w]
        field_simp
        ring
      rw [← he]
      simpa [F, id, Function.comp_def, one_div] using hv.div_const b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v) (hw.intervalIntegrable _ _)]
    dsimp [F]
    ring
  have hbnd : (∫ v in x..x + n, w v) ≤ Real.pi / b := by
    rw [hwInt]
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [Real.arctan_lt_pi_div_two ((x + n) / b), Real.neg_pi_div_two_lt_arctan (x / b)]
  exact (sum_quadrature hg hd hw hdom x n).trans (by rw [hgInt]; gcongr)

theorem euler_log_norm {z : ℂ} {n : ℕ} (hz : z.im ≠ 0) (hn : 0 < n) :
    Real.log ‖GammaSeq z n‖ =
      z.re * Real.log n + Real.log n.factorial -
        ∑ k ∈ Finset.range (n + 1), Real.log ‖z + k‖ := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk (k : ℕ) : ‖z + k‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have hi := congrArg Complex.im he
    simpa using hz (by simpa using hi)
  have hp : (∏ k ∈ Finset.range (n + 1), ‖z + k‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => hk k
  have hnP : ((n : ℝ) ^ z.re) ≠ 0 := (Real.rpow_pos_of_pos hn₀ _).ne'
  rw [GammaSeq, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn, norm_natCast, Complex.norm_prod,
    Real.log_div (mul_ne_zero hnP hfac) hp, Real.log_mul hnP hfac,
    Real.log_rpow hn₀, Real.log_prod (fun k _ => hk k)]

theorem log_norm_vertical (v b : ℝ) : Real.log ‖(⟨v, b⟩ : ℂ)‖ = Real.log (v ^ 2 + b ^ 2) / 2 := by
  have h := Real.log_pow ‖(⟨v, b⟩ : ℂ)‖ 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  change Real.log (v * v + b * b) = (2 : ℝ) * Real.log ‖(⟨v, b⟩ : ℂ)‖ at h
  simpa [pow_two] using (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by linarith only [h] :
    Real.log ‖(⟨v, b⟩ : ℂ)‖ * 2 = Real.log (v * v + b * b))

theorem lognorm_secant {a c b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.log ‖(⟨c, b⟩ : ℂ) + k‖ - Real.log ‖(⟨a, b⟩ : ℂ) + k‖ =
      ∫ v in a..c, (v + k) / ((v + k) ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun v => Real.log ((v + k) ^ 2 + b ^ 2) / 2
  have hF (v : ℝ) : HasDerivAt F ((v + k) / ((v + k)^2 + b^2)) v := by
    have hl : HasDerivAt (fun t : ℝ => t + k) 1 v := by
      simpa [id] using (hasDerivAt_id v).add_const (k : ℝ)
    have hp : (v + k : ℝ) ^ 2 + b ^ 2 ≠ 0 := (by positivity : 0 < (v + k : ℝ) ^ 2 + b ^ 2).ne'
    have hl' := (((hl.pow 2).add_const (b ^ 2)).log hp).div_const 2
    have he : (2 * (v + k) / ((v + k)^2 + b^2)) / 2 = (v + k) / ((v + k)^2 + b^2) := by ring
    rw [← he]
    simpa [F] using hl'
  have hf : Continuous (fun v : ℝ => (v + k) / ((v + k)^2 + b^2)) :=
    (by fun_prop : Continuous fun v : ℝ => v + k).div (by fun_prop) (fun v => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v) (hf.intervalIntegrable _ _)]
  have hm (v : ℝ) : (⟨v, b⟩ : ℂ) + k = ⟨v + k, b⟩ := by
    apply Complex.ext <;> simp
  simp_rw [hm, log_norm_vertical, F]

theorem log_gamma_ratio_bound {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    Real.log ‖Gamma (⟨a - u, b⟩ : ℂ)‖ - Real.log ‖Gamma (⟨a + u, b⟩ : ℂ)‖ ≤
      -2 * u * Real.log b + 2 * u * (Real.pi / b) := by
  let L : ℂ := ⟨a - u, b⟩
  let R : ℂ := ⟨a + u, b⟩
  let K : ℝ := 1 + |a| + u + b
  let G (n : ℕ) := Real.log ‖GammaSeq L n‖ - Real.log ‖GammaSeq R n‖
  let U (n : ℕ) := -2 * u * Real.log b + 2 * u * (Real.pi / b) + 2 * u * Real.log (((n : ℝ) + K) / n)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs₀ (z : ℂ) (hz : z.im = b) : Gamma z ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    have h := congrArg Complex.im he
    rw [hz] at h
    simp at h
    linarith
  have hseq (z : ℂ) (hz : z.im = b) :
      Tendsto (fun n => Real.log ‖GammaSeq z n‖) atTop (𝓝 (Real.log ‖Gamma z‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr (hs₀ z hz))).tendsto.comp (GammaSeq_tendsto_Gamma z).norm
  have hG : Tendsto G atTop (𝓝 (Real.log ‖Gamma L‖ - Real.log ‖Gamma R‖)) :=
    (hseq L rfl).sub (hseq R rfl)
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + K) / n) atTop (𝓝 1) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hn := tendsto_inv_atTop_zero.comp hcast
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hn.const_mul K)
    apply (show Tendsto (fun n : ℕ => 1 + K * (n : ℝ)⁻¹) atTop (𝓝 1) by simpa using ht).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    field_simp
  have hU : Tendsto U atTop (𝓝 (-2 * u * Real.log b + 2 * u * (Real.pi / b))) := by
    have hh := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (2 * u)
    simpa [U] using (tendsto_const_nhds (x := -2 * u * Real.log b + 2 * u * (Real.pi / b))).add hh
  apply le_of_tendsto_of_tendsto hG hU
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnorm : G n = -2 * u * Real.log n +
      ∑ k ∈ Finset.range (n + 1), (Real.log ‖R + k‖ - Real.log ‖L + k‖) := by
    dsimp only [G]
    rw [euler_log_norm (by simpa [L] using hb.ne') hn,
      euler_log_norm (by simpa [R] using hb.ne') hn, Finset.sum_sub_distrib]
    change _ = _
    dsimp [L, R]
    ring
  have haux : (∑ k ∈ Finset.range (n + 1), (Real.log ‖R + k‖ - Real.log ‖L + k‖)) ≤
      (2 * u) * (Real.log ((n : ℝ) + K) - Real.log b + Real.pi / b) := by
    have hab : a - u ≤ a + u := by linarith
    let f (k : ℕ) (v : ℝ) := (v + k) / ((v + k) ^ 2 + b ^ 2)
    have hf (k : ℕ) : Continuous (f k) :=
      (by fun_prop : Continuous fun v : ℝ => v + k).div
        (by fun_prop) (fun v => by positivity)
    simp_rw [L, R, lognorm_secant hb]
    change (∑ k ∈ Finset.range (n + 1), ∫ v in a - u..a + u, f k v) ≤ _
    rw [← intervalIntegral.integral_finsetSum (fun k _ => (hf k).intervalIntegrable (a - u) (a + u))]
    have hi : IntervalIntegrable (fun v => ∑ k ∈ Finset.range (n + 1), f k v) volume (a-u) (a+u) := by
      have he : (fun v => ∑ k ∈ Finset.range (n + 1), f k v) = ∑ k ∈ Finset.range (n + 1), f k := by
        funext v
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum _ (fun k _ => (hf k).intervalIntegrable _ _)
    have hh := intervalIntegral.integral_mono_on (μ := volume) hab hi
      (intervalIntegrable_const (c := Real.log ((n : ℝ) + K) - Real.log b + Real.pi / b))
      (fun v hv => by
        have hvb : |v + (n + 1 : ℕ)| ≤ (n : ℝ) + 1 + |a| + u := by
          have hv' : |v| ≤ |a| + u := by
            rw [abs_le]
            constructor <;> linarith [hv.1, hv.2, le_abs_self a, neg_abs_le a]
          exact (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ))]
            push_cast
            linarith)
        have hsq : (v + (n + 1 : ℕ)) ^ 2 + b ^ 2 ≤ ((n : ℝ) + K) ^ 2 := by
          have hcore := pow_le_pow_left₀ (abs_nonneg _) hvb 2
          rw [sq_abs] at hcore
          dsimp [K]
          nlinarith only [hcore, mul_nonneg hb.le (show 0 ≤ (n : ℝ) + 1 + |a| + u by positivity)]
        have hlog₁ := Real.log_le_log (show 0 < (v + (n + 1 : ℕ)) ^ 2 + b ^ 2 by positivity) hsq
        have hlog₂ := Real.log_le_log (sq_pos_of_pos hb) (show b ^ 2 ≤ v ^ 2 + b ^ 2 by nlinarith [sq_nonneg v])
        rw [Real.log_pow] at hlog₁ hlog₂
        norm_num only [Nat.cast_ofNat] at hlog₁ hlog₂
        have hquad := rational_log_quadrature hb v (n + 1)
        change (∑ k ∈ Finset.range (n + 1), f k v) ≤ _
        dsimp [f]
        linarith only [hquad, hlog₁, hlog₂])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    have hEq : a + u - (a - u) = 2 * u := by ring
    rw [hEq] at hh
    exact hh
  rw [hnorm]
  dsimp [U]
  rw [Real.log_div (by positivity : (n : ℝ) + K ≠ 0) hn₀.ne']
  linarith only [haux]

theorem gamma_ratio_bound {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    ‖Gamma (⟨a - u, b⟩ : ℂ) / Gamma (⟨a + u, b⟩ : ℂ)‖ ≤
      b ^ (-2 * u) * Real.exp (2 * u * (Real.pi / b)) := by
  have hnz (v : ℝ) : Gamma (⟨v, b⟩ : ℂ) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  rw [norm_div]
  apply (Real.log_le_log_iff (by positivity [norm_pos_iff.mpr (hnz (a - u)), norm_pos_iff.mpr (hnz (a + u))])
      (by positivity)).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr (hnz (a - u))) (norm_ne_zero_iff.mpr (hnz (a + u))),
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne', Real.log_rpow hb, Real.log_exp]
  exact log_gamma_ratio_bound hu hb

end CubicGamma
end

section
open Complex MeasureTheory Set

end

section
open Set MeasureTheory Topology Filter Metric

namespace CubicParameterIntegral

theorem differentiableOn_interval {V : Set ℂ} (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b)
    {f d : ℂ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (V ×ˢ Icc a b))
    (hd : ContinuousOn (Function.uncurry d) (V ×ˢ Icc a b))
    (hderiv : ∀ z ∈ V, ∀ u ∈ Icc a b, HasDerivAt (fun z => f z u) (d z u) z) :
    DifferentiableOn ℂ (fun z => ∫ u in a..b, f z u) V := by
  intro z hz
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z hz
  let K := closedBall z (r / 2) ×ˢ Icc a b
  have hK : K ⊆ V ×ˢ Icc a b := by
    intro p hp
    exact ⟨hrV ((closedBall_subset_ball (by linarith : r / 2 < r)) hp.1), hp.2⟩
  have hcp : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcp.exists_bound_of_continuousOn (hd.mono hK)
  let μ := volume.restrict (Ioc a b)
  have hu : ∀ᵐ u ∂μ, u ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hcontf (z : ℂ) (hz : z ∈ V) : ContinuousOn (f z) (Icc a b) := by
    have hk : ContinuousOn (fun u : ℝ => (z, u)) (Icc a b) := by fun_prop
    exact hf.comp hk (fun _ hu => ⟨hz, hu⟩)
  have hcontd (z : ℂ) (hz : z ∈ V) : ContinuousOn (d z) (Icc a b) := by
    have hk : ContinuousOn (fun u : ℝ => (z, u)) (Icc a b) := by fun_prop
    exact hd.comp hk (fun _ hu => ⟨hz, hu⟩)
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (f w) μ :=
    (show ∀ᶠ w in 𝓝 z, w ∈ V from hV.mem_nhds hz).mono fun z hz =>
      ((hcontf z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hi : Integrable (f z) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hab] using hcontf z hz
  have hdm : AEStronglyMeasurable (d z) μ :=
    ((hcontd z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ u ∂μ, ∀ w ∈ closedBall z (r / 2), ‖d w u‖ ≤ (fun _ : ℝ => M) u :=
    hu.mono fun u hu w hw => hM (w, u) ⟨hw, Ioc_subset_Icc_self hu⟩
  have hdiff : ∀ᵐ u ∂μ, ∀ w ∈ closedBall z (r / 2), HasDerivAt (f · u) (d w u) w :=
    hu.mono fun u hu w hw => hderiv w (hK (show (w,u) ∈ K from ⟨hw, Ioc_subset_Icc_self hu⟩)).1
      u (Ioc_subset_Icc_self hu)
  have hmi : Integrable (fun _ : ℝ => M) μ := integrableOn_const (measure_Ioc_lt_top (a := a) (b := b)).ne
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (closedBall_mem_nhds z (by linarith : 0 < r / 2))
    hmeas hi hdm hbound hmi hdiff
  simpa only [intervalIntegral.integral_of_le hab, μ] using hh.2.differentiableAt.differentiableWithinAt

end CubicParameterIntegral
end

section
open Complex Set MeasureTheory

namespace CubicPerronAnalytic







theorem perronIntegral_holomorphic {X C R : ℝ} (hC : 0 < C) (hR : 0 ≤ R) :
    DifferentiableOn ℂ ((fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X C R) {z : ℂ | 0 < z.re ∧ z.im < C - 1 / 2} := by
  let V := {z : ℂ | 0 < z.re ∧ z.im < C - 1 / 2}
  let E := V ×ˢ Icc (-R) R
  let S := {s : ℂ | 1 < s.re}
  let p0 : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  let w (u : ℝ) : ℂ := C + I * u
  let Xz (z : ℂ) : ℂ := z / p0
  let Z (p : ℂ × ℝ) := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) p.1 + w p.2
  let A (z : ℂ) (u : ℝ) := riemannZeta (Z (z,u))
  let B (z : ℂ) (u : ℝ) := Complex.exp (w u * Complex.log (Xz z))
  let P (u : ℝ) := Complex.exp ((w u)^2 / X) / w u
  let f (z : ℂ) (u : ℝ) := A z u ^ 2 * B z u * P u
  let d (z : ℂ) (u : ℝ) :=
    ((2 * A z u * (deriv riemannZeta (Z (z,u)) * I)) * B z u +
      A z u ^ 2 * (B z u * (w u * ((Xz z)⁻¹ * p0⁻¹)))) * P u
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hS : IsOpen S := isOpen_lt continuous_const continuous_re
  have hp : 0 < 2 * Real.pi := by positivity
  have hw (u : ℝ) : w u ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp [w, Complex.mul_re] at hr
    linarith
  have hXZ (z : ℂ) (hz : z ∈ V) : 0 < (Xz z).re := by
    change 0 < (z / ((2 * Real.pi : ℝ) : ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_pos hz.1 hp
  have hLog (z : ℂ) (hz : z ∈ V) : Xz z ∈ Complex.slitPlane := Or.inl (hXZ z hz)
  have hXne (z : ℂ) (hz : z ∈ V) : Xz z ≠ 0 := by
    intro he
    have hp := hXZ z hz
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  have hmap (p : ℂ × ℝ) (hp' : p ∈ E) : Z p ∈ S := by
    have hz := hp'.1.2
    change 1 < ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) p.1 + (C + I * p.2)).re
    simp [ Complex.mul_re]
    linarith
  have hZd : DifferentiableOn ℂ riemannZeta S := by
    intro z hz
    have hne : z ≠ 1 := by
      intro he
      have hp : 1 < z.re := hz
      rw [he, Complex.one_re] at hp
      exact lt_irrefl _ hp
    exact (differentiableAt_riemannZeta hne).differentiableWithinAt
  have hZc : Continuous Z := by dsimp [Z, w]; fun_prop
  have hZderiv : ContinuousOn (deriv riemannZeta) S := (hZd.analyticOnNhd hS).deriv.continuousOn
  have hAc : ContinuousOn (Function.uncurry A) E := hZd.continuousOn.comp hZc.continuousOn hmap
  have hZdc : ContinuousOn (fun p : ℂ × ℝ => deriv riemannZeta (Z p)) E :=
    hZderiv.comp hZc.continuousOn hmap
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hxc : Continuous fun p : ℂ × ℝ => Xz p.1 := by dsimp [Xz]; fun_prop
  have hXinv : ContinuousOn (fun p : ℂ × ℝ => (Xz p.1)⁻¹) E :=
    hxc.continuousOn.inv₀ (fun p hp => hXne p.1 hp.1)
  have hP : Continuous P := by
    unfold P
    exact (by fun_prop : Continuous fun u : ℝ => Complex.exp ((w u)^2 / X)).div hwc hw
  have hPc : ContinuousOn (fun p : ℂ × ℝ => P p.2) E := (hP.comp continuous_snd).continuousOn
  have hLogc : ContinuousOn Complex.log Complex.slitPlane := fun z hz =>
    (Complex.differentiableAt_log hz).continuousAt.continuousWithinAt
  have hLc : ContinuousOn (fun p : ℂ × ℝ => Complex.log (Xz p.1)) E :=
    hLogc.comp hxc.continuousOn fun p hp => hLog p.1 hp.1
  have hwc' : ContinuousOn (fun p : ℂ × ℝ => w p.2) E := (hwc.comp continuous_snd).continuousOn
  have hBc : ContinuousOn (Function.uncurry B) E := Complex.continuous_exp.comp_continuousOn (hwc'.mul hLc)
  have hfc : ContinuousOn (Function.uncurry f) E := ((hAc.pow 2).mul hBc).mul hPc
  have hdc : ContinuousOn (Function.uncurry d) E :=
    ((((continuousOn_const.mul hAc).mul (hZdc.mul continuousOn_const)).mul hBc).add
      ((hAc.pow 2).mul (hBc.mul (hwc'.mul (hXinv.mul continuousOn_const))))).mul hPc
  have hdiff (z : ℂ) (hz : z ∈ V) (u : ℝ) (hu : u ∈ Icc (-R) R) :
      HasDerivAt (f · u) (d z u) z := by
    have hSn : 1 < (Z (z,u)).re := hmap (z,u) ⟨hz,hu⟩
    have hne : Z (z,u) ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hSn
      exact lt_irrefl _ hSn
    have hZ : HasDerivAt (fun z => Z (z,u)) I z := by
      simpa [Z, id] using (((hasDerivAt_id z).const_mul I).const_add (1 / 2 : ℂ)).add_const (w u)
    have hAd : HasDerivAt (A · u) (deriv riemannZeta (Z (z,u)) * I) z :=
      (differentiableAt_riemannZeta hne).hasDerivAt.comp z hZ
    have hxd : HasDerivAt Xz p0⁻¹ z := by simpa [Xz, id, one_div] using (hasDerivAt_id z).div_const p0
    have hLd := (Complex.hasDerivAt_log (hLog z hz)).comp z hxd
    have hBd : HasDerivAt (B · u) (B z u * (w u * ((Xz z)⁻¹ * p0⁻¹))) z :=
      (hLd.const_mul (w u)).cexp
    simpa [d, f, pow_one, Nat.cast_ofNat] using (((hAd.pow 2).mul hBd).mul_const (P u))
  exact (CubicParameterIntegral.differentiableOn_interval hV (by linarith : -R ≤ R) hfc hdc hdiff).div_const _

end CubicPerronAnalytic
end

section
open Complex MeasureTheory Set
open scoped Interval

namespace CubicPerronShift

theorem vertical_integrals_difference {F : ℂ → ℂ} {a b yl yu : ℝ}
    (hab : a ≤ b) (hy : yl ≤ yu) (hF : DifferentiableOn ℂ F (Icc a b ×ℂ Icc yl yu)) :
    ‖(∫ y : ℝ in yl..yu, F (b + y * I)) - (∫ y : ℝ in yl..yu, F (a + y * I))‖ ≤
      (∫ x : ℝ in a..b, ‖F (x + yl * I)‖) + (∫ x : ℝ in a..b, ‖F (x + yu * I)‖) := by
  let z : ℂ := ⟨a, yl⟩
  let w : ℂ := ⟨b, yu⟩
  have hbox : DifferentiableOn ℂ F (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    simpa [z, w, uIcc_of_le hab, uIcc_of_le hy] using hF
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hbox
  let L := ∫ y : ℝ in yl..yu, F (a + y * I)
  let R := ∫ y : ℝ in yl..yu, F (b + y * I)
  let Lo := ∫ x : ℝ in a..b, F (x + yl * I)
  let Hi := ∫ x : ℝ in a..b, F (x + yu * I)
  have hbal : Lo - Hi + I • R - I • L = 0 := by simpa [z, w, L, R, Lo, Hi] using hh
  have hmove : I • (R - L) = Hi - Lo := by
    rw [smul_sub]
    calc
      I • R - I • L = (Lo - Hi + I • R - I • L) + (Hi - Lo) := by abel
      _ = _ := by rw [hbal, zero_add]
  calc
    ‖R - L‖ = ‖I • (R - L)‖ := by simp [norm_smul]
    _ = ‖Hi - Lo‖ := congrArg norm hmove
    _ ≤ ‖Hi‖ + ‖Lo‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add (intervalIntegral.norm_integral_le_integral_norm hab)
        (intervalIntegral.norm_integral_le_integral_norm hab)

theorem perronWeight_holomorphic {X a b R : ℝ} {z : ℂ} (ha : 0 < a) (ht : R < z.re) :
    DifferentiableOn ℂ ((fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z) (Icc a b ×ℂ Icc (-R) R) := by
  intro w hw
  have hw₁ : 0 < w.re := ha.trans_le hw.1.1
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hw₁
    exact (lt_irrefl _ hw₁)
  have hne : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    have hwim : -R ≤ w.im := hw.2.1
    simp [ Complex.mul_im, div_im] at hi
    linarith
  have hZ : DifferentiableAt ℂ (fun w => riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w)) w :=
    (differentiableAt_riemannZeta hne).comp (x := w) (by fun_prop)
  have hG : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w^2 / X) / w) w :=
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w^2 / X)) w).div differentiableAt_id hw₀
  exact (((hZ.pow 2).mul (by fun_prop)).mul hG).differentiableWithinAt

end CubicPerronShift
end

section
open Complex
open scoped ComplexConjugate

namespace CubicPerronPhase

theorem gamma_ratio_deformed {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    let s : ℂ := ⟨1 / 2 - y, t⟩
    ‖Gammaℝ s / Gammaℝ (1-s)‖ ≤
      (t / (2 * Real.pi)) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
  let s : ℂ := ⟨1 / 2 - y, t⟩
  let L : ℂ := ⟨1 / 4 - y / 2, t / 2⟩
  let R : ℂ := ⟨1 / 4 + y / 2, t / 2⟩
  let a : ℝ := -(1 / 2 - y) / 2
  let b : ℝ := -(1 / 2 + y) / 2
  have hL : s / 2 = L := by
    apply Complex.ext <;> simp [s, L] <;> ring
  have hR : (1-s) / 2 = conj R := by
    apply Complex.ext <;> simp [s, R] <;> ring
  have ha : (-s / 2).re = a := by simp [a, s]
  have hb : (-(1-s) / 2).re = b := by simp [b, s] <;> ring
  have hp : a - b = y := by dsimp [a, b]; ring
  have hΓ : ‖Gamma L‖ / ‖Gamma R‖ ≤ (t / 2) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
    have h := CubicGamma.gamma_ratio_bound (a := 1 / 4) (u := y / 2) (b := t / 2)
      (by positivity) (by positivity)
    have h1 : -2 * (y / 2) = -y := by ring
    have h2 : 2 * (y / 2) * (Real.pi / (t / 2)) = 2 * Real.pi * y / t := by ring
    rw [norm_div, h1, h2] at h
    exact h
  have hx : (Real.pi : ℝ) > 0 := Real.pi_pos
  change ‖Gammaℝ s / Gammaℝ (1-s)‖ ≤ _
  simp only [Gammaℝ, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    ha, hb, hL, hR, Complex.Gamma_conj, Complex.norm_conj]
  calc
    Real.pi ^ a * ‖Gamma L‖ / (Real.pi ^ b * ‖Gamma R‖) =
        (Real.pi ^ a / Real.pi ^ b) * (‖Gamma L‖ / ‖Gamma R‖) := by rw [div_mul_div_comm]
    _ = Real.pi ^ y * (‖Gamma L‖ / ‖Gamma R‖) := by rw [← Real.rpow_sub hx, hp]
    _ ≤ Real.pi ^ y * ((t / 2) ^ (-y) * Real.exp (2 * Real.pi * y / t)) := by gcongr
    _ = (t / (2 * Real.pi)) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
      rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
        Real.div_rpow (by positivity : 0 ≤ t / 2) hx.le,
        Real.rpow_neg hx.le, div_inv_eq_mul]
      ring

theorem complex_norm_at_height {t y : ℝ} (ht : 0 < t) :
    ‖(⟨t,y⟩ : ℂ) / (2 * Real.pi : ℝ)‖ = (t / (2 * Real.pi)) * Real.sqrt (1 + (y/t)^2) := by
  have ht₀ : t ≠ 0 := ht.ne'
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hnorm : ‖(⟨t,y⟩ : ℂ)‖ = t * Real.sqrt (1 + (y/t)^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (t*t + y*y) = _
    have he : t*t + y*y = t^2 * (1 + (y/t)^2) := by field_simp
    rw [he, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [hnorm]
  ring

theorem arctan_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let f (z : ℝ) := z - Real.arctan z
  have hd (z : ℝ) : HasDerivAt f (1 - (1 + z ^ 2)⁻¹) z := by
    simpa [f, Pi.sub_def, id, one_div] using (hasDerivAt_id z).sub (Real.hasDerivAt_arctan z)
  have hm := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt) (fun z => by
    rw [(hd z).deriv]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z])))
  have h := hm hx
  simpa [f, Real.arctan_zero] using h

theorem arg_le_ratio {z : ℂ} (hre : 0 < z.re) (him : 0 ≤ z.im) :
    0 ≤ z.arg ∧ z.arg ≤ z.im / z.re := by
  have h₁ := Complex.arg_nonneg_iff.mpr him
  have h₂ := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have ha := Real.arctan_tan (show -(Real.pi/2) < z.arg by linarith [Real.pi_pos]) h₂
  rw [Complex.tan_arg] at ha
  exact ⟨h₁, ha ▸ arctan_le_of_nonneg (div_nonneg him hre.le)⟩

theorem gaussian_weight_deformed {X t y r u : ℝ}
    (hX : 1 ≤ X) (ht : X ≤ t) (htX : t ≤ 2 * X)
    (hy : 0 ≤ y) (hyX : y ≤ Real.sqrt X) (hr : 0 < r) (hyr : y ≤ r)
    (hrX : r ≤ Real.sqrt X + 1) :
    let s : ℂ := ⟨1 / 2 - y, t⟩
    let x : ℂ := (⟨t,y⟩ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
    let w : ℂ := ⟨r,u⟩
    ‖(Gammaℝ s / Gammaℝ (1-s)) * Complex.exp (w ^ 2 / X + w * Complex.log x) / w‖ ≤
      2 * Real.exp (2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X)) / (r + |u|) := by
  let H := Real.sqrt X
  let s : ℂ := ⟨1 / 2 - y, t⟩
  let x : ℂ := (⟨t,y⟩ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
  let w : ℂ := ⟨r,u⟩
  let m := t / (2 * Real.pi)
  let Q := Gammaℝ s / Gammaℝ (1-s)
  have hX₀ : 0 < X := by linarith
  have ht₀ : 0 < t := hX₀.trans_le ht
  have hH : 0 < H := Real.sqrt_pos_of_pos hX₀
  have hH₁ : 1 ≤ H := Real.one_le_sqrt.mpr hX
  have hH₂ : H ^ 2 = X := Real.sq_sqrt hX₀.le
  have hHX : H ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hm : 0 < m := div_pos ht₀ hπ
  have hmX : m ≤ X := (div_le_iff₀ hπ).mpr (by nlinarith [Real.pi_gt_three])
  have hQ := gamma_ratio_deformed ht₀ hy
  change ‖Q‖ ≤ m ^ (-y) * Real.exp (2 * Real.pi * y / t) at hQ
  have hxre : x.re = m := by dsimp [x, m]; rw [Complex.div_ofReal_re]
  have hxim : x.im = y / (2 * Real.pi) := by dsimp [x]; rw [Complex.div_ofReal_im]
  have ha := arg_le_ratio (show 0 < x.re from hxre ▸ hm) (by rw [hxim]; positivity)
  rw [hxre, hxim, show y / (2 * Real.pi) / m = y / t by dsimp [m]; field_simp] at ha
  have hratio : y / t ≤ H⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hyX hH.le
    rw [← pow_two, hH₂] at h1
    have h2 : y * H ≤ t := h1.trans ht
    apply (div_le_iff₀ ht₀).mpr
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hH).2 h2
  have hratio₂ : (y / t)^2 ≤ X⁻¹ := by
    have h := pow_le_pow_left₀ (div_nonneg hy ht₀.le) hratio 2
    rw [inv_pow, hH₂] at h
    exact h
  have hLog : Real.log ‖x‖ = Real.log m + Real.log (1 + (y/t)^2) / 2 := by
    change Real.log ‖(⟨t,y⟩ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)‖ = _
    rw [complex_norm_at_height ht₀, Real.log_mul hm.ne' (by positivity : Real.sqrt (1+(y/t)^2) ≠ 0),
      Real.log_sqrt (by positivity)]
  have hgeom : r * Real.log ‖x‖ - y * Real.log m ≤ (r - y) * Real.log X + 1 := by
    have hlog₁ := Real.log_le_sub_one_of_pos (show 0 < 1 + (y/t)^2 by positivity)
    have hlog₂ := Real.log_le_log hm hmX
    have hb := mul_le_mul_of_nonneg_left hlog₂ (sub_nonneg.mpr hyr)
    have h1 : r ≤ 2 * X := by linarith
    have h2 := mul_le_mul h1 hratio₂ (sq_nonneg _) (by positivity : 0 ≤ 2 * X)
    rw [mul_inv_cancel_right₀ hX₀.ne' 2] at h2
    have h3 := mul_le_mul_of_nonneg_left hlog₁ hr.le
    rw [hLog]
    nlinarith only [hb, h2, h3, mul_one r]
  have hreal : (w ^ 2 / X + w * Complex.log x).re = (r ^ 2 - u ^ 2) / X +
      r * Real.log ‖x‖ - u * x.arg := by
    rw [Complex.add_re, Complex.div_ofReal_re, Complex.mul_re, Complex.log_re, Complex.log_im]
    dsimp [w]
    rw [pow_two, Complex.mul_re]
    ring
  have hrr : r ^ 2 / X ≤ 4 := by
    have hrH : r ≤ 2 * H := by linarith
    have h := pow_le_pow_left₀ hr.le hrH 2
    have hEq : (2 * H)^2 = 4 * X := by nlinarith only [hH₂]
    exact (div_le_iff₀ hX₀).2 (h.trans_eq hEq)
  have hyqt : 2 * Real.pi * y / t ≤ 2 * Real.pi := by
    apply (div_le_iff₀ ht₀).2
    exact mul_le_mul_of_nonneg_left (hyX.trans (hHX.trans ht)) hπ.le
  have huA : -(u * x.arg) ≤ |u| / H := calc
    -(u * x.arg) ≤ |u| * x.arg := by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) ha.1
    _ ≤ |u| * H⁻¹ := mul_le_mul_of_nonneg_left (ha.2.trans hratio) (abs_nonneg _)
    _ = _ := (div_eq_mul_inv _ _).symm
  have hquad : -u ^ 2 / X + |u| / H ≤ -u ^ 2 / (2 * X) + 1 / 2 := by
    have hsq : (|u| / H)^2 = u^2 / X := by rw [div_pow, sq_abs, hH₂]
    have hb : 0 ≤ (|u| / H)^2 - 2 * (|u| / H) + 1 := by nlinarith only [sq_nonneg (|u| / H - 1)]
    rw [hsq] at hb
    simp only [neg_div]
    rw [show u^2 / (2*X) = u^2 / X / 2 by ring]
    linarith only [hb]
  have hE : -y * Real.log m + 2 * Real.pi * y / t + (w ^ 2 / X + w * Complex.log x).re ≤
      2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X) := by
    rw [hreal, sub_div]
    simp only [neg_div] at hquad ⊢
    nlinarith only [hgeom, hrr, hyqt, huA, hquad]
  have hw : 0 < ‖w‖ := by
    have h := Complex.abs_re_le_norm w
    change |r| ≤ ‖w‖ at h
    rw [abs_of_pos hr] at h
    exact hr.trans_le h
  have hwlen : r + |u| ≤ 2 * ‖w‖ := by
    have h₁ := Complex.abs_re_le_norm w
    have h₂ := Complex.abs_im_le_norm w
    change |r| ≤ ‖w‖ at h₁
    change |u| ≤ ‖w‖ at h₂
    rw [abs_of_pos hr] at h₁
    linarith
  change ‖Q * Complex.exp (w ^ 2 / X + w * Complex.log x) / w‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_exp]
  calc
    _ ≤ (m ^ (-y) * Real.exp (2 * Real.pi * y / t) * Real.exp (w ^ 2 / X + w * Complex.log x).re) / ‖w‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (Real.exp_nonneg _)) hw.le
    _ = Real.exp (-y * Real.log m + 2 * Real.pi * y / t + (w ^ 2 / X + w * Complex.log x).re) / ‖w‖ := by
      rw [Real.rpow_def_of_pos hm]; simp [← Real.exp_add, mul_comm, add_comm, add_left_comm]
    _ ≤ Real.exp (2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X)) / ‖w‖ :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hE) hw.le
    _ ≤ _ := by
      have he : 0 < Real.exp (2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X)) := Real.exp_pos _
      exact (div_le_div_iff₀ hw (by positivity : 0 < r + |u|)).2 (by nlinarith only [mul_le_mul_of_nonneg_left hwlen he.le])

end CubicPerronPhase
end

section
open Filter

namespace CubicGaussianShells

theorem summable_shell_majorant : Summable (fun k : ℕ =>
    Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2) := by
  have hh : Summable (fun k : ℕ => Real.exp (-(k : ℝ))) := by
    simpa [mul_neg_one] using Real.summable_exp_nat_mul_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with k hk
  have hkR : 16 ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : -(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2 + 2*k ≤ -(k : ℝ) := by
    nlinarith only [hkR, sq_nonneg ((k : ℝ)-16)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * (Real.exp k)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) 2)
        (Real.exp_nonneg _)
    _ = _ := by
      rw [pow_two (Real.exp k), ← Real.exp_add, ← Real.exp_add, ← two_mul]
    _ ≤ _ := Real.exp_le_exp.mpr hpow

/-- Each shell carries a local weighted mass bound. The Gaussian makes their sum finite. -/
theorem sum_of_shell_bounds {w c : ℕ → ℝ} {M : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hc : ∀ n, 0 ≤ c n) (hM : 0 ≤ M)
    (hMass : ∀ k : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, ⌊c n⌋₊ = k) →
      (∑ n ∈ S, w n) ≤ M * Real.exp (((k : ℝ) + 1)/2) * ((k : ℝ)+1)^2) :
    Summable (fun n => w n * Real.exp (-(c n)^2/4)) ∧
    (∑' n, w n * Real.exp (-(c n)^2/4)) ≤
      M * ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let W (n : ℕ) := w n * Real.exp (-(c n)^2/4)
  let f (k : ℕ) := Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2
  let g (n : ℕ) := ⌊c n⌋₊
  have hf : Summable f := summable_shell_majorant
  have hn (n : ℕ) : 0 ≤ W n := mul_nonneg (hw n) (Real.exp_nonneg _)
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, W n) ≤ M * ∑' k : ℕ, f k := by
    let S := Finset.range N
    let A := S.image g
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := A) (g := g)
      (fun n hn => Finset.mem_image_of_mem g hn) W]
    have hle (k : ℕ) (hk : k ∈ A) : (∑ n ∈ S.filter (fun n => g n = k), W n) ≤ M * f k := by
      let F := S.filter (fun n => g n = k)
      have hc' (n : ℕ) (hn : n ∈ F) : (k : ℝ) ≤ c n := by
        rw [← (Finset.mem_filter.mp hn).2]
        exact Nat.floor_le (hc n)
      have hh := hMass k F (fun n hn => (Finset.mem_filter.mp hn).2)
      calc
        (∑ n ∈ F, W n) ≤ ∑ n ∈ F, w n * Real.exp (-(k : ℝ)^2/4) := by
          refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw n)
          have h := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) by positivity) (hc' n hn) 2
          linarith
        _ = (∑ n ∈ F, w n) * Real.exp (-(k : ℝ)^2/4) := (Finset.sum_mul ..).symm
        _ ≤ (M * Real.exp (((k : ℝ)+1)/2) * ((k : ℝ)+1)^2) * Real.exp (-(k : ℝ)^2/4) :=
          mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
        _ = _ := by
          dsimp [f]
          rw [Real.exp_add]
          ring
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum A (fun _ _ => by dsimp [f]; positivity)) hM
  have hsum' := summable_of_sum_range_le hn hsum
  exact ⟨hsum', hsum'.tsum_le_of_sum_range_le hsum⟩

end CubicGaussianShells
end

section
namespace CubicRealDivisors

theorem weighted_short {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (S : Finset ℕ)
    (hS : ∀ n ∈ S, l ≤ (n : ℝ) ∧ (n : ℝ) ≤ u) :
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
      (2 / Real.sqrt l) * ((u-l+2) * (1 + Real.log (max 1 u)) + Real.sqrt u) := by
  let m := ⌊l⌋₊ - 1
  let M := ⌊u⌋₊
  let R := M.sqrt
  have hu : 0 ≤ u := hl.le.trans hlu
  have hM : (M : ℝ) ≤ u := Nat.floor_le hu
  have hmM : m ≤ M := (Nat.sub_le _ _).trans (Nat.floor_mono hlu)
  have hm : l - 2 ≤ (m : ℝ) := by
    have hfl := Nat.lt_floor_add_one l
    by_cases h : ⌊l⌋₊ = 0
    · norm_num [m, h] at hfl ⊢
      linarith
    · have h' : 1 ≤ ⌊l⌋₊ := Nat.one_le_iff_ne_zero.mpr h
      dsimp only [m]
      rw [Nat.cast_sub h', Nat.cast_one]
      linarith
  have hsubset : S ⊆ Finset.Ioc m M := by
    intro n hn
    obtain ⟨hln, hnu⟩ := hS n hn
    have hfl : ⌊l⌋₊ ≤ n := Nat.floor_le_of_le hln
    have hn₀ : 0 < n := by exact_mod_cast hl.trans_le hln
    have hlt : m < n := by dsimp [m]; omega
    exact Finset.mem_Ioc.mpr ⟨hlt, (Nat.le_floor_iff hu).2 hnu⟩
  have hR : (R : ℝ) ≤ Real.sqrt u := by
    have hr := (Nat.sqrt_le' M)
    have hR' : (R : ℝ)^2 ≤ M := by exact_mod_cast hr
    exact (Real.le_sqrt (by positivity) hu).mpr (hR'.trans hM)
  have hRlog : Real.log R ≤ Real.log (max 1 u) := by
    by_cases hr : R = 0
    · rw [hr, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (le_max_left ..)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hr)
        ((by exact_mod_cast Nat.sqrt_le_self M : (R : ℝ) ≤ M).trans (hM.trans (le_max_right ..)))
  have hRlog₀ : 0 ≤ 1 + Real.log R := by
    by_cases hr : R = 0
    · simp [hr]
    · have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
      linarith [Real.log_nonneg hR₁]
  have hw : (M - m : ℕ) + m = M := Nat.sub_add_cancel hmM
  have hw' : ((M-m : ℕ) : ℝ) ≤ u - l + 2 := by
    rw [Nat.cast_sub hmM]
    linarith
  have hsum := CubicDivisors.short_divisor_interval m (M-m)
  rw [Nat.add_comm m (M-m), hw] at hsum
  change (∑ n ∈ Finset.Ioc m M, (n.divisors.card : ℝ)) ≤
    2 * (((M-m : ℕ) : ℝ) * (1 + Real.log R) + R) at hsum
  calc
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
        ∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt l := by
      refine Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos_of_pos hl) (Real.sqrt_le_sqrt (hS n hn).1)
    _ ≤ ∑ n ∈ Finset.Ioc m M, (n.divisors.card : ℝ) / Real.sqrt l :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ ≤ (2 * (((M-m : ℕ) : ℝ) * (1 + Real.log R) + R)) / Real.sqrt l := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (2 * ((u-l+2) * (1 + Real.log (max 1 u)) + Real.sqrt u)) / Real.sqrt l := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (2:ℝ))) (by positivity)
      exact add_le_add (mul_le_mul hw' (add_le_add le_rfl hRlog) hRlog₀ (by linarith)) hR
    _ = _ := by ring

end CubicRealDivisors
end

section
open Set

namespace CubicCutoffSmoothing

theorem weighted_log_shell {X x : ℝ} (hX : 9 ≤ X) (hL : 1 ≤ Real.log X)
    (hx : 1 ≤ x) (hxX : x ≤ X)
    (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ ⌊Real.sqrt X * |Real.log (x / n)|⌋₊ = k) :
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
      50 * Real.log X * Real.exp (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let H := Real.sqrt X
  let p := ((k : ℝ) + 1) / H
  let l := x * Real.exp (-p)
  let u := x * Real.exp p
  let L := Real.log X
  let J := 1 + Real.log u
  have hX₀ : 0 < X := by linarith
  have hx₀ : 0 < x := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hH₃ : 3 ≤ H := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 3) hX₀.le).mpr (by norm_num; exact hX)
  have hH₁ : 1 ≤ H := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hlu : l ≤ u := by
    dsimp [l,u]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx₀.le
  have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le hx (Real.one_le_exp hp.le)
  have hs' (n : ℕ) (hn : n ∈ S) : l ≤ (n : ℝ) ∧ (n : ℝ) ≤ u := by
    obtain ⟨hnpos, hfloor⟩ := hs n hn
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hlt := Nat.lt_floor_add_one (H * |Real.log (x / n)|)
    rw [hfloor] at hlt
    have ha : |Real.log (x / n)| ≤ p := (le_div_iff₀ hH).2 (by linarith [hlt])
    have hb : |Real.log ((n : ℝ) / x)| ≤ p := by
      rw [Real.log_div hn₀.ne' hx₀.ne', abs_sub_comm, ← Real.log_div hx₀.ne' hn₀.ne']
      exact ha
    obtain ⟨hneg, hpos⟩ := abs_le.mp hb
    exact ⟨by simpa [l, mul_comm] using (le_div_iff₀ hx₀).mp ((Real.le_log_iff_exp_le (div_pos hn₀ hx₀)).1 hneg),
      by simpa [u, mul_comm] using (div_le_iff₀ hx₀).mp ((Real.log_le_iff_le_exp (div_pos hn₀ hx₀)).1 hpos)⟩
  have hL₀ : 0 ≤ L := by linarith
  have hJ : J ≤ 3 * ((k : ℝ) + 1) * L := by
    have hp' : p ≤ (k : ℝ) + 1 := (div_le_self (by positivity) hH₁)
    have hlog := Real.log_le_log hx₀ hxX
    dsimp only [J,u]
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    nlinarith only [hlog, hp', hL, mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ L-1 by linarith)]
  have hJ₀ : 0 ≤ J := by dsimp [J]; linarith [Real.log_nonneg hu1]
  have hxS : 0 < Real.sqrt x := Real.sqrt_pos_of_pos hx₀
  have hS₁ : Real.sqrt x ≤ H := Real.sqrt_le_sqrt hxX
  have hS₃ : 1 / Real.sqrt x ≤ 3 := by
    have he := Real.one_le_sqrt.mpr hx
    have hx' := inv_le_one_of_one_le₀ he
    linarith [show 1 / Real.sqrt x = (Real.sqrt x)⁻¹ from one_div _]
  have hSl : Real.sqrt l = Real.sqrt x * Real.exp (-p/2) := by
    dsimp only [l]
    rw [Real.sqrt_mul hx₀.le]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hSu : Real.sqrt u = Real.sqrt x * Real.exp (p/2) := by
    dsimp only [u]
    rw [Real.sqrt_mul hx₀.le]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hExp : (Real.exp (-p/2))⁻¹ = Real.exp (p/2) := by
    rw [show -p / 2 = -(p/2) by ring, Real.exp_neg, inv_inv]
  have hUp : (u-l) / Real.sqrt l ≤ 2 * ((k:ℝ)+1) * Real.exp (3*p/2) := by
    have he : u-l = u*(1-Real.exp (-2*p)) := by
      dsimp [u,l]
      rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add, show p + -2*p = -p by ring]
    have hb := Real.add_one_le_exp (-2*p)
    have hWidth : u-l ≤ u*(2*p) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith) hu.le
    calc
      _ ≤ u * (2*p) / Real.sqrt l := div_le_div_of_nonneg_right hWidth (by positivity)
      _ = 2 * ((k:ℝ)+1) * (Real.sqrt x/H) * Real.exp (3*p/2) := by
        rw [hSl, div_eq_mul_inv, mul_inv, hExp]
        dsimp [u]
        have hq : x = (Real.sqrt x)^2 := (Real.sq_sqrt hx₀.le).symm
        nth_rw 1 [hq]
        have hExp' : Real.exp p * Real.exp (p/2) = Real.exp (3*p/2) := by rw [← Real.exp_add]; congr 1 <;> ring
        rw [← hExp']
        dsimp only [p]
        field_simp
      _ ≤ _ := by
        have h := (div_le_one hH).mpr hS₁
        calc
          _ ≤ (2 * ((k:ℝ)+1) * 1) * Real.exp (3*p/2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (Real.exp_nonneg _)
          _ = _ := by ring
  have hInv : 2 / Real.sqrt l ≤ 6 * Real.exp (3*p/2) := by
    rw [hSl, div_eq_mul_inv, mul_inv, hExp]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (Real.sqrt x)⁻¹ ≤ 3 from by simpa [one_div] using hS₃)
        (by norm_num : 0 ≤ (2:ℝ))) (Real.exp_nonneg (p/2))
    calc
      _ ≤ 6 * Real.exp (p/2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hRoot : Real.sqrt u / Real.sqrt l ≤ Real.exp (3*p/2) := by
    rw [hSu, hSl, mul_div_mul_left _ _ hxS.ne', div_eq_mul_inv, hExp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpK : Real.exp (3*p/2) ≤ Real.exp (((k : ℝ)+1)/2) := by
    apply Real.exp_le_exp.mpr
    dsimp [p]
    have ht : ((k : ℝ)+1) / H ≤ ((k : ℝ)+1) / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hH₃
    linarith
  have hA : (u - l + 2) / Real.sqrt l ≤ (8 * ((k:ℝ)+1)) * Real.exp (3*p/2) := by
    rw [add_div]
    nlinarith only [hUp, hInv, mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (Real.exp_nonneg (3*p/2))]
  have hA₀ : 0 ≤ (u - l + 2) / Real.sqrt l := by positivity [sub_nonneg.mpr hlu]
  have hv := CubicRealDivisors.weighted_short hl hlu S hs'
  rw [max_eq_right hu1] at hv
  calc
    _ ≤ (2 / Real.sqrt l) * ((u-l+2)*J+Real.sqrt u) := hv
    _ = 2 * (((u-l+2)/Real.sqrt l)*J + Real.sqrt u/Real.sqrt l) := by ring
    _ ≤ 2 * (((8*((k:ℝ)+1))*Real.exp (3*p/2)) * (3*((k:ℝ)+1)*L) + Real.exp (3*p/2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hA hJ hJ₀ (by positivity)) hRoot) (by norm_num)
    _ ≤ 50 * L * Real.exp (3*p/2) * ((k:ℝ)+1)^2 := by
      have h₁ : 1 ≤ ((k:ℝ)+1)^2 := by nlinarith [show 0 ≤ (k:ℝ) by positivity]
      have h₂ : 1 ≤ L * ((k:ℝ)+1)^2 := one_le_mul_of_one_le_of_one_le hL h₁
      have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg (3*p/2))
      nlinarith only [h₃]
    _ ≤ _ := by gcongr

theorem weighted_gaussian_sum {X x : ℝ} (hX : 9 ≤ X) (hL : 1 ≤ Real.log X)
    (hx : 1 ≤ x) (hxX : x ≤ X) :
    let d (n : ℕ) := ((n+1).divisors.card : ℝ) / Real.sqrt ((n+1 : ℕ) : ℝ)
    let q (n : ℕ) := Real.log (x / (n+1 : ℕ))
    Summable (fun n => d n * Real.exp (-(X/4) * (q n)^2)) ∧
      (∑' n, d n * Real.exp (-(X/4) * (q n)^2)) ≤ 50 * Real.log X *
        ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let d (n : ℕ) := ((n+1).divisors.card : ℝ) / Real.sqrt ((n+1 : ℕ) : ℝ)
  let q (n : ℕ) := Real.log (x / (n+1 : ℕ))
  let a (n : ℕ) := Real.sqrt X * |q n|
  have h (n : ℕ) : -(a n)^2/4 = -(X/4) * (q n)^2 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ X), sq_abs]
    ring
  have hh := CubicGaussianShells.sum_of_shell_bounds (w := d) (c := a) (M := 50 * Real.log X)
    (fun _ => by dsimp [d]; positivity) (fun _ => by dsimp [a]; positivity)
    (by linarith) (by
      intro k S hs
      let E := S.image Nat.succ
      have he (n : ℕ) (hn : n ∈ E) : 0 < n ∧ ⌊Real.sqrt X * |Real.log (x / n)|⌋₊ = k := by
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
        exact ⟨Nat.succ_pos m, hs m hm⟩
      have hf := weighted_log_shell hX hL hx hxX k E he
      rw [Finset.sum_image (fun _ _ _ _ heq => Nat.succ.inj heq)] at hf
      exact hf)
  simpa only [d,q,h] using hh

end CubicCutoffSmoothing
end

section
open Complex ArithmeticFunction
open scoped zeta

namespace CubicZetaSeries

theorem zeta_sq_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (riemannZeta s ^ 2) := by
  have hz := ArithmeticFunction.LSeriesHasSum_zeta hs
  have hm := ArithmeticFunction.LSeriesHasSum_mul (f := ζ) (g := ζ) hz hz
  have he : ((ζ : ArithmeticFunction ℂ) * ζ) = ↑(sigma 0 : ArithmeticFunction ℕ) := by
    have hd : (ζ : ArithmeticFunction ℕ) * ζ = sigma 0 := by
      simpa only [pow_zero_eq_zeta] using zeta_mul_pow_eq_sigma (k := 0)
    rw [← natCoe_mul, hd]
  rw [he] at hm
  unfold LSeriesHasSum at hm
  rw [pow_two]
  have hp := (hasSum_nat_add_iff' 1).mpr hm
  simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hp
  refine hp.congr_fun fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.sigma_zero_apply, cpow_neg, div_eq_mul_inv]

theorem coeff_majorant_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h := (zeta_sq_hasSum (s := (σ : ℂ)) (by simpa)).summable
  have hn (n : ℕ) : ‖((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖ =
      ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [norm_mul, norm_natCast, norm_natCast_cpow_of_pos (Nat.succ_pos n), neg_re, ofReal_re]
  have h' : Summable (fun n : ℕ => ‖((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖) := by
    have he (n : ℕ) : ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) =
        ((((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    simp_rw [he] at h ⊢
    have ht := Complex.summable_ofReal.mp h
    have hp (n : ℕ) : 0 ≤ ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ) := by positivity
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)] using ht
  simpa only [hn] using h'

end CubicZetaSeries
end

section
open Complex MeasureTheory Set
open CubicPerronAnalytic

namespace CubicPerronSeries





theorem perron_full_series {X C t : ℝ} (hX : 0 < X) (hC : 1/2 < C) (ht : 0 < t) :
    (∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)) / (2 * Real.pi) =
    ∑' n : ℕ, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t) n *
      (((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (Real.log ((t/(2*Real.pi)) / (n+1 : ℕ))) : ℝ) : ℂ) := by
  let x := t / (2 * Real.pi)
  let s := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)
  let w (u : ℝ) : ℂ := C + I*u
  let K (u : ℝ) : ℂ := Complex.exp (w u * (Real.log x : ℂ)) * (Complex.exp (w u ^ 2 / X) / w u)
  let A (n : ℕ) := ((n+1).divisors.card : ℝ) * ((n+1 : ℕ) : ℝ) ^ (-(1/2+C))
  let k := Real.exp (C ^ 2 / X + C * Real.log x) / C
  let g (u : ℝ) := k * Real.exp (-(u ^ 2) / X)
  let F (n : ℕ) (u : ℝ) := (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s + w u) n * K u
  have hx : 0 < x := by dsimp [x]; positivity
  have hC₀ : 0 < C := by linarith
  have hw (u : ℝ) : (w u).re = C := by simp [w, mul_re]
  have hwi (u : ℝ) : (w u).im = u := by simp [w, mul_im]
  have hwn (u : ℝ) : w u ≠ 0 := by
    intro he
    have hr := hw u
    rw [he, zero_re] at hr
    linarith
  have hs (u : ℝ) : (s+w u).re = 1/2+C := by simp [s, hw, mul_re]
  have hσ : 1 < (1/2 : ℝ)+C := by linarith
  have hA : Summable A := CubicZetaSeries.coeff_majorant_summable hσ
  have hg : Integrable g := by
    have hh := (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX)).const_mul k
    simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hh
  have hA₀ (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  have hnorm (n : ℕ) (u : ℝ) : ‖F n u‖ ≤ A n * g u := by
    have hcoef : ‖(fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u) n‖ = A n := by
      dsimp [ A]
      rw [norm_mul, norm_natCast, norm_natCast_cpow_of_pos (Nat.succ_pos n),
        neg_re, hs]
    have hw₂ : ((w u)^2).re = C^2-u^2 := by simp [pow_two, mul_re, hw, hwi]
    have hK : ‖K u‖ ≤ g u := by
      dsimp [K,g,k]
      rw [norm_mul, norm_exp, norm_div, norm_exp, div_ofReal_re, hw₂]
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hw]
      calc
        _ ≤ Real.exp (C * Real.log x) * (Real.exp ((C^2-u^2)/X) / C) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.exp_nonneg _) hC₀ (hw u ▸ re_le_norm (w u)))
            (Real.exp_nonneg _)
        _ = _ := by
          rw [← mul_div_assoc, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
          congr 2
          ring
    rw [show F n u = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u) n * K u from rfl, norm_mul, hcoef]
    exact mul_le_mul_of_nonneg_left hK (hA₀ n)
  have hi (n : ℕ) : Integrable (F n) := by
    have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply (hg.const_mul (A n)).mono'
    · have hc : Continuous (F n) := by
        dsimp only [F, K]
        simp_rw [cpow_def_of_ne_zero hn]
        have hit : Continuous w := by dsimp [w]; fun_prop
        have hp : Continuous fun u => Complex.exp (w u ^ 2 / X) / w u :=
          (by fun_prop : Continuous fun u => Complex.exp (w u ^ 2 / X)).div hit hwn
        exact (by fun_prop : Continuous fun u => ((n+1).divisors.card : ℂ) *
          Complex.exp (Complex.log ((n+1 : ℕ) : ℂ) * (-(s+w u)))).mul
            ((by fun_prop : Continuous fun u => Complex.exp (w u * (Real.log x : ℂ))).mul hp)
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (hnorm n)
  have hsum : Summable (fun n => ∫ u, ‖F n u‖) := by
    apply (hA.mul_right (∫ u : ℝ, g u)).of_nonneg_of_le
    · exact fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _
    · intro n
      rw [← MeasureTheory.integral_const_mul]
      exact integral_mono (hi n).norm (hg.const_mul (A n)) (hnorm n)
  have hpoint (u : ℝ) : (∑' n, F n u) = (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (w u) := by
    have hz := CubicZetaSeries.zeta_sq_hasSum (by rwa [hs] : 1 < (s+w u).re)
    change HasSum ((fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u)) (riemannZeta (s+w u)^2) at hz
    rw [show (fun n => F n u) = fun n => (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u) n * K u from rfl,
      tsum_mul_right, hz.tsum_eq]
    have hlog : Complex.log ((t : ℂ) / ((2*Real.pi : ℝ) : ℂ)) = (Real.log x : ℂ) := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_log hx.le]
    try dsimp only
    rw [hlog]
    dsimp [s,K]
    ring
  have hInt : (∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (w u)) = ∑' n, (∫ u, F n u) := by
    rw [integral_tsum_of_summable_integral_norm hi hsum]
    congr 1
    funext u
    exact (hpoint u).symm
  have hnint (n : ℕ) : (∫ u : ℝ, F n u) / (2*Real.pi) =
      (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * (((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (Real.log (x / (n+1 : ℕ))) : ℝ) : ℂ) := by
    let N := ((n+1 : ℕ) : ℝ)
    let q := Real.log (x/N)
    have hN : 0 < N := by dsimp [N]; positivity
    have hN₀ : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hNlog : Complex.log ((n+1 : ℕ) : ℂ) = (Real.log N : ℂ) := by
      rw [Complex.ofReal_log hN.le]
      simp [N]
    have hEq (u : ℝ) : F n u = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n *
        (Complex.exp (w u ^ 2 / X + w u * q) / w u) := by
      dsimp only [F, K, q]
      rw [Real.log_div hx.ne' hN.ne', Complex.ofReal_sub, cpow_def_of_ne_zero hN₀,
        cpow_def_of_ne_zero hN₀, hNlog]
      have he : (Real.log N : ℂ) * (-(s+w u)) =
          (Real.log N : ℂ)*(-s) + ((Real.log N : ℂ)*(-w u)) := by ring
      have he' : w u ^ 2 / (X : ℂ) + w u * (↑(Real.log x) - ↑(Real.log N)) =
          (Real.log N : ℂ) * (-w u) + w u * (Real.log x : ℂ) + w u ^ 2 / X := by ring
      rw [he, he']
      simp only [Complex.exp_add]
      ring
    simp_rw [hEq]
    rw [MeasureTheory.integral_const_mul, CubicGaussian.gaussian_perron hX hC₀ q]
    have he (v : ℝ) : Complex.exp ((-X*(q-v)^2/4 : ℝ) : ℂ) =
        (Real.exp (-(X/4)*(q-v)^2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_complex_ofReal (μ := volume.restrict (Ioi (0:ℝ)))
      (f := fun v => Real.exp (-(X/4)*(q-v)^2))]
    have hnorm₀ : Real.sqrt (Real.pi * X) / (2*Real.pi) = Real.sqrt (X/4/Real.pi) := by
      have hprod : Real.pi * X = (2*Real.pi)^2 * (X/4/Real.pi) := by
        field_simp [Real.pi_pos.ne']
        ring
      rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [Real.pi_pos.ne']
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hnorm₀
    push_cast at hcast
    try dsimp only
    push_cast
    rw [← hcast]
    have hq : Real.log (x/((n:ℝ)+1)) = q := by simp [q,N]
    rw [hq]
    ring
  rw [hInt, div_eq_mul_inv, ← tsum_mul_right]
  exact tsum_congr fun n => by
    rw [← div_eq_mul_inv]
    exact hnint n

end CubicPerronSeries
end

section
open Filter MeasureTheory Set

namespace CubicPerronTail

/-- The Gaussian contour loss absorbs powers and the cost of the original Perron line. -/
theorem gaussian_dominates_polynomial (k : ℝ) (hk : 0 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 1 ≤ X →
      Real.exp ((Real.sqrt X + 1 + k) * Real.log X - X/8) ≤ M := by
  have he : ∀ᶠ X : ℝ in atTop, ‖Real.log X‖ ≤
      (1/(8*(2+k))) * ‖X ^ (1/2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).bound (by positivity)
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp he
  let B := max a 1
  let M := Real.exp ((Real.sqrt B + 1 + k) * Real.log B)
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨M, Real.exp_nonneg _, fun X hX => ?_⟩
  have hx : 0 ≤ X := by linarith
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hl := Real.log_nonneg hX
  apply Real.exp_le_exp.mpr
  change (Real.sqrt X + 1 + k) * Real.log X - X/8 ≤
    (Real.sqrt B + 1 + k) * Real.log B
  by_cases h : B ≤ X
  · have h₁ := ha X (le_max_left a 1 |>.trans h)
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h₁
    have h₂ : Real.sqrt X + 1 + k ≤ (2+k) * Real.sqrt X := by
      nlinarith only [mul_nonneg (show 0 ≤ 1+k by linarith) (show 0 ≤ Real.sqrt X-1 by linarith)]
    have h₃ := mul_le_mul h₂ h₁ hl (by positivity : 0 ≤ (2+k) * Real.sqrt X)
    have h₄ : ((2+k) * Real.sqrt X) * (1 / (8*(2+k)) * Real.sqrt X) = X/8 := by
      have hn : 2+k ≠ 0 := by linarith
      calc
        _ = (Real.sqrt X)^2 / 8 := by field_simp [hn]
        _ = _ := by rw [Real.sq_sqrt hx]
    rw [h₄] at h₃
    linarith only [h₃, show 0 ≤ (Real.sqrt B + 1 + k) * Real.log B from
      mul_nonneg (by positivity) (Real.log_nonneg hB)]
  · have hBX := le_of_not_ge h
    have h₁ := Real.log_le_log (show 0 < X by linarith) hBX
    have h₂ : Real.sqrt X+1+k ≤ Real.sqrt B+1+k := by
      linarith only [Real.sqrt_le_sqrt hBX]
    have h₃ := mul_le_mul h₂ h₁ hl (by positivity : 0 ≤ Real.sqrt B+1+k)
    linarith only [h₃,hx]

theorem gaussian_tail {X : ℝ} (hX : 0 < X) :
    (∫ u : ℝ in {u | X/2 ≤ |u|}, Real.exp (-u^2/X)) ≤
      Real.exp (-X/8) * Real.sqrt (Real.pi * (2*X)) := by
  let S := {u : ℝ | X/2 ≤ |u|}
  let f (u : ℝ) := Real.exp (-u^2/X)
  let g (u : ℝ) := Real.exp (-u^2/(2*X))
  have hm : MeasurableSet S := isClosed_le continuous_const continuous_abs |>.measurableSet
  have hf : Integrable f := by
    simpa [f, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX))
  have h₂ : 0 < 2*X := by positivity
  have hg : Integrable g := by
    simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (integrable_exp_neg_mul_sq (b := (2*X)⁻¹) (inv_pos.mpr h₂))
  calc
    _ ≤ ∫ u : ℝ in S, Real.exp (-X/8) * g u := by
      apply setIntegral_mono_on hf.integrableOn (hg.const_mul _).integrableOn hm
      intro u hu
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ X/2) (show X/2 ≤ |u| from hu) 2
      rw [sq_abs] at hsq
      have he : X/8 ≤ u^2/(2*X) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      dsimp [f,g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [show -u ^ 2 / X = 2 * (-u ^ 2 / (2*X)) by ring]
      simp only [neg_div]
      linarith only [he]
    _ ≤ ∫ u : ℝ, Real.exp (-X/8) * g u := by
      apply setIntegral_le_integral (hg.const_mul _)
      exact ae_of_all _ fun u => by dsimp [g]; positivity
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      have he : (∫ u : ℝ, g u) = Real.sqrt (Real.pi / (2*X)⁻¹) := by
        simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using integral_gaussian ((2*X)⁻¹)
      rw [he, div_inv_eq_mul]

end CubicPerronTail
end

section
open CubicPerronSeries Complex Set

namespace CubicSmoothingComparison

theorem smoothing_comparison {X x : ℝ} {s : ℂ} (hX : 9 ≤ X) (hL : 1 ≤ Real.log X)
    (hx : 1 ≤ x) (hxX : x ≤ X) (hs : s.re = 1/2) :
    ‖(∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n) -
      (∑' n : ℕ, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * ((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (Real.log (x / (n+1 : ℕ))) : ℂ))‖ ≤
      25 * Real.log X *
        ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let q (n : ℕ) := Real.log (x / (n+1 : ℕ))
  let a (n : ℕ) := if n < ⌊x⌋₊ then (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n else 0
  let b (n : ℕ) := (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * ((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (q n) : ℂ)
  let d (n : ℕ) := ((n+1).divisors.card : ℝ) / Real.sqrt ((n+1 : ℕ) : ℝ)
  let E (n : ℕ) := d n * Real.exp (-(X/4) * (q n)^2)
  have ha (n : ℕ) : (0 ≤ q n) ↔ n < ⌊x⌋₊ := by
    have hN : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    dsimp [q]
    rw [Real.log_nonneg_iff (div_pos (by linarith) hN), one_le_div hN]
    exact (Nat.le_floor_iff (show 0 ≤ x by linarith)).symm.trans Nat.succ_le_iff
  have hn (n : ℕ) : ‖(fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n‖ = d n := by
    dsimp [d]
    rw [norm_mul,norm_natCast,norm_natCast_cpow_of_pos (Nat.succ_pos n),neg_re,hs, Real.sqrt_eq_rpow,
      show -((1:ℝ)/2) = -(1/2:ℝ) by ring, Real.rpow_neg (by positivity), div_eq_mul_inv]
    rfl
  have hpoint (n : ℕ) : ‖a n - b n‖ ≤ E n / 2 := by
    have hh := CubicGaussian.smoothing_error (show 0 < X/4 by linarith) (q n)
    have he : a n = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * (↑(if 0 ≤ q n then (1:ℝ) else 0) : ℂ) := by
      by_cases h : 0 ≤ q n
      · simp [a,h,(ha n).mp h]
      · have hn := mt (ha n).mpr h
        simp [a,h,hn]
    rw [he, show b n = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * ((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (q n) : ℂ) by rfl, ← mul_sub,
      norm_mul, hn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hd : 0 ≤ d n := by dsimp [d]; positivity
    have h := mul_le_mul_of_nonneg_left hh hd
    simpa only [ E, mul_div_assoc] using h
  have ha₀ : ∀ n ∉ Finset.range ⌊x⌋₊, a n = 0 := by
    intro n hn
    simp [a, Finset.mem_range.not.mp hn]
  have hsa : Summable a := summable_of_ne_finset_zero ha₀
  have hsumA : (∑' n, a n) = ∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n := by
    rw [tsum_eq_sum ha₀]
    exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
  obtain ⟨hE,hEbound⟩ := CubicCutoffSmoothing.weighted_gaussian_sum hX hL hx hxX
  change Summable E at hE
  have hcont : Summable (fun n => ‖a n - b n‖) :=
    (hE.div_const 2).of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  have hdif : Summable (fun n => a n - b n) := hcont.of_norm
  have hsb : Summable b := by
    have h := hsa.sub hdif
    simpa only [sub_sub_cancel] using h
  change ‖(∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n) - ∑' n, b n‖ ≤ _
  rw [← hsumA, ← hsa.tsum_sub hsb]
  refine (norm_tsum_le_tsum_norm hcont).trans ?_
  have he := hcont.tsum_le_tsum hpoint (hE.div_const 2)
  rw [tsum_div_const] at he
  refine he.trans ?_
  have hb := div_le_div_of_nonneg_right hEbound (show 0 ≤ (2:ℝ) by norm_num)
  exact hb.trans_eq (by ring)

end CubicSmoothingComparison
end

section
open Complex MeasureTheory Set
open CubicPerronAnalytic

namespace CubicPerronTruncation

theorem right_zetasq_norm_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, 3/2 ≤ s.re → ‖riemannZeta s‖^2 ≤ M := by
  let b (n : ℕ) := ((n+1).divisors.card : ℝ) * ((n+1 : ℕ) : ℝ) ^ (-(3/2 : ℝ))
  have hB : Summable b := CubicZetaSeries.coeff_majorant_summable (by norm_num)
  have hpos (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  refine ⟨∑' n, b n, tsum_nonneg hpos, fun s hs => ?_⟩
  have hζ := CubicZetaSeries.zeta_sq_hasSum (show 1 < s.re by linarith)
  let a := (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s
  change HasSum a (riemannZeta s ^ 2) at hζ
  have hab (n : ℕ) : ‖a n‖ ≤ b n := by
    dsimp [a,b]
    rw [norm_mul,norm_natCast,norm_natCast_cpow_of_pos (Nat.succ_pos n),neg_re]
    have hN : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (Nat.cast_nonneg _)
  have hA : Summable (fun n => ‖a n‖) := hB.of_nonneg_of_le (fun _ => norm_nonneg _) hab
  rw [← norm_pow, ← hζ.tsum_eq]
  exact (norm_tsum_le_tsum_norm hA).trans (hA.tsum_le_tsum hab hB)

theorem perronWeight_norm_real {X C t : ℝ} (hC : 0 < C) (ht : 0 < t) (u : ℝ) :
    ‖(fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)‖ ≤
      ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + (C + I*u))‖^2 *
        (Real.exp (C^2/X+C*Real.log (t/(2*Real.pi))) / C) * Real.exp (-u^2/X) := by
  let w : ℂ := C + I*u
  let x := t/(2*Real.pi)
  have hx : 0 < x := by dsimp [x]; positivity
  have hr : w.re = C := by simp [w,mul_re]
  have hi : w.im = u := by simp [w,mul_im]
  have hsq : (w^2).re = C^2-u^2 := by simp [pow_two,mul_re,hr,hi]
  have hlog : Complex.log ((t : ℂ) / ((2*Real.pi : ℝ) : ℂ)) = (Real.log x : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_log hx.le]
  try dsimp only
  rw [hlog]
  change ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + w)^2 * Complex.exp (w * ↑(Real.log x)) *
      (Complex.exp (w^2/X)/w)‖ ≤ _
  rw [norm_mul,norm_mul,norm_pow,norm_exp,norm_div,norm_exp,div_ofReal_re,hsq]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,hr]
  have hw : C ≤ ‖w‖ := hr ▸ re_le_norm w
  have h := div_le_div_of_nonneg_left (Real.exp_nonneg ((C^2-u^2)/X)) hC hw
  calc
    _ ≤ ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + w)‖^2 * Real.exp (C * Real.log x) *
        (Real.exp ((C^2-u^2)/X)/C) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, mul_assoc (‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + w)‖^2), ← Real.exp_add]
      rw [show C * Real.log x + (C^2-u^2)/X = (C^2/X+C*Real.log x) + (-u^2/X) by ring,
        Real.exp_add]
      ring

theorem perron_truncation_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t : ℝ, 1 ≤ X → X ≤ t → t ≤ 2*X →
      let C := Real.sqrt X+1
      ‖(∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)) / ((2*Real.pi : ℝ) : ℂ) -
        (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X C (X/2) t‖ ≤ M := by
  obtain ⟨A,hA,hζ⟩ := right_zetasq_norm_bound
  obtain ⟨B,hB,hGauss⟩ := CubicPerronTail.gaussian_dominates_polynomial 0 (by norm_num)
  let M := A * Real.exp 4 * B * Real.sqrt (2*Real.pi)
  refine ⟨M, by dsimp [M]; positivity, fun X t hX ht htx => ?_⟩
  let C := Real.sqrt X+1
  let R := X/2
  let Cx := A * Real.exp (4+C*Real.log X) / C
  let f (u : ℝ) := (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)
  let g (u : ℝ) := Real.exp (-u^2/X)
  have hX₀ : 0 < X := by linarith
  have ht₀ : 0 < t := hX₀.trans_le ht
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [Real.sqrt_nonneg X]
  have hCA : C^2/X ≤ 4 := by
    have hH : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
    have h := pow_le_pow_left₀ hC.le (show C ≤ 2*Real.sqrt X by dsimp [C]; linarith) 2
    apply (div_le_iff₀ hX₀).2
    calc
      _ ≤ (2*Real.sqrt X)^2 := h
      _ = _ := by rw [mul_pow, Real.sq_sqrt hX₀.le]; norm_num
  have hx : 0 < t/(2*Real.pi) := by positivity
  have hxX : t/(2*Real.pi) ≤ X :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
  have hfg (u : ℝ) : ‖f u‖ ≤ Cx * g u := by
    have hs : 3/2 ≤ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ) + ((C : ℂ)+I*u)).re := by
      simp [mul_re]
      linarith
    have h1 := perronWeight_norm_real (X := X) hC ht₀ u
    have h2 := Real.exp_le_exp.mpr
      (add_le_add hCA (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxX) hC.le))
    calc
      _ ≤ A * (Real.exp (4+C*Real.log X) / C) * g u :=
        h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (hζ _ hs) (div_le_div_of_nonneg_right h2 hC.le) (by positivity) hA)
          (by positivity))
      _ = _ := by ring
  have hg : Integrable g := by
    simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX₀))
  have hf : Integrable f := by
    have hc : Continuous f := by
      have hw : Continuous fun u : ℝ => (C:ℂ) + I*u := by fun_prop
      have hw₀ (u : ℝ) : (C:ℂ) + I*u ≠ 0 := by
        intro he
        have hr := congrArg Complex.re he
        simp [Complex.mul_re] at hr
        linarith
      have hz (u : ℝ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t:ℂ) + ((C:ℂ)+I*u) ≠ 1 := by
        intro he
        have hr := congrArg Complex.re he
        simp [Complex.mul_re] at hr
        linarith
      have hz' : Continuous (fun u : ℝ => riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + ((C:ℂ)+I*u))) := by
        rw [continuous_iff_continuousAt]
        intro u
        exact (differentiableAt_riemannZeta (hz u)).continuousAt.comp (g := riemannZeta) (x := u)
          (by fun_prop : Continuous fun u : ℝ => (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t:ℂ)+((C:ℂ)+I*u)).continuousAt
      have hp : Continuous fun u : ℝ => Complex.exp (((C:ℂ)+I*u)^2/X)/((C:ℂ)+I*u) :=
        (by fun_prop : Continuous fun u : ℝ => Complex.exp (((C:ℂ)+I*u)^2/X)).div hw hw₀
      dsimp [f]
      exact ((hz'.pow 2).mul (by fun_prop)).mul hp
    exact (hg.const_mul Cx).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hfg)
  have hcomp : (Ioc (-R) R)ᶜ ⊆ {u : ℝ | R ≤ |u|} := by
    intro u hu
    simp only [mem_compl_iff,mem_Ioc,not_and_or,not_lt,not_le] at hu
    simp only [mem_setOf_eq]
    rcases hu with hu | hu
    · exact (show R ≤ -u by linarith).trans (neg_le_abs _)
    · exact hu.le.trans (le_abs_self _)
  have hs : (∫ u : ℝ in (Ioc (-R) R)ᶜ, g u) ≤ Real.exp (-X/8) * Real.sqrt (Real.pi*(2*X)) := by
    refine (setIntegral_mono_set hg.integrableOn (Filter.Eventually.of_forall fun u => ?_)
      (Filter.Eventually.of_forall hcomp)).trans ?_
    · dsimp [g]; positivity
    · exact CubicPerronTail.gaussian_tail hX₀
  have he : (∫ u : ℝ, f u) - (∫ u in -R..R, f u) = ∫ u in (Ioc (-R) R)ᶜ, f u := by
    rw [intervalIntegral.integral_of_le (by dsimp [R]; linarith)]
    have hh := integral_add_compl measurableSet_Ioc hf (s := Ioc (-R) R)
    rw [← hh]
    abel
  change ‖(∫ u : ℝ, f u) / ((2*Real.pi : ℝ) : ℂ) -
    (∫ u : ℝ in -R..R, f u) / (2*Real.pi)‖ ≤ _
  rw [show (((2*Real.pi : ℝ) : ℂ)) = (2*Real.pi : ℂ) by push_cast <;> rfl]
  rw [← sub_div, he, norm_div]
  have hπ : 1 ≤ ‖(2*Real.pi : ℂ)‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  refine (div_le_self (norm_nonneg _) hπ).trans ?_
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcs : (∫ u : ℝ in (Ioc (-R) R)ᶜ, ‖f u‖) ≤
      Cx * Real.exp (-X/8) * Real.sqrt (Real.pi*(2*X)) := by
    have h := integral_mono (hf.norm.integrableOn (s := (Ioc (-R) R)ᶜ))
      ((hg.const_mul Cx).integrableOn) hfg
    rw [integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hs (by dsimp [Cx]; positivity)).trans_eq (by ring))
  refine hcs.trans ?_
  have hRoot : Real.sqrt (Real.pi*(2*X)) / C ≤ Real.sqrt (2*Real.pi) := by
    rw [show Real.pi*(2*X) = (2*Real.pi)*X by ring, Real.sqrt_mul (by positivity), mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hC).mpr (by dsimp [C]; linarith))
  have hExp : Real.exp (C*Real.log X-X/8) ≤ B := by simpa [C] using hGauss X hX
  calc
    _ = A * Real.exp 4 * Real.exp (C*Real.log X-X/8) * (Real.sqrt (Real.pi*(2*X))/C) := by
      dsimp [Cx]
      rw [Real.exp_add, show -X/8 = -(X/8) by ring, Real.exp_neg, Real.exp_sub]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hExp (by positivity)) hRoot (by positivity) (by positivity)

end CubicPerronTruncation
end

section
/-
Ported from an existing public Lean proof; the mathematics and the Lean proof are the original author's.
Original: https://github.com/ChironTheCentaur/rh-lab-zeta-second-moment/blob/02173eb934a76c5ca607a03fbc2eadef816b78fe/ZetaMomentsFC/Main.lean  (theorem RiemannZetaMoments.moment_isEquiv₁)
Original author: Sky (GitHub: ChironTheCentaur)   Licence: Apache-2.0 (LICENSE; Zeta23 parts: LICENSE.zeta23)
Submitted to lefttosolve.com by @senamakel; ported to Lean v4.33.1 / formal-conjectures 9097e2f.
Changes: the import closure of ZetaMomentsFC/Main.lean flattened into one file (each module in its own section) and
pruned to the declarations the result depends on; the copy of formal-conjectures' moment dropped in favour of the
imported one; local notations (ζ, ζ', ζ₀, Λ) expanded, the fun_prop attribute and two set_option lines removed
(one fun_prop call replaced by the explicit lemma), and API drift between Mathlib 56a00585 and the pin fixed
(Real.arctan made explicit in three lemmas, two RectangleIntegral rewrites closed with smul_add and abel).

NOTICE of the original package, retained as Apache-2.0 requires:

  ZetaSecondMoment (standalone package)
  Copyright 2026 Sky (GitHub: ChironTheCentaur)

  The original work in this package (ZetaMomentsFC/, LeanClassics/, ZetaSecondMoment.lean, check.py,
  AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

  The definition moment and the statement of moment_isEquiv₁ in ZetaMomentsFC/Main.lean are copied verbatim
  from google-deepmind/formal-conjectures (FormalConjectures/Paper/RiemannZetaMoments.lean, commit ea8e3e19),
  Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.

  Zeta23/ is a subset of zeta-23-lean, Copyright 2026 Anthropic, PBC, licensed under the Apache License,
  Version 2.0 (LICENSE.zeta23, NOTICE.zeta23), as ported to Lean v4.35.0 / Mathlib 56a005855ea1.

NOTICE.zeta23 of the original package:

  Zeta23 - a Lean 4 formalization of critical-line zero-proportion theorems
  Copyright 2026 Anthropic, PBC

  This product is licensed under the Apache License, Version 2.0 (see LICENSE).

  This product includes software derived from PrimeNumberTheoremAnd
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
  Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
  The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
  (source file, upstream commit, original copyright line) and a description of the local modifications.
  Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
  Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.
-/

-- Extracted from the merged proof of RiemannZetaMoments.moment_isEquiv-77.
-- The original notices above apply to Euler–Maclaurin and continuation.
-- This file places the extract in its own namespace and adds the connector bound.



open Complex MeasureTheory Set

end

section
open Complex MeasureTheory Set
open scoped Interval
open CubicPerronAnalytic

namespace CubicPerronEnvelope





theorem spectral_at_height (t y : ℝ) :
    (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t + y*I) = ⟨1/2-y,t⟩ := by
  apply Complex.ext <;> simp [mul_re,mul_im,sub_eq_add_neg]

theorem rotated_holomorphic {X : ℝ} (hX : 0 < X) :
    DifferentiableOn ℂ ((fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X) (Icc X (2*X) ×ℂ Icc 0 (Real.sqrt X)) := by
  let C := Real.sqrt X+1
  try dsimp only
  apply DifferentiableOn.mul
  · intro z hz
    have hi : ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z).im = z.re := by simp [ mul_im]
    have hp : 0 < z.re := hX.trans_le hz.1.1
    have hd : DifferentiableAt ℂ (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z := by
      change DifferentiableAt ℂ (fun w : ℂ => (1/2:ℂ)+I*w) z
      fun_prop
    have hsz (n : ℕ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z ≠ -2*n := by
      intro h
      have he := congrArg Complex.im h
      simp [hi,Complex.mul_im] at he
      linarith
    have hzz (n : ℕ) : 1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z ≠ -2*n := by
      intro h
      have he := congrArg Complex.im h
      simp [hi,Complex.mul_im] at he
      linarith
    have hpos₁ : Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) ≠ 0 := by
      rw [ne_eq, Gammaℝ_eq_zero_iff]
      rintro ⟨n,hn⟩
      exact hsz n (by simpa [neg_mul] using hn)
    have hpos₂ : Gammaℝ (1-(fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) ≠ 0 := by
      rw [ne_eq, Gammaℝ_eq_zero_iff]
      rintro ⟨n,hn⟩
      exact hzz n (by simpa [neg_mul] using hn)
    have hΓ (s : ℂ) (hs : Gammaℝ s ≠ 0) : DifferentiableAt ℂ Gammaℝ s := by
      simpa only [Pi.inv_def, inv_inv] using (differentiable_Gammaℝ_inv s).inv (inv_ne_zero hs)
    have hd₁ := (hΓ _ hpos₁).comp z hd
    have hd' : DifferentiableAt ℂ (fun w => 1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) w) z := by
      change DifferentiableAt ℂ (fun w : ℂ => 1-((1/2:ℂ)+I*w)) z
      fun_prop
    have hd₂ := (hΓ _ hpos₂).comp z hd'
    exact (hd₁.div hd₂ hpos₂).differentiableWithinAt
  · refine (perronIntegral_holomorphic (X := X) (C := C) (R := X/2)
      (by dsimp [C]; positivity) (by positivity)).mono ?_
    intro z hz
    exact ⟨hX.trans_le hz.1.1, by dsimp [C]; linarith [hz.2.2]⟩

theorem weighted_integrand {X t y r u : ℝ} (hX : 1 ≤ X) (ht : X ≤ t) (htX : t ≤ 2*X)
    (hy : 0 ≤ y) (hyX : y ≤ Real.sqrt X) (hr : 0 < r) (hyr : y ≤ r)
    (hrX : r ≤ Real.sqrt X+1) :
    let z : ℂ := t + y*I
    ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (r + u*I)‖ ≤
      ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r + u*I))‖^2 *
        (2 * Real.exp (2*Real.pi+6+(r-y)*Real.log X-u^2/(2*X)) / (r + |u|)) := by
  let z : ℂ := t+y*I
  let w : ℂ := r+u*I
  let x : ℂ := z / ((2*Real.pi : ℝ) : ℂ)
  have heZ : z = ⟨t,y⟩ := by apply Complex.ext <;> simp [z,mul_re,mul_im]
  have heW : w = ⟨r,u⟩ := by apply Complex.ext <;> simp [w,mul_re,mul_im]
  have heS : (1/2:ℂ)+I*z = ⟨1/2-y,t⟩ := spectral_at_height t y
  have hh := CubicPerronPhase.gaussian_weight_deformed (u := u) hX ht htX hy hyX hr hyr hrX
  have hb : ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * Complex.exp (w^2/X + w*Complex.log x) / w‖ ≤
      2 * Real.exp (2*Real.pi+6+(r-y)*Real.log X-u^2/(2*X)) / (r + |u|) := by
    try dsimp only
    rw [heS,heW]
    dsimp only [x]
    rw [heZ]
    exact hh
  change ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z w‖ ≤ ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z+w)‖^2 * _
  have hp : (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z w =
      riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z+w)^2 *
        ((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * Complex.exp (w^2/X + w*Complex.log x) / w) := by
    rw [ Complex.exp_add]
    dsimp only [x]
    ring
  rw [hp,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem connectors_uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t y a : ℝ, 2 ≤ X → X ≤ t → t ≤ 2*X →
      0 ≤ y → y ≤ Real.sqrt X → 0 < a → y ≤ a → a ≤ Real.sqrt X+1 →
      ∀ u : ℝ, |u| = X/2 →
      (∫ r in a..(Real.sqrt X+1), ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) (t+y*I) *
        (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X (t+y*I) (r+u*I)‖) ≤ M := by
  obtain ⟨B,hB,hG⟩ := CubicPerronTail.gaussian_dominates_polynomial 2 (by norm_num)
  let K := 144 * Real.exp (2*Real.pi+6)
  let M := 2*K*B
  refine ⟨M, by dsimp [M,K]; positivity, fun X t y a hX ht htX hy hyX ha hya haC u hu => ?_⟩
  let C := Real.sqrt X+1
  let z : ℂ := t+y*I
  let f (r : ℝ) := (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (r+u*I)
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hCX : C ≤ 2*X := by
    dsimp [C]
    linarith only [(Real.sqrt_le_self_iff.mpr (Or.inr hX₁)), hX₁]
  have hu₁ : -(X/2) ≤ u := (abs_le.mp hu.le).1
  have hu₂ : u ≤ X/2 := (abs_le.mp hu.le).2
  have hs (r : ℝ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I) = ⟨1/2-y+r,t+u⟩ := by
    rw [show (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z = ⟨1/2-y,t⟩ from spectral_at_height t y]
    apply Complex.ext <;> simp [mul_re,mul_im]
  have hbound (r : ℝ) (hr : r ∈ Icc a C) : ‖f r‖ ≤
      K * X * Real.exp (C*Real.log X-X/8) := by
    have hyR : y ≤ r := hya.trans hr.1
    have hr₀ := ha.trans_le hr.1
    have hRe : 1/2 ≤ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I)).re := by
      rw [hs]; change (1/2:ℝ) ≤ 1/2-y+r
      linarith
    have hIm : 1 ≤ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I)).im := by
      rw [hs]; change (1:ℝ) ≤ t+u
      linarith
    have hζ := CubicZetaGrowth.norm_zeta_le_of_half_le hRe hIm
    have hsn := Complex.norm_le_abs_re_add_abs_im ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I))
    rw [hs] at hsn
    change ‖(⟨1/2-y+r,t+u⟩:ℂ)‖ ≤ |1/2-y+r|+|t+u| at hsn
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hsn
    rw [hs] at hζ
    have hζX : ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I))‖ ≤ 6*X := by
      rw [hs]
      linarith [hr.2]
    have hζ₂ := pow_le_pow_left₀ (norm_nonneg _) hζX 2
    have hd₀ : 0 < r + |u| := by positivity
    have heU : u^2 / (2*X) = X/8 := by
      rw [← sq_abs u, hu]
      field_simp <;> norm_num
    have heE : 2*Real.pi+6+(r-y)*Real.log X-u^2/(2*X) ≤
        2*Real.pi+6+(C*Real.log X-X/8) := by
      rw [heU]
      have h' := mul_le_mul_of_nonneg_right (show r-y ≤ C by linarith [hr.2]) (Real.log_nonneg hX₁)
      linarith only [h']
    have hw := weighted_integrand (u := u) hX₁ ht htX hy hyX hr₀ hyR hr.2
    change ‖f r‖ ≤ _ at hw
    calc
      _ ≤ (6*X)^2 * (2*Real.exp (2*Real.pi+6+(C*Real.log X-X/8))/(X/2)) := by
        refine hw.trans (mul_le_mul hζ₂ ?_ (by positivity) (by positivity))
        refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr heE) (by norm_num)
        · rw [hu]
          linarith
      _ = _ := by
        dsimp [K]
        rw [Real.exp_add (2*Real.pi+6)]
        field_simp
        ring
  have hlength : |C-a| ≤ 2*X := by rw [abs_of_nonneg (sub_nonneg.mpr haC)]; linarith
  have hf : IntervalIntegrable (fun r => ‖f r‖) volume a C := by
    have hz' : z.re = t := by simp [z,mul_re]
    have hR' : X/2 < z.re := by rw [hz']; linarith
    have hD := (CubicPerronShift.perronWeight_holomorphic (X := X) (b := C) ha hR').const_mul ((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z)
    have he : MapsTo (fun r : ℝ => (r:ℂ)+u*I) (Icc a C) (Icc a C ×ℂ Icc (-(X/2)) (X/2)) := by
      intro r hr
      exact ⟨by simpa [add_re,mul_re] using hr, by simpa [add_im,mul_im] using And.intro hu₁ hu₂⟩
    have hh := (hD.continuousOn.comp
      (by fun_prop : Continuous fun r : ℝ => (r:ℂ)+u*I).continuousOn he).norm
    rw [← uIcc_of_le haC] at hh
    exact hh.intervalIntegrable
  have hI := intervalIntegral.integral_mono_on haC hf
    (intervalIntegrable_const (c := K*X*Real.exp (C*Real.log X-X/8))) hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have hGB : Real.exp ((C+2)*Real.log X-X/8) ≤ B := hG X hX₁
  change (∫ r in a..C, ‖f r‖) ≤ _
  calc
    _ ≤ K*X*Real.exp (C*Real.log X-X/8) * |C-a| := by
      rw [abs_of_nonneg (sub_nonneg.mpr haC), mul_comm]
      exact hI
    _ ≤ K*X*Real.exp (C*Real.log X-X/8) * (2*X) :=
      mul_le_mul_of_nonneg_left hlength (by positivity)
    _ = 2*K*Real.exp ((C+2)*Real.log X-X/8) := by
      rw [show (C+2)*Real.log X-X/8 = (C*Real.log X-X/8) + (Real.log X+Real.log X) by ring,
        Real.exp_add, Real.exp_add (Real.log X), Real.exp_log hX₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hGB (by positivity)

theorem displaced_envelope :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t y : ℝ, Real.exp 4 ≤ X → t ∈ Icc X (2*X) →
      y ∈ Icc 0 (Real.sqrt X) →
      let c := if y ≤ (Real.log X)⁻¹ then (Real.log X)⁻¹ else 0
      ‖(fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X (t+y*I)‖ ≤ M*(1+∫ u in -(X/2)..X/2,
        ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))‖^2/(y+c+|u|)) := by
  obtain ⟨B,hB,hCnn⟩ := connectors_uniform
  let A := 2*Real.exp (2*Real.pi+7)
  let M := A+2*B
  refine ⟨M, by dsimp [M,A]; positivity, fun X t y hX ht hy => ?_⟩
  let C := Real.sqrt X+1
  let R := X/2
  let z : ℂ := t+y*I
  let c := if y ≤ (Real.log X)⁻¹ then (Real.log X)⁻¹ else 0
  let a := y+c
  let G (w : ℂ) := (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z w
  have hX₂ : 2 ≤ X := by linarith [Real.add_one_le_exp (4:ℝ)]
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hL₄ := (Real.le_log_iff_exp_le hX₀).2 hX
  have hL : 0 < Real.log X := by linarith
  have hc₀ : 0 ≤ c := by dsimp [c]; split_ifs <;> positivity
  have hc₁ : c ≤ 1 := by
    dsimp [c]
    split_ifs
    · exact inv_le_one_of_one_le₀ (by linarith)
    · norm_num
  have hcL : c * Real.log X ≤ 1 := by
    dsimp [c]
    split_ifs
    · rw [inv_mul_cancel₀ hL.ne']
    · simp
  have ha : 0 < a := by
    by_cases hh : y ≤ (Real.log X)⁻¹
    · have hc : 0 < c := by dsimp [c]; rw [if_pos hh]; positivity
      exact add_pos_of_nonneg_of_pos hy.1 hc
    · dsimp [a]
      linarith [inv_pos.mpr hL]
  have hya : y ≤ a := by dsimp [a]; linarith
  have haC : a ≤ C := add_le_add hy.2 hc₁
  have hz : z.re = t := by simp [z,mul_re]
  have htR : R < z.re := by dsimp [R]; rw [hz]; linarith [ht.1]
  have hR : -R ≤ R := by dsimp [R]; linarith
  have hD : DifferentiableOn ℂ G (Icc a C ×ℂ Icc (-R) R) :=
    (CubicPerronShift.perronWeight_holomorphic ha htR).const_mul _
  have hmove := CubicPerronShift.vertical_integrals_difference haC hR hD
  have hHi (u : ℝ) (hu : |u| = R) :
      (∫ r in a..C, ‖G (r+u*I)‖) ≤ B :=
    hCnn X t y a hX₂ ht.1 ht.2 hy.1 hy.2 ha hya haC u hu
  let right := ∫ u : ℝ in -R..R, G (C+u*I)
  let left := ∫ u : ℝ in -R..R, G (a+u*I)
  have hdiff : ‖right-left‖ ≤ 2*B :=
    hmove.trans ((add_le_add (hHi (-R) (by rw [abs_neg,abs_of_nonneg (by dsimp [R]; positivity)]))
      (hHi R (abs_of_nonneg (by dsimp [R]; positivity)))).trans_eq (by ring))
  let J (u : ℝ) := ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))‖^2/(a+|u|)
  have hp (u : ℝ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (a+u*I) = (1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ) := by
    rw [show (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z = ⟨1/2-y,t⟩ from spectral_at_height t y]
    apply Complex.ext <;> simp [a, mul_re, mul_im] <;> ring
  have hpoint (u : ℝ) : ‖G (a+u*I)‖ ≤ A * J u := by
    have h := weighted_integrand (u := u) hX₁ ht.1 ht.2 hy.1 hy.2 ha hya haC
    have hb : 2*Real.pi+6+(a-y)*Real.log X-u^2/(2*X) ≤ 2*Real.pi+7 := by
      rw [show a-y = c by dsimp [a]; ring]
      linarith only [hcL, div_nonneg (sq_nonneg u) (show 0 ≤ 2*X by positivity)]
    change ‖G (a+u*I)‖ ≤ _ at h
    rw [hp] at h
    calc
      _ ≤ ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))‖^2 * (A/(a+|u|)) :=
        h.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
            (by norm_num)) (by positivity)) (by positivity))
      _ = _ := by dsimp [J]; ring
  have hJ (u : ℝ) : 0 ≤ J u := by dsimp [J]; positivity
  have hJint : IntervalIntegrable J volume (-R) R := by
    have hcont : ContinuousOn (fun u : ℝ => riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))) (Icc (-R) R) := by
      intro u hu
      have hne : (1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ) ≠ 1 := by
        intro he
        have him := congrArg Complex.im he
        simp [mul_im] at him
        linarith [hu.1]
      exact ((differentiableAt_riemannZeta hne).continuousAt.comp (g := riemannZeta) (x := u)
        (by fun_prop : Continuous fun u : ℝ => (1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ)).continuousAt).continuousWithinAt
    have hh : ContinuousOn J (Icc (-R) R) := by
      dsimp [J]
      exact (hcont.norm.pow 2).div (by fun_prop) (fun u _ => by positivity)
    rw [← uIcc_of_le hR] at hh
    exact hh.intervalIntegrable
  have hleft : ‖left‖ ≤ A*(∫ u in -R..R, J u) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hR
      (Filter.Eventually.of_forall (fun u _ => hpoint u)) (hJint.const_mul A)
    rw [intervalIntegral.integral_const_mul A J] at h
    exact h
  have hJ₀ : 0 ≤ ∫ u in -R..R, J u := intervalIntegral.integral_nonneg hR (fun u _ => hJ u)
  have hπ : 1 ≤ ‖(2*Real.pi : ℂ)‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hRight : (fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X z = right / (2*Real.pi) := by
    try dsimp only
    dsimp [right,G]
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    simp_rw [mul_comm I]
    rfl
  change ‖(fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X z‖ ≤ M*(1+∫ u in -R..R, J u)
  rw [hRight,norm_div]
  calc
    _ ≤ ‖right‖ := div_le_self (norm_nonneg _) hπ
    _ ≤ ‖right-left‖+‖left‖ := by
      calc ‖right‖ = ‖right-left+left‖ := by rw [sub_add_cancel]
           _ ≤ _ := norm_add_le _ _
    _ ≤ 2*B+A*(∫ u in -R..R, J u) := add_le_add hdiff hleft
    _ ≤ _ := by dsimp [M]; nlinarith only [show 0 ≤ A by dsimp [A]; positivity, hB, hJ₀, mul_nonneg hB hJ₀]

end CubicPerronEnvelope
end

section
open Complex MeasureTheory Set
open scoped ComplexConjugate
open CubicPerronAnalytic CubicPerronSeries CubicPerronEnvelope

namespace CubicPerronBottom

theorem phaseRatio_real (t : ℝ) :
    (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t = Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t) / conj (Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t)) := by
  let s := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)
  have hs : 1-s = conj s := by
    apply Complex.ext <;> simp [s,mul_re,mul_im] <;> norm_num
  have hΓ (z : ℂ) : Gammaℝ (conj z) = conj (Gammaℝ z) := by
    rw [Gammaℝ_def,Gammaℝ_def,map_mul]
    have ha : ((Real.pi:ℂ).arg) ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_pos.ne
    rw [show (conj z)/2 = conj (z/2) by simp only [map_div₀, map_ofNat],
      show -(conj z)/2 = conj (-z/2) by simp only [map_div₀, map_neg, map_ofNat],
      Complex.Gamma_conj, Complex.cpow_conj _ _ ha, Complex.conj_ofReal]
  change Gammaℝ s / Gammaℝ (1-s) = _
  rw [hs,hΓ]

theorem phaseRatio_norm_real (t : ℝ) : ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t‖ = 1 := by
  have hr : 0 < ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)).re := by
    simp [mul_re]
  have hf := Gammaℝ_ne_zero_of_re_pos hr
  rw [phaseRatio_real,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr hf)]

theorem bottom_comparison :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t : ℝ, Real.exp 4 ≤ X → t ∈ Icc X (2*X) →
      ‖(fun v : ℝ =>
          let s : ℂ := 1/2+I*v
          Gammaℝ s / conj (Gammaℝ s) *
            ∑ n ∈ Finset.range ⌊v/(2*Real.pi)⌋₊,
              ((n+1).divisors.card : ℂ) * ((n+1:ℕ):ℂ) ^ (-s)) t -
        (fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X t‖ ≤ M*Real.log X := by
  obtain ⟨A,hA,hA'⟩ := CubicPerronTruncation.perron_truncation_bound
  let B := 25 * ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  refine ⟨A+B, by positivity, fun X t hX ht => ?_⟩
  have hexp₉ : 9 ≤ Real.exp 4 := by
    have h := Real.add_one_le_exp (2:ℝ)
    rw [show (4:ℝ) = 2+2 by norm_num, Real.exp_add]
    nlinarith only [h, sq_nonneg (Real.exp 2 - 3)]
  have hX₉ := hexp₉.trans hX
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := by
    linarith [(Real.le_log_iff_exp_le hX₀).2 hX]
  have ht₀ := hX₀.trans_le ht.1
  let C := Real.sqrt X+1
  let R := X/2
  let x := t/(2*Real.pi)
  let s := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)
  let W := ∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n
  let F := (∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C+I*u)) / (2*Real.pi)
  let P := (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X C R t
  have hCx : (1/2:ℝ) < C := by dsimp [C]; linarith [Real.sqrt_nonneg X]
  have hs : s.re = 1/2 := by simp [s,mul_re]
  have hx₁ : 1 ≤ x := by
    dsimp [x]
    apply (one_le_div (by positivity)).mpr
    linarith [Real.pi_lt_four,ht.1]
  have hxX : x ≤ X := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [ht.2,Real.pi_gt_three,mul_nonneg hX₀.le (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three])]
  have htDiff : ‖F-P‖ ≤ A := by
    let J := ∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C+I*u)
    have h := hA' X t hX₁ ht.1 ht.2
    change ‖J / ((2*Real.pi : ℝ) : ℂ)-P‖ ≤ A at h
    rw [show J / ((2*Real.pi : ℝ) : ℂ) = F by
      change J / ((2*Real.pi : ℝ) : ℂ) = J / (2*Real.pi)
      push_cast <;> rfl] at h
    exact h
  have hsm := CubicSmoothingComparison.smoothing_comparison hX₉ hL hx₁ hxX hs
  have hsum := perron_full_series hX₀ hCx ht₀
  change F = _ at hsum
  have hWF : ‖W-F‖ ≤ B*Real.log X := by
    rw [hsum]
    exact hsm.trans_eq (by dsimp [B]; ring)
  have hlA : A ≤ A*Real.log X := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hA
  have hW : (fun v : ℝ =>
      let s : ℂ := 1/2+I*v
      Gammaℝ s / conj (Gammaℝ s) *
        ∑ n ∈ Finset.range ⌊v/(2*Real.pi)⌋₊,
          ((n+1).divisors.card : ℂ) * ((n+1:ℕ):ℂ) ^ (-s)) t = (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t * W := by
    rw [phaseRatio_real] <;> rfl
  rw [hW]
  change ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t * W - (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t * P‖ ≤ _
  rw [← mul_sub,norm_mul,phaseRatio_norm_real,one_mul,
    show W-P = (W-F)+(F-P) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hWF (htDiff.trans hlA)).trans_eq (by ring))

end CubicPerronBottom
end

section
open Complex Set
open scoped ComplexConjugate
open CubicPerronEnvelope

namespace CubicGaussianApproximation

theorem gaussian_approximation :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, Real.exp 4 ≤ X →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Icc X (2 * X) ×ℂ Icc 0 (Real.sqrt X)) ∧
      (∀ t ∈ Icc X (2 * X), ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t - F t‖ ≤ M * Real.log X) ∧
      (∀ t ∈ Icc X (2 * X), ∀ y ∈ Icc 0 (Real.sqrt X),
        let c := if y ≤ (Real.log X)⁻¹ then (Real.log X)⁻¹ else 0
        ‖F (t + y * I)‖ ≤ M * (1 + ∫ u in -(X / 2)..(X / 2),
          ‖riemannZeta (1 / 2 + (c : ℂ) + I * (t + u : ℝ))‖ ^ 2 / (y + c + |u|))) := by
  obtain ⟨A,hA,hbot⟩ := CubicPerronBottom.bottom_comparison
  obtain ⟨B,hB,henv⟩ := displaced_envelope
  refine ⟨A+B, by positivity, fun X hX => ⟨(fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X, ?_, ?_, ?_⟩⟩
  · exact rotated_holomorphic ((Real.exp_pos _).trans_le hX)
  · intro t ht
    have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith [Real.add_one_le_exp (4:ℝ)])
    exact (hbot X t hX ht).trans (mul_le_mul_of_nonneg_right (by linarith) hL)
  · intro t ht y hy c
    let J (u : ℝ) := ‖riemannZeta (1 / 2 + (c : ℂ) + I * (t + u : ℝ))‖ ^ 2 / (y+c+|u|)
    have hX₀ : 0 < X := (Real.exp_pos _).trans_le hX
    have hc : 0 ≤ c := by
      dsimp [c]
      split_ifs
      · have hL := (Real.le_log_iff_exp_le hX₀).2 hX
        exact inv_nonneg.mpr (by linarith)
      · exact le_rfl
    have hj (u : ℝ) : 0 ≤ J u := by dsimp [J]; positivity [hy.1]
    have hI := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (show -(X/2) ≤ X/2 by linarith) (fun u _ => hj u)
    exact (henv X t y hX ht hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

end CubicGaussianApproximation
end

end

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fdf7996af20216f61c161bde01b232c6a07427b/proofs/oeis-a136799.lean
-- The finite rectangle Cauchy formula is isolated from the Newman proof.
open Complex Real Filter Topology MeasureTheory Set Finset

namespace CubicRectCauchy

noncomputable def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, f (↑x + ↑y₁ * I)) - (∫ x : ℝ in x₁..x₂, f (↑x + ↑y₂ * I)) +
  I * (∫ y : ℝ in y₁..y₂, f (↑x₂ + ↑y * I)) - I * (∫ y : ℝ in y₁..y₂, f (↑x₁ + ↑y * I))

lemma rectInt_eq_zero_of_diff_off_singleton (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) (p : ℂ)
    (Hc : ContinuousOn f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂))
    (Hd : ∀ z ∈ (Ioo (min x₁ x₂) (max x₁ x₂) ×ℂ Ioo (min y₁ y₂) (max y₁ y₂)) \ {p},
      DifferentiableAt ℂ f z) :
    rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    (↑x₁ + ↑y₁ * I) (↑x₂ + ↑y₂ * I) {p} (Set.countable_singleton p)
    (by simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im] using Hc)
    (by simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im] using Hd)
  simpa [rectInt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, smul_eq_mul] using h

lemma integral_div_sq_add_sq (a : ℝ) (ha : 0 < a) (u v : ℝ) :
    ∫ t in u..v, a / (t ^ 2 + a ^ 2) = Real.arctan (v / a) - Real.arctan (u / a) := by
  have hderiv : ∀ t ∈ uIcc u v, HasDerivAt (fun s => Real.arctan (s / a)) (a / (t ^ 2 + a ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => s / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 := h1.arctan
    have ha0 : a ≠ 0 := ha.ne'
    have hpos : t ^ 2 + a ^ 2 ≠ 0 := by positivity
    have heq : 1 / (1 + (t / a) ^ 2) * (1 / a) = a / (t ^ 2 + a ^ 2) := by field_simp; ring
    rwa [heq] at h2
  have hcont : Continuous (fun t => a / (t ^ 2 + a ^ 2)) := by
    refine continuous_const.div (by fun_prop) (fun t => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_id_div_sq_add_sq_symm (a : ℝ) (ha : 0 < a) (R : ℝ) :
    ∫ t in (-R)..R, t / (a ^ 2 + t ^ 2) = 0 := by
  have hderiv : ∀ t ∈ uIcc (-R) R,
      HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (a ^ 2 + s ^ 2)) (t / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have hpos : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => a ^ 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
    have h2 := (h1.log hpos).const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * (2 * t / (a ^ 2 + t ^ 2)) = t / (a ^ 2 + t ^ 2) := by field_simp
    rwa [heq] at h2
  have hcont : Continuous (fun t => t / (a ^ 2 + t ^ 2)) :=
    continuous_id.div (by fun_prop) (fun t => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
  simp

lemma rectInt_inv {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectInt (fun z => z⁻¹) (-δ) R (-R) R = 2 * ↑Real.pi * I := by
  unfold rectInt
  have hne_bot : ∀ x : ℝ, (↑x + ↑(-R) * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (↑x + ↑R * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_right : ∀ y : ℝ, (↑R + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hne_left : ∀ y : ℝ, (↑(-δ) + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hint_bot : IntervalIntegrable (fun x : ℝ => (↑x + ↑(-R) * I : ℂ)⁻¹) volume (-δ) R :=
    (Continuous.inv₀ (by fun_prop) hne_bot).intervalIntegrable _ _
  have hint_top : IntervalIntegrable (fun x : ℝ => (↑x + ↑R * I : ℂ)⁻¹) volume (-δ) R :=
    (Continuous.inv₀ (by fun_prop) hne_top).intervalIntegrable _ _
  have hhoriz : (∫ x : ℝ in (-δ)..R, (↑x + ↑(-R) * I : ℂ)⁻¹) -
      (∫ x : ℝ in (-δ)..R, (↑x + ↑R * I : ℂ)⁻¹) =
      2 * I * ↑(Real.arctan 1 + Real.arctan (δ / R)) := by
    rw [← intervalIntegral.integral_sub hint_bot hint_top]
    have hfun : (fun x : ℝ => (↑x + ↑(-R) * I : ℂ)⁻¹ - (↑x + ↑R * I : ℂ)⁻¹) =
        fun x : ℝ => (2 * I) * ↑(R / (x ^ 2 + R ^ 2)) := by
      ext x
      have h1 : (↑x : ℂ) - ↑R * I ≠ 0 := by
        have := hne_bot x; push_cast at this; simpa [sub_eq_add_neg] using this
      have h2 : (↑x : ℂ) + ↑R * I ≠ 0 := hne_top x
      have hpos : (↑x : ℂ) ^ 2 + (↑R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : x ^ 2 + R ^ 2 ≠ 0)
      rw [show (↑x + ↑(-R) * I : ℂ) = ↑x - ↑R * I by push_cast; ring]
      push_cast
      field_simp [h1, h2, hpos]
      ring_nf
      simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq R hR (-δ) R, div_self hR.ne', neg_div, Real.arctan_neg, sub_neg_eq_add]
  have hright : ∫ y : ℝ in (-R)..R, (↑R + ↑y * I : ℂ)⁻¹ = ↑(2 * Real.arctan 1) := by
    have hfun : (fun y : ℝ => (↑R + ↑y * I : ℂ)⁻¹) =
        fun y : ℝ => (↑(R / (R ^ 2 + y ^ 2)) : ℂ) - I * ↑(y / (R ^ 2 + y ^ 2)) := by
      ext y
      have h1 := hne_right y
      have hpos : (↑R : ℂ) ^ 2 + (↑y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : R ^ 2 + y ^ 2 ≠ 0)
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    have hc1 : IntervalIntegrable (fun y : ℝ => (↑(R / (R ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun y => by positivity))).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun y : ℝ => I * (↑(y / (R ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) (fun y => by positivity)))).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_id_div_sq_add_sq_symm R hR R]
    have hsq : ∫ y in (-R)..R, R / (R ^ 2 + y ^ 2) = 2 * Real.arctan 1 := by
      have := integral_div_sq_add_sq R hR (-R) R
      simp_rw [add_comm (R ^ 2)]
      rw [this, div_self hR.ne', neg_div, div_self hR.ne', Real.arctan_neg]
      ring
    rw [hsq]; simp
  have hleft : ∫ y : ℝ in (-R)..R, (↑(-δ) + ↑y * I : ℂ)⁻¹ = ↑(-2 * Real.arctan (R / δ)) := by
    have hfun : (fun y : ℝ => (↑(-δ) + ↑y * I : ℂ)⁻¹) =
        fun y : ℝ => -(↑(δ / (δ ^ 2 + y ^ 2)) : ℂ) - I * ↑(y / (δ ^ 2 + y ^ 2)) := by
      ext y
      have h1 : (-↑δ : ℂ) + ↑y * I ≠ 0 := by simpa using hne_left y
      have hpos : (↑δ : ℂ) ^ 2 + (↑y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : δ ^ 2 + y ^ 2 ≠ 0)
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    have hc1 : IntervalIntegrable (fun y : ℝ => -(↑(δ / (δ ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun y => by positivity))).neg.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun y : ℝ => I * (↑(y / (δ ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) (fun y => by positivity)))).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_id_div_sq_add_sq_symm δ hδ R]
    have hsq : ∫ y in (-R)..R, δ / (δ ^ 2 + y ^ 2) = 2 * Real.arctan (R / δ) := by
      have := integral_div_sq_add_sq δ hδ (-R) R
      simp_rw [add_comm (δ ^ 2)]
      rw [this, neg_div, Real.arctan_neg]
      ring
    rw [hsq]; simp
  rw [hhoriz, hright, hleft]
  have hatan : Real.arctan (δ / R) + Real.arctan (R / δ) = Real.pi / 2 := by
    have h1 : R / δ = (δ / R)⁻¹ := by field_simp
    rw [h1, Real.arctan_inv_of_pos (div_pos hδ hR)]
    ring
  have hatan1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  calc 2 * I * (↑(Real.arctan 1) + ↑(Real.arctan (δ / R))) +
        I * (2 * ↑(Real.arctan 1)) - I * (-2 * ↑(Real.arctan (R / δ)))
      = I * (4 * ↑(Real.arctan 1) + 2 * (↑(Real.arctan (δ / R)) + ↑(Real.arctan (R / δ)))) := by ring
    _ = I * (4 * ↑(Real.pi / 4) + 2 * ↑(Real.pi / 2)) := by
        rw [hatan1, ← Complex.ofReal_add, hatan]
    _ = 2 * ↑Real.pi * I := by push_cast; ring

lemma rect_cauchy_formula_zero {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (H : ℂ → ℂ)
    (hH : ∀ z ∈ Icc (-δ) R ×ℂ Icc (-R) R, DifferentiableAt ℂ H z) :
    2 * ↑Real.pi * I * H 0 = rectInt (fun z => H z / z) (-δ) R (-R) R := by
  let K : ℂ → ℂ := fun z => if z = 0 then deriv H 0 else (H z - H 0) / z
  have hrect_eq : uIcc (-δ) R ×ℂ uIcc (-R) R = Icc (-δ) R ×ℂ Icc (-R) R := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
  have h0_mem : (0 : ℂ) ∈ Icc (-δ) R ×ℂ Icc (-R) R := by
    simp [Complex.mem_reProdIm, hδ.le, hR.le]
  have hK_cont : ContinuousOn K (uIcc (-δ) R ×ℂ uIcc (-R) R) := by
    rw [hrect_eq]
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hd : HasDerivAt H (deriv H 0) 0 := (hH 0 h0_mem).hasDerivAt
      have hlim : Tendsto (fun w => (H w - H 0) / w) (𝓝[≠] 0) (𝓝 (deriv H 0)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp hd
        refine h.congr fun w => ?_
        simp [slope_def_field]
      have hK_at : ContinuousAt K 0 := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show K 0 = deriv H 0 by simp [K] ]
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun w hw => by
          have hw0 : w ≠ 0 := hw
          simp only [K, if_neg hw0])
      exact hK_at.continuousWithinAt
    · have hcont_at : ContinuousAt (fun w => (H w - H 0) / w) z :=
        ((hH z hz).continuousAt.sub continuousAt_const).div continuousAt_id hz0
      have hK_at : ContinuousAt K z :=
        hcont_at.congr (eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => by
          have hw0 : w ≠ 0 := hw
          simp only [K, if_neg hw0])
      exact hK_at.continuousWithinAt
  have hK_diff : ∀ z ∈ (Ioo (min (-δ) R) (max (-δ) R) ×ℂ Ioo (min (-R) R) (max (-R) R)) \ {0},
      DifferentiableAt ℂ K z := by
    intro z ⟨hz, hz0⟩
    have hz_mem : z ∈ Icc (-δ) R ×ℂ Icc (-R) R := by
      rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)] at hz
      exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hd_at : DifferentiableAt ℂ (fun w => (H w - H 0) / w) z :=
      ((hH z hz_mem).sub (differentiableAt_const _)).div differentiableAt_id hz0
    exact hd_at.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => by
        have hw0 : w ≠ 0 := hw
        simp only [K, if_neg hw0])
  have hK0 : rectInt K (-δ) R (-R) R = 0 :=
    rectInt_eq_zero_of_diff_off_singleton K (-δ) R (-R) R 0 hK_cont hK_diff
  have hne_bot : ∀ x : ℝ, (↑x + ↑(-R) * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (↑x + ↑R * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_right : ∀ y : ℝ, (↑R + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hne_left : ∀ y : ℝ, (↑(-δ) + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hcontH : ContinuousOn H (Icc (-δ) R ×ℂ Icc (-R) R) :=
    fun z hz => (hH z hz).continuousAt.continuousWithinAt
  have hbot_eq : ∫ x : ℝ in (-δ)..R, K (↑x + ↑(-R) * I) =
      (∫ x : ℝ in (-δ)..R, H (↑x + ↑(-R) * I) / (↑x + ↑(-R) * I)) -
      H 0 * ∫ x : ℝ in (-δ)..R, (↑x + ↑(-R) * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun x : ℝ => H (↑x + ↑(-R) * I) / (↑x + ↑(-R) * I)) volume (-δ) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun x hx => by
        simp [Complex.mem_reProdIm, hx.1, hx.2, hR.le])).div (by fun_prop) (fun x _ => hne_bot x)
    have hc2 : IntervalIntegrable (fun x : ℝ => H 0 * (↑x + ↑(-R) * I : ℂ)⁻¹) volume (-δ) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_bot)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun x _ => by
      simp only [K, if_neg (hne_bot x)]; ring
  have htop_eq : ∫ x : ℝ in (-δ)..R, K (↑x + ↑R * I) =
      (∫ x : ℝ in (-δ)..R, H (↑x + ↑R * I) / (↑x + ↑R * I)) -
      H 0 * ∫ x : ℝ in (-δ)..R, (↑x + ↑R * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun x : ℝ => H (↑x + ↑R * I) / (↑x + ↑R * I)) volume (-δ) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun x hx => by
        simp [Complex.mem_reProdIm, hx.1, hx.2, hR.le])).div (by fun_prop) (fun x _ => hne_top x)
    have hc2 : IntervalIntegrable (fun x : ℝ => H 0 * (↑x + ↑R * I : ℂ)⁻¹) volume (-δ) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_top)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun x _ => by
      simp only [K, if_neg (hne_top x)]; ring
  have hright_eq : ∫ y : ℝ in (-R)..R, K (↑R + ↑y * I) =
      (∫ y : ℝ in (-R)..R, H (↑R + ↑y * I) / (↑R + ↑y * I)) -
      H 0 * ∫ y : ℝ in (-R)..R, (↑R + ↑y * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun y : ℝ => H (↑R + ↑y * I) / (↑R + ↑y * I)) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun y hy => by
        simp [Complex.mem_reProdIm, hy.1, hy.2]; linarith)).div (by fun_prop) (fun y _ => hne_right y)
    have hc2 : IntervalIntegrable (fun y : ℝ => H 0 * (↑R + ↑y * I : ℂ)⁻¹) volume (-R) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_right)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun y _ => by
      simp only [K, if_neg (hne_right y)]; ring
  have hleft_eq : ∫ y : ℝ in (-R)..R, K (↑(-δ) + ↑y * I) =
      (∫ y : ℝ in (-R)..R, H (↑(-δ) + ↑y * I) / (↑(-δ) + ↑y * I)) -
      H 0 * ∫ y : ℝ in (-R)..R, (↑(-δ) + ↑y * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun y : ℝ => H (↑(-δ) + ↑y * I) / (↑(-δ) + ↑y * I)) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun y hy => by
        simp [Complex.mem_reProdIm, hy.1, hy.2]; linarith)).div (by fun_prop) (fun y _ => hne_left y)
    have hc2 : IntervalIntegrable (fun y : ℝ => H 0 * (↑(-δ) + ↑y * I : ℂ)⁻¹) volume (-R) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_left)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun y _ => by
      simp only [K, if_neg (hne_left y)]; ring
  have hsplit : rectInt K (-δ) R (-R) R =
      rectInt (fun z => H z / z) (-δ) R (-R) R - H 0 * rectInt (fun z => z⁻¹) (-δ) R (-R) R := by
    unfold rectInt
    rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
    ring
  rw [hsplit, rectInt_inv hδ hR, sub_eq_zero] at hK0
  rw [hK0]; ring

end CubicRectCauchy

end

section

namespace CubicRightCauchyBound

open Complex Set MeasureTheory Filter
open scoped Interval

private theorem horiz {x y : ℝ} : (↑x + ↑y*I : ℂ).re = x ∧ (↑x+↑y*I : ℂ).im = y := by
  simp [Complex.mul_re,Complex.mul_im]

/-- A Cauchy kernel with two additional poles strictly outside the rectangle.
Only the left edge uses local mass of the boundary function. -/
theorem cauchy_square_bound {f : ℂ → ℂ} {c R M : ℝ} (hc : 0 < c) (hcR : c ≤ R)
    (hM : 0 ≤ M) (hf : ∀ z ∈ Icc (-c) R ×ℂ Icc (-R) R, DifferentiableAt ℂ f z)
    (hbound : ∀ z ∈ Icc (-c) R ×ℂ Icc (-R) R, ‖f z‖ ≤ M) :
    ‖f 0‖^2 ≤ 48*(c/R)^2*M^2 +
      64 * ∫ u in -R..R, ‖f ((-c : ℝ)+u*I)‖^2/(c+|u|) := by
  have hR : 0 < R := hc.trans_le hcR
  let H (z : ℂ) := (8*c^2 : ℝ) * f z^2/((z+(2*c : ℝ))*(z+(4*c : ℝ)))
  let G (z : ℂ) := H z/z
  let S := Icc (-c) R ×ℂ Icc (-R) R
  have hz₂ {z : ℂ} (hz : z ∈ S) : z+((2*c : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith [hz.1.1]
  have hz₄ {z : ℂ} (hz : z ∈ S) : z+((4*c : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith [hz.1.1]
  have hH : ∀ z ∈ S, DifferentiableAt ℂ H z := by
    intro z hz
    unfold H
    exact ((hf z hz).pow 2).const_mul _ |>.div (by fun_prop) (mul_ne_zero (hz₂ hz) (hz₄ hz))
  have h0 : H 0 = f 0^2 := by
    unfold H
    simp only [zero_add]
    push_cast
    have hn : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    field_simp
    ring
  have hformula := CubicRectCauchy.rect_cauchy_formula_zero hc hR H hH
  have hboundG {z : ℂ} {r : ℝ} (hr : 0 < r)
      (h₁ : r ≤ ‖z‖) (h₂ : r ≤ ‖z+(2*c:ℝ)‖) (h₃ : r ≤ ‖z+(4*c:ℝ)‖) :
      ‖G z‖ ≤ 8*c^2*‖f z‖^2/r^3 := by
    dsimp [G,H]
    rw [norm_div,norm_div,norm_mul,norm_pow,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ 8*c^2),div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul h₂ h₃ hr.le (norm_nonneg _)) h₁ hr.le (by positivity)
  let K := 8*c^2*M^2/R^3
  have hfar {z : ℂ} (hz : z ∈ S)
      (h₁ : R ≤ ‖z‖) (h₂ : R ≤ ‖z+(2*c:ℝ)‖) (h₃ : R ≤ ‖z+(4*c:ℝ)‖) : ‖G z‖ ≤ K := by
    apply (hboundG hR h₁ h₂ h₃).trans
    unfold K
    gcongr
    exact hbound z hz
  have hHi {v : ℝ} (hv : |v| = R) : ‖∫ x in (-c)..R, G (x+v*I)‖ ≤ (R+c)*K := by
    have hInt : IntervalIntegrable (fun _ : ℝ => K) volume (-c) R := intervalIntegrable_const
    have hb : -c ≤ R := by linarith
    have hn (x : ℝ) (hx : x ∈ Icc (-c) R) : ‖G (x+v*I)‖ ≤ K := by
      have hh := abs_le.mp (show |v| ≤ R by rw [hv])
      have hz : (x+v*I : ℂ) ∈ S := by exact ⟨by change (x+v*I : ℂ).re ∈ Icc (-c) R; simpa only [horiz.1] using hx,
        by change (x+v*I : ℂ).im ∈ Icc (-R) R; simpa only [horiz.2,mem_Icc] using hh⟩
      apply hfar hz
      · simpa [horiz.2,hv] using Complex.abs_im_le_norm (x+v*I)
      · simpa [horiz.2,hv] using Complex.abs_im_le_norm ((x+v*I : ℂ)+(2*c:ℝ))
      · simpa [horiz.2,hv] using Complex.abs_im_le_norm ((x+v*I : ℂ)+(4*c:ℝ))
    have h := intervalIntegral.norm_integral_le_of_norm_le hb
      (ae_of_all volume fun x hx => hn x (Ioc_subset_Icc_self hx)) hInt
    simpa [intervalIntegral.integral_const,smul_eq_mul] using h
  have hRight : ‖∫ u in -R..R, G (R+u*I)‖ ≤ (2*R)*K := by
    have hInt : IntervalIntegrable (fun _ : ℝ => K) volume (-R) R := intervalIntegrable_const
    have hb : -R ≤ R := by linarith
    have hn (u : ℝ) (hu : u ∈ Icc (-R) R) : ‖G (R+u*I)‖ ≤ K := by
      have hz : (R+u*I : ℂ) ∈ S := ⟨by change (R+u*I : ℂ).re ∈ Icc (-c) R; rw [horiz.1]; exact ⟨by linarith,le_rfl⟩,
          by change (R+u*I : ℂ).im ∈ Icc (-R) R; simpa only [horiz.2] using hu⟩
      apply hfar hz
      · simpa [horiz.1,abs_of_pos hR] using Complex.abs_re_le_norm (R+u*I)
      · have h := Complex.abs_re_le_norm ((R+u*I : ℂ)+(2*c:ℝ))
        have hp : 0 < R+2*c := by positivity
        rw [add_re,horiz.1,ofReal_re,abs_of_pos hp] at h
        linarith
      · have h := Complex.abs_re_le_norm ((R+u*I : ℂ)+(4*c:ℝ))
        have hp : 0 < R+4*c := by positivity
        rw [add_re,horiz.1,ofReal_re,abs_of_pos hp] at h
        linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le hb
      (ae_of_all volume fun u hu => hn u (Ioc_subset_Icc_self hu)) hInt
    rwa [intervalIntegral.integral_const,smul_eq_mul,show R-(-R) = 2*R by ring] at h
  let fLeft (u : ℝ) := ‖f ((-c:ℝ)+u*I)‖^2/(c+|u|)
  have hLeft : ‖∫ u in -R..R, G ((-c:ℝ)+u*I)‖ ≤ 64*(∫ u in -R..R,fLeft u) := by
    have hb : -R ≤ R := by linarith
    have hi : IntervalIntegrable fLeft volume (-R) R := by
      apply ContinuousOn.intervalIntegrable_of_Icc hb
      have hf' : ContinuousOn (fun u : ℝ => f ((-c:ℝ)+u*I)) (Icc (-R) R) := by
        have hcf : ContinuousOn f S := fun z hz => (hf z hz).continuousAt.continuousWithinAt
        apply hcf.comp (by fun_prop)
        intro u hu
        exact ⟨by change ((-c:ℝ)+u*I : ℂ).re ∈ Icc (-c) R; rw [horiz.1]; exact ⟨le_rfl,by linarith⟩,
          by change ((-c:ℝ)+u*I : ℂ).im ∈ Icc (-R) R; simpa only [horiz.2] using hu⟩
      exact (hf'.norm.pow 2).div (by fun_prop) (fun u _ => by positivity)
    have hp (u : ℝ) : ‖G ((-c:ℝ)+u*I)‖ ≤ 64*fLeft u := by
      let r := (c+|u|)/2
      let z : ℂ := ((-c:ℝ)+u*I)
      have hr : 0 < r := by dsimp [r]; positivity
      have him (a : ℝ) : |u| ≤ ‖z+(a:ℂ)‖ := by
        simpa [z, horiz.2] using Complex.abs_im_le_norm (z+(a:ℂ))
      have hre (a : ℝ) (ha : c ≤ |-c+a|) : r ≤ ‖z+(a:ℂ)‖ := by
        have he := Complex.abs_re_le_norm (z+(a:ℂ))
        rw [add_re,ofReal_re,show z.re = -c from horiz.1] at he
        dsimp [r]
        linarith [him a,ha.trans he]
      have hz : r ≤ ‖z‖ := by simpa using hre 0 (by simp [abs_of_pos hc])
      have hz2 := hre (2*c) (by rw [show -c+2*c = c by ring,abs_of_pos hc])
      have hz4 := hre (4*c) (by rw [show -c+4*c=3*c by ring,abs_of_pos (by positivity : 0 < 3*c)]; linarith)
      have he : 8*c^2*‖f z‖^2/r^3 = 64*‖f z‖^2*((c/(c+|u|))^2)/(c+|u|) := by
        dsimp [r]
        field_simp
        ring
      calc
        _ ≤ _ := hboundG hr hz hz2 hz4
        _ = _ := he
        _ ≤ _ := by
          change _ ≤ 64*(‖f z‖^2/(c+|u|))
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith [abs_nonneg u])))
    have h := intervalIntegral.norm_integral_le_of_norm_le hb
      (ae_of_all volume fun u _ => hp u) (hi.const_mul 64)
    rwa [intervalIntegral.integral_const_mul] at h
  have hn : 1 ≤ ‖(2*Real.pi*I : ℂ)‖ := by
    simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hnorm : ‖f 0‖^2 ≤ ‖CubicRectCauchy.rectInt G (-c) R (-R) R‖ := by
    rw [← hformula,h0,norm_mul,norm_pow]
    exact le_mul_of_one_le_left (by positivity) hn
  apply hnorm.trans
  unfold CubicRectCauchy.rectInt
  let lo := ∫ x in -c..R, G (x+(((-R:ℝ):ℂ))*I)
  let hi := ∫ x in -c..R, G (x+R*I)
  let right := ∫ u in -R..R, G (R+u*I)
  let left := ∫ u in -R..R, G ((-c:ℝ)+u*I)
  change ‖lo-hi+I*right-I*left‖ ≤ 48*(c/R)^2*M^2+64*(∫ u in -R..R, fLeft u)
  have hlo : ‖lo‖ ≤ (R+c)*K := hHi (v := -R) (by simp [abs_of_pos hR])
  have hhi : ‖hi‖ ≤ (R+c)*K := hHi (v := R) (abs_of_pos hR)
  have hr : ‖I*right‖ ≤ (2*R)*K := by rw [norm_mul,norm_I,one_mul]; exact hRight
  have hl : ‖I*left‖ ≤ 64*(∫ u in -R..R,fLeft u) := by rw [norm_mul,norm_I,one_mul]; exact hLeft
  have he : 6*R*K = 48*(c/R)^2*M^2 := by unfold K; field_simp; ring
  have hk : 0 ≤ K := by unfold K; positivity
  have hsum := norm_sub_le (lo-hi+I*right) (I*left)
  linarith only [hsum, norm_add_le (lo-hi) (I*right), norm_sub_le lo hi, hlo, hhi, hr, hl,
    he, mul_le_mul_of_nonneg_right hcR hk]

end CubicRightCauchyBound

end

section

namespace CubicOneInputContour

open Complex MeasureTheory Set Filter Topology
open scoped Interval ComplexConjugate

noncomputable def lineMass (t : ℝ) : ℝ := ‖riemannZeta (1/2+I*t)‖^2

def CriticalMassBound (C : ℝ) : Prop := ∀ X a b : ℝ,
    Real.exp 8 ≤ X → X/4 ≤ a → a ≤ b → b ≤ 3*X →
    (∫ t in a..b, lineMass t) ≤ C*((b-a)+X^(1/3:ℝ))*Real.log X

private theorem mass_symmetric {C X t R : ℝ} (hC : CriticalMassBound C) (hX : Real.exp 8 ≤ X)
    (hlo : X/4 ≤ t-R) (hhi : t+R ≤ 3*X) (r : ℝ) (hr : r ∈ Icc 0 R) :
    (∫ u in -r..r, lineMass (t+u)) ≤ C*X^(1/3:ℝ)*Real.log X+(2*C*Real.log X)*r := by
  have h := hC X (t-r) (t+r) hX (by linarith [hr.2]) (by linarith [hr.1]) (by linarith [hr.2])
  have he : (∫ u in -r..r, lineMass (t+u)) = ∫ v in t-r..t+r, lineMass v := by
    simpa only [add_comm t, sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_right (a := -r) (b := r) lineMass t)
  rw [he]
  linarith only [h]

private theorem lineMass_continuous : Continuous lineMass := by
  have he : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
  unfold lineMass
  simpa only [he,zero_add] using CubicEdges.zeta_square_continuous (1/2) 0 (by norm_num)

theorem shifted_square {C X t : ℝ} (hC : 0 ≤ C) (hmass : CriticalMassBound C)
    (hX : Real.exp 8 ≤ X) (ht : t ∈ Icc (X/2) (5*X/2)) :
    ‖riemannZeta ((1/2:ℂ)+((Real.log X)⁻¹:ℝ)+I*t)‖^2 ≤
      (19200+896*C)*X^(1/3:ℝ)*Real.log X^2 := by
  have hX₂ : 8 ≤ X := by linarith [Real.add_one_le_exp (8:ℝ)]
  have hX₀ : 0 < X := by linarith
  have hL : 8 ≤ Real.log X := (Real.le_log_iff_exp_le hX₀).mpr hX
  let c := (Real.log X)⁻¹
  let R := X/4
  let A := X^(1/3:ℝ)
  let f (w : ℂ) := riemannZeta ((1/2:ℂ)+(c:ℂ)+I*t+w)
  have hc : 0 < c := inv_pos.mpr (by linarith)
  have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcR : c ≤ R := by dsimp [R]; linarith
  have hA : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hcoordinates (w : ℂ) (hw : w ∈ Icc (-c) R ×ℂ Icc (-R) R) :
      let z := (1/2:ℂ)+(c:ℂ)+I*t+w
      1/2 ≤ z.re ∧ z.re ≤ X ∧ 1 ≤ z.im ∧ z.im ≤ 3*X := by
    have hre : w.re ∈ Icc (-c) R := hw.1
    have him : w.im ∈ Icc (-R) R := hw.2
    have hr : ((1/2:ℂ)+(c:ℂ)+I*t+w).re = 1/2+c+w.re := by
      norm_num [Complex.add_re,Complex.mul_re,Complex.div_re,Complex.normSq_ofNat]
    have hi : ((1/2:ℂ)+(c:ℂ)+I*t+w).im = t+w.im := by
      norm_num [Complex.add_im,Complex.mul_im,Complex.div_im]
    dsimp only
    rw [hr,hi]
    dsimp [R] at hre him
    constructor
    · linarith [hre.1]
    constructor
    · linarith [hre.2]
    constructor <;> linarith [him.1,him.2,ht.1,ht.2]
  have hdiff (w : ℂ) (hw : w ∈ Icc (-c) R ×ℂ Icc (-R) R) : DifferentiableAt ℂ f w := by
    have hw' := hcoordinates w hw
    have hn : (1/2:ℂ)+(c:ℂ)+I*t+w ≠ 1 := by
      intro he
      linarith [hw'.2.2.1, congrArg Complex.im he,one_im]
    exact (differentiableAt_riemannZeta hn).comp w (by fun_prop)
  have hbound (w : ℂ) (hw : w ∈ Icc (-c) R ×ℂ Icc (-R) R) : ‖f w‖ ≤ 5*X := by
    let z := (1/2:ℂ)+(c:ℂ)+I*t+w
    have hz := hcoordinates w hw
    have he : z = (z.re:ℂ)+(z.im:ℂ)*I := by apply Complex.ext <;> simp
    have hn : ‖z‖ ≤ 4*X := by
      have hz₀ : 0 ≤ z.re := by linarith [hz.1]
      have hz₁ : 0 ≤ z.im := by linarith [hz.2.2.1]
      have h := norm_add_le (z.re:ℂ) ((z.im:ℂ)*I)
      rw [← he] at h
      simp only [norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg hz₀,abs_of_nonneg hz₁] at h
      linarith [hz.2.1,hz.2.2.2]
    have h := CubicZetaGrowth.norm_zeta_le_of_half_le hz.1 hz.2.2.1
    change ‖riemannZeta z‖ ≤ _
    linarith only [h,hn,hX₂]
  have hcauchy := CubicRightCauchyBound.cauchy_square_bound hc hcR (show 0 ≤ 5*X by positivity) hdiff hbound
  have hJexpr (u : ℝ) : ‖f ((-c:ℝ)+u*I)‖^2 = lineMass (t+u) := by
    unfold f lineMass
    congr 3
    push_cast
    ring
  simp_rw [hJexpr] at hcauchy
  have hkernel := CubicKernel.symmetric_mass_bound (lineMass_continuous.comp (by fun_prop))
    (fun u => sq_nonneg _) hc (show 0 ≤ R by dsimp [R]; positivity)
    (show 0 ≤ C*A*Real.log X by positivity) (show 0 ≤ 2*C*Real.log X by positivity)
    (mass_symmetric hmass hX (t:=t) (R:=R) (by dsimp [R]; linarith [ht.1]) (by dsimp [R]; linarith [ht.2]))
  have hlogk : Real.log ((c+R)/c) ≤ 2*Real.log X := by
    apply le_trans _ (CubicEdges.log_kernel (by linarith) (by linarith) (show (Real.log X)⁻¹ ≤ c from le_rfl))
    apply Real.log_le_log (by dsimp [R]; positivity)
    exact div_le_div_of_nonneg_right (by dsimp [R]; linarith) hc.le
  have hr : C*A*Real.log X/c = C*A*Real.log X^2 := by dsimp [c]; rw [div_inv_eq_mul]; ring
  have hJ : (∫ u in -R..R, lineMass (t+u)/(c+|u|)) ≤ 14*C*A*Real.log X^2 := by
    change (∫ u in -R..R, lineMass (t+u)/(c+|u|)) ≤ _ at hkernel
    rw [hr] at hkernel
    have hlog := mul_le_mul_of_nonneg_left (show 1+Real.log ((c+R)/c) ≤ 3*Real.log X by linarith)
      (show 0 ≤ 2*C*Real.log X by positivity)
    nlinarith only [hkernel,hlog,mul_le_mul_of_nonneg_left hA (show 0 ≤ C*Real.log X^2 by positivity)]
  have he : 48*(c/R)^2*(5*X)^2 = 19200*c^2 := by dsimp [R]; field_simp <;> norm_num
  rw [he] at hcauchy
  have hf₀ : f 0 = riemannZeta ((1/2:ℂ)+((Real.log X)⁻¹:ℝ)+I*t) := by simp [f,c]
  rw [← hf₀]
  change ‖f 0‖^2 ≤ (19200+896*C)*A*Real.log X^2
  have hcl : c^2 ≤ A*Real.log X^2 := le_trans (pow_le_one₀ hc.le hc₁) (by
    exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith)))
  linarith only [hcauchy,hJ,mul_le_mul_of_nonneg_left hcl (by norm_num : (0:ℝ) ≤ 19200)]

private theorem displaced_kernel {C X t y : ℝ} (hC : 0 ≤ C) (hmass : CriticalMassBound C)
    (hX : Real.exp 8 ≤ X) (ht : t ∈ Icc X (2*X)) (hy : 0 ≤ y) :
    let c₀ := (Real.log X)⁻¹
    let c := if y ≤ c₀ then c₀ else 0
    let J := ∫ u in -(X/2)..X/2,
      ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))‖^2/(y+c+|u|)
    (y ≤ c₀ → J ≤ 12*(19200+896*C)*X^(1/3:ℝ)*Real.log X^3) ∧
    (c₀ < y → J ≤ 2*C*X^(1/3:ℝ)*Real.log X/y + 12*C*Real.log X^2) := by
  let c₀ := (Real.log X)⁻¹
  let c := if y ≤ c₀ then c₀ else 0
  let R := X/2
  let r := y+c
  let A := X^(1/3:ℝ)
  let K := (19200+896*C)*A*Real.log X^2
  have hX₂ : 8 ≤ X := by linarith [Real.add_one_le_exp (8:ℝ)]
  have hL : 8 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith)).mpr hX
  have hc₀ : 0 < c₀ := inv_pos.mpr (by linarith)
  have hR : 0 ≤ R := by unfold R; positivity
  let f (u : ℝ) := ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u:ℝ))‖^2
  constructor
  · intro hyc
    have hc : c = c₀ := if_pos hyc
    have hcr : c₀ ≤ r := by unfold r; linarith
    have hr : 0 < r := hc₀.trans_le hcr
    have hf : Continuous f := by
      have h₁ : (1/2+c:ℝ) < 1 := by
        have h := inv_anti₀ (by norm_num : (0:ℝ)<8) hL
        norm_num at h
        change c₀ ≤ 1/8 at h
        linarith
      have he : ((1/2+c:ℝ):ℂ) = (1/2:ℂ)+(c:ℂ) := by push_cast; ring
      simpa only [f,he] using CubicEdges.zeta_square_continuous (1/2+c) t h₁
    have hpt (u : ℝ) (hu : u ∈ Icc (-R) R) : f u ≤ K := by
      have hua : t+u ∈ Icc (X/2) (5*X/2) := by dsimp [R] at hu; constructor <;> linarith [hu.1,hu.2,ht.1,ht.2]
      simpa [f,hc,c₀,K,A] using shifted_square hC hmass hX hua
    have hmono (v : ℝ) (hv : v ∈ Icc 0 R) : (∫ u in -v..v, f u) ≤ 0+(2*K)*v := by
      have hh := intervalIntegral.integral_mono_on (μ:=volume) (show -v ≤ v by linarith [hv.1])
        (hf.intervalIntegrable _ _) (intervalIntegrable_const (c:=K))
        (fun u hu => hpt u ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.2]⟩)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hh
      linarith only [hh]
    have hj := CubicKernel.symmetric_mass_bound hf (fun _ => sq_nonneg _) hr hR (show 0 ≤ (0:ℝ) by norm_num)
      (show 0 ≤ 2*K by unfold K A; positivity) hmono
    have hlog := CubicEdges.log_kernel (by linarith) (by linarith) hcr
    have haux := mul_le_mul_of_nonneg_left (show 1+Real.log ((r+R)/r) ≤ 3*Real.log X by linarith)
      (show 0 ≤ 2*K by unfold K A; positivity)
    change (∫ u in -R..R, f u/(r+|u|)) ≤ _
    dsimp [K,A] at haux
    simp only [zero_div,zero_add] at hj
    linarith only [hj,haux]
  · intro hyc
    have hc : c = 0 := if_neg (not_le.mpr hyc)
    have hf : f = fun u => lineMass (t+u) := by funext u; simp [f,hc,lineMass]
    have hr : r = y := by simp [r,hc]
    have hj := CubicKernel.symmetric_mass_bound (lineMass_continuous.comp (by fun_prop))
      (fun u => sq_nonneg _) (hc₀.trans hyc) hR (show 0 ≤ C*A*Real.log X by unfold A; positivity)
      (show 0 ≤ 2*C*Real.log X by positivity)
      (mass_symmetric hmass hX (t:=t) (R:=R) (by dsimp [R]; linarith [ht.1])
        (by dsimp [R]; linarith [ht.2]))
    have hlog := CubicEdges.log_kernel (by linarith) (by linarith) hyc.le
    have haux := mul_le_mul_of_nonneg_left (show 1+Real.log ((y+R)/y) ≤ 3*Real.log X by linarith)
      (show 0 ≤ 2*C*Real.log X by positivity)
    change (∫ u in -R..R, f u/(r+|u|)) ≤ _
    rw [hf,hr]
    dsimp [A] at hj
    dsimp only
    simp only [div_eq_mul_inv] at hj haux ⊢
    nlinarith only [hj,haux]

noncomputable def sharpTerm (t : ℝ) : ℂ :=
  let s : ℂ := 1/2+I*t
  Gammaℝ s / conj (Gammaℝ s) * ∑ n ∈ Finset.range ⌊t/(2*Real.pi)⌋₊,
    ((n+1).divisors.card:ℂ)*((n+1:ℕ):ℂ)^(-s)

/-- The cubic estimate follows from a local second moment alone. -/
theorem cubic_from_local_mass {C : ℝ} (hC : 0 ≤ C) (hmass : CriticalMassBound C) :
    Tendsto (fun T => (∫ t in (0:ℝ)..T, (sharpTerm t^3).re)/(T*Real.log T^9)) atTop (𝓝 0) := by
  obtain ⟨G,hG,hga⟩ := CubicGaussianApproximation.gaussian_approximation
  let P := 19200+896*C
  let D := G*(1+12*C)
  let U := 1+G*(1+12*P+2*C)
  let E := G*(648+3*G^2)+((D+U)^3+8*D^3+12*U^3)
  have hP : 0 ≤ P := by unfold P; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hU : 0 < U := by unfold U; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hloc (X B : ℝ) (hX : Real.exp 8 ≤ X) (hXB : X ≤ B) (hB : B ≤ 2*X) :
      ‖∫ t in X..B, sharpTerm t^3‖ ≤ E*X*Real.log X^8 := by
    have hX₁ : 1 ≤ X := by linarith [Real.add_one_le_exp (8:ℝ)]
    have hX₀ : 0 < X := by linarith
    have hX₄ : Real.exp 4 ≤ X := (Real.exp_le_exp.mpr (by norm_num)).trans hX
    have hL : 8 ≤ Real.log X := (Real.le_log_iff_exp_le hX₀).mpr hX
    have hL₁ : 1 ≤ Real.log X := by linarith
    let V := X^(1/3:ℝ)
    have hV : 1 ≤ V := Real.one_le_rpow hX₁ (by norm_num)
    let c₀ := (Real.log X)⁻¹
    have hc₀ : 0 < c₀ := inv_pos.mpr (by linarith)
    have hcu : c₀*Real.log X = 1 := inv_mul_cancel₀ (by linarith)
    obtain ⟨F,hF,hclose,henv⟩ := hga X hX₄
    have hSub : Icc X B ⊆ Icc X (2*X) := fun t ht => ⟨ht.1,ht.2.trans hB⟩
    have hF' : DifferentiableOn ℂ F (Icc X B ×ℂ Icc 0 (Real.sqrt X)) :=
      hF.mono (fun z hz => ⟨hSub hz.1,hz.2⟩)
    have hcont : ContinuousOn (fun t : ℝ => F t) (Icc X B) := by
      apply hF'.continuousOn.comp Complex.continuous_ofReal.continuousOn
      intro t ht
      exact ⟨by simpa using ht,by simp⟩
    have hedges (t : ℝ) (ht : t ∈ Icc X B) (y : ℝ) (hy : y ∈ Ioc 0 (Real.sqrt X)) :
        ‖F (t+y*I)‖ ≤ D*Real.log X^2+min (U*V*Real.log X^3) (U*V*Real.log X^2/y) := by
      have henv' := henv t (hSub ht) y ⟨hy.1.le,hy.2⟩
      have hj := displaced_kernel hC hmass hX (hSub ht) hy.1.le
      have hun₁ : G*(1+12*P) ≤ U := by unfold U; nlinarith [mul_nonneg hG hC]
      have hun₂ : G*(2*C) ≤ U := by unfold U; nlinarith [mul_nonneg hG hP]
      have hVpow : 1 ≤ V*Real.log X^3 := one_le_mul_of_one_le_of_one_le hV (one_le_pow₀ hL₁)
      have hL₂ : 1 ≤ Real.log X^2 := one_le_pow₀ hL₁
      have hL₁₂ : Real.log X ≤ Real.log X^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hL₁ (show 0 ≤ Real.log X by positivity)]
      by_cases hh : y ≤ c₀
      · have hJ := hj.1 hh
        have hM : ‖F (t+y*I)‖ ≤ U*V*Real.log X^3 := by
          apply henv'.trans
          have hb := mul_le_mul_of_nonneg_left (add_le_add (le_rfl : (1:ℝ) ≤ 1) hJ) hG
          refine hb.trans ?_
          change G*(1+12*P*V*Real.log X^3) ≤ _
          nlinarith only [hun₁, mul_le_mul_of_nonneg_right hun₁ (show 0 ≤ V*Real.log X^3 by positivity),
            mul_le_mul_of_nonneg_left hVpow hG]
        have hmin : U*V*Real.log X^3 ≤ U*V*Real.log X^2/y := by
          apply (le_div_iff₀ hy.1).mpr
          have hc := mul_le_mul_of_nonneg_right hh (show 0 ≤ Real.log X by positivity)
          rw [hcu] at hc
          nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ U*V*Real.log X^2 by positivity)]
        exact (hM.trans (le_min le_rfl hmin)).trans (le_add_of_nonneg_left (by positivity))
      · have hh' := lt_of_not_ge hh
        have hJ := hj.2 hh'
        have hA : ‖F (t+y*I)‖ ≤ D*Real.log X^2+(G*(2*C))*V*Real.log X/y := by
          have h := henv'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ) hG)
          change ‖F (t+y*I)‖ ≤ G*(1+(2*C*V*Real.log X/y+12*C*Real.log X^2)) at h
          dsimp [D]
          simp only [div_eq_mul_inv] at h ⊢
          nlinarith only [h,mul_le_mul_of_nonneg_left hL₂ hG]
        have hML : (G*(2*C))*V*Real.log X/y ≤ U*V*Real.log X^3 := by
          apply (div_le_iff₀ hy.1).2
          have hc := mul_le_mul_of_nonneg_right hh'.le (show 0 ≤ Real.log X by positivity)
          rw [hcu] at hc
          have he : (G*(2*C))*V*Real.log X ≤ U*V*Real.log X^2 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hun₂ (by positivity)) hL₁₂
              (by positivity) (by positivity)
          have he' := mul_le_mul_of_nonneg_left hc (show 0 ≤ U*V*Real.log X^2 by positivity)
          nlinarith only [he,he']
        have hAL : (G*(2*C))*V*Real.log X/y ≤ U*V*Real.log X^2/y :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hun₂ (by positivity)) hL₁₂
            (by positivity) (by positivity)) hy.1.le
        exact hA.trans (add_le_add le_rfl (le_min hML hAL))
    have hsharp := CubicLocal.approximate_cube hX₀ hL₁ hXB hB hG hcont (fun t ht => hclose t (hSub ht))
    have hFcube := CubicLocal.contour_cube hX₁ hL₁ hXB hB hD hU hF' hedges
    let a := ∫ t in X..B, sharpTerm t^3
    let b := ∫ t : ℝ in X..B, F t^3
    change ‖a‖ ≤ _
    change ‖a-b‖ ≤ _ at hsharp
    change ‖b‖ ≤ _ at hFcube
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (by norm_num : 6 ≤ 8))
      (show 0 ≤ G*(648+3*G^2)*X by positivity)
    rw [show a = a-b+b by ring]
    have h := norm_add_le (a-b) b
    dsimp [E]
    nlinarith only [h,hsharp,hFcube,hs]
  have hiRe (a b : ℝ) : IntervalIntegrable (fun t => (sharpTerm t^3).re) volume a b :=
    CubicSharp.integrable_composition (g := fun v : ℂ => (v^3).re) (by fun_prop) a b
  have hlocRe (a b : ℝ) (ha : Real.exp 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
      ‖∫ t in a..b, (sharpTerm t^3).re‖ ≤ E*a*Real.log a^8 := by
    have hi : IntervalIntegrable (fun t => sharpTerm t^3) volume a b :=
      CubicSharp.integrable_composition (g := fun v : ℂ => v^3) (by fun_prop) a b
    have hr := Complex.reCLM.intervalIntegral_comp_comm hi
    change (∫ t in a..b, (sharpTerm t^3).re) = (∫ t in a..b, sharpTerm t^3).re at hr
    rw [hr,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hloc a b ha hab hb)
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using
    CubicAsymptotic.normalized_integral_tendsto_zero
      (show 1 ≤ Real.exp 8 by linarith [Real.add_one_le_exp (8:ℝ)]) hE hiRe hlocRe

end CubicOneInputContour

end

section

namespace CubicFirstDerivative

open Finset Complex

noncomputable def unitPhase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * I)

@[simp] theorem norm_unitPhase (x : ℝ) : ‖unitPhase x‖ = 1 := by
  simp [unitPhase, Complex.norm_exp, Complex.mul_re]

theorem unitPhase_add (x y : ℝ) : unitPhase (x + y) = unitPhase x * unitPhase y := by
  unfold unitPhase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

@[simp] theorem unitPhase_int (k : ℤ) : unitPhase k = 1 := by
  unfold unitPhase
  push_cast
  rw [show (2 * (Real.pi : ℂ) * k) * I = k * (2 * (Real.pi : ℂ) * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem unitPhase_sub (x y : ℝ) : unitPhase (x - y) * unitPhase y = unitPhase x := by
  rw [← unitPhase_add, sub_add_cancel]

private theorem sine_margin {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hx' : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  rcases le_or_gt x (1 / 2) with hm | hm
  · have hs := Real.le_sin_mul (x := 2*x) (by linarith) (by linarith)
    rw [show Real.pi / 2 * (2 * x) = Real.pi * x by ring] at hs
    linarith
  · have hs := Real.le_sin_mul (x := 2*(1-x)) (by linarith) (by linarith)
    rw [show Real.pi / 2 * (2 * (1 - x)) = Real.pi - Real.pi*x by ring,
      Real.sin_pi_sub] at hs
    linarith

noncomputable def cotPhase (x : ℝ) : ℝ := Real.cos (Real.pi*x) / Real.sin (Real.pi*x)

private theorem cotPhase_bound {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hx' : x ≤ 1 - δ) :
    |cotPhase x| ≤ (2*δ)⁻¹ := by
  have hs := sine_margin hδ hx hx'
  unfold cotPhase
  rw [abs_div, abs_of_pos (by linarith : 0 < Real.sin (Real.pi*x)), ← one_div]
  exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) (by positivity) hs

private theorem cotPhase_antitone {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1 - δ) : cotPhase y ≤ cotPhase x := by
  have hx' : 0 < Real.sin (Real.pi*x) := by linarith [sine_margin hδ hx (hxy.trans hy)]
  have hy' : 0 < Real.sin (Real.pi*y) := by linarith [sine_margin hδ (hx.trans hxy) hy]
  apply (div_le_div_iff₀ hy' hx').2
  have h := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi*y - Real.pi*x by nlinarith [Real.pi_pos])
    (show Real.pi*y - Real.pi*x ≤ Real.pi by nlinarith [Real.pi_pos])
  rw [Real.sin_sub] at h
  linarith

noncomputable def inverseIncrement (x : ℝ) : ℂ := (1 + (cotPhase x : ℂ) * I) / 2

private theorem inverseIncrement_identity {δ x : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ x) (hx' : x ≤ 1 - δ) : (1 - unitPhase x) * inverseIncrement x = 1 := by
  let a := Real.pi*x
  have hs : Real.sin a ≠ 0 := by
    change Real.sin (Real.pi*x) ≠ 0
    linarith [sine_margin hδ hx hx']
  have hsc : (Real.sin a : ℂ) ≠ 0 := by exact_mod_cast hs
  have hp : unitPhase x = (Real.cos a + (Real.sin a : ℂ)*I)^2 := by
    unfold unitPhase
    rw [show ((2 * Real.pi * x : ℝ) : ℂ)*I = (a : ℂ)*I + (a : ℂ)*I by
      unfold a
      push_cast
      ring, Complex.exp_add, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, pow_two]
  rw [hp]
  unfold inverseIncrement cotPhase
  change (1 - (Real.cos a + (Real.sin a : ℂ)*I)^2) *
    ((1 + ((Real.cos a / Real.sin a : ℝ) : ℂ)*I)/2) = 1
  rw [Complex.ofReal_div]
  field_simp [hsc]
  have htrigR := Real.sin_sq_add_cos_sq a
  have htrig : (Real.sin a : ℂ)^2 + (Real.cos a : ℂ)^2 = 1 := by exact_mod_cast htrigR
  have hI := Complex.I_sq
  linear_combination
    ((Real.sin a : ℂ)-(Real.cos a : ℂ)*I) * htrig +
    (-2*(Real.cos a : ℂ)^2*(Real.sin a : ℂ)-(Real.sin a : ℂ)^3-
      (Real.cos a : ℂ)*(Real.sin a : ℂ)^2*I) * hI

private theorem inverseIncrement_norm {δ x : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ x) (hx' : x ≤ 1 - δ) : ‖inverseIncrement x‖ ≤ (1 + (2*δ)⁻¹)/2 := by
  unfold inverseIncrement
  rw [norm_div, Complex.norm_two]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖(cotPhase x : ℂ)*I‖ := norm_add_le _ _
    _ ≤ _ := by simpa [norm_mul, Real.norm_eq_abs] using cotPhase_bound hδ hx hx'

private theorem inverseIncrement_sub_norm (x y : ℝ) :
    ‖inverseIncrement x - inverseIncrement y‖ = |cotPhase x - cotPhase y| / 2 := by
  unfold inverseIncrement
  rw [show (1 + (cotPhase x : ℂ)*I)/2 - (1 + (cotPhase y : ℂ)*I)/2 =
    ((cotPhase x : ℂ)-(cotPhase y : ℂ))*I/2 by ring, norm_div, Complex.norm_two, norm_mul,
    Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem sum_telescopes (z w : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ range (N+1), (z j-z (j+1))*w j) =
      z 0*w 0-z (N+1)*w N + ∑ j ∈ range N, z (j+1)*(w (j+1)-w j) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

private theorem sum_decrements (c : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, (c j-c (j+1)) = c 0-c N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; ring

/-- The first-derivative estimate for a finite sequence whose successive
increments are increasing and stay away from the adjacent integers. -/
theorem sum_unitPhase_le {f : ℕ → ℝ} (N : ℕ) (k : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hstrip : ∀ j ≤ N, δ ≤ f (j+1)-f j-k ∧ f (j+1)-f j-k ≤ 1-δ)
    (hmon : ∀ j < N, f (j+1)-f j ≤ f (j+2)-f (j+1)) :
    ‖∑ j ∈ range (N+1), unitPhase (f j)‖ ≤ 1+δ⁻¹ := by
  let z := fun j => unitPhase (f j)
  let d := fun j => f (j+1)-f j-k
  let w := fun j => inverseIncrement (d j)
  have hprod : ∀ j ≤ N, (z j-z (j+1))*w j = z j := by
    intro j hj
    have hd : f (j+1) = f j+d j+k := by dsimp [d]; ring
    have hz : z (j+1) = z j * unitPhase (d j) := by
      simp only [z, hd, unitPhase_add, unitPhase_int, mul_one]
    rw [hz, ← mul_one_sub, mul_assoc,
      inverseIncrement_identity hδ (hstrip j hj).1 (hstrip j hj).2, mul_one]
  have heng : (∑ j ∈ range (N+1), z j) =
      z 0*w 0-z (N+1)*w N + ∑ j ∈ range N, z (j+1)*(w (j+1)-w j) := by
    rw [← sum_telescopes]
    refine sum_congr rfl fun j hj => ?_
    exact (hprod j (Nat.lt_succ_iff.mp (mem_range.mp hj))).symm
  have hw : ∀ j ≤ N, ‖w j‖ ≤ (1+(2*δ)⁻¹)/2 := fun j hj =>
    inverseIncrement_norm hδ (hstrip j hj).1 (hstrip j hj).2
  have hvar : ∀ j < N, ‖w (j+1)-w j‖ = (cotPhase (d j)-cotPhase (d (j+1)))/2 := by
    intro j hj
    have hd : d j ≤ d (j+1) := by dsimp [d]; linarith [hmon j hj]
    have hc := cotPhase_antitone hδ (hstrip j hj.le).1 hd (hstrip (j+1) (by omega)).2
    rw [inverseIncrement_sub_norm, abs_of_nonpos (sub_nonpos.mpr hc)]
    ring
  have hbound : ∀ j ≤ N, |cotPhase (d j)| ≤ (2*δ)⁻¹ := fun j hj =>
    cotPhase_bound hδ (hstrip j hj).1 (hstrip j hj).2
  change ‖∑ j ∈ range (N+1), z j‖ ≤ _
  rw [heng]
  calc
    _ ≤ ‖z 0*w 0-z (N+1)*w N‖ + ‖∑ j ∈ range N, z (j+1)*(w (j+1)-w j)‖ :=
      norm_add_le _ _
    _ ≤ (‖w 0‖ + ‖w N‖) + ∑ j ∈ range N, ‖w (j+1)-w j‖ := by
      apply add_le_add
      · simpa [norm_mul, z] using norm_sub_le (z 0*w 0) (z (N+1)*w N)
      · simpa [norm_mul, z] using norm_sum_le (range N) (fun j => z (j+1)*(w (j+1)-w j))
    _ = (‖w 0‖ + ‖w N‖) + (cotPhase (d 0)-cotPhase (d N))/2 := by
      congr 1
      rw [← sum_decrements (fun j => cotPhase (d j)) N]
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact sum_congr rfl fun j hj => (hvar j (mem_range.mp hj)).trans (div_eq_mul_inv _ _)
    _ ≤ 1+δ⁻¹ := by
      have hinv : (2*δ)⁻¹ = δ⁻¹/2 := by field_simp
      simp only [hinv] at hw hbound
      linarith [hw 0 (by omega), hw N le_rfl, le_abs_self (cotPhase (d 0)),
        neg_abs_le (cotPhase (d N)), hbound 0 (by omega), hbound N le_rfl]

end CubicFirstDerivative

end

section

namespace CubicSecondDerivative

open Finset CubicFirstDerivative

private theorem incr_bounds {d : ℕ → ℝ} {N i j : ℕ} {lower upper : ℝ}
    (h : ∀ n < N, lower ≤ d (n+1)-d n ∧ d (n+1)-d n ≤ upper) (hij : i ≤ j) (hj : j ≤ N) :
    lower*((j : ℝ)-i) ≤ d j-d i ∧ d j-d i ≤ upper*((j : ℝ)-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    specialize ih (by omega)
    have hh := h j (by omega)
    push_cast
    constructor
    · calc
        lower * ((j : ℝ)+1-i) = lower*((j : ℝ)-i)+lower := by ring
        _ ≤ _ := by linarith [ih.1, hh.1]
    · calc
        d (j+1)-d i ≤ upper*((j : ℝ)-i)+upper := by linarith [ih.2, hh.2]
        _ = _ := by ring

private theorem mono_of_incr {d : ℕ → ℝ} {N : ℕ} {lower upper : ℝ} (hlower : 0 ≤ lower)
    (h : ∀ n < N, lower ≤ d (n+1)-d n ∧ d (n+1)-d n ≤ upper) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N) : d i ≤ d j := by
  have hd : 0 ≤ lower*((j : ℝ)-i) :=
    mul_nonneg hlower (sub_nonneg.mpr (by exact_mod_cast hij))
  linarith [(incr_bounds h hij hj).1]

private theorem bad_cell_bound {d : ℕ → ℝ} {N : ℕ} {lower upper δ : ℝ} (hlower : 0 < lower)
    (h : ∀ n < N, lower ≤ d (n+1)-d n ∧ d (n+1)-d n ≤ upper)
    (s : Finset ℕ) (k : ℤ)
    (hs : ∀ j ∈ s, j ≤ N ∧ k-δ ≤ d j ∧ d j < k+δ) (hδ : 0 < δ) :
    (s.card : ℝ) ≤ 1+2*δ/lower := by
  by_cases hsne : s.Nonempty
  · let a := s.min' hsne
    let b := s.max' hsne
    have ha : a ∈ s := min'_mem _ _
    have hb : b ∈ s := max'_mem _ _
    have hab : a ≤ b := min'_le _ _ hb
    have hsub : s ⊆ Finset.Icc a b := fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcast : (s.card : ℝ) + a ≤ (b : ℝ)+1 := by
      exact_mod_cast (show s.card + a ≤ b+1 by omega)
    have hslope := (incr_bounds h hab (hs b hb).1).1
    have hgap : (b : ℝ)-a ≤ 2*δ/lower := by
      apply (le_div_iff₀ hlower).2
      linarith [hslope, (hs a ha).2.1, (hs b hb).2.2]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hsne, card_empty, Nat.cast_zero]
    positivity

private theorem sum_Icc_to_range (f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ j ∈ range (b-a+1), f (a+j) := by
  have he : Finset.Icc a b = Finset.Ico a (b+1) := by ext j; simp only [mem_Icc, mem_Ico]; omega
  rw [he, ← Nat.Ico_zero_eq_range]
  simpa [show b-a+1+a = b+1 by omega, add_comm a] using
    (Finset.sum_Ico_add f 0 (b-a+1) a).symm

/-- The finite second-difference estimate with an explicit choice of the width
excluded around each integer. -/
theorem sum_unitPhase_le_cells (f : ℕ → ℝ) (N : ℕ) {lower upper δ : ℝ}
    (hlower : 0 < lower) (hδ : 0 < δ)
    (h : ∀ j < N, lower ≤ (f (j+2)-f (j+1))-(f (j+1)-f j) ∧
      (f (j+2)-f (j+1))-(f (j+1)-f j) ≤ upper) :
    ‖∑ j ∈ range (N+1), unitPhase (f j)‖ ≤
      (upper*N+2)*(2+δ⁻¹+2*δ/lower) := by
  classical
  let d := fun j => f (j+1)-f j
  have hmono : MonotoneOn d (Set.Iic N) := fun _ hi _ hj hij =>
    mono_of_incr hlower.le h hij hj
  let bucket : ℕ → ℤ := fun j => ⌊d j + δ⌋
  let keys := Finset.Icc (bucket 0) (bucket N)
  have hkeys : ∀ j ∈ range (N+1), bucket j ∈ keys := by
    intro j hj
    have hjN : j ≤ N := by have := mem_range.mp hj; omega
    exact mem_Icc.mpr ⟨Int.floor_mono (show d 0+δ ≤ d j+δ by linarith [hmono (Nat.zero_le N) hjN (Nat.zero_le j)]),
      Int.floor_mono (show d j+δ ≤ d N+δ by linarith [hmono hjN (show N ∈ Set.Iic N from (le_rfl : N ≤ N)) hjN])⟩
  have hkeycard : (keys.card : ℝ) ≤ upper*N+2 := by
    have hfloor : bucket 0 ≤ bucket N := (mem_Icc.mp (hkeys 0 (by simp))).2
    have hp : 0 ≤ bucket N+1-bucket 0 := by omega
    dsimp [keys]
    rw [Int.card_Icc]
    have hcast : ((bucket N+1-bucket 0).toNat : ℝ) = ((bucket N+1-bucket 0 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hp
    rw [hcast]
    push_cast
    have hu := Int.floor_le (d N + δ)
    have hl := Int.lt_floor_add_one (d 0 + δ)
    have he := (incr_bounds (d := d) h (Nat.zero_le N) (le_rfl : N ≤ N)).2
    push_cast at he
    exact le_of_lt (by dsimp [bucket]; linarith)
  have hf : ∀ k : ℤ, ‖∑ j ∈ (range (N+1)).filter (fun j => bucket j = k), unitPhase (f j)‖ ≤
      2+δ⁻¹+2*δ/lower := by
    intro k
    let s := (range (N+1)).filter (fun j => bucket j = k)
    let cutGood := (range (N+1)).filter (fun j => (k : ℝ)+δ ≤ d j ∧ d j < k+1-δ)
    let bad := s.filter (fun j => d j < k+δ)
    have hsplit : Disjoint cutGood bad := by
      refine disjoint_left.mpr fun j hj hj' => ?_
      exact (mem_filter.mp hj').2.not_ge (mem_filter.mp hj).2.1
    have hrel : ∀ j, bucket j = k ↔ (k : ℝ)-δ ≤ d j ∧ d j < k+1-δ := by
      intro j
      unfold bucket
      rw [Int.floor_eq_iff]
      constructor <;> intro ha
      · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have heq : s = cutGood ∪ bad := by
      ext j
      simp only [s, cutGood, bad, mem_union, mem_filter, hrel]
      constructor
      · rintro ⟨hj, hl, hu⟩
        by_cases hx : (k : ℝ)+δ ≤ d j
        · exact Or.inl ⟨hj, hx, hu⟩
        · exact Or.inr ⟨⟨hj, hl, hu⟩, lt_of_not_ge hx⟩
      · rintro (⟨hj, hl, hu⟩ | ⟨⟨hj, hl, hu⟩, _⟩)
        · exact ⟨hj, by linarith, hu⟩
        · exact ⟨hj, hl, hu⟩
    have hbad : (bad.card : ℝ) ≤ 1+2*δ/lower := by
      apply bad_cell_bound (d := d) hlower h bad k _ hδ
      intro j hj
      have ht := mem_filter.mp hj
      have ht' := mem_filter.mp ht.1
      exact ⟨by have := mem_range.mp ht'.1; omega, ((hrel j).mp ht'.2).1, ht.2⟩
    have hgood : ‖∑ j ∈ cutGood, unitPhase (f j)‖ ≤ 1+δ⁻¹ := by
      -- The argument with the extrema only needs the two weak margin inequalities.
      by_cases hg : cutGood.Nonempty
      · let a := cutGood.min' hg
        let b := cutGood.max' hg
        have ha : a ∈ cutGood := min'_mem _ _
        have hb : b ∈ cutGood := max'_mem _ _
        have hab : a ≤ b := min'_le _ _ hb
        have hN : b ≤ N := by have := mem_range.mp (mem_filter.mp hb).1; omega
        have he : cutGood = Finset.Icc a b := by
          ext j
          rw [mem_Icc]
          constructor
          · intro hj
            exact ⟨min'_le _ _ hj, le_max' _ _ hj⟩
          · intro hj
            have hjN := hj.2.trans hN
            exact mem_filter.mpr ⟨mem_range.mpr (by omega),
              (mem_filter.mp ha).2.1.trans (hmono (hab.trans hN) hjN hj.1),
              (hmono hjN hN hj.2).trans_lt (mem_filter.mp hb).2.2⟩
        rw [he, sum_Icc_to_range _ hab]
        apply sum_unitPhase_le (b-a) k hδ
        · intro j hj
          have hjab : a+j ∈ Finset.Icc a b := mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← he] at hjab
          have hm := (mem_filter.mp hjab).2
          simp only [← Nat.add_assoc]
          change δ ≤ d (a+j)-k ∧ d (a+j)-k ≤ 1-δ
          exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
        · intro j hj
          simp only [← Nat.add_assoc]
          change d (a+j) ≤ d (a+(j+1))
          apply hmono (show a+j ≤ N by omega) (show a+(j+1) ≤ N by omega) (by omega)
      · rw [not_nonempty_iff_eq_empty.mp hg, sum_empty, norm_zero]
        positivity
    change ‖∑ j ∈ s, unitPhase (f j)‖ ≤ _
    rw [heq, sum_union hsplit]
    have hbb : ‖∑ j ∈ bad, unitPhase (f j)‖ ≤ (bad.card : ℝ) := by
      simpa using norm_sum_le bad (fun j => unitPhase (f j))
    linarith [norm_add_le (∑ j ∈ cutGood, unitPhase (f j)) (∑ j ∈ bad, unitPhase (f j))]
  have hsum := sum_fiberwise_of_maps_to hkeys (fun j => unitPhase (f j))
  rw [← hsum]
  calc
    _ ≤ ∑ k ∈ keys, ‖∑ j ∈ (range (N+1)).filter (fun j => bucket j = k), unitPhase (f j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ keys, (2+δ⁻¹+2*δ/lower) := sum_le_sum fun k _ => hf k
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hkeycard (by positivity)

/-- Van der Corput's second derivative bound with absolute explicit constants. -/
theorem sum_unitPhase_le_secondDifference (f : ℕ → ℝ) (N : ℕ) {lower A : ℝ}
    (hlower : 0 < lower) (hA : 1 ≤ A)
    (h : ∀ j < N, lower ≤ (f (j+2)-f (j+1))-(f (j+1)-f j) ∧
      (f (j+2)-f (j+1))-(f (j+1)-f j) ≤ A*lower) :
    ‖∑ j ∈ range (N+1), unitPhase (f j)‖ ≤
      5*A*(N+1)*Real.sqrt lower+10/Real.sqrt lower := by
  have hp : 0 < Real.sqrt lower := Real.sqrt_pos_of_pos hlower
  have hsq := Real.sq_sqrt hlower.le
  by_cases hs : lower ≤ 1
  · let δ := Real.sqrt lower/2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hc : 2+δ⁻¹+2*δ/lower ≤ 5/Real.sqrt lower := by
      have h₁ : δ⁻¹ = 2/Real.sqrt lower := by dsimp [δ]; field_simp
      have h₂ : 2*δ/lower = 1/Real.sqrt lower := by
        dsimp [δ]
        field_simp
        linarith [hsq]
      rw [h₁, h₂]
      have hroot : Real.sqrt lower ≤ 1 := by simpa using Real.sqrt_le_sqrt hs
      have he : (2 : ℝ) ≤ 2/Real.sqrt lower := (le_div_iff₀ hp).2 (by linarith)
      calc
        _ = 2+3/Real.sqrt lower := by ring
        _ ≤ 2/Real.sqrt lower+3/Real.sqrt lower := by gcongr
        _ = _ := by ring
    have hh := sum_unitPhase_le_cells f N hlower hδ h
    have hn : 0 ≤ A*lower*N+2 := by positivity
    calc
      _ ≤ (A*lower*N+2)*(2+δ⁻¹+2*δ/lower) := hh
      _ ≤ (A*lower*N+2)*(5/Real.sqrt lower) := mul_le_mul_of_nonneg_left hc hn
      _ = 5*A*N*Real.sqrt lower+10/Real.sqrt lower := by
        generalize he : Real.sqrt lower = q at hp hsq ⊢
        rw [← hsq]
        field_simp
        ring
      _ ≤ _ := by gcongr; linarith
  · have hh : ‖∑ j ∈ range (N+1), unitPhase (f j)‖ ≤ (N : ℝ)+1 := by
      simpa using norm_sum_le (range (N+1)) (fun j => unitPhase (f j))
    have hroot : 1 ≤ Real.sqrt lower := by simpa using Real.sqrt_le_sqrt (le_of_not_ge hs)
    have hprod : (N : ℝ)+1 ≤ 5*A*(N+1)*Real.sqrt lower := by
      calc
        _ = 5*(1/5 : ℝ)*(N+1)*1 := by ring
        _ ≤ _ := by gcongr <;> linarith
    exact hh.trans (hprod.trans (le_add_of_nonneg_right (by positivity)))

private theorem unit_step_mean_value {f f' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ y ∈ Set.Icc x (x+1), HasDerivAt f (f' y) y) :
    ∃ c ∈ Set.Ioo x (x+1), f' c = f (x+1)-f x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f f' (show x < x+1 by linarith)
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => hf y (Set.Ioo_subset_Icc_self hy))
  exact ⟨c,hc,by simpa using he⟩

theorem second_difference_bounds {f f' f'' : ℝ → ℝ} {x lower upper : ℝ}
    (hf : ∀ y ∈ Set.Icc x (x+2), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+2), HasDerivAt f' (f'' y) y)
    (h : ∀ y ∈ Set.Icc x (x+2), lower ≤ f'' y ∧ f'' y ≤ upper) :
    lower ≤ (f (x+2)-f (x+1))-(f (x+1)-f x) ∧
      (f (x+2)-f (x+1))-(f (x+1)-f x) ≤ upper := by
  have hg (y : ℝ) (hy : y ∈ Set.Icc x (x+1)) :
      HasDerivAt (fun z => f (z+1)-f z) (f' (y+1)-f' y) y := by
    have ha : y+1 ∈ Set.Icc x (x+2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb : y ∈ Set.Icc x (x+2) := ⟨hy.1, by linarith [hy.2]⟩
    exact ((hf (y+1) ha).comp_add_const y 1).sub (hf y hb)
  obtain ⟨c,hc,he⟩ := unit_step_mean_value hg
  have haux (y : ℝ) (hy : y ∈ Set.Icc c (c+1)) : y ∈ Set.Icc x (x+2) :=
    ⟨by linarith [hy.1,hc.1], by linarith [hy.2,hc.2]⟩
  obtain ⟨d,hd,he'⟩ := unit_step_mean_value (fun y hy => hf' y (haux y hy))
  have hb := h d (haux d (Set.Ioo_subset_Icc_self hd))
  rw [he', he, show x+1+1 = x+2 by ring] at hb
  exact hb

end CubicSecondDerivative

end

section

open Finset

namespace CubicAbelWeights

private theorem sum_weighted_prefix (z : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range (N+1), (w j : ℂ) * z j) =
      (w N : ℂ) * (∑ j ∈ range (N+1), z j) +
        ∑ j ∈ range N, ((w j-w (j+1) : ℝ) : ℂ) * (∑ k ∈ range (j+1), z k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (f := fun j => (w j : ℂ)*z j), ih,
      sum_range_succ (f := fun j => ((w j-w (j+1) : ℝ) : ℂ) * (∑ k ∈ range (j+1), z k)),
      show (∑ j ∈ range (N.succ+1), z j) = (∑ j ∈ range (N+1), z j)+z (N+1) from
        sum_range_succ z (N+1)]
    push_cast
    ring

theorem norm_sum_weighted_le {z : ℕ → ℂ} {w : ℕ → ℝ} {N : ℕ} {M : ℝ}
    (hbound : ∀ j ≤ N, ‖∑ k ∈ range (j+1), z k‖ ≤ M) :
    ‖∑ j ∈ range (N+1), (w j : ℂ)*z j‖ ≤
      (|w N|+∑ j ∈ range N, |w j-w (j+1)|)*M := by
  let P (j : ℕ) := ∑ k ∈ range (j+1), z k
  rw [sum_weighted_prefix]
  change ‖(w N : ℂ) * P N + ∑ j ∈ range N, ((w j-w (j+1) : ℝ) : ℂ) * P j‖ ≤ _
  calc
    _ ≤ ‖(w N : ℂ) * P N‖ + ∑ j ∈ range N, ‖((w j-w (j+1) : ℝ) : ℂ) * P j‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ |w N| * M + ∑ j ∈ range N, |w j-w (j+1)| * M := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hbound N le_rfl) (abs_nonneg _))
        (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hbound j (mem_range.mp hj).le) (abs_nonneg _))
    _ = _ := by rw [add_mul, Finset.sum_mul]

private theorem sum_decrements (c : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, (c j-c (j+1)) = c 0-c N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; ring

/-- The total variation of the product is at most twice the product of the
individual upper bounds, even when the product itself changes direction. -/
theorem weight_product_variation {a b : ℕ → ℝ} {N : ℕ} {A B : ℝ}
    (ha : ∀ j ≤ N, 0 ≤ a j ∧ a j ≤ A) (hb : ∀ j ≤ N, 0 ≤ b j ∧ b j ≤ B)
    (ham : ∀ j < N, a (j+1) ≤ a j) (hbm : ∀ j < N, b j ≤ b (j+1)) :
    |a N*b N|+(∑ j ∈ range N, |a j*b j-a (j+1)*b (j+1)|) ≤ 3*A*B := by
  have hA : 0 ≤ A := (ha N le_rfl).1.trans (ha N le_rfl).2
  have hB : 0 ≤ B := (hb N le_rfl).1.trans (hb N le_rfl).2
  have hvar : (∑ j ∈ range N, |a j*b j-a (j+1)*b (j+1)|) ≤
      B*(a 0-a N)+A*(b N-b 0) := by
    calc
      _ ≤ ∑ j ∈ range N, (B*(a j-a (j+1))+A*(b (j+1)-b j)) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        have h₁ := ham j hj'
        have h₂ := hbm j hj'
        have he : a j*b j-a (j+1)*b (j+1) =
            (a j-a (j+1))*b j - a (j+1)*(b (j+1)-b j) := by ring
        rw [he]
        apply (abs_sub _ _).trans
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (hb j hj'.le).1),
          abs_of_nonneg (mul_nonneg (ha (j+1) (by omega)).1 (sub_nonneg.mpr h₂))]
        apply add_le_add
        · rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hb j hj'.le).2 (sub_nonneg.mpr h₁)
        · exact mul_le_mul_of_nonneg_right (ha (j+1) (by omega)).2 (sub_nonneg.mpr h₂)
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_decrements]
        simp_rw [show ∀ j, b (j+1)-b j = -(b j-b (j+1)) by intro; ring]
        rw [sum_neg_distrib, sum_decrements]
        ring
  rw [abs_of_nonneg (mul_nonneg (ha N le_rfl).1 (hb N le_rfl).1)]
  have hlim := mul_le_mul (ha N le_rfl).2 (hb N le_rfl).2 (hb N le_rfl).1 hA
  have hleft := mul_le_mul_of_nonneg_left (show a 0-a N ≤ A by linarith [ha 0 (Nat.zero_le N), (ha N le_rfl).1]) hB
  have hright := mul_le_mul_of_nonneg_left (show b N-b 0 ≤ B by linarith [(hb N le_rfl).2,(hb 0 (Nat.zero_le N)).1]) hA
  linarith

end CubicAbelWeights

end

section

namespace CubicDirichletPhase

theorem phase_hasDeriv {t h x : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (fun y : ℝ => t*(Real.log (y+h)-Real.log y))
      (t*((x+h)⁻¹-x⁻¹)) x := by
  have hp : 0 < x+h := by linarith
  have h₁ := (Real.hasDerivAt_log hp.ne').comp x ((hasDerivAt_id x).add_const h)
  simpa only [Function.comp_def,id_eq,Pi.sub_apply,mul_one] using
    (h₁.sub (Real.hasDerivAt_log hx.ne')).const_mul t

theorem phase_second_hasDeriv {t h x : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (fun y : ℝ => t*((y+h)⁻¹-y⁻¹))
      (t*((x^2)⁻¹-((x+h)^2)⁻¹)) x := by
  have hp : 0 < x+h := by linarith
  have h₁ := (hasDerivAt_inv hp.ne').comp x ((hasDerivAt_id x).add_const h)
  have h₂ := (h₁.sub (hasDerivAt_inv hx.ne')).const_mul t
  simpa only [Function.comp_def,id_eq,Pi.sub_apply,mul_one,sub_neg_eq_add,sub_eq_add_neg,
    neg_neg,add_comm] using h₂

theorem second_derivative_band {X L h x : ℝ} (hX : 0 ≤ X) (hL : 0 < L)
    (hx₁ : L ≤ x) (hx₂ : x ≤ 2*L) (hh : 0 < h) (hhx : h ≤ x/2) :
    X*h/(18*L^3) ≤ X*((x^2)⁻¹-((x+h)^2)⁻¹) ∧
      X*((x^2)⁻¹-((x+h)^2)⁻¹) ≤ 5*X*h/L^3 := by
  have hx : 0 < x := hL.trans_le hx₁
  have hp : 0 < x+h := by positivity
  have hp₁ : L ≤ x+h := le_trans hx₁ (by linarith)
  have hp₂ : x+h ≤ 3*L := by linarith
  let d := x^2*(x+h)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hD₁ : L^4 ≤ d := by
    have h₁ := pow_le_pow_left₀ hL.le hx₁ 2
    have h₂ := pow_le_pow_left₀ hL.le hp₁ 2
    dsimp [d]
    nlinarith only [mul_le_mul h₁ h₂ (sq_nonneg L) (sq_nonneg x)]
  have hD₂ : d ≤ 36*L^4 := by
    have h₁ := pow_le_pow_left₀ hx.le hx₂ 2
    have h₂ := pow_le_pow_left₀ hp.le hp₂ 2
    dsimp [d]
    nlinarith only [mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)]
  have he : X*((x^2)⁻¹-((x+h)^2)⁻¹) = (X*h*(2*x+h))/d := by
    dsimp [d]
    field_simp [hx.ne', hp.ne']
    ring
  rw [he]
  have hN₁ : X*h*(2*L) ≤ X*h*(2*x+h) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hN₂ : X*h*(2*x+h) ≤ X*h*(5*L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  constructor
  · calc
      _ = (X*h*(2*L))/(36*L^4) := by field_simp [hL.ne']; ring
      _ ≤ _ := div_le_div₀ (by positivity) hN₁ hd hD₂
  · calc
      _ ≤ (X*h*(5*L))/L^4 := div_le_div₀ (by positivity) hN₂ (by positivity) hD₁
      _ = _ := by field_simp [hL.ne']

end CubicDirichletPhase

end

section

namespace CubicLogShiftExponential

open Finset Set CubicFirstDerivative CubicSecondDerivative

noncomputable def phase (t h x : ℝ) := (t/(2*Real.pi))*(Real.log (x+h)-Real.log x)
noncomputable def rate (t h x : ℝ) := (t/(2*Real.pi))*((x+h)⁻¹-x⁻¹)
noncomputable def curvature (t h x : ℝ) := (t/(2*Real.pi))*((x^2)⁻¹-((x+h)^2)⁻¹)

theorem phase_deriv {t h x : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (phase t h) (rate t h x) x :=
  CubicDirichletPhase.phase_hasDeriv (t := t/(2*Real.pi)) hx hh

theorem rate_deriv {t h x : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (rate t h) (curvature t h x) x :=
  CubicDirichletPhase.phase_second_hasDeriv (t := t/(2*Real.pi)) hx hh

private theorem rate_bounds {T t L h x : ℝ} (hT : 0 < T) (ht : T/2 ≤ t) (ht' : t ≤ 2*T)
    (hL : 0 < L) (hx : L ≤ x) (hx' : x ≤ 4*L) (hh : 0 < h) (hh' : h ≤ L) :
    -(T*h/L^2) ≤ rate t h x ∧ rate t h x ≤ -(T*h/(320*L^2)) := by
  have hp : 0 < x := hL.trans_le hx
  have hxprod : L^2 ≤ x*(x+h) := by nlinarith only [mul_le_mul hx (show L ≤ x+h by linarith) hL.le hp.le]
  have hxprod' : x*(x+h) ≤ 20*L^2 := by
    have h := mul_le_mul hx' (show x+h ≤ 5*L by linarith) (by positivity : 0 ≤ x+h) (by positivity : 0 ≤ 4*L)
    nlinarith only [h]
  have htlo : T/16 ≤ t/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ (T/16)*(2*4) := by gcongr; exact Real.pi_lt_four.le
      _ ≤ t := by linarith
  have hthi : t/(2*Real.pi) ≤ T := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ 2*T := ht'
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three]) hT.le]
  have he : rate t h x = -((t/(2*Real.pi))*h/(x*(x+h))) := by
    unfold rate
    field_simp
    ring
  rw [he]
  constructor
  · rw [neg_le_neg_iff]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hthi hh.le) (by positivity) hxprod
  · rw [neg_le_neg_iff]
    rw [show T*h/(320*L^2) = (T/16)*h/(20*L^2) by ring]
    exact div_le_div₀ (mul_nonneg (le_trans (by positivity : 0 ≤ T/16) htlo) hh.le)
      (mul_le_mul_of_nonneg_right htlo hh.le) (by positivity) hxprod'

private theorem curvature_bounds {T t L h x : ℝ} (hT : 0 < T) (ht : T/2 ≤ t) (ht' : t ≤ 2*T)
    (hL : 0 < L) (hx : L ≤ x) (hx' : x ≤ 4*L) (hh : 0 < h) (hhx : h ≤ x/2) :
    T*h/(2304*L^3) ≤ curvature t h x ∧ curvature t h x ≤ 5*T*h/L^3 := by
  have htlo : T/16 ≤ t/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [ht, mul_le_mul_of_nonneg_left (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      (show 0 ≤ T/16 by positivity)]
  have hthi : t/(2*Real.pi) ≤ T := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [ht',mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three]) hT.le]
  have ht₀ : 0 ≤ t/(2*Real.pi) := (by positivity : 0 ≤ T/16).trans htlo
  let C := t/(2*Real.pi)
  have hscale₁ : T*h/(2304*L^3) ≤ C*h/(144*L^3) := by
    dsimp [C]
    rw [show T*h/(2304*L^3) = ((T/16)*h)/(144*L^3) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htlo hh.le) (by positivity)
  have hscale₂ : 5*C*h/L^3 ≤ 5*T*h/L^3 := by dsimp [C]; gcongr
  change _ ≤ curvature t h x ∧ curvature t h x ≤ _
  rcases le_or_gt x (2*L) with hx₂ | hx₂
  · have hp := CubicDirichletPhase.second_derivative_band ht₀ hL hx hx₂ hh hhx
    change C*h/(18*L^3) ≤ curvature t h x ∧ curvature t h x ≤ 5*C*h/L^3 at hp
    exact ⟨hscale₁.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [pow_pos hL 3] : (18:ℝ)*L^3 ≤ 144*L^3)).trans hp.1),
      hp.2.trans hscale₂⟩
  · have hp := CubicDirichletPhase.second_derivative_band ht₀ (show 0 < 2*L by positivity) hx₂.le
      (show x ≤ 2*(2*L) by linarith) hh hhx
    change C*h/(18*(2*L)^3) ≤ curvature t h x ∧ curvature t h x ≤ 5*C*h/(2*L)^3 at hp
    rw [show 18*(2*L)^3 = 144*L^3 by ring] at hp
    exact ⟨hscale₁.trans hp.1, hp.2.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr; linarith)).trans hscale₂)⟩

private theorem increment_value {t h x : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    ∃ y ∈ Set.Ioo x (x+1), phase t h (x+1)-phase t h x = rate t h y := by
  have hd {y : ℝ} (hy : y ∈ Set.Icc x (x+1)) := phase_deriv (t := t) (hx.trans_le hy.1) hh
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (phase t h) (rate t h) (show x < x+1 by linarith)
    (fun _ hy => (hd hy).continuousAt.continuousWithinAt) (fun _ hy => hd (Set.Ioo_subset_Icc_self hy))
  exact ⟨y,hy,by simpa using he.symm⟩

/-- Square-root cancellation bounds the general near-shift phase sum. -/
theorem log_shift_second {T t L h : ℝ} (hT : 0 < T) (ht : T/2 ≤ t) (ht' : t ≤ 2*T)
    (hL : 0 < L) (hh : 0 < h) (a N : ℕ) (ha : L ≤ (a : ℝ)) (hha : 2*h ≤ (a : ℝ))
    (hb : (a : ℝ)+N+1 ≤ 4*L) :
    let lower := T*h/(2304*L^3)
    ‖∑ j ∈ range (N+1), unitPhase (phase t h ((a : ℝ)+j))‖ ≤
      57600*(N+1)*Real.sqrt lower+10/Real.sqrt lower := by
  let lower := T*h/(2304*L^3)
  have hlower : 0 < lower := by dsimp [lower]; positivity
  have he (j : ℕ) (hj : j < N) : ∀ x ∈ Set.Icc ((a : ℝ)+j) ((a : ℝ)+j+2),
      lower ≤ curvature t h x ∧ curvature t h x ≤ 11520*lower := by
    intro x hx
    have hj' : (j : ℝ)+1 ≤ N := by exact_mod_cast (Nat.lt_iff_add_one_le.mp hj)
    have hp := curvature_bounds hT ht ht' hL (show L ≤ x by linarith [hx.1])
      (show x ≤ 4*L by linarith [hx.2]) hh (show h ≤ x/2 by linarith [hx.1])
    convert hp using 2
    dsimp [lower]
    ring
  have hV := sum_unitPhase_le_secondDifference (fun j => phase t h ((a : ℝ)+j)) N hlower
    (show (1:ℝ) ≤ 11520 by norm_num) (fun j hj => by
      have hp := second_difference_bounds
        (fun x hx => phase_deriv (t := t) (by linarith [hx.1] : 0 < x) hh.le)
        (fun x hx => rate_deriv (t := t) (by linarith [hx.1] : 0 < x) hh.le) (he j hj)
      push_cast
      simpa only [Nat.cast_ofNat,← add_assoc] using hp)
  simpa only [show (5:ℝ)*11520 = 57600 by norm_num] using hV

/-- For shifts below the first possible phase wrap, the first-derivative
estimate applies across the entire near-diagonal block. -/
theorem log_shift_first {T t L h : ℝ} (hT : 0 < T) (ht : T/2 ≤ t) (ht' : t ≤ 2*T)
    (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ L) (a N : ℕ) (ha : L ≤ (a : ℝ))
    (hha : 2*h ≤ (a : ℝ)) (hb : (a : ℝ)+N+1 ≤ 4*L) (hsmall : T*h/L^2 ≤ 1/2) :
    ‖∑ j ∈ range (N+1), unitPhase (phase t h ((a : ℝ)+j))‖ ≤ 1+320*L^2/(T*h) := by
  let δ := T*h/(320*L^2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmargin (j : ℕ) (hj : j ≤ N) :
      -(T*h/L^2) ≤ phase t h ((a : ℝ)+j+1)-phase t h ((a : ℝ)+j) ∧
        phase t h ((a : ℝ)+j+1)-phase t h ((a : ℝ)+j) ≤ -δ := by
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    obtain ⟨y,hy,he⟩ := increment_value (t := t) (h := h) (x := (a : ℝ)+j) (by linarith) hh.le
    rw [he]
    exact rate_bounds hT ht ht' hL (by linarith [hy.1]) (by linarith [hy.2]) hh hh'
  have hδ₁ : δ ≤ 1/2 := by
    dsimp [δ]
    calc
      _ ≤ T*h/L^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg L])
      _ ≤ _ := hsmall
  have hf (j : ℕ) (hj : j < N) : (phase t h ((a : ℝ)+j+1)-phase t h ((a : ℝ)+j)) ≤
      phase t h ((a : ℝ)+j+2)-phase t h ((a : ℝ)+j+1) := by
    have hj' : (j : ℝ)+1 ≤ N := by exact_mod_cast (Nat.lt_iff_add_one_le.mp hj)
    have hnorm {x : ℝ} (hx : x ∈ Set.Icc ((a : ℝ)+j) ((a : ℝ)+j+2)) : 0 < x :=
      by linarith [hx.1]
    have hcv (x : ℝ) (hx : x ∈ Set.Icc ((a : ℝ)+j) ((a : ℝ)+j+2)) :
        (0 : ℝ) ≤ curvature t h x ∧ curvature t h x ≤ 5*T*h/L^3 := by
      have hp := curvature_bounds hT ht ht' hL (show L ≤ x by linarith [hx.1])
        (show x ≤ 4*L by linarith [hx.2]) hh (show h ≤ x/2 by linarith [hx.1])
      exact ⟨(by positivity : 0 ≤ T*h/(2304*L^3)).trans hp.1,hp.2⟩
    have hp := second_difference_bounds (fun _ hx => phase_deriv (hnorm hx) hh.le)
      (fun _ hx => rate_deriv (hnorm hx) hh.le) hcv
    linarith [hp.1]
  have b := sum_unitPhase_le (f := fun j => phase t h ((a : ℝ)+j)) N (-1) hδ
    (fun j hj => by
      have hhj := hmargin j hj
      push_cast
      simp only [← add_assoc]
      exact ⟨by linarith [hhj.1],by linarith [hhj.2]⟩)
    (fun j hj => by push_cast; simpa only [←add_assoc,Nat.cast_ofNat] using hf j hj)
  convert b using 1
  dsimp [δ]
  field_simp

end CubicLogShiftExponential

end

section

namespace CubicGaussianShiftBlock

open Finset Complex CubicFirstDerivative CubicLogShiftExponential

noncomputable def damping (U h x : ℝ) := Real.exp (-(U^2)*(Real.log ((x+h)/x))^2/4)
noncomputable def amplitude (h x : ℝ) := (Real.sqrt (x*(x+h)))⁻¹
noncomputable def dampBound (U L h : ℝ) := Real.exp (-(U*h/(6*L))^2)

private theorem damping_le {U L h x : ℝ} (hL : 0 < L) (hx : L ≤ x) (hx' : x ≤ 2*L)
    (hh : 0 ≤ h) (hh' : h ≤ L) : damping U h x ≤ dampBound U L h := by
  have hp : 0 < x := hL.trans_le hx
  have hph : 0 < x+h := by positivity
  have hlog : h/(3*L) ≤ Real.log ((x+h)/x) := by
    have hlogineq := Real.log_le_sub_one_of_pos (div_pos hp hph)
    rw [Real.log_div hp.ne' hph.ne'] at hlogineq
    rw [Real.log_div hph.ne' hp.ne']
    calc
      _ ≤ h/(x+h) := div_le_div_of_nonneg_left hh hph (by linarith)
      _ = 1-x/(x+h) := by field_simp; ring
      _ ≤ _ := by linarith [hlogineq]
  have hs := pow_le_pow_left₀ (show 0 ≤ h/(3*L) by positivity) hlog 2
  apply Real.exp_le_exp.mpr
  have he : (U*h/(6*L))^2 = U^2*(h/(3*L))^2/4 := by ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg U)]

private theorem damping_mono {U h x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hh : 0 ≤ h) :
    damping U h x ≤ damping U h y := by
  have hy : 0 < y := hx.trans_le hxy
  have he (v : ℝ) (hv : 0 < v) : (v+h)/v = 1+h/v := by field_simp
  have hratio : (y+h)/y ≤ (x+h)/x := by
    rw [he x hx, he y hy]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hh hx hxy)
  have hn : 0 ≤ Real.log ((y+h)/y) := Real.log_nonneg (by rw [he y hy]; linarith [div_nonneg hh hy.le])
  have hlog := Real.log_le_log (by positivity : 0 < (y+h)/y) hratio
  have hd := pow_le_pow_left₀ hn hlog 2
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg U)]

private theorem amp_nonneg (h x : ℝ) : 0 ≤ amplitude h x := by unfold amplitude; positivity

private theorem amp_le {h L x : ℝ} (hL : 0 < L) (hx : L ≤ x) (hh : 0 ≤ h) : amplitude h x ≤ L⁻¹ := by
  have hp : 0 < x := hL.trans_le hx
  apply inv_anti₀ hL
  apply (Real.le_sqrt hL.le (by positivity)).mpr
  nlinarith only [mul_le_mul hx (show L ≤ x+h by linarith) hL.le hp.le]

private theorem amp_anti {h x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hh : 0 ≤ h) :
    amplitude h y ≤ amplitude h x := by
  apply inv_anti₀ (by positivity)
  exact Real.sqrt_le_sqrt (mul_le_mul hxy (by linarith) (by positivity) (hx.le.trans hxy))

noncomputable def shiftSum (U t h : ℝ) (a N : ℕ) : ℂ :=
  ∑ j ∈ range (N+1), ((amplitude h ((a:ℝ)+j)*damping U h ((a:ℝ)+j) : ℝ) : ℂ) *
    unitPhase (phase t h ((a:ℝ)+j))

private theorem shift_sum_le {U t h L : ℝ} (hL : 0 < L) (hh : 0 ≤ h) (hh' : h ≤ L)
    (a N : ℕ) (ha : L ≤ (a:ℝ)) (hb : (a:ℝ)+N ≤ 2*L) {M : ℝ} (hM : 0 ≤ M)
    (hprefix : ∀ j ≤ N, ‖∑ k ∈ range (j+1), unitPhase (phase t h ((a:ℝ)+k))‖ ≤ M) :
    ‖shiftSum U t h a N‖ ≤ 3*L⁻¹*dampBound U L h*M := by
  have hp (j : ℕ) : L ≤ (a:ℝ)+j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hp' (j : ℕ) (hj : j ≤ N) : (a:ℝ)+j ≤ 2*L := by
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
    linarith
  unfold shiftSum
  apply (CubicAbelWeights.norm_sum_weighted_le hprefix).trans
  refine mul_le_mul_of_nonneg_right
    (CubicAbelWeights.weight_product_variation
      (a := fun j => amplitude h ((a:ℝ)+j)) (b := fun j => damping U h ((a:ℝ)+j))
      (A := L⁻¹) (B := dampBound U L h) ?_ ?_ ?_ ?_) hM
  · exact fun j _ => ⟨amp_nonneg _ _, amp_le hL (hp j) hh⟩
  · exact fun j hj => ⟨Real.exp_nonneg _, damping_le hL (hp j) (hp' j hj) hh hh'⟩
  · intro j hj
    exact amp_anti (hL.trans_le (hp j)) (by push_cast; linarith) hh
  · intro j hj
    exact damping_mono (hL.trans_le (hp j)) (by push_cast; linarith) hh

theorem shift_sum_first {U T t L h : ℝ} (hT : 0 < T) (ht : T/2 ≤ t) (ht' : t ≤ 2*T)
    (hL : 1 ≤ L) (hh : 0 < h) (hh' : h ≤ L) (a N : ℕ) (ha : L ≤ (a:ℝ))
    (hha : 2*h ≤ (a : ℝ)) (hb : (a:ℝ)+N ≤ 2*L) (hs : T*h/L^2 ≤ 1/2) :
    ‖shiftSum U t h a N‖ ≤ 963*dampBound U L h*L/(T*h) := by
  have hL₀ : 0 < L := by linarith
  have hprefix : ∀ j ≤ N, ‖∑ k ∈ range (j+1), unitPhase (phase t h ((a:ℝ)+k))‖ ≤ 1+320*L^2/(T*h) := by
    intro j hj
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
    exact log_shift_first hT ht ht' hL₀ hh hh' a j ha hha (by linarith) hs
  have hb' := shift_sum_le (U:=U) hL₀ hh.le hh' a N ha hb (by positivity) hprefix
  have hq : 1 ≤ L^2/(T*h) := by
    apply (le_div_iff₀ (by positivity)).2
    have he := (div_le_iff₀ (by positivity : 0 < L^2)).1 hs
    nlinarith only [he,sq_nonneg L]
  have hc : 1+320*L^2/(T*h) ≤ 321*L^2/(T*h) := by
    calc
      _ ≤ L^2/(T*h)+320*L^2/(T*h) := add_le_add hq le_rfl
      _ = _ := by ring
  calc
    _ ≤ _ := hb'
    _ ≤ 3*L⁻¹*dampBound U L h*(321*L^2/(T*h)) :=
      mul_le_mul_of_nonneg_left hc (by unfold dampBound; positivity)
    _ = _ := by field_simp; ring

theorem shift_sum_second {U T t L h : ℝ} (hT : 0 < T) (ht : T/2 ≤ t) (ht' : t ≤ 2*T)
    (hL : 1 ≤ L) (hh : 0 < h) (hh' : h ≤ L) (a N : ℕ) (ha : L ≤ (a:ℝ))
    (hha : 2*h ≤ (a : ℝ)) (hb : (a:ℝ)+N ≤ 2*L) :
    ‖shiftSum U t h a N‖ ≤ 10000*dampBound U L h/L *
      (Real.sqrt (T/L)*Real.sqrt h +(L*Real.sqrt L/Real.sqrt T)*h^(-1/2:ℝ)) := by
  have hL₀ : 0 < L := by linarith
  let q := Real.sqrt (T*h/(2304*L^3))
  have hq : 0 < q := by dsimp [q]; positivity
  have hprefix : ∀ j ≤ N, ‖∑ k ∈ range (j+1), unitPhase (phase t h ((a:ℝ)+k))‖ ≤
      115200*L*q+10/q := by
    intro j hj
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
    have hz := log_shift_second hT ht ht' hL₀ hh a j ha hha (by linarith)
    dsimp only at hz
    apply hz.trans
    have hn : (j:ℝ)+1 ≤ 2*L := by linarith
    change 57600*((j:ℝ)+1)*q+10/q ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hn hq.le]
  have hb' := shift_sum_le (U:=U) hL₀ hh.le hh' a N ha hb (by positivity) hprefix
  let A := Real.sqrt (T/L)*Real.sqrt h
  let B := (L*Real.sqrt L/Real.sqrt T)*h^(-1/2:ℝ)
  have hdecomp : q = A/(48*L) := by
    unfold q A
    have he : T*h/(2304*L^3) = ((T/L)*h)/((48*L)^2) := by field_simp; ring
    rw [he,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hinv : q⁻¹ = 48*B := by
    unfold q B
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul hT.le,
      show 2304*L^3 = ((48*L)^2)*L by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
      inv_div, show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg hh.le,← Real.sqrt_eq_rpow]
    ring
  change ‖shiftSum U t h a N‖ ≤ 10000*dampBound U L h/L*(A+B)
  apply hb'.trans
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ dampBound U L h/L := by unfold dampBound; positivity
  have hx : 115200*L*q+10/q = 2400*A+480*B := by
    rw [div_eq_mul_inv,hinv,hdecomp]
    field_simp
    ring
  rw [hx]
  calc
    _ = (dampBound U L h/L)*(7200*A+1440*B) := by ring
    _ ≤ (dampBound U L h/L)*(10000*(A+B)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

end CubicGaussianShiftBlock

end

section

open Set MeasureTheory
open Finset (range sum_le_sum mul_sum)

namespace CubicGaussianSumBounds

private theorem sum_antitone_le_integral {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) (hf : AntitoneOn f (Ioi 0))
    (hn : ∀ x ∈ Ioi 0, 0 ≤ f x) (N : ℕ) :
    ∑ j ∈ range N, f ((j : ℝ)+1) ≤ ∫ x in Ioi 0, f x := by
  have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hi.mono_set (fun _ hx => ha.trans_lt hx.1)
  have hpartial (M : ℕ) : (∑ j ∈ range M, f ((j : ℝ)+1)) ≤ ∫ x in (0:ℝ)..(M:ℝ), f x := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ,
        ← intervalIntegral.integral_add_adjacent_intervals (hint (by norm_num) (by positivity : 0 ≤ (M:ℝ)))
          (hint (by positivity : 0 ≤ (M:ℝ)) (by linarith : (M:ℝ) ≤ (M:ℝ)+1))]
      apply add_le_add ih
      have hp : (∫ x in (M:ℝ)..(M:ℝ)+1, f ((M:ℝ)+1)) ≤ ∫ x in (M:ℝ)..(M:ℝ)+1, f x := by
        rw [intervalIntegral.integral_of_le (by linarith : (M:ℝ) ≤ (M:ℝ)+1),
          intervalIntegral.integral_of_le (by linarith : (M:ℝ) ≤ (M:ℝ)+1)]
        have hsub : Ioc (M : ℝ) ((M:ℝ)+1) ⊆ Ioi 0 := fun _ hx =>
          (Nat.cast_nonneg M).trans_lt hx.1
        refine setIntegral_mono_on (integrableOn_const (C := f ((M:ℝ)+1)) (by simp [Real.volume_Ioc]))
          (hi.mono_set hsub) measurableSet_Ioc ?_
        intro x hx
        exact hf (hsub hx) (show (M:ℝ)+1 ∈ Ioi 0 from by change 0 < (M:ℝ)+1; positivity) hx.2
      simpa using hp
  apply (hpartial N).trans
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ (N:ℝ))]
  exact setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi hn)
    (Filter.Eventually.of_forall (fun _ hx => hx.1))

/-- The singularity at zero is integrable. The sum starts at one. -/
theorem gaussian_sum_inverse_sqrt {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ j ∈ range N, ((j : ℝ)+1)^(-1/2 : ℝ)*Real.exp (-(a*((j:ℝ)+1))^2) ≤
      (Real.Gamma (1/4)/2) * a^(-1/2 : ℝ) := by
  let f (x : ℝ) := x^(-1/2 : ℝ)*Real.exp (-(a*x)^2)
  have he (x : ℝ) : f x = x^(-1/2 : ℝ)*Real.exp (-(a^2)*x^2) := by
    dsimp [f]
    rw [show -(a*x)^2 = -(a^2)*x^2 by ring]
  have hi : IntegrableOn f (Ioi 0) := by
    rw [show f = _ from funext he]
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (by norm_num)
  have hm : AntitoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    have hax : 0 ≤ a*x := mul_nonneg ha.le hx.le
    have hay : 0 ≤ a*y := mul_nonneg ha.le hy.le
    have h := pow_le_pow_left₀ hax (mul_le_mul_of_nonneg_left hxy ha.le) 2
    dsimp [f]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num))
      (Real.exp_le_exp.mpr (neg_le_neg h)) (Real.exp_nonneg _) (Real.rpow_nonneg hx.le _)
  have hfn : ∀ x ∈ Ioi 0, 0 ≤ f x := by intro x hx; dsimp [f]; exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _)
  refine (sum_antitone_le_integral hi hm hfn N).trans_eq ?_
  simp_rw [he]
  simp only [← Real.rpow_natCast, Nat.cast_ofNat]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
    (by norm_num : (-1:ℝ) < -1/2) (show 0 < a^(2:ℝ) by positivity)]
  rw [← Real.rpow_mul ha.le]
  norm_num
  ring

theorem self_mul_exp_neg_sq_half_le_one {y : ℝ} :
    y*Real.exp (-y^2/2) ≤ 1 := by
  have hb : y ≤ Real.exp (y^2/2) := by linarith [Real.add_one_le_exp (y^2/2),sq_nonneg (y-1)]
  have he : Real.exp (-y^2/2) = (Real.exp (y^2/2))⁻¹ := by rw [show -y^2/2 = -(y^2/2) by ring,Real.exp_neg]
  rw [he,← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hb

theorem gaussian_sum_sqrt {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ j ∈ range N, ((j : ℝ)+1)^(1/2 : ℝ)*Real.exp (-(a*((j:ℝ)+1))^2) ≤
      ((Real.Gamma (1/4)/2) * Real.sqrt 2 ^ (1/2 : ℝ)) * a^(-3/2 : ℝ) := by
  let b := a/Real.sqrt 2
  have hs : 0 < Real.sqrt 2 := by positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound (x : ℝ) (hx : 0 < x) : x^(1/2 : ℝ)*Real.exp (-(a*x)^2) ≤
      a⁻¹*(x^(-1/2 : ℝ)*Real.exp (-(b*x)^2)) := by
    have hf := self_mul_exp_neg_sq_half_le_one (y := a*x)
    have hb2 : (b*x)^2 = (a*x)^2/2 := by
      dsimp [b]
      rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt (by norm_num)]
    have hpow : x^(1/2 : ℝ) = x^(-1/2 : ℝ)*x := by
      calc
        _ = x^((-1/2 : ℝ)+1) := by norm_num
        _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]
    rw [hpow, hb2, show -(a*x)^2 = -(a*x)^2/2 + -(a*x)^2/2 by ring, Real.exp_add]
    calc
      _ = (a*x*Real.exp (-(a*x)^2/2)) * (a⁻¹*(x^(-1/2 : ℝ)*Real.exp (-(a*x)^2/2))) := by
        field_simp
      _ ≤ _ := by
        simpa [neg_div] using mul_le_mul_of_nonneg_right hf (show 0 ≤ a⁻¹*(x^(-1/2 : ℝ)*Real.exp (-(a*x)^2/2)) by positivity)
  calc
    _ ≤ ∑ j ∈ range N, a⁻¹*(((j:ℝ)+1)^(-1/2:ℝ)*Real.exp (-(b*((j:ℝ)+1))^2)) :=
      sum_le_sum fun j _ => hbound _ (by positivity)
    _ ≤ a⁻¹*((Real.Gamma (1/4)/2)*b^(-1/2 : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (gaussian_sum_inverse_sqrt hb N) (inv_nonneg.mpr ha.le)
    _ = _ := by
      dsimp [b]
      rw [Real.div_rpow ha.le hs.le, show ((-1/2 : ℝ)) = -(1/2) by ring, Real.rpow_neg hs.le, div_inv_eq_mul]
      rw [show a⁻¹*(Real.Gamma (1/4)/2*(a^(-(1/2):ℝ)*Real.sqrt 2^(1/2:ℝ))) =
        (Real.Gamma (1/4)/2*Real.sqrt 2^(1/2:ℝ))*(a^(-(1/2):ℝ)*a⁻¹) by ring,
        ← Real.rpow_neg_one, ← Real.rpow_add ha]
      norm_num

end CubicGaussianSumBounds

end

section

namespace CubicShiftMass

open Finset CubicGaussianShiftBlock CubicGaussianSumBounds

private theorem inv_range_le_log (L : ℕ) :
    ∑ j ∈ range L, (((j : ℝ)+1)⁻¹) ≤ 1+Real.log L := by
  have he : (∑ j ∈ range L, (((j : ℝ)+1)⁻¹)) = (harmonic L : ℝ) := by
    induction L with
    | zero => simp
    | succ L ih => rw [sum_range_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih]; push_cast; rfl
  rw [he]
  exact harmonic_le_one_add_log L

private theorem half_tail {U L h : ℝ} (hU : 0 < U) (hL : 0 < L) (hh : 0 < h)
    (hbig : 1/2 < U^3*h/L^2) :
    dampBound U L h ≤ Real.exp (-(L/(24*U^2))^2) * Real.exp (-(U*h/(12*L))^2) := by
  have he : L/(24*U^2) ≤ U*h/(12*L) := by
    apply (le_div_iff₀ (by positivity : 0 < 12*L)).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 24*U^2)).2
    have h := (lt_div_iff₀ (by positivity : 0 < L^2)).1 hbig
    nlinarith only [h]
  have hh₂ := pow_le_pow_left₀ (show 0 ≤ L/(24*U^2) by positivity) he 2
  unfold dampBound
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [show U*h/(6*L) = 2*(U*h/(12*L)) by ring]
  nlinarith only [hh₂, sq_nonneg (U*h/(12*L))]

private theorem scale_factors {U L : ℝ} (hU : 0 < U) (hL : 0 < L) :
    let a := U/(12*L)
    Real.sqrt (U^3/L)*a^(-3/2:ℝ)/L = 12*Real.sqrt 12 ∧
      ((L*Real.sqrt L)/Real.sqrt (U^3))*a^(-1/2:ℝ)/L = Real.sqrt 12*(L/U^2) := by
  let a := U/(12*L)
  have ha : 0 < a := by dsimp [a]; positivity
  have hUL : Real.sqrt ((12:ℝ)*L) = Real.sqrt 12*Real.sqrt L := Real.sqrt_mul (by norm_num) _
  have h₁ : a^(-1/2:ℝ) = Real.sqrt 12*Real.sqrt L/Real.sqrt U := by
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg ha.le,← Real.sqrt_eq_rpow]
    dsimp [a]
    rw [Real.sqrt_div hU.le, hUL, inv_div]
  have h₂ : a^(-3/2:ℝ) = a^(-1/2:ℝ) * (12*L/U) := by
    rw [show (-3/2:ℝ) = -1/2 + -1 by norm_num, Real.rpow_add ha, Real.rpow_neg_one]
    simp [a,inv_div]
  have h₃ : Real.sqrt (U^3) = U*Real.sqrt U := by
    rw [pow_succ,Real.sqrt_mul (sq_nonneg U),Real.sqrt_sq hU.le]
  have h₄ : Real.sqrt (U^3/L) = U*Real.sqrt U/Real.sqrt L := by
    rw [Real.sqrt_div (by positivity), h₃]
  change Real.sqrt (U^3/L)*a^(-3/2:ℝ)/L = 12*Real.sqrt 12 ∧
      ((L*Real.sqrt L)/Real.sqrt (U^3))*a^(-1/2:ℝ)/L = Real.sqrt 12*(L/U^2)
  rw [h₂,h₁,h₃,h₄]
  have hz₁ : Real.sqrt U ≠ 0 := (Real.sqrt_pos_of_pos hU).ne'
  have hz₂ : Real.sqrt L ≠ 0 := (Real.sqrt_pos_of_pos hL).ne'
  constructor
  · field_simp
  · field_simp
    nlinarith only [Real.sq_sqrt hU.le, Real.sq_sqrt hL.le]

/-- Summing the first- and second-derivative bounds at the window size `U`,
where the ordinate is of scale `U^3`.  The first-derivative contribution is
proportional to the block length and can therefore be summed geometrically. -/
theorem mass_of_shift_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ) (L : ℕ) (F : ℕ → ℂ),
    0 < U → 1 ≤ L →
    (∀ j < L, U^3*((j:ℝ)+1)/(L:ℝ)^2 ≤ 1/2 →
      ‖F j‖ ≤ 963*dampBound U L ((j:ℝ)+1)*(L:ℝ)/(U^3*((j:ℝ)+1))) →
    (∀ j < L, ‖F j‖ ≤ 10000*dampBound U L ((j:ℝ)+1)/(L:ℝ) *
      (Real.sqrt (U^3/(L:ℝ))*Real.sqrt ((j:ℝ)+1) +
        ((L:ℝ)*Real.sqrt L/Real.sqrt (U^3))*((j:ℝ)+1)^(-1/2:ℝ))) →
    (∑ j ∈ range L, ‖F j‖) ≤ C*(1+(L:ℝ)/U^3*(1+Real.log L)) := by
  let C₀ := Real.Gamma (1/4)/2
  let C₁ := C₀ * Real.sqrt 2^(1/2:ℝ)
  let C₂ := 10000*(12*Real.sqrt 12*C₁+24*Real.sqrt 12*C₀)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact div_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (by norm_num)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨963+C₂,by positivity,?_⟩
  intro U L F hU hL hfirst hsecond
  have hL₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0:ℝ) < L := by linarith
  let a := U/(12*(L:ℝ))
  let q := (L:ℝ)/(24*U^2)
  let A := Real.sqrt (U^3/(L:ℝ))
  let B := (L:ℝ)*Real.sqrt L/Real.sqrt (U^3)
  let w₁ (j : ℕ) := (963*(L:ℝ)/U^3)*(((j:ℝ)+1)⁻¹)
  let w₂ (j : ℕ) := (10000/(L:ℝ))*Real.exp (-q^2)*
      (A*(((j:ℝ)+1)^(1/2:ℝ)*Real.exp (-(a*((j:ℝ)+1))^2))+
       B*(((j:ℝ)+1)^(-1/2:ℝ)*Real.exp (-(a*((j:ℝ)+1))^2)))
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h₁ (j : ℕ) : 0 ≤ w₁ j := by dsimp [w₁]; positivity
  have h₂ (j : ℕ) : 0 ≤ w₂ j := by dsimp [w₂]; positivity
  have hpt : ∀ j < L, ‖F j‖ ≤ w₁ j+w₂ j := by
    intro j hj
    let h : ℝ := (j:ℝ)+1
    have hh : 0 < h := by dsimp [h]; positivity
    by_cases hs : U^3*h/(L:ℝ)^2 ≤ 1/2
    · have hc : dampBound U L h ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (U*h/(6*(L:ℝ)))])
      refine (hfirst j hj hs).trans ((?_ : 963*dampBound U L h*(L:ℝ)/(U^3*h) ≤ w₁ j).trans (le_add_of_nonneg_right (h₂ j)))
      calc
        _ ≤ 963*1*(L:ℝ)/(U^3*h) := by gcongr
        _ = _ := by dsimp [w₁,h]; field_simp
    · have he := half_tail hU hL₀ hh (lt_of_not_ge hs)
      refine (hsecond j hj).trans ((?_ : 10000*dampBound U L h/(L:ℝ)*(A*Real.sqrt h+B*h^(-1/2:ℝ)) ≤ w₂ j).trans
        (le_add_of_nonneg_left (h₁ j)))
      calc
        _ ≤ (10000* (Real.exp (-q^2)*Real.exp (-(a*h)^2)) / (L:ℝ)) * (A*Real.sqrt h+B*h^(-1/2:ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ hL₀.le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          unfold a q
          rw [div_mul_eq_mul_div]
          exact he
        _ = _ := by dsimp [w₂,h]; rw [Real.sqrt_eq_rpow]; ring
  have hw₁ : (∑ j ∈ range L, w₁ j) ≤ 963*((L:ℝ)/U^3)*(1+Real.log L) := by
    unfold w₁
    rw [← mul_sum]
    have h := mul_le_mul_of_nonneg_left (inv_range_le_log L)
      (show 0 ≤ 963*(L:ℝ)/U^3 by positivity)
    exact h.trans_eq (by ring)
  have hw₂ : (∑ j ∈ range L, w₂ j) ≤ C₂ := by
    have hsum₁ := gaussian_sum_sqrt ha L
    have hsum₂ := gaussian_sum_inverse_sqrt ha L
    have hscale := scale_factors hU hL₀
    change A*a^(-3/2:ℝ)/(L:ℝ) = 12*Real.sqrt 12 ∧ B*a^(-1/2:ℝ)/(L:ℝ) = Real.sqrt 12*((L:ℝ)/U^2) at hscale
    have hb : Real.exp (-q^2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hqexp : q*Real.exp (-q^2) ≤ 1 := by
      refine le_trans ?_ (self_mul_exp_neg_sq_half_le_one (y:=q))
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_nonneg q])) hq
    have h24 : (L:ℝ)/U^2*Real.exp (-q^2) ≤ 24 := by
      have he : (L:ℝ)/U^2 = 24*q := by dsimp [q]; ring
      rw [he, mul_assoc]
      linarith
    unfold w₂
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    calc
      _ ≤ (10000/(L:ℝ))*Real.exp (-q^2)*(A*(C₁*a^(-3/2:ℝ))+B*(C₀*a^(-1/2:ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hsum₁ hA) (mul_le_mul_of_nonneg_left hsum₂ hB)) (by positivity)
      _ = 10000*(C₁*(A*a^(-3/2:ℝ)/(L:ℝ))*Real.exp (-q^2)+
          C₀*(B*a^(-1/2:ℝ)/(L:ℝ))*Real.exp (-q^2)) := by ring
      _ ≤ C₂ := by
        rw [hscale.1,hscale.2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hA' := mul_le_mul_of_nonneg_left hb (show 0 ≤ C₁*(12*Real.sqrt 12) by positivity)
        have hB' := mul_le_mul_of_nonneg_left h24 (show 0 ≤ C₀*Real.sqrt 12 by positivity)
        nlinarith only [hA',hB']
  have hnon : 0 ≤ (L:ℝ)/U^3*(1+Real.log L) := by positivity [Real.log_nonneg hL₁]
  calc
    _ ≤ ∑ j ∈ range L, (w₁ j+w₂ j) := sum_le_sum (fun j hj => hpt j (mem_range.mp hj))
    _ ≤ 963*((L:ℝ)/U^3)*(1+Real.log L)+C₂ := by rw [sum_add_distrib]; exact add_le_add hw₁ hw₂
    _ ≤ _ := by nlinarith [mul_nonneg hC₂ hnon]

end CubicShiftMass

end

section

namespace CubicShiftPairing

open Finset

noncomputable def closePairs (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun p => p.1 < p.2 ∧ 2*(p.2-p.1) ≤ p.1)

noncomputable def shiftFiber (M L h : ℕ) : Finset ℕ :=
  Icc (max L (2*h)) (min (2*L-1) (M-h))

private theorem mem_closePairs {M n m : ℕ} : (n,m) ∈ closePairs M ↔
    1 ≤ n ∧ n < m ∧ m ≤ M ∧ 2*(m-n) ≤ n := by
  simp only [closePairs,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hn, _⟩, ⟨_, hm⟩⟩, hnm, h⟩
    exact ⟨hn, hnm, hm, h⟩
  · rintro ⟨hn,hnm,hm,h⟩
    exact ⟨⟨⟨hn,hnm.le.trans hm⟩,⟨hn.trans hnm.le,hm⟩⟩,hnm,h⟩

private theorem mem_shiftFiber {M L h n : ℕ} (hL : 1 ≤ L) (hh : 1 ≤ h) :
    n ∈ shiftFiber M L h ↔ L ≤ n ∧ n < 2*L ∧ 2*h ≤ n ∧ n+h ≤ M := by
  simp only [shiftFiber,mem_Icc,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨hnl,h2h⟩, ⟨hnu,hnM⟩⟩
    exact ⟨hnl,by omega,h2h,by omega⟩
  · rintro ⟨hnl,hnu,h2h,hnM⟩
    exact ⟨⟨hnl,h2h⟩,by omega,by omega⟩

/-- Each close pair appears once, in the dyadic block of its lower index and
in the fiber labeled by its positive shift. -/
theorem close_pairs_sum {E : Type*} [AddCommMonoid E] (M : ℕ) (w : ℕ → ℕ → E) :
    ∑ p ∈ closePairs M, w p.1 p.2 =
      ∑ k ∈ range (Nat.log 2 M+1), ∑ j ∈ range (2^k),
        ∑ n ∈ shiftFiber M (2^k) (j+1), w n (n+(j+1)) := by
  classical
  let J (k : ℕ) := (range (2^k)).sigma (fun j => shiftFiber M (2^k) (j+1))
  let K := (range (Nat.log 2 M+1)).sigma J
  have hr : (∑ p ∈ K, w p.2.2 (p.2.2+(p.2.1+1))) =
       ∑ k ∈ range (Nat.log 2 M+1), ∑ j ∈ range (2^k),
        ∑ n ∈ shiftFiber M (2^k) (j+1), w n (n+(j+1)) := by
    rw [show K = (range (Nat.log 2 M+1)).sigma J from rfl, sum_sigma]
    apply sum_congr rfl
    intro k _
    rw [show J k = (range (2^k)).sigma (fun j => shiftFiber M (2^k) (j+1)) from rfl, sum_sigma]
  rw [← hr]
  let atIndex (p : ℕ × ℕ) : Σ k : ℕ, Σ j : ℕ, ℕ := ⟨Nat.log 2 p.1, ⟨p.2-p.1-1,p.1⟩⟩
  refine sum_bij (fun p _ => atIndex p) ?_ ?_ ?_ ?_
  · rintro ⟨n,m⟩ hp
    obtain ⟨hn,hnm,hm,hh⟩ := mem_closePairs.mp hp
    have hLo := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hHi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [Nat.succ_eq_add_one,pow_succ] at hHi
    have hL : 1 ≤ 2^Nat.log 2 n := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have hk : Nat.log 2 n ≤ Nat.log 2 M := Nat.log_mono_right (hnm.le.trans hm)
    have he : m-n-1+1 = m-n := by omega
    simp only [K,J,atIndex,mem_sigma,mem_range]
    refine ⟨by omega, by omega, (mem_shiftFiber hL (by omega)).mpr ?_⟩
    rw [he]
    exact ⟨hLo, by omega, hh, by omega⟩
  · rintro ⟨n,m⟩ hp ⟨n',m'⟩ hp' he
    have hr₁ := congrArg (fun p : Σ k : ℕ, Σ j : ℕ, ℕ => p.2.2) he
    have hr₂ := congrArg (fun p : Σ k : ℕ, Σ j : ℕ, ℕ => p.2.1) he
    change n = n' at hr₁
    change m-n-1 = m'-n'-1 at hr₂
    obtain ⟨_,hnm,_,_⟩ := mem_closePairs.mp hp
    obtain ⟨_,hnm',_,_⟩ := mem_closePairs.mp hp'
    exact Prod.ext hr₁ (by omega)
  · rintro ⟨k,⟨j,n⟩⟩ hp
    have hL : 1 ≤ 2^k := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    simp only [K,J,mem_sigma,mem_range] at hp
    obtain ⟨hl,hu,hh,hnM⟩ := (mem_shiftFiber hL (by omega)).mp hp.2.2
    have he : Nat.log 2 n = k := (Nat.log_eq_iff (Or.inr ⟨by decide,by omega⟩)).2
      ⟨hl,by simpa only [Nat.succ_eq_add_one,pow_succ,Nat.mul_comm] using hu⟩
    refine ⟨(n,n+(j+1)),mem_closePairs.mpr ⟨by omega,by omega,hnM,by omega⟩,?_⟩
    change (⟨Nat.log 2 n,⟨n+(j+1)-n-1,n⟩⟩ : Σ k : ℕ, Σ j : ℕ, ℕ) = ⟨k,⟨j,n⟩⟩
    rw [he,show n+(j+1)-n-1 = j by omega]
  · rintro ⟨n,m⟩ hp
    have h := (mem_closePairs.mp hp).2.1
    change w n m = w n (n+(m-n-1+1))
    rw [show n+(m-n-1+1) = m by omega]

private theorem opp_pair_sum {E : Type*} [AddCommMonoid E] (S : Finset ℕ) (w : ℕ → ℕ → E) :
    ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), w p.1 p.2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), w p.2 p.1 := by
  classical
  refine sum_bij (fun p _ => (p.2,p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨n,m⟩ hp
    simp only [mem_filter,mem_product] at hp ⊢
    exact ⟨⟨hp.1.2,hp.1.1⟩,hp.2⟩
  · rintro ⟨n,m⟩ _ ⟨n',m'⟩ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rintro ⟨n,m⟩ hp
    simp only [mem_filter,mem_product] at hp
    exact ⟨(m,n),mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2,hp.1.1⟩,hp.2⟩,rfl⟩
  · rintro ⟨n,m⟩ _
    rfl

/-- Keep the diagonal and both orientations of the off-diagonal terms. -/
theorem pair_sum_split {E : Type*} [AddCommMonoid E] (S : Finset ℕ) (w : ℕ → ℕ → E) :
    ∑ m ∈ S, ∑ n ∈ S, w m n = (∑ n ∈ S, w n n) +
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), (w p.1 p.2+w p.2 p.1) := by
  classical
  let P := S ×ˢ S
  let D := P.filter (fun p : ℕ × ℕ => p.1 = p.2)
  let A := P.filter (fun p => p.1 < p.2)
  let B := P.filter (fun p => p.2 < p.1)
  have hDA : Disjoint D A := disjoint_left.mpr fun _ hd ha =>
    (mem_filter.mp ha).2.ne (mem_filter.mp hd).2
  have hab : Disjoint (D ∪ A) B := by
    refine disjoint_left.mpr fun p hp hb => ?_
    rcases mem_union.mp hp with hd | ha
    · exact (mem_filter.mp hb).2.ne (mem_filter.mp hd).2.symm
    · exact (lt_asymm (mem_filter.mp ha).2) (mem_filter.mp hb).2
  have hP : P = D ∪ A ∪ B := by
    ext p
    simp only [D,A,B,mem_union,mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inr ⟨hp,h⟩)
      · exact Or.inl (Or.inl ⟨hp,h⟩)
      · exact Or.inr ⟨hp,h⟩
    · rintro ((h|h)|h) <;> exact h.1
  have hdiag : (∑ p ∈ D, w p.1 p.2) = ∑ n ∈ S, w n n := by
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq he
      exact Prod.ext he (by rw [←(mem_filter.mp hp).2,←(mem_filter.mp hq).2,he])
    · intro n hn
      exact ⟨(n,n),mem_filter.mpr ⟨mem_product.mpr ⟨hn,hn⟩,rfl⟩,rfl⟩
    · intro p hp
      rw [(mem_filter.mp hp).2]
  rw [← show (∑ p ∈ P, w p.1 p.2) = (∑ m ∈ S, ∑ n ∈ S, w m n) from
    Finset.sum_product S S (fun p : ℕ × ℕ => w p.1 p.2)]
  rw [hP,sum_union hab,sum_union hDA,hdiag]
  rw [show (∑ p ∈ B, w p.1 p.2) = ∑ p ∈ A, w p.2 p.1 from opp_pair_sum S w]
  rw [sum_add_distrib]
  ac_rfl

end CubicShiftPairing

end

section

namespace CubicDirichletClosePairs

open Finset Complex CubicFirstDerivative CubicLogShiftExponential
open CubicGaussianShiftBlock CubicShiftPairing CubicShiftMass

noncomputable def pairKernel (U t : ℝ) (n m : ℕ) : ℂ :=
  (((Real.sqrt ((n:ℝ)*(m:ℝ)))⁻¹ : ℝ) : ℂ) *
    Real.exp (-(U^2)*(Real.log (m:ℝ)-Real.log (n:ℝ))^2/4) *
    Complex.exp (I*(t:ℂ)*(Real.log (m:ℝ)-Real.log (n:ℝ) : ℝ))

private theorem kernel_shift {U t : ℝ} {n h : ℕ} (hn : 1 ≤ n) :
    pairKernel U t n (n+h) =
      ((amplitude (h:ℝ) (n:ℝ)*damping U h n : ℝ) : ℂ)*unitPhase (phase t h n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hm : 0 < (n:ℝ)+h := by positivity
  have he : unitPhase (phase t h n) =
      Complex.exp (I*(t:ℂ)*(Real.log ((n:ℝ)+h)-Real.log (n:ℝ) : ℝ)) := by
    unfold unitPhase phase
    congr 1
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  unfold pairKernel amplitude damping
  rw [he,Nat.cast_add,Real.log_div hm.ne' hn'.ne',Complex.ofReal_mul]

private theorem sum_Icc_to_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) {a b : ℕ}
    (hab : a ≤ b) : ∑ n ∈ Icc a b, f n = ∑ j ∈ range (b-a+1), f (a+j) := by
  have he : Icc a b = Ico a (b+1) := by ext j; simp only [mem_Icc,mem_Ico]; omega
  rw [he,← Nat.Ico_zero_eq_range]
  simpa [show b-a+1+a = b+1 by omega,add_comm a] using
    (Finset.sum_Ico_add f 0 (b-a+1) a).symm

private theorem field_bounds {U t : ℝ} (hU : 0 < U) (ht : U^3/2 ≤ t) (ht' : t ≤ 2*U^3)
    (M L j : ℕ) (hL : 1 ≤ L) (hj : j < L) :
    let h := ((j:ℝ)+1)
    let F := ∑ n ∈ shiftFiber M L (j+1), pairKernel U t n (n+(j+1))
    (U^3*h/(L:ℝ)^2 ≤ 1/2 → ‖F‖ ≤ 963*dampBound U L h*(L:ℝ)/(U^3*h)) ∧
    ‖F‖ ≤ 10000*dampBound U L h/(L:ℝ) *
      (Real.sqrt (U^3/(L:ℝ))*Real.sqrt h + ((L:ℝ)*Real.sqrt L/Real.sqrt (U^3))*h^(-1/2:ℝ)) := by
  let l := max L (2*(j+1))
  let r := min (2*L-1) (M-(j+1))
  have hl : L ≤ l := le_max_left ..
  have hhl : 2*(j+1) ≤ l := le_max_right ..
  have hr : r ≤ 2*L-1 := min_le_left ..
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hh : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hh' : (j:ℝ)+1 ≤ L := by exact_mod_cast (Nat.lt_iff_add_one_le.mp hj)
  have hT : 0 < U^3 := by positivity
  dsimp only
  by_cases hrl : l ≤ r
  · have hEq : (∑ n ∈ shiftFiber M L (j+1), pairKernel U t n (n+(j+1))) =
        shiftSum U t ((j:ℝ)+1) l (r-l) := by
      change (∑ n ∈ Icc l r, pairKernel U t n (n+(j+1))) = _
      rw [sum_Icc_to_range _ hrl]
      unfold shiftSum
      apply sum_congr rfl
      intro i hi
      rw [kernel_shift (show 1 ≤ l+i by omega)]
      push_cast
      rfl
    rw [hEq]
    have hl' : (L:ℝ) ≤ l := by exact_mod_cast hl
    have hhl' : 2*((j:ℝ)+1) ≤ l := by exact_mod_cast hhl
    have hr' : (l:ℝ)+(r-l:ℕ) ≤ 2*(L:ℝ) := by
      exact_mod_cast (show l+(r-l) ≤ 2*L by omega)
    exact ⟨shift_sum_first hT ht ht' hL' hh hh' l (r-l) hl' hhl' hr',
      shift_sum_second hT ht ht' hL' hh hh' l (r-l) hl' hhl' hr'⟩
  · have hF : shiftFiber M L (j+1) = ∅ := Finset.Icc_eq_empty hrl
    rw [hF, sum_empty,norm_zero]
    constructor
    · intro _
      unfold dampBound
      positivity
    · unfold dampBound
      positivity

private theorem geom_powers (K : ℕ) : (∑ k ∈ range K, (2:ℝ)^k) = 2^K-1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ,ih,pow_succ]; ring

/-- The close pairs contribute at most a single power of the logarithm,
prior to multiplication by the Gaussian prefactor. -/
theorem close_pair_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U t : ℝ) (M : ℕ),
    0 < U → 1 ≤ M → (M:ℝ) ≤ 100*U^3 → U^3/2 ≤ t → t ≤ 2*U^3 →
      ‖∑ p ∈ closePairs M, pairKernel U t p.1 p.2‖ ≤ C*(1+Real.log M) := by
  obtain ⟨B,hB,hbound⟩ := mass_of_shift_bounds
  let C := B*(201+(Real.log 2)⁻¹)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro U t M hU hM hMt ht ht'
  let K := Nat.log 2 M
  let F (k j : ℕ) := ∑ n ∈ shiftFiber M (2^k) (j+1), pairKernel U t n (n+(j+1))
  have hM₀ : (0:ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt hM)
  have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM₁
  have hpowK : (2:ℝ)^K ≤ M := by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : M ≠ 0))
  have hK : (K:ℝ) ≤ Real.log M/Real.log 2 := by
    apply (le_div_iff₀ hlog₂).2
    have hl := Real.log_le_log (show 0 < (2:ℝ)^K by positivity) hpowK
    simpa only [Real.log_pow] using hl
  have hBnd (k : ℕ) (hk : k ≤ K) :
      ‖∑ j ∈ range (2^k), F k j‖ ≤ B*(1+(2:ℝ)^k/U^3*(1+Real.log M)) := by
    have hL : 1 ≤ 2^k := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    apply (norm_sum_le _ _).trans
    have h := hbound U (2^k) (F k) hU hL
      (fun j hj => (field_bounds hU ht ht' M (2^k) j hL hj).1)
      (fun j hj => (field_bounds hU ht ht' M (2^k) j hL hj).2)
    have hl : Real.log ((2:ℝ)^k) ≤ Real.log M :=
      Real.log_le_log (by positivity) ((pow_le_pow_right₀ (by norm_num) hk).trans hpowK)
    push_cast at h
    exact h.trans (by gcongr)
  have hsumK : (∑ k ∈ range (K+1), (2:ℝ)^k) / U^3 ≤ 200 := by
    rw [geom_powers,pow_succ]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hcount : (K:ℝ)+1 ≤ (1+(Real.log 2)⁻¹)*(1+Real.log M) := by
    rw [div_eq_mul_inv] at hK
    nlinarith [inv_nonneg.mpr hlog₂.le]
  rw [close_pairs_sum]
  change ‖∑ k ∈ range (K+1), ∑ j ∈ range (2^k), F k j‖ ≤ _
  calc
    _ ≤ ∑ k ∈ range (K+1), ‖∑ j ∈ range (2^k), F k j‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (K+1), B*(1+(2:ℝ)^k/U^3*(1+Real.log M)) :=
      sum_le_sum fun k hk => hBnd k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = B*((K:ℝ)+1+((∑ k ∈ range (K+1), (2:ℝ)^k)/U^3)*(1+Real.log M)) := by
      rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one]
      simp_rw [div_eq_mul_inv,← sum_mul]
    _ ≤ C*(1+Real.log M) := by
      refine (mul_le_mul_of_nonneg_left (add_le_add hcount
        (mul_le_mul_of_nonneg_right hsumK (by linarith))) hB).trans_eq ?_
      unfold C
      ring

end CubicDirichletClosePairs

end

section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace CubicGaussianDirichletMean

noncomputable def oscillatoryGaussian (U q u : ℝ) : ℂ :=
  Complex.exp ((-u^2/U^2 : ℝ) + I*u*q)

theorem oscillatoryGaussian_norm (U q u : ℝ) :
    ‖oscillatoryGaussian U q u‖ = Real.exp (-u^2/U^2) := by
  rw [oscillatoryGaussian,Complex.norm_exp]
  congr 1
  change (((-u^2/U^2 : ℝ):ℂ)+I*(u:ℂ)*(q:ℂ)).re = _
  simp only [Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub,neg_zero,zero_add,add_zero]

theorem oscillatoryGaussian_integrable {U : ℝ} (hU : 0 < U) (q : ℝ) :
    Integrable (oscillatoryGaussian U q) := by
  have h : Integrable (fun u : ℝ => Real.exp (-u^2/U^2)) := by
    have he (u : ℝ) : -u^2/U^2 = -((U^2)⁻¹) * u^2 := by ring
    simp_rw [he]
    exact integrable_exp_neg_mul_sq (b := (U^2)⁻¹) (by positivity)
  refine h.mono' ?_ (Filter.Eventually.of_forall fun u => (oscillatoryGaussian_norm U q u).le)
  exact (by unfold oscillatoryGaussian; fun_prop : Continuous (oscillatoryGaussian U q)).aestronglyMeasurable

theorem oscillatoryGaussian_integral {U : ℝ} (hU : 0 < U) (q : ℝ) :
    (∫ u : ℝ, oscillatoryGaussian U q u) =
      (U*Real.sqrt Real.pi : ℝ) * Real.exp (-(U^2)*q^2/4) := by
  have h := CubicGaussian.shifted_gaussian (X := U^2) (by positivity) 0 q
  have he (u : ℝ) : Complex.exp ((((0:ℝ):ℂ)+I*u)^2/((U^2:ℝ):ℂ) +
      (((0:ℝ):ℂ)+I*u)*q) = oscillatoryGaussian U q u := by
    unfold oscillatoryGaussian
    congr 1
    push_cast
    simp only [zero_add]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [he] at h
  rw [h,Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hU.le, mul_comm (Real.sqrt Real.pi) U,
    ← Complex.ofReal_exp]

theorem gaussian_weighted_square {ι : Type*} (S : Finset ι) (a : ι → ℂ) (p : ι → ℝ)
    {U : ℝ} (hU : 0 < U) :
    ((∫ u : ℝ, Real.exp (-u^2/U^2)*‖∑ n ∈ S, a n*Complex.exp (I*u*(p n))‖^2 : ℝ) : ℂ) =
      ((U*Real.sqrt Real.pi : ℝ) : ℂ) *
        ∑ m ∈ S, ∑ n ∈ S, a m*conj (a n)*
          (Real.exp (-(U^2)*(p m-p n)^2/4) : ℝ) := by
  let b (n : ι) (u : ℝ) := a n*Complex.exp (I*u*(p n))
  let F (u : ℝ) := ∑ n ∈ S, b n u
  let W (u : ℝ) := Real.exp (-u^2/U^2)
  let w (m n : ι) := a m*conj (a n)
  let G (m n : ι) (u : ℝ) := w m n * oscillatoryGaussian U (p m-p n) u
  have hp (m n : ι) (u : ℝ) :
      (W u : ℂ)* (b m u*conj (b n u)) = G m n u := by
    dsimp [b,W,G,w,oscillatoryGaussian]
    rw [map_mul, ← Complex.exp_conj, Complex.ofReal_exp]
    have he : conj (I*(u:ℂ)*(p n)) = -I*(u:ℂ)*(p n) := by simp
    rw [he]
    have ht : ((-u^2/U^2 : ℝ) : ℂ) + I*(u:ℂ)*((p m-p n : ℝ) : ℂ) =
        ((-u^2/U^2 : ℝ) : ℂ) + I*(u:ℂ)*(p m) + (-I)*(u:ℂ)*(p n) := by
      push_cast
      ring
    rw [ht, Complex.exp_add, Complex.exp_add]
    ring
  have hpoint (u : ℝ) : ((W u*‖F u‖^2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, G m n u := by
    push_cast
    rw [← Complex.mul_conj' (F u)]
    dsimp only [F]
    rw [map_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => hp m n u
  have hGi (m n : ι) : Integrable (G m n) :=
    (oscillatoryGaussian_integrable hU (p m-p n)).const_mul _
  have hsum (m : ι) : Integrable (fun u => ∑ n ∈ S, G m n u) :=
    integrable_finsetSum S (fun n _ => hGi m n)
  have hG (m n : ι) : (∫ u : ℝ, G m n u) =
      ((U*Real.sqrt Real.pi : ℝ) : ℂ) *
        (w m n*(Real.exp (-(U^2)*(p m-p n)^2/4) : ℝ)) := by
    dsimp only [G]
    rw [MeasureTheory.integral_const_mul, oscillatoryGaussian_integral hU]
    ring
  change ((∫ u : ℝ, W u*‖F u‖^2 : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal (f := fun u => W u*‖F u‖^2)]
  simp_rw [hpoint]
  rw [integral_finsetSum S (fun m _ => hsum m)]
  conv => lhs; arg 2; ext m; rw [integral_finsetSum S (fun n _ => hGi m n)]
  simp_rw [hG, ← Finset.mul_sum]
  rfl

end CubicGaussianDirichletMean


namespace CubicGaussianDirichletMean

theorem square_integral_le_gaussian {ι : Type*} (S : Finset ι) (a : ι → ℂ) (p : ι → ℝ)
    {U : ℝ} (hU : 0 < U) :
    (∫ u : ℝ in -U..U, ‖∑ n ∈ S, a n*Complex.exp (I*u*(p n))‖^2) ≤
      Real.exp 1 * ∫ u : ℝ, Real.exp (-u^2/U^2)*‖∑ n ∈ S, a n*Complex.exp (I*u*(p n))‖^2 := by
  let b (n : ι) (u : ℝ) := a n*Complex.exp (I*u*(p n))
  let F (u : ℝ) := ‖∑ n ∈ S, b n u‖^2
  let W (u : ℝ) := Real.exp (-u^2/U^2)
  let J (u : ℝ) := Real.exp 1 * (W u * F u)
  let A := (∑ n ∈ S, ‖a n‖)^2
  have hF : Continuous F := by
    unfold F
    exact (continuous_finsetSum S (fun n _ => by dsimp [b]; fun_prop)).norm.pow 2
  have hF₀ (u : ℝ) : 0 ≤ F u := by dsimp [F]; positivity
  have hFA (u : ℝ) : F u ≤ A := by
    dsimp [F,A]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [b]
    rw [norm_mul,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  have hW : Integrable W := by
    have he (u : ℝ) : -u^2/U^2 = -((U^2)⁻¹)*u^2 := by ring
    unfold W
    simp_rw [he]
    exact integrable_exp_neg_mul_sq (b := (U^2)⁻¹) (by positivity)
  have hJ : Integrable J := by
    have hG := (hW.mul_const A).const_mul (Real.exp 1)
    have hc : AEStronglyMeasurable J := by
      have h : Continuous W := by dsimp [W]; fun_prop
      exact (continuous_const.mul (h.mul hF)).aestronglyMeasurable
    refine hG.mono' hc (Filter.Eventually.of_forall fun u => ?_)
    have hJ₀ : 0 ≤ J u := by dsimp [J]; exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hF₀ u))
    rw [Real.norm_of_nonneg hJ₀]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFA u) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hpoint (u : ℝ) (hu : u ∈ Ioc (-U) U) : F u ≤ J u := by
    have h := pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr ⟨hu.1.le,hu.2⟩) 2
    rw [sq_abs] at h
    have hq := (div_le_iff₀ (by positivity : 0 < U^2)).mpr ((h.trans_eq (one_mul _).symm))
    have he : 1 ≤ Real.exp 1 * W u := by
      dsimp [W]
      rw [← Real.exp_add]
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ _ := Real.exp_le_exp.mpr (by simp only [neg_div]; linarith only [hq])
    change F u ≤ _
    calc
      F u = 1 * F u := (one_mul _).symm
      _ ≤ (Real.exp 1 * W u)*F u := mul_le_mul_of_nonneg_right he (hF₀ u)
      _ = _ := by dsimp [J]; ring
  change (∫ u in -U..U, F u) ≤ Real.exp 1 * ∫ u : ℝ, W u*F u
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_const_mul]
  have hFi : IntegrableOn F (Ioc (-U) U) := (hF.intervalIntegrable (μ := volume) (-U) U).1
  have h := setIntegral_mono_on hFi hJ.integrableOn measurableSet_Ioc hpoint
  apply h.trans
  exact setIntegral_le_integral hJ (ae_of_all _ fun u => by
    dsimp [J]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hF₀ u)))

end CubicGaussianDirichletMean

end

section

namespace CubicDirichletMoment

open Finset Complex MeasureTheory CubicShiftPairing CubicDirichletClosePairs
open scoped ComplexConjugate Interval

noncomputable def dirichletPoly (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 M, ((Real.sqrt (n:ℝ))⁻¹ : ℝ) * Complex.exp (-I*(t:ℂ)*(Real.log (n:ℝ):ℝ))

private theorem log_ratio_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hfar : n < 2*(m-n)) :
    Real.log ((3:ℝ)/2) ≤ Real.log (m:ℝ)-Real.log (n:ℝ) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hnm)
  rw [← Real.log_div hm₀.ne' hn₀.ne']
  apply Real.log_le_log (by norm_num)
  apply (le_div_iff₀ hn₀).2
  have he : 3*n < 2*m := by omega
  have he' : (3:ℝ)*n < 2*(m:ℝ) := by exact_mod_cast he
  linarith

private theorem norm_pair_far {U t : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hfar : n < 2*(m-n)) :
    ‖pairKernel U t n m‖ ≤ Real.exp (-(Real.log ((3:ℝ)/2)^2/4)*U^2) := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast (hn.trans hnm.le)
  have hs : 1 ≤ Real.sqrt ((n:ℝ)*(m:ℝ)) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hnr) (sub_nonneg.mpr hmr)]
  have hp : 0 ≤ Real.log ((3:ℝ)/2) := Real.log_nonneg (by norm_num)
  have hlog := pow_le_pow_left₀ hp (log_ratio_lt hn hnm hfar) 2
  have he : Real.exp (-(U^2)*(Real.log (m:ℝ)-Real.log (n:ℝ))^2/4) ≤
      Real.exp (-(Real.log ((3:ℝ)/2)^2/4)*U^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg U)]
  unfold pairKernel
  simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (Real.exp_nonneg _),norm_exp]
  have hphase : (I*(t:ℂ)*((Real.log (m:ℝ)-Real.log (n:ℝ):ℝ):ℂ)).re = 0 := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_sub,neg_zero,mul_one,one_mul,add_zero,zero_add]
  rw [hphase,Real.exp_zero,mul_one]
  apply (mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hs)).trans he

private theorem norm_pair_diag (U t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖pairKernel U t n n‖ = (n:ℝ)⁻¹ := by
  have hnr : (0:ℝ) ≤ n := by positivity
  unfold pairKernel
  simp [sub_self,Real.sqrt_mul_self hnr]

private theorem pair_conj (U t : ℝ) (n m : ℕ) :
    conj (pairKernel U t n m) = pairKernel U t m n := by
  unfold pairKernel
  rw [map_mul,map_mul,← Complex.exp_conj]
  simp only [conj_ofReal,map_mul,conj_I]
  rw [show (n:ℝ)*(m:ℝ) = (m:ℝ)*(n:ℝ) by ring]
  have h : (Real.log (m:ℝ)-Real.log (n:ℝ))^2 = (Real.log (n:ℝ)-Real.log (m:ℝ))^2 := by ring
  rw [h]
  congr 2
  push_cast
  ring

private theorem far_mass_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ U t : ℝ, ∀ M : ℕ,
    0 < U → (M:ℝ) ≤ 100*U^3 →
    ‖∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun p => p.1 < p.2 ∧ p.1 < 2*(p.2-p.1)),
      pairKernel U t p.1 p.2‖ ≤ D := by
  let κ := Real.log ((3:ℝ)/2)^2/4
  have hκ : 0 < κ := by unfold κ; exact div_pos (sq_pos_of_pos (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨60000/κ^3,by positivity,?_⟩
  intro U t M hU hM
  let S := Icc 1 M
  let F := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.1 < 2*(p.2-p.1))
  have hcard : (F.card:ℝ) ≤ (M:ℝ)^2 := by
    have hh := card_filter_le (s := S ×ˢ S) (p := fun p => p.1 < p.2 ∧ p.1 < 2*(p.2-p.1))
    rw [card_product] at hh
    have hs : S.card = M := by dsimp [S]; rw [Nat.card_Icc]; omega
    rw [hs] at hh
    exact_mod_cast (show F.card ≤ M^2 by simpa only [pow_two] using hh)
  have hp : U^6*Real.exp (-(κ*U^2)) ≤ 6/κ^3 := by
    have h := Real.pow_div_factorial_le_exp (x := κ*U^2) (by positivity) 3
    have h' : κ^3*U^6 ≤ 6*Real.exp (κ*U^2) := by
      norm_num [Nat.factorial] at h
      nlinarith only [h,show (κ*U^2)^3 = κ^3*U^6 by ring]
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    rw [show 6/κ^3*Real.exp (κ*U^2) = (6*Real.exp (κ*U^2))/κ^3 by ring]
    exact (le_div_iff₀' (by positivity : 0 < κ^3)).2 h'
  change ‖∑ p ∈ F, pairKernel U t p.1 p.2‖ ≤ _
  calc
    _ ≤ ∑ p ∈ F, ‖pairKernel U t p.1 p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ F, Real.exp (-(κ*U^2)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hmem,hnm,hfar⟩ := mem_filter.mp hp
      have hn := (mem_Icc.mp (mem_product.mp hmem).1).1
      simpa only [κ, neg_mul] using norm_pair_far (U:=U) (t:=t) hn hnm hfar
    _ = (F.card:ℝ)*Real.exp (-(κ*U^2)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 10000*(U^6*Real.exp (-(κ*U^2))) := by
      have he := pow_le_pow_left₀ (show 0 ≤ (M:ℝ) by positivity) hM 2
      have hcard' : (F.card:ℝ) ≤ 10000*U^6 := by
        refine hcard.trans (he.trans_eq ?_)
        ring
      have h := mul_le_mul_of_nonneg_right hcard' (Real.exp_nonneg (-(κ*U^2)))
      nlinarith only [h]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 10000)
      exact hh.trans_eq (by ring)

private theorem square_sum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U t : ℝ) (M : ℕ),
    0 < U → 1 ≤ M → (M:ℝ) ≤ 100*U^3 → U^3/2 ≤ t → t ≤ 2*U^3 →
    ‖∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M, pairKernel U t n m‖ ≤ C*(1+Real.log M) := by
  obtain ⟨C,hC,hclose⟩ := close_pair_mass
  obtain ⟨D,hD,hfar⟩ := far_mass_bound
  refine ⟨1+2*(C+D),by positivity,?_⟩
  intro U t M hU hM hMt ht ht'
  let S := Icc 1 M
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let k := pairKernel U t
  let L := ∑ p ∈ P, k p.1 p.2
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM'
  have hdiag : ‖∑ n ∈ S, k n n‖ ≤ 1+Real.log M := by
    refine (norm_sum_le _ _).trans ?_
    have he : (∑ n ∈ S, ‖k n n‖) = (harmonic M : ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      exact sum_congr rfl fun n hn => by rw [norm_pair_diag U t (mem_Icc.mp hn).1]; simp
    rw [he]
    exact harmonic_le_one_add_log M
  have hL : ‖L‖ ≤ (C+D)*(1+Real.log M) := by
    have hs := sum_filter_add_sum_filter_not P
      (p := fun p : ℕ × ℕ => 2*(p.2-p.1) ≤ p.1) (f := fun p => k p.1 p.2)
    have he₁ : P.filter (fun p => 2*(p.2-p.1) ≤ p.1) = closePairs M := by
      ext p
      simp [P,S,closePairs, and_assoc]
    have he₂ : P.filter (fun p => ¬2*(p.2-p.1) ≤ p.1) =
        (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.1 < 2*(p.2-p.1)) := by
      ext p
      simp [P, and_assoc]
    rw [he₁,he₂] at hs
    change ‖∑ p ∈ P, k p.1 p.2‖ ≤ _
    rw [← hs]
    have hb := (norm_add_le _ _).trans
      (add_le_add (hclose U t M hU hM hMt ht ht') (hfar U t M hU hMt))
    nlinarith [mul_nonneg hD hlog]
  have hflip : (∑ p ∈ P, k p.2 p.1) = conj L := by
    unfold L
    rw [map_sum]
    exact sum_congr rfl fun p _ => (pair_conj U t p.1 p.2).symm
  have he : (∑ n ∈ S, ∑ m ∈ S, k n m) = (∑ n ∈ S, k n n)+L+conj L := by
    rw [pair_sum_split,sum_add_distrib]
    change _ + (L+∑ p ∈ P, k p.2 p.1) = _
    rw [hflip]
    ring
  change ‖∑ n ∈ S, ∑ m ∈ S, k n m‖ ≤ _
  rw [he]
  have h := (norm_add_le ((∑ n ∈ S, k n n)+L) (conj L)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_conj] at h
  nlinarith only [h,hdiag,hL]

/-- The short Dirichlet polynomial moment uses both sides of the diagonal and
preserves the sharp integer cutoff. -/
theorem dirichlet_short_square : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U t : ℝ) (M : ℕ),
    0 < U → 1 ≤ M → (M:ℝ) ≤ 100*U^3 → U^3/2 ≤ t → t ≤ 2*U^3 →
    (∫ u in -U..U, ‖dirichletPoly M (t+u)‖^2) ≤ C*U*(1+Real.log M) := by
  obtain ⟨B,hB,hBnd⟩ := square_sum_bound
  refine ⟨Real.exp 1*Real.sqrt Real.pi*B,by positivity,?_⟩
  intro U t M hU hM hMt ht ht'
  let S := Icc 1 M
  let a (n : ℕ) : ℂ := ((Real.sqrt (n:ℝ))⁻¹ : ℝ)*Complex.exp (-I*(t:ℂ)*(Real.log (n:ℝ):ℝ))
  let p (n : ℕ) := -Real.log (n:ℝ)
  have hp (u : ℝ) : dirichletPoly M (t+u) = ∑ n ∈ S, a n*Complex.exp (I*u*(p n)) := by
    unfold dirichletPoly
    apply sum_congr rfl
    intro n hn
    dsimp [a,p]
    rw [show -I*((t+u:ℝ):ℂ)*(Real.log (n:ℝ):ℝ) =
      (-I*(t:ℂ)*(Real.log (n:ℝ):ℝ)) + I*(u:ℂ)*(-Real.log (n:ℝ):ℝ) by push_cast; ring, Complex.exp_add]
    ring
  have hga := CubicGaussianDirichletMean.gaussian_weighted_square S a p hU
  have he (n m : ℕ) (hn : n ∈ S) (hm : m ∈ S) :
      a n*conj (a m)*(Real.exp (-U^2*(p n-p m)^2/4):ℝ) = pairKernel U t n m := by
    dsimp [a,p,pairKernel]
    rw [map_mul,conj_ofReal,← Complex.exp_conj,map_mul,map_mul,map_neg,conj_I,neg_neg,conj_ofReal,conj_ofReal]
    have hu (m n : ℝ) : -m - -n = n-m := by ring
    rw [hu, Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ))]
    rw [show I*(t:ℂ)*(Real.log (m:ℝ)-Real.log (n:ℝ):ℝ) =
      -I*(t:ℂ)*(Real.log (n:ℝ):ℝ) + I*(t:ℂ)*(Real.log (m:ℝ):ℝ) by push_cast; ring, Complex.exp_add]
    push_cast
    rw [mul_inv]
    ring
  have hsum : (∑ n ∈ S, ∑ m ∈ S, a n*conj (a m)*(Real.exp (-U^2*(p n-p m)^2/4):ℝ)) =
      ∑ n ∈ S, ∑ m ∈ S, pairKernel U t n m := by
    exact sum_congr rfl fun n hn => sum_congr rfl fun m hm => he n m hn hm
  rw [hsum] at hga
  simp_rw [← hp] at hga
  have hnn : 0 ≤ ∫ u : ℝ, Real.exp (-u^2/U^2)*‖dirichletPoly M (t+u)‖^2 :=
    integral_nonneg fun u => by positivity
  have hn := congrArg norm hga
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hnn,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ U*Real.sqrt Real.pi)] at hn
  have hh := CubicGaussianDirichletMean.square_integral_le_gaussian S a p hU
  simp_rw [← hp] at hh
  refine hh.trans ?_
  rw [hn]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBnd U t M hU hM hMt ht ht')
    (by positivity)) (Real.exp_nonneg 1)).trans_eq (by ring)

end CubicDirichletMoment

end

section

namespace CubicEulerFourierTail

open Set Filter MeasureTheory Complex
open scoped Interval

noncomputable def phase (k : ℤ) (t x : ℝ) := 2*Real.pi*k*x-t*Real.log x
noncomputable def rate (k : ℤ) (t x : ℝ) := 2*Real.pi*k-t/x
noncomputable def mode (k : ℤ) (t x : ℝ) : ℂ := Complex.exp (I*(phase k t x : ℝ))
noncomputable def amp (x : ℝ) : ℝ := x^(-5/2 : ℝ)
noncomputable def aux (k : ℤ) (t x : ℝ) : ℝ := amp x / rate k t x
noncomputable def err (k : ℤ) (t x : ℝ) : ℝ :=
  ((-5/2 : ℝ)*x^(-7/2 : ℝ))/rate k t x - amp x*(t/x^2)/(rate k t x)^2

private theorem rate_bound {k : ℤ} (hk : k ≠ 0) {t x : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (htx : t ≤ x) : 1 ≤ |rate k t x| := by
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hk)
  have hπ : 2 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hq : t/x ≤ 1 := (div_le_one hx).2 htx
  have hq₀ : 0 ≤ t/x := div_nonneg ht hx.le
  have h := abs_add_le (2*Real.pi*(k:ℝ)-t/x) (t/x)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi), abs_of_nonneg hq₀] at h
  have h₂ : (2:ℝ) ≤ 2*Real.pi*|(k:ℝ)| := by nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (sub_nonneg.mpr hk₁)]
  exact show 1 ≤ |2*Real.pi*(k:ℝ)-t/x| by linarith

@[simp] theorem norm_mode (k : ℤ) (t x : ℝ) : ‖mode k t x‖ = 1 := by
  rw [mode,Complex.norm_exp]
  simp [Complex.mul_re]

private theorem aux_deriv {k : ℤ} {t x : ℝ} (hx : 0 < x) (hr : rate k t x ≠ 0) :
    HasDerivAt (aux k t) (err k t x) x := by
  have hA : HasDerivAt amp ((-5/2 : ℝ)*x^(-7/2 : ℝ)) x := by
    change HasDerivAt (fun y : ℝ => y^(-5/2 : ℝ)) _ x
    simpa only [show (-5/2 : ℝ)-1 = -7/2 by norm_num] using
      Real.hasDerivAt_rpow_const (x := x) (p := (-5/2 : ℝ)) (Or.inl hx.ne')
  have hr' : HasDerivAt (rate k t) (t/x^2) x := by
    have h := ((hasDerivAt_inv hx.ne').const_mul t).const_sub (2*Real.pi*(k:ℝ))
    change HasDerivAt (fun y : ℝ => 2*Real.pi*k-t/y) _ x
    simpa [div_eq_mul_inv, Pi.sub_apply] using h
  have he : (((-5/2 : ℝ)*x^(-7/2 : ℝ))*rate k t x-amp x*(t/x^2))/(rate k t x)^2 = err k t x := by
    unfold err
    field_simp
  change HasDerivAt (fun y => amp y / rate k t y) _ x
  rw [←he]
  exact hA.div hr' hr

private theorem mode_deriv {k : ℤ} {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (mode k t) (I*(rate k t x : ℝ)*mode k t x) x := by
  have h := ((hasDerivAt_id x).const_mul (2*Real.pi*(k:ℝ))).sub
    ((Real.hasDerivAt_log hx.ne').const_mul t)
  have hd : HasDerivAt (phase k t) (rate k t x) x := by
    change HasDerivAt (fun y : ℝ => 2*Real.pi*k*y-t*Real.log y) _ x
    change HasDerivAt ((fun y : ℝ => 2*Real.pi*↑k*y) - fun y : ℝ => t*Real.log y) _ x
    change HasDerivAt _ (2*Real.pi*(k:ℝ)-t/x) x
    simpa only [div_eq_mul_inv, mul_one, id_eq] using h
  change HasDerivAt (fun y : ℝ => Complex.exp (I*(phase k t y : ℝ))) _ x
  simpa only [mode,mul_comm] using (hd.ofReal_comp.const_mul I).cexp

private theorem abs_aux_le {k : ℤ} (hk : k ≠ 0) {t x : ℝ} (hx : 0 < x)
    (ht : 0 ≤ t) (htx : t ≤ x) : |aux k t x| ≤ amp x := by
  rw [aux,abs_div,abs_of_nonneg (by unfold amp; positivity)]
  exact (div_le_iff₀ (by linarith [rate_bound hk hx ht htx])).2
    (le_mul_of_one_le_right (by unfold amp; positivity) (rate_bound hk hx ht htx))

private theorem abs_err_le {k : ℤ} (hk : k ≠ 0) {t x : ℝ} (hx : 0 < x)
    (ht : 0 ≤ t) (htx : t ≤ x) : |err k t x| ≤ (7/2 : ℝ)*x^(-7/2 : ℝ) := by
  have hr := rate_bound hk hx ht htx
  have hr₀ : 0 < |rate k t x| := by linarith
  have hs : (1 : ℝ) ≤ |rate k t x|^2 := one_le_pow₀ hr
  have hnon : 0 ≤ x^(-7/2 : ℝ) := by positivity
  have hfrac : amp x*(t/x^2) ≤ x^(-7/2 : ℝ) := by
    calc
      _ ≤ amp x*(x/x^2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right htx (sq_nonneg _)) (by unfold amp; positivity)
      _ = _ := by
        rw [show x/x^2 = x^(-1 : ℝ) by rw [Real.rpow_neg_one]; field_simp]
        rw [amp, ← Real.rpow_add hx, show (-5/2 : ℝ)+ -1 = -7/2 by norm_num]
  change |((-5/2 : ℝ)*x^(-7/2 : ℝ))/rate k t x - amp x*(t/x^2)/(rate k t x)^2| ≤ _
  refine (abs_sub _ _).trans ?_
  simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hnon,
    show |(-5/2 : ℝ)| = 5/2 by norm_num]
  have ht₀ : 0 ≤ t/x^2 := by positivity
  rw [abs_of_nonneg (show 0 ≤ amp x by unfold amp; positivity),abs_of_nonneg ht, abs_of_pos hx, ← abs_pow]
  rw [abs_of_nonneg (sq_nonneg (rate k t x))]
  have h₁ : (5/2 : ℝ)*x^(-7/2 : ℝ)/|rate k t x| ≤ (5/2 : ℝ)*x^(-7/2 : ℝ) :=
    (div_le_iff₀ hr₀).2 (le_mul_of_one_le_right (by positivity) hr)
  have h₂ : amp x*(t/x^2)/(rate k t x)^2 ≤ x^(-7/2 : ℝ) := by
    have hs' : (1 : ℝ) ≤ (rate k t x)^2 := by simpa only [sq_abs] using hs
    exact (div_le_iff₀ (by linarith)).2 (hfrac.trans (le_mul_of_one_le_right hnon hs'))
  linarith

/-- The Fourier mode of the Euler remainder gains one power of the cutoff.
The bound is uniform in the nonzero Fourier index. -/
theorem norm_integral_mode_tail {k : ℤ} (hk : k ≠ 0) {t N : ℝ} (hN : 1 ≤ N)
    (ht : 0 ≤ t) (htN : t ≤ N) :
    ‖∫ x in Ioi N, (amp x : ℂ)*mode k t x‖ ≤ 4*amp N := by
  have hN₀ : 0 < N := by linarith
  let g (x : ℝ) := (aux k t x : ℂ)*mode k t x
  let A (x : ℝ) := (amp x : ℂ)*mode k t x
  let e (x : ℝ) := (err k t x : ℂ)*mode k t x
  have hr {x : ℝ} (hx : N ≤ x) : rate k t x ≠ 0 := by
    have hh := rate_bound hk (hN₀.trans_le hx) ht (htN.trans hx)
    exact abs_pos.mp (by linarith)
  have hg {x : ℝ} (hx : N ≤ x) : HasDerivAt g (e x+I*A x) x := by
    have h := (aux_deriv (hN₀.trans_le hx) (hr hx)).ofReal_comp.mul (mode_deriv (k := k) (t := t) (hN₀.trans_le hx))
    change HasDerivAt (fun y : ℝ => (aux k t y : ℂ)*mode k t y) _ x
    have he : (e x+I*A x) = (err k t x : ℂ)*mode k t x +
        (aux k t x : ℂ)*(I*(rate k t x : ℝ)*mode k t x) := by
      dsimp [A,e,aux]
      push_cast
      have hh : (rate k t x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hr hx)
      field_simp
    rw [he]
    exact h
  have hA : ContinuousOn A (Ici N) := by
    apply ContinuousOn.mul
    · exact (continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const
        (fun x hx => Or.inl (hN₀.trans_le hx).ne')))
    · exact fun _ hx => (mode_deriv (k := k) (t := t) (hN₀.trans_le hx)).continuousAt.continuousWithinAt
  have hE : ContinuousOn e (Ici N) := by
    have hh : ContinuousOn (err k t) (Ici N) := by
      have hp (x : ℝ) (hx : x ∈ Ici N) : 0 < x := hN₀.trans_le hx
      have hpow (p : ℝ) : ContinuousOn (fun x : ℝ => x^p) (Ici N) :=
        continuousOn_id.rpow_const (fun x hx => Or.inl (hp x hx).ne')
      have hrcont : ContinuousOn (rate k t) (Ici N) :=
        continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun x hx => (hp x hx).ne'))
      have hscont : ContinuousOn (fun x : ℝ => t/x^2) (Ici N) :=
        continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hp x hx).ne')
      exact (((hpow (-7/2)).const_mul _).div hrcont (fun _ hx => hr hx)).sub
        (((hpow (-5/2)).mul hscont).div (hrcont.pow 2) (fun _ hx => pow_ne_zero _ (hr hx)))
    exact (continuous_ofReal.comp_continuousOn hh).mul (fun _ hx =>
      (mode_deriv (k := k) (t := t) (hN₀.trans_le hx)).continuousAt.continuousWithinAt)
  have hpow : IntegrableOn (fun x : ℝ => x^(-7/2 : ℝ)) (Ioi N) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hN₀
  have hmono {M : ℝ} (hM : N ≤ M) : ‖∫ x in N..M, e x‖ ≤ (7/5 : ℝ)*amp N := by
    have hi (x : ℝ) (hx : x ∈ Icc N M) : ‖e x‖ ≤ (7/2 : ℝ)*x^(-7/2 : ℝ) := by
      simpa [e,norm_mul,Real.norm_eq_abs] using abs_err_le hk (hN₀.trans_le hx.1) ht (htN.trans hx.1)
    calc
      _ ≤ ∫ x in N..M, ‖e x‖ := intervalIntegral.norm_integral_le_integral_norm hM
      _ ≤ ∫ x in N..M, (7/2 : ℝ)*x^(-7/2 : ℝ) :=
        intervalIntegral.integral_mono_on hM
          ((hE.mono (fun _ hx => hx.1)).norm.intervalIntegrable_of_Icc hM)
          ((continuousOn_id.rpow_const (fun x hx => Or.inl (hN₀.trans_le hx.1).ne')).const_mul _ |>.intervalIntegrable_of_Icc hM) hi
      _ ≤ ∫ x in Ioi N, (7/2 : ℝ)*x^(-7/2 : ℝ) := by
        rw [intervalIntegral.integral_of_le hM]
        exact setIntegral_mono_set (hpow.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx =>
            mul_nonneg (by norm_num) (Real.rpow_nonneg (hN₀.le.trans hx.le) _)))
          (Eventually.of_forall (fun _ hx => hx.1))
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-7/2 : ℝ) < -1) hN₀]
        unfold amp
        norm_num
        ring
  have hfinite : ∀ᶠ M : ℝ in atTop, ‖∫ x in N..M, A x‖ ≤ 4*amp N := by
    filter_upwards [eventually_ge_atTop N] with M hM
    have hiA : IntervalIntegrable A volume N M := (hA.mono (fun _ hx => hx.1)).intervalIntegrable_of_Icc hM
    have hiE : IntervalIntegrable e volume N M := (hE.mono (fun _ hx => hx.1)).intervalIntegrable_of_Icc hM
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg ((uIcc_of_le hM ▸ hx).1)) (hiE.add (hiA.const_mul I))
    rw [intervalIntegral.integral_add hiE (hiA.const_mul I), intervalIntegral.integral_const_mul] at hft
    have hf : I*(∫ x in N..M, A x) = g M-g N-(∫ x in N..M, e x) := by linear_combination hft
    have hgB {x : ℝ} (hx : N ≤ x) : ‖g x‖ ≤ amp N := by
      have hU := abs_aux_le hk (hN₀.trans_le hx) ht (htN.trans hx)
      simp only [g,norm_mul,norm_mode,mul_one,norm_real,Real.norm_eq_abs]
      exact hU.trans (Real.rpow_le_rpow_of_nonpos hN₀ hx (by norm_num))
    calc
      _ = ‖I*(∫ x in N..M, A x)‖ := by simp
      _ ≤ (‖g M‖+‖g N‖) + ‖∫ x in N..M, e x‖ := by
        rw [hf]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by linarith [hgB hM,hgB (le_rfl : N ≤ N),hmono hM, show 0 ≤ amp N by unfold amp; positivity]
  have hAi : IntegrableOn A (Ioi N) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/2 : ℝ) < -1) hN₀).mono' ?_ ?_
    · exact (hA.mono (fun _ hx => (mem_Ioi.mp hx).le) |>.aestronglyMeasurable measurableSet_Ioi)
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
        simp [A,amp,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hN₀.le.trans hx.le) _)]
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi N hAi tendsto_id).norm hfinite

end CubicEulerFourierTail

end

section

namespace CubicBernoulliTail

open CubicEulerFourierTail MeasureTheory Complex Set Filter
open scoped Interval Topology

noncomputable def bernoulliTwo (x : ℝ) := bernoulliFun 2 (Int.fract x)
noncomputable def bernoulliCoeff (k : ℤ) : ℂ := -(Nat.factorial 2 : ℂ)/(2*Real.pi*I*k)^2

private theorem bernoulliTwo_eq_periodized (x : ℝ) :
    bernoulliTwo x = periodizedBernoulli 2 (x : UnitAddCircle) := by
  have h : Int.fract x ∈ Ico (0 : ℝ) (0+1) :=
    ⟨Int.fract_nonneg x,by simpa using Int.fract_lt_one x⟩
  have he := AddCircle.liftIco_coe_apply (f := bernoulliFun 2) h
  rw [show (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) by simp]
  exact he.symm

theorem continuous_bernoulliTwo : Continuous bernoulliTwo := by
  rw [show bernoulliTwo = fun x : ℝ => periodizedBernoulli 2 (x : UnitAddCircle) from funext bernoulliTwo_eq_periodized]
  exact (periodizedBernoulli.continuous (by decide : 2 ≠ 1)).comp (AddCircle.continuous_mk' (1:ℝ))

theorem abs_bernoulliTwo_le (x : ℝ) : |bernoulliTwo x| ≤ 1 := by
  have h := Int.fract_nonneg x
  have h' := (Int.fract_lt_one x).le
  rw [bernoulliTwo,bernoulliFun_two,abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract x), mul_nonneg h (sub_nonneg.mpr h')]

theorem bernoulliTwo_hasDerivWithinAt_right (x : ℝ) :
    HasDerivWithinAt bernoulliTwo (2*(Int.fract x-1/2)) (Ici x) x := by
  let m : ℝ := ⌊x⌋
  let P (y : ℝ) := (y-m)^2-(y-m)+6⁻¹
  have hP : HasDerivAt P (2*(Int.fract x-1/2)) x := by
    have hg := (hasDerivAt_id x).sub_const m
    have hp := ((hg.pow 2).sub hg).add_const (6⁻¹ : ℝ)
    have he : (2:ℝ)*(x-m)^(2-1)*1-1 = 2*(Int.fract x-1/2) := by
      norm_num
      unfold Int.fract m
      ring
    exact he ▸ hp
  refine hP.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
  have h₁ : ∀ᶠ y in 𝓝[Ici x] x, y < m+1 :=
    mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show x < m+1 from Int.lt_floor_add_one x))) (fun _ hx => hx)
  filter_upwards [self_mem_nhdsWithin, h₁] with y hy hlt
  have hf : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨(Int.floor_le x).trans hy, hlt⟩
  simp [bernoulliTwo, bernoulliFun_two, P, Int.fract, hf, m]

private theorem hasSum_bernoulliTwo (x : ℝ) :
    HasSum (fun k : ℤ => bernoulliCoeff k * fourier k (x : UnitAddCircle))
      (bernoulliTwo x : ℂ) := by
  let B : C(UnitAddCircle, ℂ) :=
    ⟨fun y => (periodizedBernoulli 2 y : ℂ), continuous_ofReal.comp
      (periodizedBernoulli.continuous (by decide : 2 ≠ 1))⟩
  have hc (k : ℤ) : fourierCoeff B k = bernoulliCoeff k := fourierCoeff_bernoulli_eq (by decide : 2 ≠ 0) k
  have hb : Summable (fourierCoeff B) := (summable_bernoulli_fourier (by decide : 2 ≤ 2)).congr (fun k => (hc k).symm)
  have h := has_pointwise_sum_fourier_series_of_summable hb (x : UnitAddCircle)
  simp_rw [hc,smul_eq_mul] at h
  simpa only [bernoulliTwo_eq_periodized, B, ContinuousMap.coe_mk] using h

/-- The periodized Bernoulli polynomial can be integrated mode by mode
against the power and logarithmic phase on the Euler tail. -/
theorem bernoulli_tail_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t N : ℝ,
    1 ≤ N → 0 ≤ t → t ≤ N →
    ‖∫ x in Ioi N,
      (bernoulliTwo x : ℂ)*(amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ))‖ ≤ C*amp N := by
  have hsumc : Summable (fun k => ‖bernoulliCoeff k‖) :=
    (summable_bernoulli_fourier (by decide : 2 ≤ 2)).norm
  refine ⟨4*(∑' k, ‖bernoulliCoeff k‖), by positivity, ?_⟩
  intro t N hN ht htN
  let F (k : ℤ) (x : ℝ) : ℂ := bernoulliCoeff k*(amp x : ℂ)*mode k t x
  have hN₀ : 0 < N := by linarith
  have hA : IntegrableOn amp (Ioi N) := integrableOn_Ioi_rpow_of_lt (by norm_num) hN₀
  have hnorm (k : ℤ) {x : ℝ} (hx : N < x) : ‖F k x‖ = ‖bernoulliCoeff k‖*amp x := by
    simp [F,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ amp x by unfold amp; exact Real.rpow_nonneg (by linarith) _)]
  have hint (k : ℤ) : IntegrableOn (F k) (Ioi N) := by
    refine (hA.const_mul ‖bernoulliCoeff k‖).mono' ?_ ?_
    · have hfc : ContinuousOn (F k) (Ioi N) := by
        have hp (x : ℝ) (hx : x ∈ Ioi N) : 0 < x := hN₀.trans hx
        have hAmp : ContinuousOn (fun x : ℝ => (amp x : ℂ)) (Ioi N) :=
          continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const
            (fun x hx => Or.inl (hp x hx).ne'))
        have hPhase : ContinuousOn (phase k t) (Ioi N) :=
          (continuousOn_id.const_mul _).sub
            ((Real.continuousOn_log.mono (fun x hx => (hp x hx).ne')).const_mul _)
        exact (hAmp.const_mul (bernoulliCoeff k)).mul
          ((continuous_ofReal.comp_continuousOn hPhase).const_mul I).cexp
      exact hfc.aestronglyMeasurable measurableSet_Ioi
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx => (hnorm k hx).le
  have hsum : Summable (fun k => ∫ x in Ioi N, ‖F k x‖) := by
    apply (hsumc.mul_right (∫ x in Ioi N, amp x)).congr
    intro k
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => (hnorm k hx).symm
  have hid (x : ℝ) : (∑' k, F k x) =
      (bernoulliTwo x : ℂ)*(amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ)) := by
    have h := (hasSum_bernoulliTwo x).mul_right ((amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ)))
    rw [mul_assoc]
    have he (k : ℤ) : F k x = bernoulliCoeff k*fourier k (x : UnitAddCircle)*
        ((amp x : ℂ)*Complex.exp (-I*(t : ℂ)*(Real.log x : ℝ))) := by
      rw [fourier_coe_apply]
      dsimp [F,mode,phase]
      simp only [ofReal_sub, ofReal_mul,ofReal_ofNat,ofReal_intCast,div_one]
      rw [show I*(2*(Real.pi:ℂ)*(k:ℂ)*(x:ℂ)-(t:ℂ)*(Real.log x:ℂ)) =
        2*(Real.pi:ℂ)*I*(k:ℂ)*(x:ℂ)+(-I*(t:ℂ)*(Real.log x:ℂ)) by ring, Complex.exp_add]
      ring
    simp_rw [← he] at h
    exact h.tsum_eq
  rw [← show (fun x => (∑' k, F k x)) = _ from funext hid, ← integral_tsum_of_summable_integral_norm hint hsum]
  have hb (k : ℤ) : ‖∫ x in Ioi N, F k x‖ ≤ ‖bernoulliCoeff k‖*(4*amp N) := by
    by_cases hk : k = 0
    · subst k
      simp [F,bernoulliCoeff]
    · simp only [F,mul_assoc,integral_const_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_mode_tail hk hN ht htN) (norm_nonneg _)
  have hnorms : Summable (fun k => ‖∫ x in Ioi N, F k x‖) :=
    (hsumc.mul_right (4*amp N)).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    _ ≤ ∑' k, ‖∫ x in Ioi N, F k x‖ := norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' k, ‖bernoulliCoeff k‖*(4*amp N) := hnorms.tsum_le_tsum hb (hsumc.mul_right _)
    _ = _ := by rw [tsum_mul_right]; ring

end CubicBernoulliTail

end

section

namespace CubicZetaEulerTruncation

open CubicBernoulliTail CubicZetaGrowth MeasureTheory Complex Set Filter
open scoped Interval Topology

noncomputable def spectral (t : ℝ) : ℂ := 1/2+I*t

private theorem cpow_line_norm {t d x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ)^(-(spectral t)-(d:ℂ))‖ = x^(-1/2-d : ℝ) := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  congr 1
  norm_num [spectral,mul_re]

private theorem cpow_line_phase {t x : ℝ} (hx : 0 < x) :
    (x : ℂ)^(-(spectral t)-2) = (CubicEulerFourierTail.amp x : ℂ)*
      Complex.exp (-I*(t:ℂ)*(Real.log x : ℝ)) := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx₀, ← Complex.ofReal_log hx.le]
  have h : (Real.log x : ℂ)*(-spectral t-2) =
      ((Real.log x*(-5/2 : ℝ) : ℝ) : ℂ) + (-I*(t:ℂ)*(Real.log x : ℝ)) := by
    unfold spectral
    push_cast
    ring
  rw [h,Complex.exp_add,← Complex.ofReal_exp]
  rw [CubicEulerFourierTail.amp, Real.rpow_def_of_pos hx]

private theorem powDerivative {s : ℂ} {x : ℝ} (hx : 0 < x) (hs : -s-1 ≠ 0) :
    HasDerivAt (fun y : ℝ => (y : ℂ)^(-s-1)) ((-s-1)*(x : ℂ)^(-s-2)) x := by
  have h := hasDerivAt_ofReal_cpow_const hx.ne' hs
  simpa only [show -s-1-1 = -s-2 by ring] using h

private theorem tail_part_integrable {t d N : ℝ} (hN : 0 < N) (hd : 1/2 < d)
    {a : ℝ → ℝ} (hmeas : Measurable a) (ha : ∀ x ∈ Ioi N, |a x| ≤ 1) :
    IntegrableOn (fun x => (a x : ℂ)*(x : ℂ)^(-spectral t-d)) (Ioi N) := by
  refine (integrableOn_Ioi_rpow_of_lt (show (-1/2-d : ℝ) < -1 by linarith) hN).mono' ?_ ?_
  · exact (continuous_ofReal.measurable.comp hmeas |>.mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [norm_mul,norm_real,Real.norm_eq_abs,cpow_line_norm (hN.trans hx)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hN.trans hx).le _) (ha x hx)

private theorem eulerParts {t N : ℝ} (hN : 0 < N) :
    let s := spectral t
    (∫ x in Ioi N, ((Int.fract x-1/2 : ℝ) : ℂ)*(x : ℂ)^(-s-1)) =
      (-(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)+(s+1)*(∫ x in Ioi N, (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-2)))/2 := by
  let s := spectral t
  let F (x : ℝ) := ((Int.fract x-1/2 : ℝ) : ℂ)*(x : ℂ)^(-s-1)
  let J (x : ℝ) := (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-2)
  let G (x : ℝ) := (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-1)
  have hS : s ≠ 0 := by intro he; have hr := congrArg Complex.re he; norm_num [s,spectral,mul_re] at hr
  have hS' : -s-1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num [s,spectral,mul_re] at hr
  have hB (x : ℝ) : |Int.fract x-1/2| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.fract_nonneg x],by linarith [Int.fract_lt_one x]⟩
  have hiF : IntegrableOn F (Ioi N) :=
    tail_part_integrable hN (by norm_num : (1/2:ℝ)<1) (measurable_fract.sub measurable_const) (fun x _ => hB x)
  have hiJ : IntegrableOn J (Ioi N) :=
    tail_part_integrable hN (by norm_num : (1/2:ℝ)<2) continuous_bernoulliTwo.measurable
      (fun x _ => abs_bernoulliTwo_le x)
  have hfinite {R : ℝ} (hR : N ≤ R) : (2:ℂ)*(∫ x in N..R,F x) - (s+1)*(∫ x in N..R,J x) = G R-G N := by
    have hcont : ContinuousOn G (Icc N R) := by
      apply (continuous_ofReal.comp continuous_bernoulliTwo).continuousOn.mul
      intro x hx
      exact (powDerivative (hN.trans_le hx.1) hS').continuousAt.continuousWithinAt
    have hd (x : ℝ) (hx : x ∈ Ioo N R) :
        HasDerivWithinAt G (2*F x-(s+1)*J x) (Ioi x) x := by
      have h₁ := (bernoulliTwo_hasDerivWithinAt_right x).ofReal_comp.mono Ioi_subset_Ici_self
      have h₂ := (powDerivative (hN.trans hx.1) hS').hasDerivWithinAt (s := Ioi x)
      have hp := h₁.mul h₂
      change HasDerivWithinAt (fun y => (bernoulliTwo y:ℂ)*(y:ℂ)^(-s-1)) _ (Ioi x) x
      have he : (2*(Int.fract x-1/2):ℝ)*(x:ℂ)^(-s-1)+
          (bernoulliTwo x:ℂ)*((-s-1)*(x:ℂ)^(-s-2)) = 2*F x-(s+1)*J x := by
        dsimp [F,J]
        push_cast
        ring
      rw [← he]
      exact hp
    have hFi : IntervalIntegrable F volume N R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hiF.mono_set (fun _ hx => hx.1))
    have hJi : IntervalIntegrable J volume N R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hiJ.mono_set (fun _ hx => hx.1))
    have hft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR hcont hd
      ((hFi.const_mul 2).sub (hJi.const_mul (s+1)))
    simpa only [intervalIntegral.integral_sub (hFi.const_mul 2) (hJi.const_mul (s+1)),
      intervalIntegral.integral_const_mul] using hft
  have hG0 : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change ‖(bernoulliTwo x:ℂ)*(x:ℂ)^(-spectral t-1)‖ ≤ _
    have he : ‖(x:ℂ)^(-spectral t-1)‖ = x^(-1/2-1:ℝ) := by
      simpa using cpow_line_norm (t:=t) (d:=1) hx
    rw [norm_mul,norm_real,Real.norm_eq_abs,he]
    simpa only [show (-1/2-1 : ℝ) = -(3/2) by norm_num] using
      mul_le_of_le_one_left (Real.rpow_nonneg hx.le (-1/2-1)) (abs_bernoulliTwo_le x)
  have hFt := intervalIntegral_tendsto_integral_Ioi N hiF tendsto_id
  have hJt := intervalIntegral_tendsto_integral_Ioi N hiJ tendsto_id
  have heq : (fun R => 2*(∫ x in N..R, F x)-(s+1)*(∫ x in N..R, J x)) =ᶠ[atTop]
      fun R => G R-G N := by
    filter_upwards [eventually_ge_atTop N] with R hR
    exact hfinite hR
  have he₀ := tendsto_nhds_unique_of_eventuallyEq
    (((tendsto_const_nhds.mul hFt).sub (tendsto_const_nhds.mul hJt))) (hG0.sub_const (G N)) heq
  change (∫ x in Ioi N, F x) = (-(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)+(s+1)*(∫ x in Ioi N,J x))/2
  apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
  dsimp only [G] at he₀
  linear_combination he₀

/-- A length proportional to the ordinate suffices for a square-mean
argument. This bound uses only Euler summation and nonstationary Fourier modes. -/
theorem zeta_long_truncation : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (t : ℝ),
    1 ≤ t → t ≤ N → (N : ℝ) ≤ 100*t →
    ‖riemannZeta (spectral t) - ∑ n ∈ Finset.range N, ((n+1:ℕ):ℂ)^(-spectral t)‖ ≤
      C*(N:ℝ)^(-1/2:ℝ) := by
  obtain ⟨C, hC, htail⟩ := bernoulli_tail_bound
  refine ⟨200+4*C,by positivity,?_⟩
  intro N t ht htN hNt
  let s := spectral t
  have hN : (1:ℝ) ≤ N := ht.trans htN
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hs : s.re = 1/2 := by simp [s,spectral,mul_re]
  have hsim : s.im = t := by simp [s,spectral,mul_im]
  have hs₁ : s ≠ 1 := by intro he; rw [he,one_im] at hsim; linarith
  have hs₀ : s ≠ 0 := by intro he; rw [he,zero_im] at hsim; linarith
  have hSn : ‖s‖ ≤ 2*(N:ℝ) := by
    have h := norm_add_le (1/2:ℂ) (I*(t:ℂ))
    simp only [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t),norm_div,
      norm_one,Complex.norm_two] at h
    dsimp [s,spectral]
    linarith
  have hS1n : ‖s+1‖ ≤ 3*(N:ℝ) := by
    have h := norm_add_le s (1:ℂ)
    simp only [norm_one] at h
    linarith
  have h1s : t ≤ ‖1-s‖ := by simpa [hsim,abs_of_pos (by linarith : 0 < t)] using Complex.abs_im_le_norm (1-s)
  let J := ∫ x in Ioi (N:ℝ), (bernoulliTwo x:ℂ)*(x:ℂ)^(-s-2)
  have hJ : ‖J‖ ≤ C*(N:ℝ)^(-5/2:ℝ) := by
    have he : J = ∫ x in Ioi (N:ℝ), (bernoulliTwo x:ℂ)*(CubicEulerFourierTail.amp x:ℂ)*
        Complex.exp (-I*(t:ℂ)*(Real.log x:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only [s]
      rw [cpow_line_phase (hN₀.trans hx),← mul_assoc]
    rw [he]
    exact htail t N hN (by linarith) htN
  let P := ∑ n ∈ Finset.range N, ((n+1:ℕ):ℂ)^(-s)
  have hsum : (∑ n ∈ Finset.range (N+1), 1/(n:ℂ)^s) = P := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_cpow hs₀,div_zero,add_zero]
    unfold P
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cpow_neg,one_div]
  have hrem' : (∫ x in Ioi (N:ℝ), (((⌊x⌋ : ℤ):ℂ)+1/2-(x:ℂ))*(x:ℂ)^(-(s+1))) =
      -(∫ x in Ioi (N:ℝ), ((Int.fract x-1/2:ℝ):ℂ)*(x:ℂ)^(-s-1)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [show -s-1 = -(s+1) by ring]
    unfold Int.fract
    push_cast
    ring
  have hex : riemannZeta s-P =
      (- (N:ℂ)^(1-s))/(1-s) + (-(N:ℂ)^(-s))/2 +
      s*((bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J)/2 := by
    rw [← Zeta0EqZeta (N := N) (by exact_mod_cast hN₀) (by rw [hs]; norm_num) hs₁,
      riemannZeta0_apply,hsum,hrem']
    have he := eulerParts (t := t) hN₀
    rw [he]
    dsimp only [s,J]
    push_cast
    ring
  have hb : ‖(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)‖ ≤ (N:ℝ)^(-3/2:ℝ) := by
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    have he : ‖(N:ℂ)^(-s-1)‖ = (N:ℝ)^(-1/2-1:ℝ) := by
      simpa using cpow_line_norm (t:=t) (d:=1) hN₀
    rw [he]
    simp only [show (-1/2-1:ℝ) = -3/2 by norm_num]
    exact mul_le_of_le_one_left (by positivity) (abs_bernoulliTwo_le N)
  have he₁ : ‖(-(N:ℂ)^(1-s))/(1-s)‖ ≤ 100*(N:ℝ)^(-1/2:ℝ) := by
    simp only [norm_div,norm_neg]
    change ‖((N:ℝ):ℂ)^(1-s)‖ / ‖1-s‖ ≤ _
    rw [norm_cpow_eq_rpow_re_of_pos (x := (N:ℝ)) hN₀,sub_re,one_re,hs,show (1-1/2:ℝ) = 1/2 by norm_num]
    apply (div_le_iff₀ (by linarith)).2
    have he : (N:ℝ)^(1/2:ℝ) = (N:ℝ)^(-1/2:ℝ)*(N:ℝ) := by
      rw [show (1/2:ℝ) = -1/2+1 by norm_num,Real.rpow_add hN₀,Real.rpow_one]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (hNt.trans (mul_le_mul_of_nonneg_left h1s (by norm_num)))
      (show 0 ≤ (N:ℝ)^(-1/2:ℝ) by positivity)]
  have he₂ : ‖(-(N:ℂ)^(-s))/2‖ = (N:ℝ)^(-1/2:ℝ)/2 := by
    simp only [norm_div,norm_neg,Complex.norm_two]
    change ‖((N:ℝ):ℂ)^(-s)‖ / 2 = _
    rw [norm_cpow_eq_rpow_re_of_pos (x := (N:ℝ)) hN₀,neg_re,hs]
    congr 2
    ring
  have he₃ : ‖s*((bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J)/2‖ ≤ (1+3*C)*(N:ℝ)^(-1/2:ℝ) := by
    rw [norm_div,norm_mul,Complex.norm_two]
    have hb' : ‖(bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J‖ ≤
        (N:ℝ)^(-3/2:ℝ)+(3*(N:ℝ))*(C*(N:ℝ)^(-5/2:ℝ)) := by
      refine (norm_sub_le _ _).trans (add_le_add hb ?_)
      rw [norm_mul]
      exact mul_le_mul hS1n hJ (norm_nonneg _) (by positivity)
    calc
      _ ≤ (2*(N:ℝ))*((N:ℝ)^(-3/2:ℝ)+(3*(N:ℝ))*(C*(N:ℝ)^(-5/2:ℝ)))/2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul hSn hb' (norm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by
        have h₁ : (N:ℝ)*(N:ℝ)^(-3/2:ℝ) = (N:ℝ)^(-1/2:ℝ) := by
          nth_rw 1 [← Real.rpow_one (N:ℝ)]
          rw [← Real.rpow_add hN₀]; norm_num
        have h₂ : (N:ℝ)^2*(N:ℝ)^(-5/2:ℝ) = (N:ℝ)^(-1/2:ℝ) := by
          rw [← Real.rpow_natCast,← Real.rpow_add hN₀]; norm_num
        calc
          _ = (N:ℝ)*(N:ℝ)^(-3/2:ℝ)+(3*C)*((N:ℝ)^2*(N:ℝ)^(-5/2:ℝ)) := by ring
          _ = _ := by rw [h₁,h₂]; ring
  change ‖riemannZeta s-P‖ ≤ _
  rw [hex]
  let a := (-(N:ℂ)^(1-s))/(1-s)
  let b := (-(N:ℂ)^(-s))/2
  let d := s*((bernoulliTwo N:ℂ)*(N:ℂ)^(-s-1)-(s+1)*J)/2
  change ‖a+b+d‖ ≤ _
  have h := (norm_add_le (a+b) d).trans (add_le_add (norm_add_le a b) le_rfl)
  change ‖a‖ ≤ _ at he₁
  change ‖b‖ = _ at he₂
  change ‖d‖ ≤ _ at he₃
  linarith only [h,he₁,he₂,he₃,show 0 ≤ (N:ℝ)^(-1/2:ℝ) by positivity,
    mul_nonneg hC (show 0 ≤ (N:ℝ)^(-1/2:ℝ) by positivity)]

end CubicZetaEulerTruncation

end

section

namespace CubicLocalZetaMean

open Complex MeasureTheory Set Filter CubicZetaEulerTruncation CubicDirichletMoment
open scoped Interval

noncomputable def criticalSquare (t : ℝ) : ℝ := ‖riemannZeta (spectral t)‖^2

theorem criticalSquare_continuous : Continuous criticalSquare := by
  unfold criticalSquare
  refine (continuous_iff_continuousAt.mpr (fun t => ?_)).norm.pow 2
  have hne : spectral t ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [spectral,mul_re] at h
  exact (differentiableAt_riemannZeta hne).continuousAt.comp
    (by unfold spectral; fun_prop : Continuous spectral).continuousAt

private theorem cpow_term {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n:ℂ)^(-spectral t) = ((Real.sqrt (n:ℝ))⁻¹ : ℝ)*Complex.exp (-I*(t:ℂ)*(Real.log (n:ℝ):ℝ)) := by
  have hR : 0 < (n:ℝ) := by exact_mod_cast hn
  change ((n:ℝ):ℂ)^(-spectral t) = _
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hR.ne'), ← Complex.ofReal_log hR.le]
  have h : (Real.log (n:ℝ):ℂ)*(-spectral t) = ((Real.log (n:ℝ)*(-1/2:ℝ):ℝ):ℂ)+
      (-I*(t:ℂ)*(Real.log (n:ℝ):ℝ)) := by
    unfold spectral
    push_cast
    ring
  rw [h,Complex.exp_add,← Complex.ofReal_exp,← Real.rpow_def_of_pos hR,
    show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg hR.le,← Real.sqrt_eq_rpow]

private theorem poly_eq {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    (∑ n ∈ Finset.range M, ((n+1:ℕ):ℂ)^(-spectral t)) = dirichletPoly M t := by
  unfold dirichletPoly
  have he : Finset.Icc 1 M = Finset.Ico 1 (M+1) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [he,← Finset.sum_Ico_add _ 0 M 1]
  simp only [zero_add,Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cpow_term (Nat.succ_pos n),add_comm 1 n]

private theorem cube_root_power {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem short_critical_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.exp 4 ≤ t →
    let U := t^(1/3:ℝ)
    (∫ u in -U..U, criticalSquare (t+u)) ≤ C*U*Real.log t := by
  obtain ⟨K,hK,htrunc⟩ := zeta_long_truncation
  obtain ⟨B,hB,hpoly⟩ := dirichlet_short_square
  refine ⟨8*B+4*K^2,by positivity,?_⟩
  intro t ht
  let U := t^(1/3:ℝ)
  let N := ⌈2*t⌉₊
  have ht₀ : 0 < t := (Real.exp_pos _).trans_le ht
  have ht₄ : 4 ≤ t := by linarith [Real.add_one_le_exp (4:ℝ)]
  have hL : 4 ≤ Real.log t := (Real.le_log_iff_exp_le ht₀).mpr ht
  have hU : 0 < U := by unfold U; positivity
  have hU3 : U^3 = t := cube_root_power ht₀.le
  have hUt : U ≤ t/2 := by
    have h1 : (2:ℝ) ≤ U^2 := by
      have hpow : U^2 = t^(2/3:ℝ) := by unfold U; rw [← Real.rpow_mul_natCast ht₀.le]; norm_num
      rw [hpow]
      have h2 := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) (show (1/2:ℝ) ≤ 2/3 by norm_num)
      have h3 := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4) ht₄ (by norm_num : (0:ℝ) ≤ 2/3)
      have h4 : (4:ℝ)^(1/2:ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
      exact h4.symm.le.trans (h2.trans h3)
    nlinarith only [hU3,mul_le_mul_of_nonneg_right h1 hU.le]
  have hNlow : 2*t ≤ N := Nat.le_ceil _
  have hNhi : (N:ℝ) ≤ 3*t := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*t by positivity)
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by linarith)
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hbound (u : ℝ) (hu : u ∈ Icc (-U) U) :
      ‖riemannZeta (spectral (t+u))-dirichletPoly N (t+u)‖ ≤ K := by
    have h1 : 1 ≤ t+u := by linarith [hu.1]
    have h2 : t+u ≤ (N:ℝ) := by linarith [hu.2]
    have h3 : (N:ℝ) ≤ 100*(t+u) := by linarith [hu.1]
    have h := htrunc N (t+u) h1 h2 h3
    rw [poly_eq hN1] at h
    refine h.trans (mul_le_of_le_one_right hK ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hpt (u : ℝ) (hu : u ∈ Icc (-U) U) :
      criticalSquare (t+u) ≤ 2*‖dirichletPoly N (t+u)‖^2+2*K^2 := by
    let z := riemannZeta (spectral (t+u))
    let P := dirichletPoly N (t+u)
    have hh : ‖z‖ ≤ ‖P‖+K := by
      have he := norm_add_le P (z-P)
      rw [add_sub_cancel] at he
      exact he.trans (add_le_add le_rfl (hbound u hu))
    have hz := pow_le_pow_left₀ (norm_nonneg z) hh 2
    dsimp [criticalSquare]
    nlinarith only [hz, sq_nonneg (‖P‖-K)]
  have hP : Continuous (dirichletPoly N) := by
    unfold dirichletPoly
    exact continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hcont : Continuous fun u : ℝ => ‖dirichletPoly N (t+u)‖^2 :=
    (hP.comp (by fun_prop)).norm.pow 2
  have hI := intervalIntegral.integral_mono_on (μ:=volume) (show -U ≤ U by linarith)
    ((criticalSquare_continuous.comp (by fun_prop)).intervalIntegrable _ _)
    (((hcont.const_mul (2:ℝ)).add continuous_const).intervalIntegrable _ _) hpt
  simp only [Pi.add_apply,Function.comp_apply] at hI
  rw [intervalIntegral.integral_add ((hcont.const_mul (2:ℝ)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hI
  have hp := hpoly U t N hU hN1 (by rw [hU3]; linarith) (by rw [hU3]; linarith) (by rw [hU3]; linarith)
  have hlogN : 1+Real.log N ≤ 4*Real.log t := by
    have hh := Real.log_le_log hN₀ hNhi
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) ht₀.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hh := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ B*U by positivity)
  have hK' := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log t by linarith)
    (show 0 ≤ 4*K^2*U by positivity)
  change _ ≤ (8*B+4*K^2)*U*Real.log t
  nlinarith only [hI,hp,hh,hK']

private theorem integral_by_cover {f : ℝ → ℝ} (hC : Continuous f) {a b h M : ℝ}
    (hab : a ≤ b) (hh : 0 < h) (hM : 0 ≤ M)
    (hshort : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x ≤ h → ∫ t in x..y, f t ≤ M) :
    (∫ t in a..b, f t) ≤ M*((b-a)/h+1) := by
  have hstep (n : ℕ) (y : ℝ) (ha : a ≤ y) (hy : y ≤ b) (hyn : y ≤ a+n*h) :
      (∫ t in a..y, f t) ≤ (n:ℝ)*M := by
    induction n generalizing y with
    | zero =>
      have he : y = a := le_antisymm (by simpa using hyn) ha
      simp [he]
    | succ n ih =>
      let z := a+n*h
      by_cases hz : y ≤ z
      · have hp := ih y ha hy hz
        have he : (n:ℝ)*M ≤ (n.succ:ℝ)*M := by gcongr; omega
        exact hp.trans he
      · have hzy : z ≤ y := le_of_not_ge hz
        have haz : a ≤ z := le_add_of_nonneg_right (by positivity)
        have hz0 : z ≤ a+n*h := le_rfl
        have hp := ih z haz (hzy.trans hy) hz0
        have htail := hshort z y haz hzy hy (by dsimp [z]; push_cast at hyn; linarith)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable a z) (hC.intervalIntegrable z y)]
        push_cast
        linarith
  let K := ⌈(b-a)/h⌉₊
  have hq : 0 ≤ (b-a)/h := div_nonneg (sub_nonneg.mpr hab) hh.le
  have hK : (b-a)/h ≤ K := Nat.le_ceil _
  have hK' : (K:ℝ) ≤ (b-a)/h+1 := (Nat.ceil_lt_add_one hq).le
  have hB : b ≤ a+K*h := by linarith [(div_le_iff₀ hh).mp hK]
  exact (hstep K b hab le_rfl hB).trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hK' hM)

/-- The local mean-square estimate is uniform for all subintervals of the
height band used by the contour, including intervals shorter than `X^(1/3)`. -/
theorem local_critical_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ X a b : ℝ,
    Real.exp 8 ≤ X → X/4 ≤ a → a ≤ b → b ≤ 3*X →
    (∫ t in a..b, criticalSquare t) ≤ C*((b-a)+X^(1/3:ℝ))*Real.log X := by
  obtain ⟨B,hB,hshort⟩ := short_critical_mass
  refine ⟨4*B,by positivity,?_⟩
  intro X a b hX ha hab hb
  let H := X^(1/3:ℝ)
  have hX₀ : 0 < X := (Real.exp_pos _).trans_le hX
  have hLX : 8 ≤ Real.log X := (Real.le_log_iff_exp_le hX₀).mpr hX
  have hH : 0 < H := by unfold H; positivity
  have hsmall (a' b' : ℝ) (ha' : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ b) (hlen : b'-a' ≤ H) :
      (∫ t in a'..b', criticalSquare t) ≤ 4*B*H*Real.log X := by
    let t := (a'+b')/2
    let U := t^(1/3:ℝ)
    have htlo : X/4 ≤ t := by unfold t; linarith
    have hthi : t ≤ 3*X := by unfold t; linarith
    have ht : Real.exp 4 ≤ t := by
      have he : 4*Real.exp 4 ≤ Real.exp 8 := by
        rw [show (8:ℝ)=4+4 by norm_num,Real.exp_add]
        nlinarith [Real.add_one_le_exp (4:ℝ),Real.exp_pos (4:ℝ)]
      linarith
    have ht₀ : 0 < t := (Real.exp_pos _).trans_le ht
    have hU : 0 < U := by unfold U; positivity
    have hUlo : H/2 ≤ U := by
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ X/4) htlo (by norm_num : (0:ℝ) ≤ 1/3)
      rw [Real.div_rpow hX₀.le (by norm_num : (0:ℝ) ≤ 4)] at h
      have h4 : (4:ℝ)^(1/3:ℝ) ≤ 2 := by
        have hh : (4:ℝ)^(1/3:ℝ) ≤ (4:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rwa [← Real.sqrt_eq_rpow, show Real.sqrt 4 = 2 by norm_num] at hh
      exact (div_le_div_of_nonneg_left hH.le (by positivity) h4).trans h
    have hUhi : U ≤ 2*H := by
      have h := Real.rpow_le_rpow ht₀.le hthi (by norm_num : (0:ℝ) ≤ 1/3)
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hX₀.le] at h
      have h3 : (3:ℝ)^(1/3:ℝ) ≤ 2 := by
        have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 8) (by norm_num : (0:ℝ) ≤ 1/3)
        have h8 : (8:ℝ)^(1/3:ℝ) = 2 := by
          rw [show (8:ℝ) = (2:ℝ)^3 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [h8] at hh
      exact h.trans (mul_le_mul_of_nonneg_right h3 hH.le)
    have hlog : Real.log t ≤ 2*Real.log X := by
      have h := Real.log_le_log ht₀ hthi
      rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hX₀.ne'] at h
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    have hs := hshort t ht
    have hmid : (∫ s in t-U..t+U, criticalSquare s) ≤ B*U*Real.log t := by
      have he : (∫ u in -U..U, criticalSquare (t+u)) = ∫ s in t-U..t+U, criticalSquare s := by
        simpa only [neg_add_eq_sub,add_comm t] using
          (intervalIntegral.integral_comp_add_right criticalSquare t (a := -U) (b := U))
      rw [← he]
      exact hs
    have hm := intervalIntegral.integral_mono_interval (μ:=volume) (f:=criticalSquare)
      (show t-U ≤ a' by dsimp [t]; linarith) hab' (show b' ≤ t+U by dsimp [t]; linarith)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (criticalSquare_continuous.intervalIntegrable (t-U) (t+U))
    refine hm.trans (hmid.trans ?_)
    have hL₀ : 0 ≤ Real.log t := Real.log_nonneg (by linarith [Real.add_one_le_exp (4:ℝ)])
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hUhi hB) hlog hL₀ (by positivity)
    nlinarith only [h]
  have h := integral_by_cover criticalSquare_continuous hab hH
    (show 0 ≤ 4*B*H*Real.log X by positivity) hsmall
  refine h.trans_eq ?_
  field_simp <;> ring

end CubicLocalZetaMean

end

open Complex MeasureTheory Set Filter Topology

/-- The pure cubic term is negligible at the sixth moment's logarithmic scale. -/
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1.H2 := by
  obtain ⟨C, hC, hmass⟩ := CubicLocalZetaMean.local_critical_mean
  have hmass' : CubicOneInputContour.CriticalMassBound C := by
    simpa only [CubicOneInputContour.CriticalMassBound, CubicOneInputContour.lineMass,
      CubicLocalZetaMean.criticalSquare, CubicZetaEulerTruncation.spectral] using hmass
  exact CubicOneInputContour.cubic_from_local_mass hC hmass'
