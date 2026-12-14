/-
SPDX-License-Identifier: Apache-2.0
Formal statement by dzako (upstream commit 81f213429cc67fa28cac6ee1059fb3c266999dbf).
Proof from @dzako (PR #193545, commit d7ee07bab8f77279a42ed1055677d4f0ff3f262e).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d7ee07bab8f77279a42ed1055677d4f0ff3f262e/proofs/mo-414554.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_414554

/-!
# Proof for mo-414554

We exhibit the explicit real-coefficient quadratic polynomial vector field
`P(x, y) = x² + 1`, `Q(x, y) = a₀ y + x` with `a₀ = log 3 / π ∈ ℝ`, i.e.,
`X₀(z, w) = (z² + 1, a₀ w + z)` on `ℂ²`:

1. `P₀ = X 0 ^ 2 + 1` and `Q₀ = C a₀ * X 1 + X 0` are relatively prime in `ℝ[x, y]`.
2. Setting `uMob(z) = (1 + i z) / (1 - i z)` and `c₀ = 1 + i a₀ / 2`, the explicit integral
   `wStar(z) = -i / a₀ - u / (c₀ (1 + u)) - (u² / c₀) ∫₀¹ t^(1 + i a₀/2) / (1 + u t)² dt`
   defines a holomorphic solution of `(z² + 1) w'(z) = a₀ w(z) + z` on `ℂ \ i(-∞, -1]`,
   whose conjugate reflection `wStarNeg(z) = conj (wStar (conj z))` solves the same ODE on
   `ℂ \ i[1, ∞)`. At `z = 0` (`u = 1`), `y₀ := Im(wStar 0) ≤ -1/a₀ + 3/4 < -3/4 < 0`.
3. The leaf `L = Leaf X₀ (0, wStar 0)` is a complex limit cycle: it contains `p₁ = (i/3, wStar(i/3))`,
   and along the exact closed real-time loop `γ(s) = (zLoop(π s), wStar(zLoop(π s)))` around `z = i`,
   the exact global flow realizes the nontrivial linear holonomy `h(u) = 3 u` on `σ(u) = (i/3, wStar(i/3) + u)`.
4. Three explicit star-shaped charts `Ω₀`, `U₊ = {Im z > 1}`, `U₋ = {Im z < -1}` carry explicit
   first integrals `H₀, H₊, H₋` whose transition laws act on `Y = (Im H₀ + y₀) / y₀` by
   `Y ↦ 3 Y ± 2` and their inverses, preserving the odd triadic rationals `{m / 3^k : Odd m}`.
   Since `p₀` has `Y = 1` (odd) while every `(x, y) ∈ ℝ²` has `Y = 0` (even), `L ∩ ℝ² = ∅`.
5. Explicit smooth flow-paths circling `-i` once and `+i` `n` times, followed by a real-axis
   segment, place `(x, wStar x + exp(a₀ arctan x) · 4 · 3^n · i y₀) ∈ L` for every `x ∈ ℝ` and
   `n ∈ ℕ`. Any polynomial `F ∈ ℂ[z, w]` vanishing on `L` therefore vanishes identically, so `L`
   is not an algebraic leaf.
-/

open OMA.S_mo_414554

namespace OMA.P_mo_414554

/-! ### Section 1: Constants, vector field, and coprimality -/

private noncomputable def a0 : ℝ := Real.log 3 / Real.pi

private lemma a0_pos : 0 < a0 :=
  div_pos (Real.log_pos (by norm_num)) Real.pi_pos

private lemma a0_ne_zero : a0 ≠ 0 := a0_pos.ne'

private lemma a0_mul_pi : a0 * Real.pi = Real.log 3 :=
  div_mul_cancel₀ (Real.log 3) Real.pi_ne_zero

private lemma exp_a0_pi : Real.exp (a0 * Real.pi) = 3 := by
  rw [a0_mul_pi, Real.exp_log (by norm_num)]

private lemma exp_a0_pi_div_two_sq :
    Real.exp (a0 * Real.pi / 2) * Real.exp (a0 * Real.pi / 2) = 3 := by
  rw [← Real.exp_add, show a0 * Real.pi / 2 + a0 * Real.pi / 2 = a0 * Real.pi by ring, exp_a0_pi]

private lemma exp_neg_a0_pi_div_two_mul_three :
    3 * Real.exp (-(a0 * Real.pi / 2)) = Real.exp (a0 * Real.pi / 2) := by
  have h1 : Real.exp (a0 * Real.pi / 2) * Real.exp (-(a0 * Real.pi / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    3 * Real.exp (-(a0 * Real.pi / 2))
        = (Real.exp (a0 * Real.pi / 2) * Real.exp (a0 * Real.pi / 2)) *
            Real.exp (-(a0 * Real.pi / 2)) := by rw [exp_a0_pi_div_two_sq]
    _ = Real.exp (a0 * Real.pi / 2) *
          (Real.exp (a0 * Real.pi / 2) * Real.exp (-(a0 * Real.pi / 2))) := by ring
    _ = Real.exp (a0 * Real.pi / 2) := by rw [h1, mul_one]

private lemma inv_a0_gt_three_halves : (3 : ℝ) / 2 < 1 / a0 := by
  have hlog : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [show 1 / a0 = Real.pi / Real.log 3 by simp [a0]]
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog_pos]
  nlinarith

private noncomputable def P0 : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 + 1

private noncomputable def Q0 : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a0 * MvPolynomial.X 1 + MvPolynomial.X 0

private noncomputable def X0 (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 ^ 2 + 1, (a0 : ℂ) * p.2 + p.1)

private lemma evalVec_P0_Q0 : evalVec P0 Q0 = X0 := by
  funext p
  simp [evalVec, P0, Q0, X0]

private lemma isRelPrime_P0_Q0 : IsRelPrime P0 Q0 := by
  intro d hdP hdQ
  let sw := MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
  let e1 := MvPolynomial.finSuccEquiv ℝ 1
  let e := sw.toRingEquiv.trans e1.toRingEquiv
  have hsw0 : sw (MvPolynomial.X 0) = MvPolynomial.X 1 := by
    simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  have hsw1 : sw (MvPolynomial.X 1) = MvPolynomial.X 0 := by
    simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  have he1_X0 : e1 (MvPolynomial.X 0) = Polynomial.X := by
    exact MvPolynomial.finSuccEquiv_X_zero
  have he1_X1 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
    change MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))) =
      Polynomial.C (MvPolynomial.X 0)
    exact MvPolynomial.finSuccEquiv_X_succ
  have heP : e P0 = Polynomial.C (MvPolynomial.X 0 ^ 2 + 1) := by
    change e1 (sw (MvPolynomial.X 0 ^ 2 + 1)) = _
    rw [map_add, map_pow, map_one, hsw0, map_add, map_pow, map_one, he1_X1]
    simp [map_add, map_pow]
  have heQ : e Q0 =
      Polynomial.C (MvPolynomial.C a0) * Polynomial.X + Polynomial.C (MvPolynomial.X 0) := by
    change e1 (sw (MvPolynomial.C a0 * MvPolynomial.X 1 + MvPolynomial.X 0)) = _
    rw [map_add, map_mul, hsw1, hsw0]
    have hswC : sw (MvPolynomial.C a0) = MvPolynomial.C a0 := by
      simp [sw, MvPolynomial.renameEquiv_apply]
    rw [hswC, map_add, map_mul, he1_X0, he1_X1]
    have he1C : e1 (MvPolynomial.C a0) = Polynomial.C (MvPolynomial.C a0) := by
      have hc := e1.commutes a0
      simpa [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] using hc
    rw [he1C]
  have h1 : e d ∣ Polynomial.C (MvPolynomial.X 0 ^ 2 + 1) := by
    rw [← heP]; exact map_dvd e hdP
  have h2 : e d ∣ Polynomial.C (MvPolynomial.C a0) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0) := by
    rw [← heQ]; exact map_dvd e hdQ
  rcases h1 with ⟨g, hg⟩
  have hCne : (Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 2 + 1) :
      Polynomial (MvPolynomial (Fin 1) ℝ)) ≠ 0 := by
    intro h0
    have hmv : (MvPolynomial.X (0 : Fin 1) ^ 2 + 1 : MvPolynomial (Fin 1) ℝ) = 0 :=
      Polynomial.C_eq_zero.mp h0
    have hev := congr_arg (MvPolynomial.eval (fun _ => (0 : ℝ))) hmv
    simp at hev
  have hed_ne : e d ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hg; exact hCne hg
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hCne hg
  have hdeg : (e d).natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hed_ne hg_ne
    rw [← hg, Polynomial.natDegree_C] at hmul
    omega
  have hed_eq : e d = Polynomial.C ((e d).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rcases h2 with ⟨f, hf⟩
  rw [hed_eq] at hf
  have hcoeff : MvPolynomial.C a0 = (e d).coeff 0 * f.coeff 1 := by
    have h := congr_arg (fun p => p.coeff 1) hf
    simpa [Polynomial.coeff_C_mul] using h
  have hunit_c : IsUnit ((e d).coeff 0) := by
    refine isUnit_iff_exists_inv.mpr ⟨f.coeff 1 * MvPolynomial.C a0⁻¹, ?_⟩
    calc
      (e d).coeff 0 * (f.coeff 1 * MvPolynomial.C a0⁻¹)
          = ((e d).coeff 0 * f.coeff 1) * MvPolynomial.C a0⁻¹ := by ring
      _ = MvPolynomial.C a0 * MvPolynomial.C a0⁻¹ := by rw [← hcoeff]
      _ = MvPolynomial.C (a0 * a0⁻¹) := by rw [← map_mul]
      _ = 1 := by rw [mul_inv_cancel₀ a0_ne_zero, map_one]
  have hunit_ed : IsUnit (e d) := by
    rw [hed_eq]; exact hunit_c.map Polynomial.C
  exact (MulEquiv.isUnit_map (f := e.toMulEquiv)).mp hunit_ed

/-! ### Section 2: Explicit holomorphic solution `wStar` and `wStarNeg` -/

private noncomputable def c0 : ℂ := 1 + Complex.I * ((a0 : ℂ) / 2)

private lemma c0_re : c0.re = 1 := by simp [c0]

private lemma c0_ne_zero : c0 ≠ 0 := by
  intro h; have := congr_arg Complex.re h; simp [c0_re] at this

private lemma one_le_norm_c0 : (1 : ℝ) ≤ ‖c0‖ := by
  calc
    (1 : ℝ) = |c0.re| := by rw [c0_re, abs_one]
    _ ≤ ‖c0‖ := Complex.abs_re_le_norm c0

private noncomputable def gFun (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) * Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ)) else 0

private lemma gFun_zero : gFun 0 = 0 := by simp [gFun]

private lemma gFun_one : gFun 1 = 1 := by simp [gFun]

private lemma norm_exp_ia0_log (t : ℝ) :
    ‖Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ)).re = 0 := by
    simp
  rw [hre, Real.exp_zero]

private lemma norm_gFun_of_nonneg {t : ℝ} (ht : 0 ≤ t) : ‖gFun t‖ = t := by
  by_cases hpos : 0 < t
  · simp only [gFun, if_pos hpos, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      norm_exp_ia0_log, mul_one]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht
    simp [ht0, gFun]

private lemma norm_gFun_le (t : ℝ) : ‖gFun t‖ ≤ |t| := by
  by_cases hpos : 0 < t
  · rw [norm_gFun_of_nonneg hpos.le, abs_of_pos hpos]
  · simp [gFun, hpos]

private lemma continuous_gFun : Continuous gFun := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with hlt | rfl | hgt
  · have hev : gFun =ᶠ[nhds t₀] (fun _ => (0 : ℂ)) := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      simp [gFun, not_lt.mpr ht.le]
    exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun t ht => ?_⟩
    rw [gFun_zero, dist_zero_right]
    rw [Real.dist_eq, sub_zero] at ht
    exact (norm_gFun_le t).trans_lt ht
  · have hev : gFun =ᶠ[nhds t₀]
        (fun t : ℝ => (t : ℂ) * Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ))) := by
      filter_upwards [lt_mem_nhds hgt] with t ht
      simp [gFun, ht]
    have hcont : ContinuousAt
        (fun t : ℝ => (t : ℂ) * Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ))) t₀ := by
      have h1 : ContinuousAt (fun t : ℝ => (t : ℂ)) t₀ := Complex.continuous_ofReal.continuousAt
      have h2 : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) t₀ :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hgt.ne')
      exact h1.mul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul h2))
    exact hcont.congr hev.symm

private lemma hasDerivAt_mul_gFun (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * gFun s) ((c0 + 1) * gFun t) t := by
  by_cases hpos : 0 < t
  · have hev : (fun s : ℝ => (s : ℂ) * gFun s) =ᶠ[nhds t]
        (fun s : ℝ => (s : ℂ) ^ 2 * Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log s : ℂ))) := by
      filter_upwards [lt_mem_nhds hpos] with s hs
      simp [gFun, hs, sq, mul_assoc]
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa [sq, two_mul] using hof.fun_mul hof
    have hlog : HasDerivAt (fun s : ℝ => (Real.log s : ℂ)) ((t : ℂ)⁻¹) t := by
      have hr : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log hpos.ne'
      simpa [Complex.ofReal_inv] using hr.ofReal_comp
    have hexp : HasDerivAt
        (fun s : ℝ => Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log s : ℂ)))
        (Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ)) *
          (Complex.I * ((a0 : ℂ) / 2) * (t : ℂ)⁻¹)) t := by
      have harg := hlog.const_mul (Complex.I * ((a0 : ℂ) / 2))
      simpa using harg.cexp
    have hprod := hsq.fun_mul hexp
    have hderiv_eq :
        2 * (t : ℂ) * Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ)) +
          (t : ℂ) ^ 2 * (Complex.exp (Complex.I * ((a0 : ℂ) / 2) * (Real.log t : ℂ)) *
            (Complex.I * ((a0 : ℂ) / 2) * (t : ℂ)⁻¹)) =
        (c0 + 1) * gFun t := by
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      simp only [gFun, if_pos hpos, c0]
      field_simp [htne]
      ring
    rw [hderiv_eq] at hprod
    exact hprod.congr_of_eventuallyEq hev
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht
    subst ht0
    rw [gFun_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    simp only [zero_add, Complex.ofReal_zero, gFun_zero, mul_zero, sub_zero, smul_zero,
      norm_mul, Complex.norm_real]
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hle : ‖gFun h‖ ≤ ε := (norm_gFun_le h).trans (by simpa [Real.norm_eq_abs] using hh.le)
    rw [mul_comm ε ‖h‖]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg h)

private def SlitU : Set ℂ :=
  {u : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + u * (t : ℂ) ≠ 0}

private lemma mem_SlitU_of_im_ne_or_gt {u : ℂ} (h : u.im ≠ 0 ∨ -1 < u.re) : u ∈ SlitU := by
  intro t ht heq
  have htne : t ≠ 0 := by
    intro h0; subst h0; simp at heq
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
  have hre : 1 + u.re * t = 0 := by
    have := congr_arg Complex.re heq
    simpa using this
  have him : u.im * t = 0 := by
    have := congr_arg Complex.im heq
    simpa using this
  rcases h with him_ne | hre_gt
  · exact him_ne ((mul_eq_zero.mp him).resolve_right htne)
  · nlinarith [ht.2]

private lemma exists_pos_lower_bound_SlitU {u₀ : ℂ} (hu₀ : u₀ ∈ SlitU) :
    ∃ m > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ ‖1 + u₀ * (t : ℂ)‖ := by
  have hcont : ContinuousOn (fun t : ℝ => ‖1 + u₀ * (t : ℂ)‖) (Set.Icc (0 : ℝ) 1) := by
    exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).norm).continuousOn
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  refine ⟨‖1 + u₀ * (t₁ : ℂ)‖, norm_pos_iff.mpr (hu₀ t₁ ht₁), fun t ht => hmin ht⟩

private lemma isOpen_SlitU : IsOpen SlitU := by
  rw [Metric.isOpen_iff]
  intro u₀ hu₀
  obtain ⟨m, hm, hlb⟩ := exists_pos_lower_bound_SlitU hu₀
  refine ⟨m / 2, half_pos hm, fun u hu t ht => ?_⟩
  have hdist : ‖u - u₀‖ < m / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hdiff : ‖(1 + u * (t : ℂ)) - (1 + u₀ * (t : ℂ))‖ < m / 2 := by
    have heq : (1 + u * (t : ℂ)) - (1 + u₀ * (t : ℂ)) = (u - u₀) * (t : ℂ) := by ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc ‖u - u₀‖ * t ≤ ‖u - u₀‖ * 1 := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
      _ = ‖u - u₀‖ := mul_one _
      _ < m / 2 := hdist
  have hpos : 0 < ‖1 + u * (t : ℂ)‖ := by
    have htri := norm_sub_norm_le (1 + u₀ * (t : ℂ)) (1 + u * (t : ℂ))
    rw [norm_sub_rev] at htri
    linarith [hlb t ht]
  exact norm_pos_iff.mp hpos

private noncomputable def FFun (u : ℂ) : ℂ :=
  -Complex.I / (a0 : ℂ) - u / (c0 * (1 + u)) -
    (u ^ 2 / c0) * ∫ t in (0 : ℝ)..1, gFun t / (1 + u * (t : ℂ)) ^ 2

private lemma hasDerivAt_FFun_ode {u₀ : ℂ} (hu₀ : u₀ ∈ SlitU) :
    ∃ d : ℂ, HasDerivAt FFun d u₀ ∧
      u₀ * d + Complex.I * ((a0 : ℂ) / 2) * FFun u₀ = (1 - u₀) / (2 * (1 + u₀)) := by
  obtain ⟨m, hm, hlb⟩ := exists_pos_lower_bound_SlitU hu₀
  have h1u₀ : 1 + u₀ ≠ 0 := by simpa using hu₀ 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hlb_ball : ∀ u ∈ Metric.ball u₀ (m / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      m / 2 ≤ ‖1 + u * (t : ℂ)‖ := by
    intro u hu t ht
    have hdist : ‖u - u₀‖ < m / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hdiff : ‖(1 + u * (t : ℂ)) - (1 + u₀ * (t : ℂ))‖ ≤ m / 2 := by
      have heq : (1 + u * (t : ℂ)) - (1 + u₀ * (t : ℂ)) = (u - u₀) * (t : ℂ) := by ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc ‖u - u₀‖ * t ≤ ‖u - u₀‖ * 1 := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
        _ = ‖u - u₀‖ := mul_one _
        _ ≤ m / 2 := hdist.le
    have htri := norm_sub_norm_le (1 + u₀ * (t : ℂ)) (1 + u * (t : ℂ))
    rw [norm_sub_rev] at htri
    linarith [hlb t ht]
  let K : ℂ → ℝ → ℂ := fun u t => gFun t / (1 + u * (t : ℂ)) ^ 2
  let K' : ℂ → ℝ → ℂ := fun u t => -2 * (t : ℂ) * gFun t / (1 + u * (t : ℂ)) ^ 3
  let B : ℝ := 2 / (m / 2) ^ 3
  have hK_deriv : HasDerivAt (fun u : ℂ => ∫ t in (0 : ℝ)..1, K u t)
      (∫ t in (0 : ℝ)..1, K' u₀ t) u₀ := by
    have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := K) (F' := K') (x₀ := u₀) (s := Metric.ball u₀ (m / 2))
      (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume) (bound := fun _ => B)
      (Metric.ball_mem_nhds u₀ (half_pos hm))
      (by
        filter_upwards [Metric.ball_mem_nhds u₀ (half_pos hm)] with u hu
        have hcont : ContinuousOn (K u) (Set.Icc 0 1) := by
          refine continuous_gFun.continuousOn.div ?_ ?_
          · exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow 2).continuousOn
          · intro t ht
            exact pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm) (hlb_ball u hu t ht)))
        rw [Set.uIoc_of_le zero_le_one]
        exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        have hcont : ContinuousOn (K u₀) (Set.Icc 0 1) := by
          refine continuous_gFun.continuousOn.div ?_ ?_
          · exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow 2).continuousOn
          · intro t ht; exact pow_ne_zero 2 (hu₀ t ht)
        exact hcont.intervalIntegrable_of_Icc zero_le_one)
      (by
        have hcont : ContinuousOn (K' u₀) (Set.Icc 0 1) := by
          refine ((continuous_const.mul Complex.continuous_ofReal).mul continuous_gFun).continuousOn.div ?_ ?_
          · exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow 3).continuousOn
          · intro t ht; exact pow_ne_zero 3 (hu₀ t ht)
        rw [Set.uIoc_of_le zero_le_one]
        exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards with t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        intro u hu
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
        have hden : m / 2 ≤ ‖1 + u * (t : ℂ)‖ := hlb_ball u hu t htIcc
        have hm2 : 0 < m / 2 := half_pos hm
        simp only [K', norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg htIcc.1, norm_gFun_of_nonneg htIcc.1]
        have hnum : 2 * t * t ≤ 2 := by nlinarith [htIcc.1, htIcc.2]
        have hden3 : (m / 2) ^ 3 ≤ ‖1 + u * (t : ℂ)‖ ^ 3 :=
          pow_le_pow_left₀ hm2.le hden 3
        exact div_le_div₀ (by positivity) hnum (pow_pos hm2 3) hden3)
      intervalIntegrable_const
      (by
        filter_upwards with t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        intro u hu
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
        have hne : 1 + u * (t : ℂ) ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm) (hlb_ball u hu t htIcc))
        have hlin : HasDerivAt (fun v : ℂ => 1 + v * (t : ℂ)) (t : ℂ) u := by
          simpa using ((hasDerivAt_id u).mul_const (t : ℂ)).const_add (1 : ℂ)
        have hsq : HasDerivAt (fun v : ℂ => (1 + v * (t : ℂ)) ^ 2)
            (2 * (1 + u * (t : ℂ)) * (t : ℂ)) u := by
          have h1 := hlin.fun_mul hlin
          have hfn : (fun v : ℂ => (1 + v * (t : ℂ)) * (1 + v * (t : ℂ))) =
              fun v : ℂ => (1 + v * (t : ℂ)) ^ 2 := by funext v; ring
          rw [hfn] at h1
          exact h1.congr_deriv (by ring)
        have hdiv : HasDerivAt (fun v : ℂ => gFun t / (1 + v * (t : ℂ)) ^ 2)
            (K' u t) u := by
          have hd := (hasDerivAt_const u (gFun t)).fun_div hsq (pow_ne_zero 2 hne)
          exact hd.congr_deriv (by simp only [K']; field_simp [hne]; ring)
        exact hdiv)
    exact h1.2
  -- Now differentiate FFun at u₀
  have hterm2 : HasDerivAt (fun u : ℂ => u / (c0 * (1 + u))) (1 / (c0 * (1 + u₀) ^ 2)) u₀ := by
    have hden : HasDerivAt (fun u : ℂ => c0 * (1 + u)) c0 u₀ := by
      simpa using ((hasDerivAt_id u₀).const_add (1 : ℂ)).const_mul c0
    have hd := (hasDerivAt_id u₀).fun_div hden (mul_ne_zero c0_ne_zero h1u₀)
    exact hd.congr_deriv (by simp only [id]; field_simp [c0_ne_zero, h1u₀]; ring)
  have hterm3_pref : HasDerivAt (fun u : ℂ => u ^ 2 / c0) (2 * u₀ / c0) u₀ := by
    have hsq : HasDerivAt (fun u : ℂ => u ^ 2) (2 * u₀) u₀ :=
      (hasDerivAt_pow 2 u₀).congr_deriv (by ring)
    exact hsq.div_const c0
  have hterm3 := hterm3_pref.fun_mul hK_deriv
  have hFFun : HasDerivAt FFun
      (-(1 / (c0 * (1 + u₀) ^ 2)) -
        (2 * u₀ / c0 * (∫ t in (0 : ℝ)..1, K u₀ t) +
          u₀ ^ 2 / c0 * (∫ t in (0 : ℝ)..1, K' u₀ t))) u₀ := by
    have h12 : HasDerivAt (fun u : ℂ => -Complex.I / (a0 : ℂ) - u / (c0 * (1 + u)))
        (-(1 / (c0 * (1 + u₀) ^ 2))) u₀ := by
      exact ((hasDerivAt_const u₀ (-Complex.I / (a0 : ℂ))).fun_sub hterm2).congr_deriv (by ring)
    exact h12.fun_sub hterm3
  refine ⟨_, hFFun, ?_⟩
  -- FTC identity on [0, 1] for H(t) = t * gFun t / (1 + u₀ * t)^2
  let H : ℝ → ℂ := fun t => (t : ℂ) * gFun t / (1 + u₀ * (t : ℂ)) ^ 2
  let H' : ℝ → ℂ := fun t => (c0 + 1) * K u₀ t + u₀ * K' u₀ t
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (H' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hne : 1 + u₀ * (t : ℂ) ≠ 0 := hu₀ t ht
    have hnum := hasDerivAt_mul_gFun t ht.1
    have hlin : HasDerivAt (fun s : ℝ => 1 + u₀ * (s : ℂ)) u₀ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul u₀).const_add (1 : ℂ)
    have hsq : HasDerivAt (fun s : ℝ => (1 + u₀ * (s : ℂ)) ^ 2)
        (2 * (1 + u₀ * (t : ℂ)) * u₀) t := by
      have h1 := hlin.fun_mul hlin
      have hfn : (fun s : ℝ => (1 + u₀ * (s : ℂ)) * (1 + u₀ * (s : ℂ))) =
          fun s : ℝ => (1 + u₀ * (s : ℂ)) ^ 2 := by funext s; ring
      rw [hfn] at h1
      exact h1.congr_deriv (by ring)
    have hdiv := hnum.fun_div hsq (pow_ne_zero 2 hne)
    exact hdiv.congr_deriv (by simp only [H', K, K']; field_simp [hne]; ring)
  have hK_int : IntervalIntegrable (K u₀) MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (K u₀) (Set.Icc 0 1) := by
      refine continuous_gFun.continuousOn.div ?_ ?_
      · exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow 2).continuousOn
      · intro t ht; exact pow_ne_zero 2 (hu₀ t ht)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hK'_int : IntervalIntegrable (K' u₀) MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (K' u₀) (Set.Icc 0 1) := by
      refine ((continuous_const.mul Complex.continuous_ofReal).mul continuous_gFun).continuousOn.div ?_ ?_
      · exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow 3).continuousOn
      · intro t ht; exact pow_ne_zero 3 (hu₀ t ht)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hH'_int : IntervalIntegrable H' MeasureTheory.volume 0 1 :=
    (hK_int.const_mul (c0 + 1)).add (hK'_int.const_mul u₀)
  have hftc : ∫ t in (0 : ℝ)..1, H' t = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH'_int
  have hftc_expand :
      (c0 + 1) * (∫ t in (0 : ℝ)..1, K u₀ t) + u₀ * (∫ t in (0 : ℝ)..1, K' u₀ t) =
        1 / (1 + u₀) ^ 2 := by
    have hadd : ∫ t in (0 : ℝ)..1, H' t =
        (c0 + 1) * (∫ t in (0 : ℝ)..1, K u₀ t) + u₀ * (∫ t in (0 : ℝ)..1, K' u₀ t) := by
      simp only [H']
      rw [intervalIntegral.integral_add (hK_int.const_mul (c0 + 1)) (hK'_int.const_mul u₀),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hadd, hftc]
    simp [H, gFun_zero, gFun_one]
  -- Combine algebraically
  have ha0C : (a0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a0_ne_zero
  have hia0 : Complex.I * ((a0 : ℂ) / 2) = c0 - 1 := by simp [c0]
  have hfirst : Complex.I * ((a0 : ℂ) / 2) * (-Complex.I / (a0 : ℂ)) = 1 / 2 := by
    field_simp [ha0C]
    simp [Complex.I_sq]
  simp only [FFun]
  set I1 := ∫ t in (0 : ℝ)..1, K u₀ t
  set I2 := ∫ t in (0 : ℝ)..1, K' u₀ t
  have hcomb :
      u₀ * (-(1 / (c0 * (1 + u₀) ^ 2)) - (2 * u₀ / c0 * I1 + u₀ ^ 2 / c0 * I2)) +
        Complex.I * ((a0 : ℂ) / 2) *
          (-Complex.I / (a0 : ℂ) - u₀ / (c0 * (1 + u₀)) - u₀ ^ 2 / c0 * I1) =
      1 / 2 - u₀ / (c0 * (1 + u₀) ^ 2) - (c0 - 1) * u₀ / (c0 * (1 + u₀)) -
        (u₀ ^ 2 / c0) * ((c0 + 1) * I1 + u₀ * I2) := by
    have h1 : Complex.I * ((a0 : ℂ) / 2) *
        (-Complex.I / (a0 : ℂ) - u₀ / (c0 * (1 + u₀)) - u₀ ^ 2 / c0 * I1) =
      1 / 2 - (c0 - 1) * u₀ / (c0 * (1 + u₀)) - (c0 - 1) * (u₀ ^ 2 / c0 * I1) := by
      rw [mul_sub, mul_sub, hfirst, hia0]
      ring
    rw [h1]
    ring
  rw [hcomb, hftc_expand]
  field_simp [c0_ne_zero, h1u₀]
  ring

private noncomputable def uMob (z : ℂ) : ℂ :=
  (1 + Complex.I * z) / (1 - Complex.I * z)

private def DomPlus : Set ℂ := {z : ℂ | z.re ≠ 0 ∨ -1 < z.im}

private def DomMinus : Set ℂ := {z : ℂ | z.re ≠ 0 ∨ z.im < 1}

private lemma one_sub_I_mul_ne_zero {z : ℂ} (hz : z ∈ DomPlus) : 1 - Complex.I * z ≠ 0 := by
  intro h
  have hre : 1 + z.im = 0 := by
    have := congr_arg Complex.re h; simp at this; linarith
  have him : -z.re = 0 := by
    have := congr_arg Complex.im h; simp at this; linarith
  rcases hz with h1 | h2
  · exact h1 (by linarith)
  · linarith

private lemma one_add_I_mul_ne_zero {z : ℂ} (hz : z ∈ DomMinus) : 1 + Complex.I * z ≠ 0 := by
  intro h
  have hre : 1 - z.im = 0 := by
    have := congr_arg Complex.re h; simp at this; linarith
  have him : z.re = 0 := by
    have := congr_arg Complex.im h; simp at this; linarith
  rcases hz with h1 | h2
  · exact h1 him
  · linarith

private lemma uMob_mem_SlitU {z : ℂ} (hz : z ∈ DomPlus) : uMob z ∈ SlitU := by
  have hden := one_sub_I_mul_ne_zero hz
  intro t ht heq
  have hnum : (1 - Complex.I * z) + (1 + Complex.I * z) * (t : ℂ) = 0 := by
    have hmul := congr_arg (· * (1 - Complex.I * z)) heq
    simp only [uMob, zero_mul, add_mul, one_mul] at hmul
    rw [mul_comm _ (t : ℂ), mul_assoc, div_mul_cancel₀ _ hden, mul_comm (t : ℂ)] at hmul
    exact hmul
  have hre : 1 + t + (1 - t) * z.im = 0 := by
    have := congr_arg Complex.re hnum
    simp at this; linarith
  have him : (t - 1) * z.re = 0 := by
    have := congr_arg Complex.im hnum
    simp at this; linarith
  have ht1 : t ≠ 1 := by
    intro h1; subst h1; linarith
  have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
  rcases hz with hzr | hzi
  · exact hzr ((mul_eq_zero.mp him).resolve_left (by linarith))
  · nlinarith [ht.1]

private lemma hasDerivAt_uMob {z : ℂ} (hz : z ∈ DomPlus) :
    HasDerivAt uMob (2 * Complex.I / (1 - Complex.I * z) ^ 2) z := by
  have hden := one_sub_I_mul_ne_zero hz
  have h1 : HasDerivAt (fun w : ℂ => 1 + Complex.I * w) Complex.I z := by
    simpa using ((hasDerivAt_id z).const_mul Complex.I).const_add (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => 1 - Complex.I * w) (-Complex.I) z := by
    exact ((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul Complex.I)).congr_deriv (by ring)
  have hdiv := h1.fun_div h2 hden
  exact hdiv.congr_deriv (by field_simp [hden]; ring)

private noncomputable def wStar (z : ℂ) : ℂ := FFun (uMob z)

private noncomputable def wStarNeg (z : ℂ) : ℂ := starRingEnd ℂ (wStar (starRingEnd ℂ z))

private lemma hasDerivAt_wStar {z : ℂ} (hz : z ∈ DomPlus) :
    ∃ d : ℂ, HasDerivAt wStar d z ∧ (z ^ 2 + 1) * d = (a0 : ℂ) * wStar z + z := by
  obtain ⟨df, hdf, hode⟩ := hasDerivAt_FFun_ode (uMob_mem_SlitU hz)
  have hu := hasDerivAt_uMob hz
  have hcomp : HasDerivAt wStar (df * (2 * Complex.I / (1 - Complex.I * z) ^ 2)) z :=
    hdf.comp z hu
  refine ⟨_, hcomp, ?_⟩
  have hden := one_sub_I_mul_ne_zero hz
  have h1u : 1 + uMob z = 2 / (1 - Complex.I * z) := by
    simp only [uMob]; field_simp [hden]; ring
  have h1mu : 1 - uMob z = -2 * Complex.I * z / (1 - Complex.I * z) := by
    simp only [uMob]; field_simp [hden]; ring
  have h1u_ne : 1 + uMob z ≠ 0 := by
    rw [h1u]; exact div_ne_zero (by norm_num) hden
  have hrhs : (1 - uMob z) / (2 * (1 + uMob z)) = -Complex.I * z / 2 := by
    rw [h1u, h1mu]; field_simp [hden]
  have hz2 : z ^ 2 + 1 = (1 + Complex.I * z) * (1 - Complex.I * z) := by
    ring_nf; simp [Complex.I_sq]
  have hmul := congr_arg (fun w => 2 * Complex.I * w) hode
  rw [hrhs] at hmul
  have hlhs_eq :
      2 * Complex.I * (uMob z * df + Complex.I * ((a0 : ℂ) / 2) * FFun (uMob z)) =
      (z ^ 2 + 1) * (df * (2 * Complex.I / (1 - Complex.I * z) ^ 2)) - (a0 : ℂ) * wStar z := by
    simp only [wStar, uMob]
    rw [hz2]
    field_simp [hden]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (a0 : ℂ) * FFun ((1 + Complex.I * z) / (1 - Complex.I * z)) * (1 - Complex.I * z) * hi
  have hrhs_eq : 2 * Complex.I * (-Complex.I * z / 2) = z := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      2 * Complex.I * (-Complex.I * z / 2) = -(Complex.I * Complex.I) * z := by ring
      _ = z := by rw [this]; ring
  rw [hlhs_eq, hrhs_eq] at hmul
  exact eq_add_of_sub_eq' hmul

private lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {z d : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ d) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  have h1 := hf hε
  have hcont : ContinuousAt (starRingEnd ℂ) (0 : ℂ) := Complex.continuous_conj.continuousAt
  have hpre : Filter.Tendsto (starRingEnd ℂ) (nhds (0 : ℂ)) (nhds (0 : ℂ)) := by
    simpa using hcont.tendsto
  filter_upwards [hpre h1] with h hh
  have hrew : starRingEnd ℂ (f (starRingEnd ℂ (z + h))) -
      starRingEnd ℂ (f (starRingEnd ℂ z)) - h • starRingEnd ℂ d =
    starRingEnd ℂ (f (starRingEnd ℂ z + starRingEnd ℂ h) - f (starRingEnd ℂ z) -
      (starRingEnd ℂ h) • d) := by
    simp [map_add, map_sub, map_mul, smul_eq_mul]
  rw [hrew, Complex.norm_conj]
  simpa [Complex.norm_conj] using hh

private lemma hasDerivAt_wStarNeg {z : ℂ} (hz : z ∈ DomMinus) :
    ∃ d : ℂ, HasDerivAt wStarNeg d z ∧ (z ^ 2 + 1) * d = (a0 : ℂ) * wStarNeg z + z := by
  have hzc : starRingEnd ℂ z ∈ DomPlus := by
    rcases hz with h1 | h2
    · left; simpa using h1
    · right; simp; linarith
  obtain ⟨d, hd, hode⟩ := hasDerivAt_wStar hzc
  refine ⟨starRingEnd ℂ d, hasDerivAt_conj_comp hd, ?_⟩
  have hconj := congr_arg (starRingEnd ℂ) hode
  simpa [wStarNeg, map_add, map_mul, map_pow, Complex.conj_ofReal] using hconj

private noncomputable def y0 : ℝ := (wStar 0).im

private lemma y0_lt_neg_half : y0 < -(1 : ℝ) / 2 := by
  have hu0 : uMob 0 = 1 := by simp [uMob]
  have hw0 : wStar 0 = -Complex.I / (a0 : ℂ) - 1 / (c0 * 2) -
      (1 / c0) * ∫ t in (0 : ℝ)..1, gFun t / (1 + (t : ℂ)) ^ 2 := by
    simp only [wStar, FFun, hu0]
    norm_num
  have hterm1 : (-Complex.I / (a0 : ℂ)).im = -(1 / a0) := by
    rw [neg_div, Complex.neg_im, Complex.div_ofReal_im, Complex.I_im]
  have hnorm2 : ‖(1 : ℂ) / (c0 * 2)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have hle : (2 : ℝ) ≤ ‖c0‖ * 2 := by linarith [one_le_norm_c0]
    exact one_div_le_one_div_of_le (by norm_num) hle
  have hnorm3 : ‖(1 / c0) * ∫ t in (0 : ℝ)..1, gFun t / (1 + (t : ℂ)) ^ 2‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_div, norm_one]
    have hc_inv : 1 / ‖c0‖ ≤ 1 := div_le_one_of_le₀ one_le_norm_c0 (norm_nonneg _)
    have hint_le : ‖∫ t in (0 : ℝ)..1, gFun t / (1 + (t : ℂ)) ^ 2‖ ≤ 1 / 4 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := (1 / 4 : ℝ)) (f := fun t : ℝ => gFun t / (1 + (t : ℂ)) ^ 2)
        (by
          intro t ht
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have h1t : (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
          rw [norm_div, norm_pow, h1t, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            norm_gFun_of_nonneg ht0]
          rw [div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (t - 1)])
      simpa using h1
    calc
      1 / ‖c0‖ * ‖∫ t in (0 : ℝ)..1, gFun t / (1 + (t : ℂ)) ^ 2‖
          ≤ 1 * (1 / 4) := mul_le_mul hc_inv hint_le (norm_nonneg _) zero_le_one
      _ = 1 / 4 := one_mul _
  have him2 : |((1 : ℂ) / (c0 * 2)).im| ≤ 1 / 2 :=
    (Complex.abs_im_le_norm _).trans hnorm2
  have him3 : |((1 / c0) * ∫ t in (0 : ℝ)..1, gFun t / (1 + (t : ℂ)) ^ 2).im| ≤ 1 / 4 :=
    (Complex.abs_im_le_norm _).trans hnorm3
  have hy0 : y0 = -(1 / a0) - ((1 : ℂ) / (c0 * 2)).im -
      ((1 / c0) * ∫ t in (0 : ℝ)..1, gFun t / (1 + (t : ℂ)) ^ 2).im := by
    simp only [y0, hw0, Complex.sub_im, hterm1]
  linarith [neg_abs_le ((1 : ℂ) / (c0 * 2)).im,
    neg_abs_le ((1 / c0) * ∫ t in (0 : ℝ)..1, gFun t / (1 + (t : ℂ)) ^ 2).im,
    inv_a0_gt_three_halves]

private lemma y0_ne_zero : y0 ≠ 0 := (lt_trans y0_lt_neg_half (by norm_num)).ne

/-! ### Section 3: Three star-shaped charts, first integrals, and `L ∩ ℝ² = ∅` -/

private lemma is_const_on_Icc01_of_hasDerivAt_zero {f : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f 0 t) :
    f 1 = f 0 := by
  apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have h1 := (hd t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      rw [h1.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      simp)
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)

private lemma is_const_on_ball_of_hasDerivAt_zero {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt f 0 z) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, f z = f 0 := by
  intro z hz
  apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball (0 : ℂ) r)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      have h1 := (hd w hw).hasFDerivAt.hasFDerivWithinAt (s := Metric.ball (0 : ℂ) r)
      rw [h1.fderivWithin (Metric.isOpen_ball.uniqueDiffOn w hw)]
      simp)
    hz (Metric.mem_ball_self hr)

private def Ω0 : Set ℂ := {z : ℂ | z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)}
private def Uplus : Set ℂ := {z : ℂ | 1 < z.im}
private def Uminus : Set ℂ := {z : ℂ | z.im < -1}

private lemma Ω0_sub_DomPlus : Ω0 ⊆ DomPlus := fun _ hz =>
  hz.elim Or.inl (fun h => Or.inr h.1)

private lemma Ω0_sub_DomMinus : Ω0 ⊆ DomMinus := fun _ hz =>
  hz.elim Or.inl (fun h => Or.inr h.2)

private lemma Uplus_sub_DomPlus : Uplus ⊆ DomPlus := fun _ hz =>
  Or.inr (by linarith [show (1 : ℝ) < _ from hz])

private lemma Uminus_sub_DomMinus : Uminus ⊆ DomMinus := fun _ hz =>
  Or.inr (by linarith [show _ < (-1 : ℝ) from hz])

private lemma isOpen_Ω0 : IsOpen Ω0 := by
  have h1 : IsOpen {z : ℂ | z.re ≠ 0} :=
    isOpen_ne.preimage Complex.continuous_re
  have h2 : IsOpen {z : ℂ | -1 < z.im ∧ z.im < 1} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  exact h1.union h2

private lemma isOpen_Uplus : IsOpen Uplus :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma isOpen_Uminus : IsOpen Uminus :=
  isOpen_lt Complex.continuous_im continuous_const

private lemma cover_punctured {z : ℂ} (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) :
    z ∈ Ω0 ∨ z ∈ Uplus ∨ z ∈ Uminus := by
  by_cases hre : z.re ≠ 0
  · exact Or.inl (Or.inl hre)
  · push Not at hre
    rcases lt_trichotomy z.im 1 with hlt1 | heq1 | hgt1
    · rcases lt_trichotomy z.im (-1) with hltm1 | heqm1 | hgtm1
      · exact Or.inr (Or.inr hltm1)
      · exfalso; apply h2; apply Complex.ext <;> simp [hre, heqm1]
      · exact Or.inl (Or.inr ⟨hgtm1, hlt1⟩)
    · exfalso; apply h1; apply Complex.ext <;> simp [hre, heq1]
    · exact Or.inr (Or.inl hgt1)

private noncomputable def phi0 (z : ℂ) : ℂ :=
  (Complex.log (1 + Complex.I * z) - Complex.log (1 - Complex.I * z)) / (2 * Complex.I)

private noncomputable def phiPlus (z : ℂ) : ℂ :=
  (Complex.log (-(1 + Complex.I * z)) - Complex.log (1 - Complex.I * z)) / (2 * Complex.I)

private noncomputable def phiMinus (z : ℂ) : ℂ :=
  (Complex.log (1 + Complex.I * z) - Complex.log (-(1 - Complex.I * z))) / (2 * Complex.I)

private lemma mem_slitPlane_one_add_I_of_Ω0 {z : ℂ} (hz : z ∈ Ω0) :
    1 + Complex.I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with hre | ⟨_, him⟩
  · right; simpa using hre
  · left; simp; linarith

private lemma mem_slitPlane_one_sub_I_of_Ω0 {z : ℂ} (hz : z ∈ Ω0) :
    1 - Complex.I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with hre | ⟨him, _⟩
  · right; simp [hre]
  · left; simp; linarith

private lemma hasDerivAt_phi0 {z : ℂ} (hz : z ∈ Ω0) :
    HasDerivAt phi0 (1 / (z ^ 2 + 1)) z := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (1 + Complex.I * w))
      (Complex.I / (1 + Complex.I * z)) z := by
    have ha : HasDerivAt (fun w : ℂ => 1 + Complex.I * w) Complex.I z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).const_add (1 : ℂ)
    exact ha.clog (mem_slitPlane_one_add_I_of_Ω0 hz)
  have h2 : HasDerivAt (fun w : ℂ => Complex.log (1 - Complex.I * w))
      (-Complex.I / (1 - Complex.I * z)) z := by
    have hb : HasDerivAt (fun w : ℂ => 1 - Complex.I * w) (-Complex.I) z :=
      ((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul Complex.I)).congr_deriv (by ring)
    exact hb.clog (mem_slitPlane_one_sub_I_of_Ω0 hz)
  have hd := (h1.fun_sub h2).div_const (2 * Complex.I)
  refine hd.congr_deriv ?_
  have hne1 := one_add_I_mul_ne_zero (Ω0_sub_DomMinus hz)
  have hne2 := one_sub_I_mul_ne_zero (Ω0_sub_DomPlus hz)
  have hz2 : z ^ 2 + 1 = (1 + Complex.I * z) * (1 - Complex.I * z) := by
    ring_nf; simp [Complex.I_sq]
  rw [hz2]
  field_simp [hne1, hne2, Complex.I_ne_zero]
  ring

private lemma hasDerivAt_phiPlus {z : ℂ} (hz : z ∈ Uplus) :
    HasDerivAt phiPlus (1 / (z ^ 2 + 1)) z := by
  have hsp1 : -(1 + Complex.I * z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp; linarith [show (1 : ℝ) < z.im from hz]
  have hsp2 : 1 - Complex.I * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp; linarith [show (1 : ℝ) < z.im from hz]
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (-(1 + Complex.I * w)))
      ((-Complex.I) / (-(1 + Complex.I * z))) z := by
    have ha : HasDerivAt (fun w : ℂ => -(1 + Complex.I * w)) (-Complex.I) z := by
      have ha0 : HasDerivAt (fun w : ℂ => 1 + Complex.I * w) Complex.I z := by
        simpa using ((hasDerivAt_id z).const_mul Complex.I).const_add (1 : ℂ)
      exact ha0.fun_neg
    exact ha.clog hsp1
  have h2 : HasDerivAt (fun w : ℂ => Complex.log (1 - Complex.I * w))
      (-Complex.I / (1 - Complex.I * z)) z := by
    have hb : HasDerivAt (fun w : ℂ => 1 - Complex.I * w) (-Complex.I) z :=
      ((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul Complex.I)).congr_deriv (by ring)
    exact hb.clog hsp2
  have hd := (h1.fun_sub h2).div_const (2 * Complex.I)
  refine hd.congr_deriv ?_
  have hne1 : 1 + Complex.I * z ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith [show (1 : ℝ) < z.im from hz]
  have hne2 : 1 - Complex.I * z ≠ 0 := one_sub_I_mul_ne_zero (Uplus_sub_DomPlus hz)
  have hz2 : z ^ 2 + 1 = (1 + Complex.I * z) * (1 - Complex.I * z) := by
    ring_nf; simp [Complex.I_sq]
  rw [hz2]
  field_simp [hne1, hne2, Complex.I_ne_zero]
  ring

private lemma hasDerivAt_phiMinus {z : ℂ} (hz : z ∈ Uminus) :
    HasDerivAt phiMinus (1 / (z ^ 2 + 1)) z := by
  have hsp1 : 1 + Complex.I * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp; linarith [show z.im < (-1 : ℝ) from hz]
  have hsp2 : -(1 - Complex.I * z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp; linarith [show z.im < (-1 : ℝ) from hz]
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (1 + Complex.I * w))
      (Complex.I / (1 + Complex.I * z)) z := by
    have ha : HasDerivAt (fun w : ℂ => 1 + Complex.I * w) Complex.I z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).const_add (1 : ℂ)
    exact ha.clog hsp1
  have h2 : HasDerivAt (fun w : ℂ => Complex.log (-(1 - Complex.I * w)))
      (Complex.I / (-(1 - Complex.I * z))) z := by
    have hb : HasDerivAt (fun w : ℂ => -(1 - Complex.I * w)) Complex.I z := by
      have hb0 : HasDerivAt (fun w : ℂ => 1 - Complex.I * w) (-Complex.I) z :=
        ((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul Complex.I)).congr_deriv (by ring)
      exact hb0.fun_neg.congr_deriv (by ring)
    exact hb.clog hsp2
  have hd := (h1.fun_sub h2).div_const (2 * Complex.I)
  refine hd.congr_deriv ?_
  have hne1 : 1 + Complex.I * z ≠ 0 := one_add_I_mul_ne_zero (Uminus_sub_DomMinus hz)
  have hne2 : 1 - Complex.I * z ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith [show z.im < (-1 : ℝ) from hz]
  have hz2 : z ^ 2 + 1 = (1 + Complex.I * z) * (1 - Complex.I * z) := by
    ring_nf; simp [Complex.I_sq]
  rw [hz2]
  field_simp [hne1, hne2, Complex.I_ne_zero]
  ring

private lemma log_eq_log_neg_add_I_pi {w : ℂ} (him : 0 < w.im) :
    Complex.log w = Complex.log (-w) + Complex.I * Real.pi := by
  have harg := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
  simp only [Complex.log, norm_neg, harg]
  push_cast
  ring

private lemma log_eq_log_neg_sub_I_pi {w : ℂ} (him : w.im < 0) :
    Complex.log w = Complex.log (-w) - Complex.I * Real.pi := by
  have harg := Complex.arg_neg_eq_arg_add_pi_of_im_neg him
  simp only [Complex.log, norm_neg, harg]
  push_cast
  ring

private lemma phi0_eq_phiPlus_add {z : ℂ} (hre : 0 < z.re) :
    phi0 z = phiPlus z + (Real.pi : ℂ) / 2 := by
  have him : 0 < (1 + Complex.I * z).im := by simpa using hre
  simp only [phi0, phiPlus]
  rw [log_eq_log_neg_add_I_pi him]
  field_simp [Complex.I_ne_zero]
  ring

private lemma phi0_eq_phiPlus_sub {z : ℂ} (hre : z.re < 0) :
    phi0 z = phiPlus z - (Real.pi : ℂ) / 2 := by
  have him : (1 + Complex.I * z).im < 0 := by simpa using hre
  simp only [phi0, phiPlus]
  rw [log_eq_log_neg_sub_I_pi him]
  field_simp [Complex.I_ne_zero]
  ring

private lemma phi0_eq_phiMinus_add {z : ℂ} (hre : 0 < z.re) :
    phi0 z = phiMinus z + (Real.pi : ℂ) / 2 := by
  have him : (1 - Complex.I * z).im < 0 := by simp; linarith
  simp only [phi0, phiMinus]
  rw [log_eq_log_neg_sub_I_pi him]
  field_simp [Complex.I_ne_zero]
  ring

private lemma phi0_eq_phiMinus_sub {z : ℂ} (hre : z.re < 0) :
    phi0 z = phiMinus z - (Real.pi : ℂ) / 2 := by
  have him : 0 < (1 - Complex.I * z).im := by simp; linarith
  simp only [phi0, phiMinus]
  rw [log_eq_log_neg_add_I_pi him]
  field_simp [Complex.I_ne_zero]
  ring

private noncomputable def H0 (p : ℂ × ℂ) : ℂ :=
  Complex.exp (-(a0 : ℂ) * phi0 p.1) * (p.2 - wStar p.1)

private noncomputable def Hplus (p : ℂ × ℂ) : ℂ :=
  Complex.exp (-(a0 : ℂ) * phiPlus p.1) * (p.2 - wStar p.1)

private noncomputable def Hminus (p : ℂ × ℂ) : ℂ :=
  Complex.exp (-(a0 : ℂ) * phiMinus p.1) * (p.2 - wStarNeg p.1)

private lemma exp_neg_phi0_mul_diff_eq {z : ℂ} (hz : z ∈ Ω0) :
    Complex.exp (-(a0 : ℂ) * phi0 z) * (wStar z - wStarNeg z) = 2 * Complex.I * (y0 : ℂ) := by
  let ψ : ℝ → ℂ := fun t =>
    Complex.exp (-(a0 : ℂ) * phi0 ((t : ℂ) * z)) * (wStar ((t : ℂ) * z) - wStarNeg ((t : ℂ) * z))
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Ω0 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; right; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rcases hz with hre | ⟨h1, h2⟩
      · left; simp [mul_ne_zero htpos.ne' hre]
      · right; simp; constructor <;> nlinarith [ht.2]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := by
    intro t ht
    have htz := hmem t ht
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hphi := (hasDerivAt_phi0 htz).scomp t hline
    obtain ⟨dw1, hdw1, hode1⟩ := hasDerivAt_wStar (Ω0_sub_DomPlus htz)
    obtain ⟨dw2, hdw2, hode2⟩ := hasDerivAt_wStarNeg (Ω0_sub_DomMinus htz)
    have hw1 : HasDerivAt (fun s : ℝ => wStar ((s : ℂ) * z)) (z • dw1) t :=
      HasDerivAt.scomp (g₁ := wStar) t hdw1 hline
    have hw2 : HasDerivAt (fun s : ℝ => wStarNeg ((s : ℂ) * z)) (z • dw2) t :=
      HasDerivAt.scomp (g₁ := wStarNeg) t hdw2 hline
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-(a0 : ℂ) * phi0 ((s : ℂ) * z)))
        (Complex.exp (-(a0 : ℂ) * phi0 ((t : ℂ) * z)) * (-(a0 : ℂ) * (z * (1 / (((t : ℂ) * z) ^ 2 + 1))))) t := by
      have harg := hphi.const_mul (-(a0 : ℂ))
      simpa [smul_eq_mul] using harg.cexp
    have hprod := hexp.fun_mul (hw1.fun_sub hw2)
    have hne : ((t : ℂ) * z) ^ 2 + 1 ≠ 0 := by
      have hz2 : ((t : ℂ) * z) ^ 2 + 1 =
          (1 + Complex.I * ((t : ℂ) * z)) * (1 - Complex.I * ((t : ℂ) * z)) := by
        ring_nf; simp [Complex.I_sq]
      rw [hz2]
      exact mul_ne_zero (one_add_I_mul_ne_zero (Ω0_sub_DomMinus htz))
        (one_sub_I_mul_ne_zero (Ω0_sub_DomPlus htz))
    refine hprod.congr_deriv ?_
    have hsub : (((t : ℂ) * z) ^ 2 + 1) * (dw1 - dw2) =
        (a0 : ℂ) * (wStar ((t : ℂ) * z) - wStarNeg ((t : ℂ) * z)) := by
      linear_combination hode1 - hode2
    have hdw : dw1 - dw2 =
        (a0 : ℂ) * (wStar ((t : ℂ) * z) - wStarNeg ((t : ℂ) * z)) /
          (((t : ℂ) * z) ^ 2 + 1) := by
      rw [eq_div_iff hne, mul_comm]; exact hsub
    have hsm : z • dw1 - z • dw2 = z * (dw1 - dw2) := by
      simp [smul_eq_mul, mul_sub]
    rw [hsm, hdw]
    field_simp [hne]
    ring
  have hconst : ψ 1 = ψ 0 := is_const_on_Icc01_of_hasDerivAt_zero hderiv
  have hψ1 : ψ 1 = Complex.exp (-(a0 : ℂ) * phi0 z) * (wStar z - wStarNeg z) := by
    simp [ψ]
  have hψ0 : ψ 0 = 2 * Complex.I * (y0 : ℂ) := by
    simp only [ψ, Complex.ofReal_zero, zero_mul, phi0, mul_zero, add_zero, sub_zero,
      Complex.log_one, sub_self, zero_div, Complex.exp_zero, one_mul, wStarNeg, map_zero]
    apply Complex.ext
    · simp [y0]
    · simp [y0]; ring
  rw [← hψ1, hconst, hψ0]

private lemma H0_add_two_I_y0 {p : ℂ × ℂ} (hz : p.1 ∈ Ω0) :
    H0 p + 2 * Complex.I * (y0 : ℂ) =
      Complex.exp (-(a0 : ℂ) * phi0 p.1) * (p.2 - wStarNeg p.1) := by
  rw [← exp_neg_phi0_mul_diff_eq hz]
  simp only [H0]
  ring

private def OddTriadic (r : ℝ) : Prop :=
  ∃ (k : ℕ) (m : ℤ), Odd m ∧ r = (m : ℝ) / (3 : ℝ) ^ k

private lemma oddTriadic_one : OddTriadic 1 :=
  ⟨0, 1, odd_one, by norm_num⟩

private lemma not_oddTriadic_zero : ¬ OddTriadic 0 := by
  rintro ⟨k, m, hm, h0⟩
  have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
  have hm0 : (m : ℝ) = 0 := by
    have := (div_eq_zero_iff.mp h0.symm).resolve_right h3
    exact this
  have hmint : m = 0 := by exact_mod_cast hm0
  subst hmint
  rcases hm with ⟨n, hn⟩
  omega

private lemma oddTriadic_iff_mul_three_sub_two (r : ℝ) :
    OddTriadic r ↔ OddTriadic (3 * r - 2) := by
  constructor
  · rintro ⟨k, m, ⟨n, rfl⟩, rfl⟩
    refine ⟨k, 3 * (2 * n + 1) - 2 * 3 ^ k, ?_, ?_⟩
    · refine ⟨3 * n + 1 - 3 ^ k, ?_⟩; ring
    · push_cast
      have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h3]
  · rintro ⟨k, m, ⟨n, rfl⟩, h⟩
    refine ⟨k + 1, (2 * n + 1) + 2 * 3 ^ k, ?_, ?_⟩
    · refine ⟨n + 3 ^ k, ?_⟩; ring
    · push_cast
      have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
      have hr : r = ((2 * (n : ℝ) + 1) / (3 : ℝ) ^ k + 2) / 3 := by
        linarith [show 3 * r - 2 = (2 * (n : ℝ) + 1) / (3 : ℝ) ^ k by simpa using h]
      rw [hr, pow_succ]
      field_simp [h3]

private lemma oddTriadic_iff_mul_three_add_two (r : ℝ) :
    OddTriadic r ↔ OddTriadic (3 * r + 2) := by
  constructor
  · rintro ⟨k, m, ⟨n, rfl⟩, rfl⟩
    refine ⟨k, 3 * (2 * n + 1) + 2 * 3 ^ k, ?_, ?_⟩
    · refine ⟨3 * n + 1 + 3 ^ k, ?_⟩; ring
    · push_cast
      have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h3]
  · rintro ⟨k, m, ⟨n, rfl⟩, h⟩
    refine ⟨k + 1, (2 * n + 1) - 2 * 3 ^ k, ?_, ?_⟩
    · refine ⟨n - 3 ^ k, ?_⟩; ring
    · push_cast
      have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
      have hr : r = ((2 * (n : ℝ) + 1) / (3 : ℝ) ^ k - 2) / 3 := by
        linarith [show 3 * r + 2 = (2 * (n : ℝ) + 1) / (3 : ℝ) ^ k by simpa using h]
      rw [hr, pow_succ]
      field_simp [h3]

open Classical in
private noncomputable def InS (p : ℂ × ℂ) : Prop :=
  if p.1 ∈ Ω0 then
    OddTriadic (((H0 p).im + y0) / y0)
  else if p.1 ∈ Uplus then
    OddTriadic ((Real.exp (-(a0 * Real.pi / 2)) * (Hplus p).im + y0) / y0)
  else if p.1 ∈ Uminus then
    OddTriadic ((Real.exp (-(a0 * Real.pi / 2)) * (Hminus p).im - y0) / y0)
  else False

private lemma inS_iff_Ω0 {p : ℂ × ℂ} (hz : p.1 ∈ Ω0) :
    InS p ↔ OddTriadic (((H0 p).im + y0) / y0) := by
  simp [InS, hz]

private lemma inS_iff_Uplus {p : ℂ × ℂ} (hz : p.1 ∈ Uplus) :
    InS p ↔ OddTriadic ((Real.exp (-(a0 * Real.pi / 2)) * (Hplus p).im + y0) / y0) := by
  by_cases h0 : p.1 ∈ Ω0
  · rw [inS_iff_Ω0 h0]
    have hre_ne : p.1.re ≠ 0 := by
      rcases h0 with h | ⟨_, h2⟩
      · exact h
      · linarith [show (1 : ℝ) < p.1.im from hz]
    rcases lt_or_gt_of_ne hre_ne with hlt | hgt
    · have hH : H0 p = ((Real.exp (a0 * Real.pi / 2) : ℝ) : ℂ) * Hplus p := by
        simp only [H0, Hplus, phi0_eq_phiPlus_sub hlt]
        rw [show -(a0 : ℂ) * (phiPlus p.1 - (Real.pi : ℂ) / 2) =
            ((a0 * Real.pi / 2 : ℝ) : ℂ) + (-(a0 : ℂ) * phiPlus p.1) by push_cast; ring]
        rw [Complex.exp_add, Complex.ofReal_exp, mul_assoc]
      have him : (H0 p).im = 3 * (Real.exp (-(a0 * Real.pi / 2)) * (Hplus p).im) := by
        rw [hH, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          ← exp_neg_a0_pi_div_two_mul_three]
        ring
      rw [him]
      have heq : (3 * (Real.exp (-(a0 * Real.pi / 2)) * (Hplus p).im) + y0) / y0 =
          3 * ((Real.exp (-(a0 * Real.pi / 2)) * (Hplus p).im + y0) / y0) - 2 := by
        field_simp [y0_ne_zero]; ring
      rw [heq]
      exact (oddTriadic_iff_mul_three_sub_two _).symm
    · have hH : H0 p = ((Real.exp (-(a0 * Real.pi / 2)) : ℝ) : ℂ) * Hplus p := by
        simp only [H0, Hplus, phi0_eq_phiPlus_add hgt]
        rw [show -(a0 : ℂ) * (phiPlus p.1 + (Real.pi : ℂ) / 2) =
            ((-(a0 * Real.pi / 2) : ℝ) : ℂ) + (-(a0 : ℂ) * phiPlus p.1) by push_cast; ring]
        rw [Complex.exp_add, Complex.ofReal_exp, mul_assoc]
      have him : (H0 p).im = Real.exp (-(a0 * Real.pi / 2)) * (Hplus p).im := by
        rw [hH, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [him]
  · simp [InS, h0, hz]

private lemma inS_iff_Uminus {p : ℂ × ℂ} (hz : p.1 ∈ Uminus) :
    InS p ↔ OddTriadic ((Real.exp (-(a0 * Real.pi / 2)) * (Hminus p).im - y0) / y0) := by
  by_cases h0 : p.1 ∈ Ω0
  · rw [inS_iff_Ω0 h0]
    have hre_ne : p.1.re ≠ 0 := by
      rcases h0 with h | ⟨h1, _⟩
      · exact h
      · linarith [show p.1.im < (-1 : ℝ) from hz]
    rcases lt_or_gt_of_ne hre_ne with hlt | hgt
    · have hH : H0 p + 2 * Complex.I * (y0 : ℂ) =
          ((Real.exp (a0 * Real.pi / 2) : ℝ) : ℂ) * Hminus p := by
        rw [H0_add_two_I_y0 h0]
        simp only [Hminus, phi0_eq_phiMinus_sub hlt]
        rw [show -(a0 : ℂ) * (phiMinus p.1 - (Real.pi : ℂ) / 2) =
            ((a0 * Real.pi / 2 : ℝ) : ℂ) + (-(a0 : ℂ) * phiMinus p.1) by push_cast; ring]
        rw [Complex.exp_add, Complex.ofReal_exp, mul_assoc]
      have him : (H0 p).im + 2 * y0 =
          3 * (Real.exp (-(a0 * Real.pi / 2)) * (Hminus p).im) := by
        have h1 := congr_arg Complex.im hH
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
          Complex.re_ofNat, Complex.im_ofNat, mul_one] at h1
        rw [h1, ← exp_neg_a0_pi_div_two_mul_three]; ring
      have heq : ((H0 p).im + y0) / y0 =
          3 * ((Real.exp (-(a0 * Real.pi / 2)) * (Hminus p).im - y0) / y0) + 2 := by
        have h1 : (H0 p).im + y0 = 3 * (Real.exp (-(a0 * Real.pi / 2)) * (Hminus p).im) - y0 := by
          linarith
        rw [h1]; field_simp [y0_ne_zero]; ring
      rw [heq]
      exact (oddTriadic_iff_mul_three_add_two _).symm
    · have hH : H0 p + 2 * Complex.I * (y0 : ℂ) =
          ((Real.exp (-(a0 * Real.pi / 2)) : ℝ) : ℂ) * Hminus p := by
        rw [H0_add_two_I_y0 h0]
        simp only [Hminus, phi0_eq_phiMinus_add hgt]
        rw [show -(a0 : ℂ) * (phiMinus p.1 + (Real.pi : ℂ) / 2) =
            ((-(a0 * Real.pi / 2) : ℝ) : ℂ) + (-(a0 : ℂ) * phiMinus p.1) by push_cast; ring]
        rw [Complex.exp_add, Complex.ofReal_exp, mul_assoc]
      have him : (H0 p).im + 2 * y0 = Real.exp (-(a0 * Real.pi / 2)) * (Hminus p).im := by
        have h1 := congr_arg Complex.im hH
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
          Complex.re_ofNat, Complex.im_ofNat, mul_one] at h1
        exact h1
      have h1 : (H0 p).im + y0 = Real.exp (-(a0 * Real.pi / 2)) * (Hminus p).im - y0 := by
        linarith
      rw [h1]
  · have hnp : p.1 ∉ Uplus := by
      intro hp; linarith [show (1 : ℝ) < p.1.im from hp, show p.1.im < (-1 : ℝ) from hz]
    simp [InS, h0, hnp, hz]

private lemma inS_p0 : InS (0, wStar 0) := by
  have hz : (0 : ℂ) ∈ Ω0 := Or.inr (by simp)
  rw [inS_iff_Ω0 hz]
  simp only [H0, sub_self, mul_zero, Complex.zero_im, zero_add, div_self y0_ne_zero]
  exact oddTriadic_one

private lemma not_inS_real (x y : ℝ) : ¬ InS ((x : ℂ), (y : ℂ)) := by
  have hz : (x : ℂ) ∈ Ω0 := Or.inr (by simp)
  rw [inS_iff_Ω0 hz]
  have hphi_im : (phi0 (x : ℂ)).im = 0 := by
    have hconj : 1 - Complex.I * (x : ℂ) = starRingEnd ℂ (1 + Complex.I * (x : ℂ)) := by
      apply Complex.ext <;> simp
    have harg_ne : (1 + Complex.I * (x : ℂ)).arg ≠ Real.pi := by
      intro hpi
      have hre := (Complex.arg_eq_pi_iff.mp hpi).1
      simp at hre
      linarith
    have hlogc : Complex.log (1 - Complex.I * (x : ℂ)) =
        starRingEnd ℂ (Complex.log (1 + Complex.I * (x : ℂ))) := by
      rw [hconj, Complex.log_conj _ harg_ne]
    simp only [phi0]
    rw [hlogc]
    have hsub : Complex.log (1 + Complex.I * (x : ℂ)) -
        starRingEnd ℂ (Complex.log (1 + Complex.I * (x : ℂ))) =
        2 * Complex.I * ((Complex.log (1 + Complex.I * (x : ℂ))).im : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [hsub, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    simp
  have hconj_H : starRingEnd ℂ (H0 ((x : ℂ), (y : ℂ))) =
      H0 ((x : ℂ), (y : ℂ)) + 2 * Complex.I * (y0 : ℂ) := by
    rw [H0_add_two_I_y0 hz]
    simp only [H0, wStarNeg, map_mul, map_sub, map_neg, Complex.conj_ofReal, ← Complex.exp_conj]
    have hpc : starRingEnd ℂ (phi0 (x : ℂ)) = phi0 (x : ℂ) := by
      apply Complex.ext <;> simp [hphi_im]
    rw [hpc]
  have him : (H0 ((x : ℂ), (y : ℂ))).im = -y0 := by
    have := congr_arg Complex.im hconj_H
    simp at this
    linarith
  rw [him, neg_add_cancel, zero_div]
  exact not_oddTriadic_zero

/-! ### Section 4: ODE zero-uniqueness for `z' = z² + 1` and invariance of `InS` along leaf paths -/

private lemma ode_pole_unique {r : ℝ} {φ : ℂ → ℂ} {c : ℂ} (hc : c ^ 2 + 1 = 0)
    (h0 : φ 0 = c)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt φ (φ z ^ 2 + 1) z) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, φ z = c := by
  intro z hz
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let g : ℝ → ℂ := fun t => φ ((t : ℂ) * z) - c
  have hg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((t : ℂ) * z) ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < r := hzr
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (z * (g t * (φ ((t : ℂ) * z) + c))) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have h2 : HasDerivAt (fun s : ℝ => φ ((s : ℂ) * z)) (z • (φ ((t : ℂ) * z) ^ 2 + 1)) t :=
      (hderiv _ (hg_mem t ht)).scomp t h1
    have h3 : HasDerivAt g (z • (φ ((t : ℂ) * z) ^ 2 + 1)) t := h2.sub_const c
    refine h3.congr_deriv ?_
    simp only [g, smul_eq_mul]
    linear_combination z * hc
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hphi_cont : ContinuousOn (fun t : ℝ => φ ((t : ℂ) * z) + c) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    exact (((hderiv _ (hg_mem t ht)).scomp t h1).add_const c).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hphi_cont
  let K : ℝ := 2 * (‖z‖ * max M 0 + 1)
  have hKpos : 0 < K := by positivity
  let E : ℝ → ℝ := fun t => Real.exp (-K * t) * ‖g t‖ ^ 2
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt E
        (Real.exp (-K * t) *
          (-K * ‖g t‖ ^ 2 + 2 * (g t).re * (z * (g t * (φ ((t : ℂ) * z) + c))).re +
            2 * (g t).im * (z * (g t * (φ ((t : ℂ) * z) + c))).im)) t := by
    intro t ht
    have hd := hg_deriv t ht
    have hre : HasDerivAt (fun s : ℝ => (g s).re) (z * (g t * (φ ((t : ℂ) * z) + c))).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    have him : HasDerivAt (fun s : ℝ => (g s).im) (z * (g t * (φ ((t : ℂ) * z) + c))).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
    have hnsq : HasDerivAt (fun s : ℝ => ‖g s‖ ^ 2)
        (2 * (g t).re * (z * (g t * (φ ((t : ℂ) * z) + c))).re +
          2 * (g t).im * (z * (g t * (φ ((t : ℂ) * z) + c))).im) t := by
      have heq : (fun s : ℝ => ‖g s‖ ^ 2) = fun s => (g s).re * (g s).re + (g s).im * (g s).im := by
        funext s; rw [Complex.sq_norm, Complex.normSq_apply]
      rw [heq]
      exact ((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -K * s) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      simpa using hlin.exp
    exact (hexp.fun_mul hnsq).congr_deriv (by ring)
  have hE_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv E t ≤ 0 := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    set v := z * (g t * (φ ((t : ℂ) * z) + c))
    have hcs : (g t).re * v.re + (g t).im * v.im ≤ ‖g t‖ * ‖v‖ := by
      have h1 : ((g t).re * v.re + (g t).im * v.im) ^ 2 ≤ (‖g t‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        nlinarith [sq_nonneg ((g t).re * v.im - (g t).im * v.re)]
      nlinarith [mul_nonneg (norm_nonneg (g t)) (norm_nonneg v)]
    have hv : ‖v‖ ≤ (‖z‖ * max M 0 + 1) * ‖g t‖ := by
      simp only [v, norm_mul]
      have hphiM : ‖φ ((t : ℂ) * z) + c‖ ≤ max M 0 := (hM t ht).trans (le_max_left M 0)
      calc
        ‖z‖ * (‖g t‖ * ‖φ ((t : ℂ) * z) + c‖)
            = (‖z‖ * ‖φ ((t : ℂ) * z) + c‖) * ‖g t‖ := by ring
        _ ≤ (‖z‖ * max M 0) * ‖g t‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hphiM (norm_nonneg z)) (norm_nonneg _)
        _ ≤ (‖z‖ * max M 0 + 1) * ‖g t‖ := by nlinarith [norm_nonneg (g t)]
    have hgv : 2 * ((g t).re * v.re + (g t).im * v.im) ≤ K * ‖g t‖ ^ 2 := by
      dsimp only [K]
      nlinarith [norm_nonneg (g t)]
    linarith
  have hE_anti : AntitoneOn E (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hE_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => hE_nonpos t (interior_subset ht))
  have hE1 : E 1 ≤ E 0 :=
    hE_anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hE0 : E 0 = 0 := by simp [E, g, h0]
  rw [hE0] at hE1
  have hnn : 0 ≤ E 1 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hEq0 : E 1 = 0 := le_antisymm hE1 hnn
  have hgn : ‖g 1‖ = 0 := by
    have := (mul_eq_zero.mp hEq0).resolve_left (Real.exp_pos _).ne'
    exact sq_eq_zero_iff.mp this
  have hg1 : g 1 = 0 := norm_eq_zero.mp hgn
  simpa [g, sub_eq_zero] using hg1

private lemma leafPath_avoids_poles {γ : ℝ → ℂ × ℂ} (hγ : IsLeafPath X0 γ)
    (h0 : (γ 0).1 ≠ Complex.I ∧ (γ 0).1 ≠ -Complex.I) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).1 ≠ Complex.I ∧ (γ s).1 ≠ -Complex.I := by
  have hclopen : ∀ c : ℂ, c ^ 2 + 1 = 0 → (γ 0).1 ≠ c →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).1 ≠ c := by
    intro c hc h0c
    let T : Set (Set.Icc (0 : ℝ) 1) := {s | (γ s.1).1 = c}
    have hopen : IsOpen T := by
      rw [Metric.isOpen_iff]
      intro ⟨s₀, hs₀⟩ hs₀T
      obtain ⟨δ, hδ, r, hr, φ, τ, hφ0, hφd, hτc, hτ0, hτeq⟩ := hγ.2.2 s₀ hs₀
      have hφ1_0 : (φ 0).1 = c := by rw [hφ0]; exact hs₀T
      have hφ1_d : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun w => (φ w).1) ((φ z).1 ^ 2 + 1) z := by
        intro z hz
        exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hφd z hz)
      have hφ1_eq := ode_pole_unique hc hφ1_0 hφ1_d
      refine ⟨δ, hδ, fun ⟨s, hs⟩ hdist => ?_⟩
      have hsball : s ∈ Metric.ball s₀ δ := hdist
      have ⟨hτmem, hγeq⟩ := hτeq s ⟨hs, hsball⟩
      show (γ s).1 = c
      rw [hγeq]
      exact hφ1_eq (τ s) hτmem
    have hclosed : IsClosed T := by
      have hcont : Continuous (fun s : Set.Icc (0 : ℝ) 1 => (γ s.1).1) :=
        continuous_fst.comp (continuousOn_iff_continuous_domRestrict.mp hγ.1)
      exact isClosed_singleton.preimage hcont
    rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hemp | huniv
    · intro s hs hsc
      have : (⟨s, hs⟩ : Set.Icc (0 : ℝ) 1) ∈ (∅ : Set (Set.Icc (0 : ℝ) 1)) := by
        rw [← hemp]; exact hsc
      exact this
    · exfalso
      have h0mem : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ T := by
        rw [huniv]; trivial
      exact h0c h0mem
  intro s hs
  exact ⟨hclopen Complex.I (by simp [Complex.I_sq]) h0.1 s hs,
    hclopen (-Complex.I) (by simp [Complex.I_sq]) h0.2 s hs⟩

private lemma hasDerivAt_H0_along {φ : ℂ → ℂ × ℂ} {t : ℂ}
    (hφ : HasDerivAt φ (X0 (φ t)) t) (hmem : (φ t).1 ∈ Ω0) :
    HasDerivAt (fun z => H0 (φ z)) 0 t := by
  have h1 : HasDerivAt (fun z => (φ z).1) ((φ t).1 ^ 2 + 1) t :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hφ
  have h2 : HasDerivAt (fun z => (φ z).2) ((a0 : ℂ) * (φ t).2 + (φ t).1) t :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hφ
  have hphi := (hasDerivAt_phi0 hmem).comp t h1
  obtain ⟨dw, hdw, hode⟩ := hasDerivAt_wStar (Ω0_sub_DomPlus hmem)
  have hw : HasDerivAt (fun z => wStar (φ z).1) (dw * ((φ t).1 ^ 2 + 1)) t :=
    HasDerivAt.comp (h₂ := wStar) t hdw h1
  have hexp : HasDerivAt (fun z => Complex.exp (-(a0 : ℂ) * phi0 (φ z).1))
      (Complex.exp (-(a0 : ℂ) * phi0 (φ t).1) *
        (-(a0 : ℂ) * (1 / ((φ t).1 ^ 2 + 1) * ((φ t).1 ^ 2 + 1)))) t := by
    exact (hphi.const_mul (-(a0 : ℂ))).cexp
  have hprod := hexp.fun_mul (h2.fun_sub hw)
  have hne : (φ t).1 ^ 2 + 1 ≠ 0 := by
    have hz2 : (φ t).1 ^ 2 + 1 = (1 + Complex.I * (φ t).1) * (1 - Complex.I * (φ t).1) := by
      ring_nf; simp [Complex.I_sq]
    rw [hz2]
    exact mul_ne_zero (one_add_I_mul_ne_zero (Ω0_sub_DomMinus hmem))
      (one_sub_I_mul_ne_zero (Ω0_sub_DomPlus hmem))
  refine hprod.congr_deriv ?_
  have h1c : 1 / ((φ t).1 ^ 2 + 1) * ((φ t).1 ^ 2 + 1) = 1 := one_div_mul_cancel hne
  rw [h1c, mul_one, mul_comm dw, hode]
  ring

private lemma hasDerivAt_Hplus_along {φ : ℂ → ℂ × ℂ} {t : ℂ}
    (hφ : HasDerivAt φ (X0 (φ t)) t) (hmem : (φ t).1 ∈ Uplus) :
    HasDerivAt (fun z => Hplus (φ z)) 0 t := by
  have h1 : HasDerivAt (fun z => (φ z).1) ((φ t).1 ^ 2 + 1) t :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hφ
  have h2 : HasDerivAt (fun z => (φ z).2) ((a0 : ℂ) * (φ t).2 + (φ t).1) t :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hφ
  have hphi := (hasDerivAt_phiPlus hmem).comp t h1
  obtain ⟨dw, hdw, hode⟩ := hasDerivAt_wStar (Uplus_sub_DomPlus hmem)
  have hw : HasDerivAt (fun z => wStar (φ z).1) (dw * ((φ t).1 ^ 2 + 1)) t :=
    HasDerivAt.comp (h₂ := wStar) t hdw h1
  have hexp : HasDerivAt (fun z => Complex.exp (-(a0 : ℂ) * phiPlus (φ z).1))
      (Complex.exp (-(a0 : ℂ) * phiPlus (φ t).1) *
        (-(a0 : ℂ) * (1 / ((φ t).1 ^ 2 + 1) * ((φ t).1 ^ 2 + 1)))) t := by
    exact (hphi.const_mul (-(a0 : ℂ))).cexp
  have hprod := hexp.fun_mul (h2.fun_sub hw)
  have hne : (φ t).1 ^ 2 + 1 ≠ 0 := by
    have hz2 : (φ t).1 ^ 2 + 1 = (1 + Complex.I * (φ t).1) * (1 - Complex.I * (φ t).1) := by
      ring_nf; simp [Complex.I_sq]
    rw [hz2]
    refine mul_ne_zero ?_ (one_sub_I_mul_ne_zero (Uplus_sub_DomPlus hmem))
    intro h; have := congr_arg Complex.re h; simp at this; linarith [show (1 : ℝ) < (φ t).1.im from hmem]
  refine hprod.congr_deriv ?_
  have h1c : 1 / ((φ t).1 ^ 2 + 1) * ((φ t).1 ^ 2 + 1) = 1 := one_div_mul_cancel hne
  rw [h1c, mul_one, mul_comm dw, hode]
  ring

private lemma hasDerivAt_Hminus_along {φ : ℂ → ℂ × ℂ} {t : ℂ}
    (hφ : HasDerivAt φ (X0 (φ t)) t) (hmem : (φ t).1 ∈ Uminus) :
    HasDerivAt (fun z => Hminus (φ z)) 0 t := by
  have h1 : HasDerivAt (fun z => (φ z).1) ((φ t).1 ^ 2 + 1) t :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hφ
  have h2 : HasDerivAt (fun z => (φ z).2) ((a0 : ℂ) * (φ t).2 + (φ t).1) t :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hφ
  have hphi := (hasDerivAt_phiMinus hmem).comp t h1
  obtain ⟨dw, hdw, hode⟩ := hasDerivAt_wStarNeg (Uminus_sub_DomMinus hmem)
  have hw : HasDerivAt (fun z => wStarNeg (φ z).1) (dw * ((φ t).1 ^ 2 + 1)) t :=
    HasDerivAt.comp (h₂ := wStarNeg) t hdw h1
  have hexp : HasDerivAt (fun z => Complex.exp (-(a0 : ℂ) * phiMinus (φ z).1))
      (Complex.exp (-(a0 : ℂ) * phiMinus (φ t).1) *
        (-(a0 : ℂ) * (1 / ((φ t).1 ^ 2 + 1) * ((φ t).1 ^ 2 + 1)))) t := by
    exact (hphi.const_mul (-(a0 : ℂ))).cexp
  have hprod := hexp.fun_mul (h2.fun_sub hw)
  have hne : (φ t).1 ^ 2 + 1 ≠ 0 := by
    have hz2 : (φ t).1 ^ 2 + 1 = (1 + Complex.I * (φ t).1) * (1 - Complex.I * (φ t).1) := by
      ring_nf; simp [Complex.I_sq]
    rw [hz2]
    refine mul_ne_zero (one_add_I_mul_ne_zero (Uminus_sub_DomMinus hmem)) ?_
    intro h; have := congr_arg Complex.re h; simp at this; linarith [show (φ t).1.im < (-1 : ℝ) from hmem]
  refine hprod.congr_deriv ?_
  have h1c : 1 / ((φ t).1 ^ 2 + 1) * ((φ t).1 ^ 2 + 1) = 1 := one_div_mul_cancel hne
  rw [h1c, mul_one, mul_comm dw, hode]
  ring

private lemma leafPath_preserves_inS {γ : ℝ → ℂ × ℂ} (hγ : IsLeafPath X0 γ)
    (h0 : InS (γ 0)) : InS (γ 1) := by
  have hp0 : (γ 0).1 ≠ Complex.I ∧ (γ 0).1 ≠ -Complex.I := by
    constructor <;> (intro heq; simp [InS, Ω0, Uplus, Uminus, heq] at h0; linarith [h0.1])
  have hno := leafPath_avoids_poles hγ hp0
  have hloc : IsLocallyConstant (fun s : Set.Icc (0 : ℝ) 1 => InS (γ s.1)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨s₀, hs₀⟩
    obtain ⟨δ, hδ, r, hr, φ, τ, hφ0, hφd, hτc, hτ0, hτeq⟩ := hγ.2.2 s₀ hs₀
    have hcont_φ1 : ContinuousAt (fun z => (φ z).1) 0 :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).continuous.continuousAt.comp
        (hφd 0 (Metric.mem_ball_self hr)).continuousAt
    have hτ_cont : ContinuousAt (fun s : Set.Icc (0 : ℝ) 1 => τ s.1) ⟨s₀, hs₀⟩ := by
      have hopen_s : Set.Icc (0 : ℝ) 1 ∩ Metric.ball s₀ δ ∈ nhdsWithin s₀ (Set.Icc (0 : ℝ) 1) :=
        inter_mem_nhdsWithin (Set.Icc (0 : ℝ) 1) (Metric.ball_mem_nhds s₀ hδ)
      have hcw : ContinuousWithinAt τ (Set.Icc (0 : ℝ) 1) s₀ :=
        (hτc s₀ ⟨hs₀, Metric.mem_ball_self hδ⟩).mono_of_mem_nhdsWithin hopen_s
      exact continuousWithinAt_iff_continuousAt_domRestrict _ hs₀ |>.mp hcw
    rcases cover_punctured (hno s₀ hs₀).1 (hno s₀ hs₀).2 with hΩ | hUp | hUm
    · have hpre : (fun z => (φ z).1) ⁻¹' Ω0 ∈ nhds (0 : ℂ) :=
        hcont_φ1.preimage_mem_nhds (isOpen_Ω0.mem_nhds (by rw [hφ0]; exact hΩ))
      obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.mp hpre
      let r' := min r r₁
      have hr' : 0 < r' := lt_min hr hr₁
      have hconst : ∀ z ∈ Metric.ball (0 : ℂ) r', H0 (φ z) = H0 (φ 0) :=
        is_const_on_ball_of_hasDerivAt_zero hr' (fun w hw =>
          hasDerivAt_H0_along (hφd w (Metric.ball_subset_ball (min_le_left _ _) hw))
            (hr₁sub (Metric.ball_subset_ball (min_le_right _ _) hw)))
      have hnbd1 : {s : Set.Icc (0 : ℝ) 1 | s.1 ∈ Metric.ball s₀ δ} ∈ nhds ⟨s₀, hs₀⟩ :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds s₀ hδ)
      have hnbd2 : {s : Set.Icc (0 : ℝ) 1 | τ s.1 ∈ Metric.ball (0 : ℂ) r'} ∈ nhds ⟨s₀, hs₀⟩ :=
        hτ_cont.preimage_mem_nhds (by show Metric.ball (0 : ℂ) r' ∈ nhds (τ s₀); rw [hτ0]; exact Metric.ball_mem_nhds 0 hr')
      filter_upwards [Filter.inter_mem hnbd1 hnbd2] with s ⟨hs1, hs2⟩
      have hγs := (hτeq s.1 ⟨s.2, hs1⟩).2
      have hmem_s : (γ s.1).1 ∈ Ω0 := by
        rw [hγs]; exact hr₁sub (Metric.ball_subset_ball (min_le_right _ _) hs2)
      show InS (γ s.1) = InS (γ s₀)
      apply propext
      rw [inS_iff_Ω0 hmem_s, inS_iff_Ω0 hΩ, hγs, hconst (τ s.1) hs2, hφ0]
    · have hpre : (fun z => (φ z).1) ⁻¹' Uplus ∈ nhds (0 : ℂ) :=
        hcont_φ1.preimage_mem_nhds (isOpen_Uplus.mem_nhds (by rw [hφ0]; exact hUp))
      obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.mp hpre
      let r' := min r r₁
      have hr' : 0 < r' := lt_min hr hr₁
      have hconst : ∀ z ∈ Metric.ball (0 : ℂ) r', Hplus (φ z) = Hplus (φ 0) :=
        is_const_on_ball_of_hasDerivAt_zero hr' (fun w hw =>
          hasDerivAt_Hplus_along (hφd w (Metric.ball_subset_ball (min_le_left _ _) hw))
            (hr₁sub (Metric.ball_subset_ball (min_le_right _ _) hw)))
      have hnbd1 : {s : Set.Icc (0 : ℝ) 1 | s.1 ∈ Metric.ball s₀ δ} ∈ nhds ⟨s₀, hs₀⟩ :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds s₀ hδ)
      have hnbd2 : {s : Set.Icc (0 : ℝ) 1 | τ s.1 ∈ Metric.ball (0 : ℂ) r'} ∈ nhds ⟨s₀, hs₀⟩ :=
        hτ_cont.preimage_mem_nhds (by show Metric.ball (0 : ℂ) r' ∈ nhds (τ s₀); rw [hτ0]; exact Metric.ball_mem_nhds 0 hr')
      filter_upwards [Filter.inter_mem hnbd1 hnbd2] with s ⟨hs1, hs2⟩
      have hγs := (hτeq s.1 ⟨s.2, hs1⟩).2
      have hmem_s : (γ s.1).1 ∈ Uplus := by
        rw [hγs]; exact hr₁sub (Metric.ball_subset_ball (min_le_right _ _) hs2)
      show InS (γ s.1) = InS (γ s₀)
      apply propext
      rw [inS_iff_Uplus hmem_s, inS_iff_Uplus hUp, hγs, hconst (τ s.1) hs2, hφ0]
    · have hpre : (fun z => (φ z).1) ⁻¹' Uminus ∈ nhds (0 : ℂ) :=
        hcont_φ1.preimage_mem_nhds (isOpen_Uminus.mem_nhds (by rw [hφ0]; exact hUm))
      obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.mp hpre
      let r' := min r r₁
      have hr' : 0 < r' := lt_min hr hr₁
      have hconst : ∀ z ∈ Metric.ball (0 : ℂ) r', Hminus (φ z) = Hminus (φ 0) :=
        is_const_on_ball_of_hasDerivAt_zero hr' (fun w hw =>
          hasDerivAt_Hminus_along (hφd w (Metric.ball_subset_ball (min_le_left _ _) hw))
            (hr₁sub (Metric.ball_subset_ball (min_le_right _ _) hw)))
      have hnbd1 : {s : Set.Icc (0 : ℝ) 1 | s.1 ∈ Metric.ball s₀ δ} ∈ nhds ⟨s₀, hs₀⟩ :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds s₀ hδ)
      have hnbd2 : {s : Set.Icc (0 : ℝ) 1 | τ s.1 ∈ Metric.ball (0 : ℂ) r'} ∈ nhds ⟨s₀, hs₀⟩ :=
        hτ_cont.preimage_mem_nhds (by show Metric.ball (0 : ℂ) r' ∈ nhds (τ s₀); rw [hτ0]; exact Metric.ball_mem_nhds 0 hr')
      filter_upwards [Filter.inter_mem hnbd1 hnbd2] with s ⟨hs1, hs2⟩
      have hγs := (hτeq s.1 ⟨s.2, hs1⟩).2
      have hmem_s : (γ s.1).1 ∈ Uminus := by
        rw [hγs]; exact hr₁sub (Metric.ball_subset_ball (min_le_right _ _) hs2)
      show InS (γ s.1) = InS (γ s₀)
      apply propext
      rw [inS_iff_Uminus hmem_s, inS_iff_Uminus hUm, hγs, hconst (τ s.1) hs2, hφ0]
  have heq := hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1))
    (Set.mem_univ (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1))
  exact heq.symm ▸ h0

private lemma leaf_disjoint_real :
    ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∉ Leaf X0 (0, wStar 0) := by
  rintro x y ⟨γ, hγ, h0, h1⟩
  have hin : InS (γ 1) := leafPath_preserves_inS hγ (by rw [h0]; exact inS_p0)
  rw [h1] at hin
  exact not_inS_real x y hin

/-! ### Section 5: Exact complex-time flow, closed limit cycle, and holonomy `h(u) = 3 u` -/

private noncomputable def zTan (t : ℂ) : ℂ := Complex.sin t / Complex.cos t

private lemma cos_ne_zero_of_im_ne_zero {t : ℂ} (him : t.im ≠ 0) : Complex.cos t ≠ 0 := by
  intro h
  have h1 := Complex.cos_eq_zero_iff.mp h
  rcases h1 with ⟨k, hk⟩
  have := congr_arg Complex.im hk
  simp at this
  exact him this

private lemma hasDerivAt_zTan {t : ℂ} (hc : Complex.cos t ≠ 0) :
    HasDerivAt zTan (zTan t ^ 2 + 1) t := by
  have hd := (Complex.hasDerivAt_sin t).fun_div (Complex.hasDerivAt_cos t) hc
  refine hd.congr_deriv ?_
  simp only [zTan]
  field_simp [hc]
  ring

private lemma sin_re_im (t : ℂ) :
    (Complex.sin t).re = Real.sin t.re * Real.cosh t.im ∧
    (Complex.sin t).im = Real.cos t.re * Real.sinh t.im := by
  have ht : t = (t.re : ℂ) + (t.im : ℂ) * Complex.I := (Complex.re_add_im t).symm
  have h : Complex.sin t = ((Real.sin t.re * Real.cosh t.im : ℝ) : ℂ) +
      ((Real.cos t.re * Real.sinh t.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [ht]
    rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    push_cast; ring
  rw [h]
  constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private lemma cos_re_im (t : ℂ) :
    (Complex.cos t).re = Real.cos t.re * Real.cosh t.im ∧
    (Complex.cos t).im = -(Real.sin t.re * Real.sinh t.im) := by
  have ht : t = (t.re : ℂ) + (t.im : ℂ) * Complex.I := (Complex.re_add_im t).symm
  have h : Complex.cos t = ((Real.cos t.re * Real.cosh t.im : ℝ) : ℂ) -
      ((Real.sin t.re * Real.sinh t.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [ht]
    rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    push_cast; ring
  rw [h]
  constructor <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private lemma zTan_im_pos_of_im_pos {t : ℂ} (him : 0 < t.im) : 0 < (zTan t).im := by
  have hc := cos_ne_zero_of_im_ne_zero him.ne'
  have ⟨hsr, hsi⟩ := sin_re_im t
  have ⟨hcr, hci⟩ := cos_re_im t
  have heq : (zTan t).im = Real.sinh (2 * t.im) / (2 * ‖Complex.cos t‖ ^ 2) := by
    have hcos_sq : ‖Complex.cos t‖ ^ 2 = (Complex.cos t).re ^ 2 + (Complex.cos t).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [zTan, Complex.div_im, ← Complex.sq_norm, hcos_sq]
    rw [hsr, hsi, hcr, hci]
    have h1 : Real.cos t.re * Real.sinh t.im * (Real.cos t.re * Real.cosh t.im) -
        Real.sin t.re * Real.cosh t.im * -(Real.sin t.re * Real.sinh t.im) =
        Real.sinh t.im * Real.cosh t.im := by
      have hsc := Real.sin_sq_add_cos_sq t.re
      calc
        Real.cos t.re * Real.sinh t.im * (Real.cos t.re * Real.cosh t.im) -
            Real.sin t.re * Real.cosh t.im * -(Real.sin t.re * Real.sinh t.im)
            = (Real.sin t.re ^ 2 + Real.cos t.re ^ 2) * (Real.sinh t.im * Real.cosh t.im) := by ring
        _ = Real.sinh t.im * Real.cosh t.im := by rw [hsc, one_mul]
    have h2 : Real.sinh (2 * t.im) = 2 * Real.sinh t.im * Real.cosh t.im :=
      Real.sinh_two_mul t.im
    rw [← sub_div, h1, h2]
    field_simp
  rw [heq]
  exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (by positivity)

private lemma zTan_im_neg_of_im_neg {t : ℂ} (him : t.im < 0) : (zTan t).im < 0 := by
  have hpos := zTan_im_pos_of_im_pos (t := -t) (by simpa using him)
  have hodd : zTan (-t) = -zTan t := by simp [zTan, Complex.sin_neg, Complex.cos_neg, neg_div]
  rw [hodd, Complex.neg_im] at hpos
  linarith

private lemma zTan_sq_add_one_ne_zero {t : ℂ} (hc : Complex.cos t ≠ 0) :
    zTan t ^ 2 + 1 ≠ 0 := by
  have hsc := Complex.sin_sq_add_cos_sq t
  have heq : zTan t ^ 2 + 1 = 1 / Complex.cos t ^ 2 := by
    simp only [zTan]; field_simp [hc]; exact hsc
  rw [heq]
  exact div_ne_zero one_ne_zero (pow_ne_zero 2 hc)

private lemma hasDerivAt_flowPlus {t c : ℂ} (hc : Complex.cos t ≠ 0) (hz : zTan t ∈ DomPlus) :
    HasDerivAt (fun s => (zTan s, wStar (zTan s) + Complex.exp ((a0 : ℂ) * s) * c))
      (X0 (zTan t, wStar (zTan t) + Complex.exp ((a0 : ℂ) * t) * c)) t := by
  have hz1 := hasDerivAt_zTan hc
  obtain ⟨dw, hdw, hode⟩ := hasDerivAt_wStar hz
  have hw1 : HasDerivAt (fun s => wStar (zTan s)) (dw * (zTan t ^ 2 + 1)) t := hdw.comp t hz1
  have hexp : HasDerivAt (fun s : ℂ => Complex.exp ((a0 : ℂ) * s) * c)
      (Complex.exp ((a0 : ℂ) * t) * (a0 : ℂ) * c) t := by
    have h1 := ((hasDerivAt_id t).const_mul (a0 : ℂ)).cexp
    simpa [mul_one] using h1.mul_const c
  have h2 : HasDerivAt (fun s => wStar (zTan s) + Complex.exp ((a0 : ℂ) * s) * c)
      ((a0 : ℂ) * (wStar (zTan t) + Complex.exp ((a0 : ℂ) * t) * c) + zTan t) t := by
    refine (hw1.fun_add hexp).congr_deriv ?_
    rw [mul_comm dw, hode]
    ring
  exact hz1.prodMk h2

private lemma hasDerivAt_flowMinus {t c : ℂ} (hc : Complex.cos t ≠ 0) (hz : zTan t ∈ DomMinus) :
    HasDerivAt (fun s => (zTan s, wStarNeg (zTan s) + Complex.exp ((a0 : ℂ) * s) * c))
      (X0 (zTan t, wStarNeg (zTan t) + Complex.exp ((a0 : ℂ) * t) * c)) t := by
  have hz1 := hasDerivAt_zTan hc
  obtain ⟨dw, hdw, hode⟩ := hasDerivAt_wStarNeg hz
  have hw1 : HasDerivAt (fun s => wStarNeg (zTan s)) (dw * (zTan t ^ 2 + 1)) t := hdw.comp t hz1
  have hexp : HasDerivAt (fun s : ℂ => Complex.exp ((a0 : ℂ) * s) * c)
      (Complex.exp ((a0 : ℂ) * t) * (a0 : ℂ) * c) t := by
    have h1 := ((hasDerivAt_id t).const_mul (a0 : ℂ)).cexp
    simpa [mul_one] using h1.mul_const c
  have h2 : HasDerivAt (fun s => wStarNeg (zTan s) + Complex.exp ((a0 : ℂ) * s) * c)
      ((a0 : ℂ) * (wStarNeg (zTan t) + Complex.exp ((a0 : ℂ) * t) * c) + zTan t) t := by
    refine (hw1.fun_add hexp).congr_deriv ?_
    rw [mul_comm dw, hode]
    ring
  exact hz1.prodMk h2

private lemma hasDerivAt_flowPlus_shift {t₀ z c : ℂ}
    (hc : Complex.cos (t₀ + z) ≠ 0) (hz : zTan (t₀ + z) ∈ DomPlus) :
    HasDerivAt (fun w : ℂ => (zTan (t₀ + w), wStar (zTan (t₀ + w)) + Complex.exp ((a0 : ℂ) * (t₀ + w)) * c))
      (X0 (zTan (t₀ + z), wStar (zTan (t₀ + z)) + Complex.exp ((a0 : ℂ) * (t₀ + z)) * c)) z := by
  have htr : HasDerivAt (fun w : ℂ => t₀ + w) 1 z := by simpa using (hasDerivAt_id z).const_add t₀
  have hz1 : HasDerivAt (fun w : ℂ => zTan (t₀ + w)) (zTan (t₀ + z) ^ 2 + 1) z :=
    ((hasDerivAt_zTan hc).comp z htr).congr_deriv (by ring)
  obtain ⟨dw, hdw, hode⟩ := hasDerivAt_wStar hz
  have hw1 : HasDerivAt (fun w : ℂ => wStar (zTan (t₀ + w))) (dw * (zTan (t₀ + z) ^ 2 + 1)) z :=
    HasDerivAt.comp (h₂ := wStar) z hdw hz1
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((a0 : ℂ) * (t₀ + w)) * c)
      (Complex.exp ((a0 : ℂ) * (t₀ + z)) * (a0 : ℂ) * c) z := by
    have h1 := (htr.const_mul (a0 : ℂ)).cexp
    exact (h1.mul_const c).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℂ => wStar (zTan (t₀ + w)) + Complex.exp ((a0 : ℂ) * (t₀ + w)) * c)
      ((a0 : ℂ) * (wStar (zTan (t₀ + z)) + Complex.exp ((a0 : ℂ) * (t₀ + z)) * c) + zTan (t₀ + z)) z := by
    refine (hw1.fun_add hexp).congr_deriv ?_
    rw [mul_comm dw, hode]; ring
  exact hz1.prodMk h2

private lemma hasDerivAt_flowMinus_shift {t₀ z c : ℂ}
    (hc : Complex.cos (t₀ + z) ≠ 0) (hz : zTan (t₀ + z) ∈ DomMinus) :
    HasDerivAt (fun w : ℂ => (zTan (t₀ + w), wStarNeg (zTan (t₀ + w)) + Complex.exp ((a0 : ℂ) * (t₀ + w)) * c))
      (X0 (zTan (t₀ + z), wStarNeg (zTan (t₀ + z)) + Complex.exp ((a0 : ℂ) * (t₀ + z)) * c)) z := by
  have htr : HasDerivAt (fun w : ℂ => t₀ + w) 1 z := by simpa using (hasDerivAt_id z).const_add t₀
  have hz1 : HasDerivAt (fun w : ℂ => zTan (t₀ + w)) (zTan (t₀ + z) ^ 2 + 1) z :=
    ((hasDerivAt_zTan hc).comp z htr).congr_deriv (by ring)
  obtain ⟨dw, hdw, hode⟩ := hasDerivAt_wStarNeg hz
  have hw1 : HasDerivAt (fun w : ℂ => wStarNeg (zTan (t₀ + w))) (dw * (zTan (t₀ + z) ^ 2 + 1)) z :=
    HasDerivAt.comp (h₂ := wStarNeg) z hdw hz1
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((a0 : ℂ) * (t₀ + w)) * c)
      (Complex.exp ((a0 : ℂ) * (t₀ + z)) * (a0 : ℂ) * c) z := by
    have h1 := (htr.const_mul (a0 : ℂ)).cexp
    exact (h1.mul_const c).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℂ => wStarNeg (zTan (t₀ + w)) + Complex.exp ((a0 : ℂ) * (t₀ + w)) * c)
      ((a0 : ℂ) * (wStarNeg (zTan (t₀ + z)) + Complex.exp ((a0 : ℂ) * (t₀ + z)) * c) + zTan (t₀ + z)) z := by
    refine (hw1.fun_add hexp).congr_deriv ?_
    rw [mul_comm dw, hode]; ring
  exact hz1.prodMk h2

private lemma isOpen_DomPlus : IsOpen DomPlus :=
  (isOpen_ne.preimage Complex.continuous_re).union
    (isOpen_lt continuous_const Complex.continuous_im)

private lemma isOpen_DomMinus : IsOpen DomMinus :=
  (isOpen_ne.preimage Complex.continuous_re).union
    (isOpen_lt Complex.continuous_im continuous_const)

private lemma isLeafPath_of_flowPlus {α : ℝ → ℂ} (c : ℂ)
    (hαc : ContinuousOn α (Set.Icc (0 : ℝ) 1))
    (hcos : ∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.cos (α s) ≠ 0)
    (hdom : ∀ s ∈ Set.Icc (0 : ℝ) 1, zTan (α s) ∈ DomPlus) :
    IsLeafPath X0 (fun s => (zTan (α s), wStar (zTan (α s)) + Complex.exp ((a0 : ℂ) * α s) * c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₀ hs₀
    have hfc := (hasDerivAt_flowPlus (c := c) (hcos s₀ hs₀) (hdom s₀ hs₀)).continuousAt
    exact hfc.comp_continuousWithinAt (hαc s₀ hs₀)
  · intro s hs heq
    have h1 := congr_arg Prod.fst heq
    exact zTan_sq_add_one_ne_zero (hcos s hs) h1
  · intro s₀ hs₀
    have hopen : IsOpen {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ DomPlus} := by
      have h1 : IsOpen {t : ℂ | Complex.cos t ≠ 0} := isOpen_ne.preimage Complex.continuous_cos
      have h2 : ContinuousOn zTan {t : ℂ | Complex.cos t ≠ 0} :=
        Complex.continuous_sin.continuousOn.div Complex.continuous_cos.continuousOn (fun _ ht => ht)
      exact h2.isOpen_inter_preimage h1 isOpen_DomPlus
    have hmem : α s₀ ∈ {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ DomPlus} := ⟨hcos s₀ hs₀, hdom s₀ hs₀⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen (α s₀) hmem
    have hpre : α ⁻¹' Metric.ball (α s₀) r ∈ nhdsWithin s₀ (Set.Icc (0 : ℝ) 1) :=
      (hαc s₀ hs₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (α s₀) hr)
    obtain ⟨U, hUopen, hs₀U, hUsub⟩ := mem_nhdsWithin.mp hpre
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hUopen s₀ hs₀U
    refine ⟨δ, hδ, r, hr,
      fun z => (zTan (α s₀ + z),
        wStar (zTan (α s₀ + z)) + Complex.exp ((a0 : ℂ) * (α s₀ + z)) * c),
      fun s => α s - α s₀, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro z hz
      have hz' : α s₀ + z ∈ Metric.ball (α s₀) r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have ⟨hc', hd'⟩ := hrsub hz'
      exact hasDerivAt_flowPlus_shift hc' hd'
    · exact (hαc.mono Set.inter_subset_left).sub continuousOn_const
    · simp
    · intro s hs
      have hball : α s ∈ Metric.ball (α s₀) r := hUsub ⟨hδsub hs.2, hs.1⟩
      refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hball, ?_⟩
      simp [add_sub_cancel]

private lemma isLeafPath_of_flowMinus {α : ℝ → ℂ} (c : ℂ)
    (hαc : ContinuousOn α (Set.Icc (0 : ℝ) 1))
    (hcos : ∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.cos (α s) ≠ 0)
    (hdom : ∀ s ∈ Set.Icc (0 : ℝ) 1, zTan (α s) ∈ DomMinus) :
    IsLeafPath X0 (fun s => (zTan (α s), wStarNeg (zTan (α s)) + Complex.exp ((a0 : ℂ) * α s) * c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₀ hs₀
    have hfc := (hasDerivAt_flowMinus (c := c) (hcos s₀ hs₀) (hdom s₀ hs₀)).continuousAt
    exact hfc.comp_continuousWithinAt (hαc s₀ hs₀)
  · intro s hs heq
    have h1 := congr_arg Prod.fst heq
    exact zTan_sq_add_one_ne_zero (hcos s hs) h1
  · intro s₀ hs₀
    have hopen : IsOpen {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ DomMinus} := by
      have h1 : IsOpen {t : ℂ | Complex.cos t ≠ 0} := isOpen_ne.preimage Complex.continuous_cos
      have h2 : ContinuousOn zTan {t : ℂ | Complex.cos t ≠ 0} :=
        Complex.continuous_sin.continuousOn.div Complex.continuous_cos.continuousOn (fun _ ht => ht)
      exact h2.isOpen_inter_preimage h1 isOpen_DomMinus
    have hmem : α s₀ ∈ {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ DomMinus} := ⟨hcos s₀ hs₀, hdom s₀ hs₀⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen (α s₀) hmem
    have hpre : α ⁻¹' Metric.ball (α s₀) r ∈ nhdsWithin s₀ (Set.Icc (0 : ℝ) 1) :=
      (hαc s₀ hs₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (α s₀) hr)
    obtain ⟨U, hUopen, hs₀U, hUsub⟩ := mem_nhdsWithin.mp hpre
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hUopen s₀ hs₀U
    refine ⟨δ, hδ, r, hr,
      fun z => (zTan (α s₀ + z),
        wStarNeg (zTan (α s₀ + z)) + Complex.exp ((a0 : ℂ) * (α s₀ + z)) * c),
      fun s => α s - α s₀, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro z hz
      have hz' : α s₀ + z ∈ Metric.ball (α s₀) r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have ⟨hc', hd'⟩ := hrsub hz'
      exact hasDerivAt_flowMinus_shift hc' hd'
    · exact (hαc.mono Set.inter_subset_left).sub continuousOn_const
    · simp
    · intro s hs
      have hball : α s ∈ Metric.ball (α s₀) r := hUsub ⟨hδsub hs.2, hs.1⟩
      refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hball, ?_⟩
      simp [add_sub_cancel]

private lemma zTan_I_mul_pos {y : ℝ} (hy : 0 < y) :
    Complex.cos (Complex.I * (y : ℂ)) ≠ 0 ∧ zTan (Complex.I * (y : ℂ)) ∈ DomPlus := by
  have him : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  exact ⟨cos_ne_zero_of_im_ne_zero him.ne',
    Or.inr (by linarith [zTan_im_pos_of_im_pos him])⟩

private lemma p1_mem_leaf :
    (zTan Complex.I, wStar (zTan Complex.I)) ∈ Leaf X0 (0, wStar 0) := by
  let α : ℝ → ℂ := fun s => Complex.I * (s : ℂ)
  have hlp := isLeafPath_of_flowPlus (α := α) 0
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
    (fun s hs => by
      by_cases hs0 : s = 0
      · subst hs0; simp [α]
      · exact (zTan_I_mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0))).1)
    (fun s hs => by
      by_cases hs0 : s = 0
      · subst hs0; right; simp [α, zTan]
      · exact (zTan_I_mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0))).2)
  refine ⟨_, hlp, ?_, ?_⟩
  · simp [α, zTan]
  · simp [α]

private lemma isComplexLimitCycle_p0 : IsComplexLimitCycle X0 (0, wStar 0) := by
  refine ⟨by simp [X0], (zTan Complex.I, wStar (zTan Complex.I)), p1_mem_leaf, ?_⟩
  let γ : ℝ → ℂ × ℂ := fun s =>
    (zTan (Complex.I + (Real.pi * s : ℝ)), wStar (zTan (Complex.I + (Real.pi * s : ℝ))))
  let σ : ℂ → ℂ × ℂ := fun u => (zTan Complex.I, wStar (zTan Complex.I) + u)
  let h : ℂ → ℂ := fun u => 3 * u
  refine ⟨γ, σ, h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsLeafPath X0 γ
    let α : ℝ → ℂ := fun s => Complex.I + ((Real.pi * s : ℝ) : ℂ)
    have hlp := isLeafPath_of_flowPlus (α := α) 0
      (continuous_const.add (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).continuousOn
      (fun s _ => cos_ne_zero_of_im_ne_zero (by simp [α]))
      (fun s _ => Or.inr (by linarith [zTan_im_pos_of_im_pos (t := α s) (by simp [α])]))
    simpa [γ, α] using hlp
  · simp [γ]
  · simp only [γ, mul_one, zTan]
    rw [show Complex.I + (Real.pi : ℂ) = Complex.I + Real.pi by rfl,
      Complex.sin_add_pi, Complex.cos_add_pi, neg_div_neg_eq]
  · -- IsTransversal
    refine ⟨1, zero_lt_one, ?_, by simp [σ], ?_⟩
    · exact (differentiable_const _).prodMk ((differentiable_const _).add differentiable_id) |>.differentiableOn
    · have hσ2 : HasDerivAt (fun u : ℂ => wStar (zTan Complex.I) + u) 1 0 :=
        ((hasDerivAt_const (0 : ℂ) (wStar (zTan Complex.I))).fun_add (hasDerivAt_id 0)).congr_deriv (by ring)
      have hd : HasDerivAt σ ((0 : ℂ), (1 : ℂ)) 0 :=
        (hasDerivAt_const (0 : ℂ) (zTan Complex.I)).prodMk hσ2
      rw [hd.deriv]
      simp only [zero_mul, one_mul, zero_sub, neg_ne_zero, X0]
      exact zTan_sq_add_one_ne_zero (cos_ne_zero_of_im_ne_zero (by simp))
  · -- IsHolonomyMap
    let Γ : ℝ × ℂ → ℂ × ℂ := fun p =>
      (zTan (Complex.I + ((Real.pi * p.1 : ℝ) : ℂ)),
        wStar (zTan (Complex.I + ((Real.pi * p.1 : ℝ) : ℂ))) +
          Complex.exp ((a0 : ℂ) * ((Real.pi * p.1 : ℝ) : ℂ)) * p.2)
    refine ⟨1, zero_lt_one, (differentiable_const (3 : ℂ) |>.mul differentiable_id).differentiableOn,
      by simp [h], Γ, ?_, ?_, ?_, ?_, ?_⟩
    · -- ContinuousOn Γ
      intro ⟨s₀, u₀⟩ ⟨hs₀, _⟩
      have ht_cont : Continuous (fun p : ℝ × ℂ => Complex.I + ((Real.pi * p.1 : ℝ) : ℂ)) :=
        continuous_const.add
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst))
      have h1 : ContinuousAt zTan (Complex.I + ((Real.pi * s₀ : ℝ) : ℂ)) :=
        (hasDerivAt_zTan (cos_ne_zero_of_im_ne_zero (by simp))).continuousAt
      have hzDom : zTan (Complex.I + ((Real.pi * s₀ : ℝ) : ℂ)) ∈ DomPlus :=
        Or.inr (by linarith [zTan_im_pos_of_im_pos (t := Complex.I + ((Real.pi * s₀ : ℝ) : ℂ)) (by simp)])
      obtain ⟨_, hdw, _⟩ := hasDerivAt_wStar hzDom
      have h2 : ContinuousAt (fun p : ℝ × ℂ => zTan (Complex.I + ((Real.pi * p.1 : ℝ) : ℂ))) (s₀, u₀) :=
        ContinuousAt.comp (g := zTan) h1 ht_cont.continuousAt
      have h3 : ContinuousAt (fun p : ℝ × ℂ => wStar (zTan (Complex.I + ((Real.pi * p.1 : ℝ) : ℂ)))) (s₀, u₀) :=
        ContinuousAt.comp (g := wStar) hdw.continuousAt h2
      have h4 : ContinuousAt
          (fun p : ℝ × ℂ => Complex.exp ((a0 : ℂ) * ((Real.pi * p.1 : ℝ) : ℂ)) * p.2) (s₀, u₀) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).mul continuous_snd
          |>.continuousAt
      exact (h2.prodMk (h3.add h4)).continuousWithinAt
    · intro s _ u _ heq
      exact zTan_sq_add_one_ne_zero (cos_ne_zero_of_im_ne_zero (by simp)) (congr_arg Prod.fst heq)
    · intro s _; simp [Γ, γ]
    · intro u _
      refine ⟨by simp [Γ, σ], ?_⟩
      simp only [Γ, σ, h, mul_one]
      have hzt : zTan (Complex.I + (Real.pi : ℂ)) = zTan Complex.I := by
        simp only [zTan, Complex.sin_add_pi, Complex.cos_add_pi, neg_div_neg_eq]
      have hexp : Complex.exp ((a0 : ℂ) * (Real.pi : ℂ)) = 3 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, exp_a0_pi]
        norm_num
      rw [hzt, hexp]
    · -- Flow-box charts Ψ_{s₀}
      intro s₀ hs₀
      let t₀ : ℂ := Complex.I + ((Real.pi * s₀ : ℝ) : ℂ)
      let Ψ : ℂ × ℂ → ℂ × ℂ := fun p =>
        (zTan (t₀ + p.1), wStar (zTan (t₀ + p.1)) + Complex.exp ((a0 : ℂ) * p.1) * p.2)
      let τ : ℝ × ℂ → ℂ := fun p => ((Real.pi * (p.1 - s₀) : ℝ) : ℂ)
      let η : ℂ → ℂ := fun u => Complex.exp ((a0 : ℂ) * ((Real.pi * s₀ : ℝ) : ℂ)) * u
      have hball_ok : ∀ t ∈ Metric.ball (0 : ℂ) (1 / 2),
          Complex.cos (t₀ + t) ≠ 0 ∧ zTan (t₀ + t) ∈ DomPlus := by
        intro t ht
        have hnt : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
        have him_t : |t.im| < 1 / 2 := (Complex.abs_im_le_norm t).trans_lt hnt
        have him_pos : 0 < (t₀ + t).im := by
          simp only [t₀, Complex.add_im, Complex.I_im, Complex.ofReal_im, add_zero]
          linarith [(abs_lt.mp him_t).1]
        exact ⟨cos_ne_zero_of_im_ne_zero him_pos.ne',
          Or.inr (by linarith [zTan_im_pos_of_im_pos him_pos])⟩
      have hη_bound : ‖Complex.exp ((a0 : ℂ) * ((Real.pi * s₀ : ℝ) : ℂ))‖ ≤ 3 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← exp_a0_pi]
        apply Real.exp_le_exp.mpr
        have hprod : 0 < a0 * Real.pi := mul_pos a0_pos Real.pi_pos
        have : a0 * (Real.pi * s₀) = (a0 * Real.pi) * s₀ := by ring
        rw [this]
        nlinarith [hs₀.2]
      refine ⟨1 / 8, by norm_num, 1 / 2, by norm_num, 1 / 8, by norm_num, by norm_num,
        Ψ, τ, η, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- DifferentiableOn ℂ Ψ
        intro ⟨t, v⟩ ⟨ht, _⟩
        have ⟨hc, hd⟩ := hball_ok t ht
        have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => t₀ + p.1) (t, v) :=
          (differentiableAt_const t₀).add differentiableAt_fst
        have hz_diff : DifferentiableAt ℂ (fun p : ℂ × ℂ => zTan (t₀ + p.1)) (t, v) :=
          DifferentiableAt.comp (g := zTan) (t, v) (hasDerivAt_zTan hc).differentiableAt h1
        obtain ⟨_, hdw, _⟩ := hasDerivAt_wStar hd
        have hw_diff : DifferentiableAt ℂ (fun p : ℂ × ℂ => wStar (zTan (t₀ + p.1))) (t, v) :=
          DifferentiableAt.comp (g := wStar) (t, v) hdw.differentiableAt hz_diff
        have hexp_diff : DifferentiableAt ℂ
            (fun p : ℂ × ℂ => Complex.exp ((a0 : ℂ) * p.1) * p.2) (t, v) :=
          (((differentiableAt_const (a0 : ℂ)).mul differentiableAt_fst).cexp).mul differentiableAt_snd
        exact (hz_diff.prodMk (hw_diff.add hexp_diff)).differentiableWithinAt
      · simp [Ψ, t₀, γ]
      · intro t ht v _
        have ⟨hc, hd⟩ := hball_ok t ht
        have hcomp := hasDerivAt_flowPlus_shift (t₀ := t₀) (z := t)
          (c := Complex.exp (-(a0 : ℂ) * t₀) * v) hc hd
        have heq_fn :
            (fun z : ℂ =>
              (zTan (t₀ + z),
                wStar (zTan (t₀ + z)) +
                  Complex.exp ((a0 : ℂ) * (t₀ + z)) * (Complex.exp (-(a0 : ℂ) * t₀) * v))) =
            (fun z => Ψ (z, v)) := by
          funext z
          simp only [Ψ, Prod.mk.injEq, true_and]
          rw [mul_add, Complex.exp_add]
          have hcan : Complex.exp ((a0 : ℂ) * t₀) * Complex.exp (-(a0 : ℂ) * t₀) = 1 := by
            rw [← Complex.exp_add]; simp
          calc
            wStar (zTan (t₀ + z)) +
                Complex.exp ((a0 : ℂ) * t₀) * Complex.exp ((a0 : ℂ) * z) *
                  (Complex.exp (-(a0 : ℂ) * t₀) * v)
                = wStar (zTan (t₀ + z)) +
                    (Complex.exp ((a0 : ℂ) * t₀) * Complex.exp (-(a0 : ℂ) * t₀)) *
                      (Complex.exp ((a0 : ℂ) * z) * v) := by ring
            _ = wStar (zTan (t₀ + z)) + Complex.exp ((a0 : ℂ) * z) * v := by rw [hcan, one_mul]
        have heq_pt : (zTan (t₀ + t), wStar (zTan (t₀ + t)) +
            Complex.exp ((a0 : ℂ) * (t₀ + t)) * (Complex.exp (-(a0 : ℂ) * t₀) * v)) = Ψ (t, v) :=
          congrFun heq_fn t
        rw [heq_fn, heq_pt] at hcomp
        exact hcomp
      · -- Nonvanishing Jacobian of Ψ at (0, 0)
        have ⟨hc0, hd0⟩ := hball_ok 0 (Metric.mem_ball_self (by norm_num))
        have h1 : HasDerivAt (fun z : ℂ => Ψ (z, 0)) (X0 (Ψ (0, 0))) 0 := by
          have hfl := hasDerivAt_flowPlus_shift (t₀ := t₀) (z := 0) (c := 0) hc0 hd0
          simpa [Ψ] using hfl
        have h2 : HasDerivAt (fun w : ℂ => Ψ (0, w)) (0, 1) 0 := by
          have ha : HasDerivAt (fun _ : ℂ => zTan (t₀ + 0)) 0 0 := hasDerivAt_const 0 _
          have hb : HasDerivAt (fun w : ℂ => wStar (zTan (t₀ + 0)) + w) 1 0 :=
            ((hasDerivAt_const (0 : ℂ) (wStar (zTan (t₀ + 0)))).fun_add (hasDerivAt_id 0)).congr_deriv (by ring)
          have hfn : (fun w : ℂ => Ψ (0, w)) = fun w => (zTan (t₀ + 0), wStar (zTan (t₀ + 0)) + w) := by
            funext w; simp [Ψ]
          rw [hfn]
          exact ha.prodMk hb
        rw [h1.deriv, h2.deriv]
        simp only [mul_one, mul_zero, sub_zero, Ψ, X0, add_zero]
        exact zTan_sq_add_one_ne_zero (by simpa using hc0)
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn
      · exact (continuous_const.mul continuous_id).continuousOn
      · simp [τ]
      · simp [η]
      · intro s hs u hu
        refine ⟨?_, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          simp only [τ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
          have hsd : |s - s₀| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using hs.2
          nlinarith [Real.pi_lt_four, Real.pi_pos, abs_nonneg (s - s₀)]
        · rw [Metric.mem_ball, dist_zero_right]
          simp only [η, norm_mul]
          have hu' : ‖u‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hu
          nlinarith [norm_nonneg u]
        · simp only [Γ, Ψ, τ, η, t₀, Prod.mk.injEq]
          have hadd : Complex.I + ((Real.pi * s₀ : ℝ) : ℂ) +
              ((Real.pi * (s - s₀) : ℝ) : ℂ) = Complex.I + ((Real.pi * s : ℝ) : ℂ) := by
            push_cast; ring
          refine ⟨by rw [hadd], ?_⟩
          rw [hadd]
          congr 1
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast; ring
  · intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      linarith
    · intro heq
      have hre := congr_arg Complex.re heq
      simp [h] at hre
      linarith

/-! ### Section 6: Infinitely many branches in `Leaf X0 (0, wStar 0)` and non-algebraicity -/

private lemma contOn_union_isClosed {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {s t : Set α} (hs : ContinuousOn f s) (ht : ContinuousOn f t)
    (hsc : IsClosed s) (htc : IsClosed t) : ContinuousOn f (s ∪ t) := by
  intro x hx
  by_cases hxs : x ∈ s
  · by_cases hxt : x ∈ t
    · exact continuousWithinAt_union.mpr ⟨hs x hxs, ht x hxt⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hs x hxs) ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.mp htc.isOpen_compl x hxt
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist =>
        h1 (hy.resolve_right (h2 (hdist.trans_le (min_le_right _ _))))
          (hdist.trans_le (min_le_left _ _))⟩
  · have hxt : x ∈ t := hx.resolve_left hxs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (ht x hxt) ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.mp hsc.isOpen_compl x hxs
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist =>
      h1 (hy.resolve_left (h2 (hdist.trans_le (min_le_right _ _))))
        (hdist.trans_le (min_le_left _ _))⟩

private lemma exists_ball_phi0_zTan_eq_id :
    ∃ r > 0, ∀ z ∈ Metric.ball (0 : ℂ) r,
      Complex.cos z ≠ 0 ∧ zTan z ∈ Ω0 ∧ phi0 (zTan z) = z := by
  have hopen : IsOpen {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ Ω0} := by
    have h1 : IsOpen {t : ℂ | Complex.cos t ≠ 0} := isOpen_ne.preimage Complex.continuous_cos
    have h2 : ContinuousOn zTan {t : ℂ | Complex.cos t ≠ 0} :=
      Complex.continuous_sin.continuousOn.div Complex.continuous_cos.continuousOn (fun _ ht => ht)
    exact h2.isOpen_inter_preimage h1 isOpen_Ω0
  have h0 : (0 : ℂ) ∈ {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ Ω0} := by
    refine ⟨by simp, Or.inr (by simp [zTan])⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨r, hr, fun z hz => ?_⟩
  have ⟨hc, hΩ⟩ := hrsub hz
  refine ⟨hc, hΩ, ?_⟩
  have hderiv : ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun t => phi0 (zTan t) - t) 0 w := by
    intro w hw
    have ⟨hcw, hΩw⟩ := hrsub hw
    have h1 := (hasDerivAt_phi0 hΩw).comp w (hasDerivAt_zTan hcw)
    have h2 := h1.fun_sub (hasDerivAt_id w)
    refine h2.congr_deriv ?_
    have hne := zTan_sq_add_one_ne_zero hcw
    field_simp [hne]
    ring
  have hconst := is_const_on_ball_of_hasDerivAt_zero hr hderiv z hz
  have hval0 : phi0 (zTan 0) - 0 = 0 := by simp [zTan, phi0]
  rw [hval0] at hconst
  exact sub_eq_zero.mp hconst

private lemma branch_point_mem_leaf (x : ℝ) (n : ℕ) :
    ((x : ℂ), wStar (x : ℂ) +
      Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
        ((4 * (3 : ℝ) ^ n : ℝ) : ℂ) * Complex.I * (y0 : ℂ)) ∈
      Leaf X0 (0, wStar 0) := by
  let α₁ : ℝ → ℂ := fun s => ((2 * Real.pi * s : ℝ) : ℂ) - Complex.I * ((Real.sin (2 * Real.pi * s) : ℝ) : ℂ)
  let α₂ : ℝ → ℂ := fun s =>
    ((((n : ℝ) * Real.pi + Real.arctan x) * (2 * s - 1) : ℝ) : ℂ) +
      Complex.I * ((Real.sin (Real.pi * (2 * s - 1)) : ℝ) : ℂ)
  let γ : ℝ → ℂ × ℂ := fun s =>
    if s ≤ 1 / 2 then
      (zTan (α₁ s), wStarNeg (zTan (α₁ s)) + Complex.exp ((a0 : ℂ) * α₁ s) * (2 * Complex.I * (y0 : ℂ)))
    else
      (zTan (α₂ s), wStar (zTan (α₂ s)) + Complex.exp ((a0 : ℂ) * α₂ s) * (4 * Complex.I * (y0 : ℂ)))
  have hα₁_cont : Continuous α₁ :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  have hα₂_cont : Continuous α₂ :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_const.mul continuous_id).sub continuous_const)))))
  have hα₁_ok : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), Complex.cos (α₁ s) ≠ 0 ∧ zTan (α₁ s) ∈ DomMinus := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt0
    · exact ⟨by simp [α₁], Or.inr (by simp [α₁, zTan])⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hpi : α₁ (1 / 2) = (Real.pi : ℂ) := by
          simp only [α₁]; norm_num [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
        rw [hpi]
        exact ⟨by simp, Or.inr (by simp [zTan])⟩
      · have hsin : 0 < Real.sin (2 * Real.pi * s) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        have him : (α₁ s).im < 0 := by
          simp only [α₁, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          linarith
        exact ⟨cos_ne_zero_of_im_ne_zero him.ne,
          Or.inr (by linarith [zTan_im_neg_of_im_neg him])⟩
  have hα₂_ok : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, Complex.cos (α₂ s) ≠ 0 ∧ zTan (α₂ s) ∈ DomPlus := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · have h0 : α₂ (1 / 2) = 0 := by simp [α₂]
      rw [h0]
      exact ⟨by simp, Or.inr (by simp [zTan])⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have h1 : α₂ 1 = (((n : ℝ) * Real.pi + Real.arctan x : ℝ) : ℂ) := by
          simp only [α₂]; norm_num [Real.sin_pi]
        rw [h1, ← Complex.ofReal_cos]
        have hcos_ne : Real.cos ((n : ℝ) * Real.pi + Real.arctan x) ≠ 0 := by
          rw [add_comm, Real.cos_add_nat_mul_pi]
          exact mul_ne_zero (pow_ne_zero n (by norm_num)) (Real.cos_arctan_pos x).ne'
        refine ⟨Complex.ofReal_ne_zero.mpr hcos_ne, ?_⟩
        right
        have htan_real : zTan ((((n : ℝ) * Real.pi + Real.arctan x : ℝ) : ℂ)) = (x : ℂ) := by
          simp only [zTan, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_div]
          congr 1
          rw [add_comm, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi,
            mul_div_mul_left _ _ (pow_ne_zero n (by norm_num)), ← Real.tan_eq_sin_div_cos,
            Real.tan_arctan]
        rw [htan_real]; simp
      · have hsin : 0 < Real.sin (Real.pi * (2 * s - 1)) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        have him : 0 < (α₂ s).im := by
          simp only [α₂, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          linarith
        exact ⟨cos_ne_zero_of_im_ne_zero him.ne',
          Or.inr (by linarith [zTan_im_pos_of_im_pos him])⟩
  have hmatch :
      (zTan (α₁ (1 / 2)), wStarNeg (zTan (α₁ (1 / 2))) +
        Complex.exp ((a0 : ℂ) * α₁ (1 / 2)) * (2 * Complex.I * (y0 : ℂ))) =
      (zTan (α₂ (1 / 2)), wStar (zTan (α₂ (1 / 2))) +
        Complex.exp ((a0 : ℂ) * α₂ (1 / 2)) * (4 * Complex.I * (y0 : ℂ))) := by
    have hα₁h : α₁ (1 / 2) = (Real.pi : ℂ) := by
      simp only [α₁]; norm_num [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
    have hα₂h : α₂ (1 / 2) = 0 := by simp [α₂]
    rw [hα₁h, hα₂h]
    have hzpi : zTan (Real.pi : ℂ) = 0 := by simp [zTan]
    have hz0 : zTan 0 = 0 := by simp [zTan]
    have hexppi : Complex.exp ((a0 : ℂ) * (Real.pi : ℂ)) = 3 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, exp_a0_pi]; norm_num
    have hdiff0 : wStar 0 - wStarNeg 0 = 2 * Complex.I * (y0 : ℂ) := by
      have h := exp_neg_phi0_mul_diff_eq (z := 0) (Or.inr (by simp))
      simpa [phi0] using h
    rw [hzpi, hz0, hexppi]
    refine Prod.ext rfl ?_
    simp only [mul_zero, Complex.exp_zero, one_mul]
    linear_combination -hdiff0
  have hγ_left : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      γ s = (zTan (α₁ s), wStarNeg (zTan (α₁ s)) +
        Complex.exp ((a0 : ℂ) * α₁ s) * (2 * Complex.I * (y0 : ℂ))) :=
    fun s hs => by simp only [γ, if_pos hs.2]
  have hγ_right : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      γ s = (zTan (α₂ s), wStar (zTan (α₂ s)) +
        Complex.exp ((a0 : ℂ) * α₂ s) * (4 * Complex.I * (y0 : ℂ))) := by
    intro s hs
    by_cases h : s ≤ 1 / 2
    · have hs' : s = 1 / 2 := le_antisymm h hs.1
      subst hs'; simp only [γ, if_pos h, hmatch]
    · simp only [γ, if_neg h]
  refine ⟨γ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- ContinuousOn γ [0, 1]
    have h1 : ContinuousOn γ (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine ContinuousOn.congr (fun s₀ hs₀ => ?_) hγ_left
      exact (hasDerivAt_flowMinus (c := 2 * Complex.I * (y0 : ℂ))
        (hα₁_ok s₀ hs₀).1 (hα₁_ok s₀ hs₀).2).continuousAt.comp_continuousWithinAt
        (hα₁_cont.continuousOn.continuousWithinAt hs₀)
    have h2 : ContinuousOn γ (Set.Icc (1 / 2 : ℝ) 1) := by
      refine ContinuousOn.congr (fun s₀ hs₀ => ?_) hγ_right
      exact (hasDerivAt_flowPlus (c := 4 * Complex.I * (y0 : ℂ))
        (hα₂_ok s₀ hs₀).1 (hα₂_ok s₀ hs₀).2).continuousAt.comp_continuousWithinAt
        (hα₂_cont.continuousOn.continuousWithinAt hs₀)
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]; constructor
      · rintro ⟨h0, h1⟩; rcases le_total s (1 / 2) with h | h <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨h, h1⟩]
      · rintro (⟨h0, h⟩ | ⟨h, h1⟩) <;> constructor <;> linarith
    rw [hunion]
    exact contOn_union_isClosed h1 h2 isClosed_Icc isClosed_Icc
  · -- X0 (γ s) ≠ 0
    intro s hs heq
    by_cases h : s ≤ 1 / 2
    · rw [hγ_left s ⟨hs.1, h⟩] at heq
      exact zTan_sq_add_one_ne_zero (hα₁_ok s ⟨hs.1, h⟩).1 (congr_arg Prod.fst heq)
    · rw [hγ_right s ⟨le_of_not_ge h, hs.2⟩] at heq
      exact zTan_sq_add_one_ne_zero (hα₂_ok s ⟨le_of_not_ge h, hs.2⟩).1 (congr_arg Prod.fst heq)
  · -- Local holomorphic integral curve charts
    intro s₀ hs₀
    rcases lt_trichotomy s₀ (1 / 2) with hlt | rfl | hgt
    · -- Case s₀ < 1/2
      have hopen : IsOpen {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ DomMinus} := by
        have h1 : IsOpen {t : ℂ | Complex.cos t ≠ 0} := isOpen_ne.preimage Complex.continuous_cos
        have h2 : ContinuousOn zTan {t : ℂ | Complex.cos t ≠ 0} :=
          Complex.continuous_sin.continuousOn.div Complex.continuous_cos.continuousOn (fun _ ht => ht)
        exact h2.isOpen_inter_preimage h1 isOpen_DomMinus
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen (α₁ s₀) (hα₁_ok s₀ ⟨hs₀.1, hlt.le⟩)
      obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.continuousAt_iff.mp (hα₁_cont.continuousAt (x := s₀)) r hr
      let δ := min δ₁ (1 / 2 - s₀)
      have hδ : 0 < δ := lt_min hδ₁ (by linarith)
      refine ⟨δ, hδ, r, hr,
        fun z => (zTan (α₁ s₀ + z),
          wStarNeg (zTan (α₁ s₀ + z)) + Complex.exp ((a0 : ℂ) * (α₁ s₀ + z)) * (2 * Complex.I * (y0 : ℂ))),
        fun s => α₁ s - α₁ s₀, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [add_zero, γ, if_pos hlt.le]
      · intro z hz
        have hz' : α₁ s₀ + z ∈ Metric.ball (α₁ s₀) r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        have ⟨hc', hd'⟩ := hrsub hz'
        exact hasDerivAt_flowMinus_shift hc' hd'
      · exact (hα₁_cont.sub continuous_const).continuousOn
      · simp
      · intro s hs
        have hdist : dist s s₀ < δ := hs.2
        have hd1 : dist s s₀ < δ₁ := hdist.trans_le (min_le_left _ _)
        have hd2 : |s - s₀| < 1 / 2 - s₀ := by
          simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
        have hsl : s ≤ 1 / 2 := by linarith [(abs_lt.mp hd2).2]
        refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hδ₁sub hd1, ?_⟩
        simp only [γ, if_pos hsl, add_sub_cancel]
    · -- Gluing point s₀ = 1/2!
      obtain ⟨r, hr, hball⟩ := exists_ball_phi0_zTan_eq_id
      have hα₁h : α₁ (1 / 2) = (Real.pi : ℂ) := by
        simp only [α₁]; norm_num [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
      have hα₂h : α₂ (1 / 2) = 0 := by simp [α₂]
      let τ : ℝ → ℂ := fun s => if s ≤ 1 / 2 then α₁ s - (Real.pi : ℂ) else α₂ s
      have hτ_cont : Continuous τ := by
        have h1 : ContinuousOn τ (Set.Iic (1 / 2 : ℝ)) :=
          (hα₁_cont.sub (continuous_const (y := (Real.pi : ℂ)))).continuousOn.congr (fun s hs => by
            simp only [τ, if_pos (show s ≤ 1 / 2 from hs)]; rfl)
        have h2 : ContinuousOn τ (Set.Ici (1 / 2 : ℝ)) :=
          hα₂_cont.continuousOn.congr (fun s hs => by
            by_cases h : s ≤ 1 / 2
            · have hs' : s = 1 / 2 := le_antisymm h hs
              subst hs'; simp only [τ, if_pos h, hα₁h, hα₂h, sub_self]
            · simp only [τ, if_neg h])
        have hunion : (Set.univ : Set ℝ) = Set.Iic (1 / 2) ∪ Set.Ici (1 / 2) := by
          ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
          exact le_total s (1 / 2)
        rw [← continuousOn_univ, hunion]
        exact contOn_union_isClosed h1 h2 isClosed_Iic isClosed_Ici
      have hτ_half : τ (1 / 2) = 0 := by simp only [τ, if_pos (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2), hα₁h, sub_self]
      obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.mp (hτ_cont.continuousAt (x := (1 / 2 : ℝ))) r hr
      refine ⟨δ, hδ, r, hr,
        fun z => (zTan z, wStar (zTan z) + Complex.exp ((a0 : ℂ) * z) * (4 * Complex.I * (y0 : ℂ))),
        τ, ?_, ?_, hτ_cont.continuousOn, hτ_half, ?_⟩
      · rw [hγ_right (1 / 2) ⟨le_rfl, by norm_num⟩, hα₂h]
      · intro z hz
        have ⟨hc', hΩ', _⟩ := hball z hz
        exact hasDerivAt_flowPlus (c := 4 * Complex.I * (y0 : ℂ)) hc' (Ω0_sub_DomPlus hΩ')
      · intro s hs
        have hτmem : τ s ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, ← hτ_half]
          exact hδsub hs.2
        refine ⟨hτmem, ?_⟩
        by_cases h : s ≤ 1 / 2
        · have hτs : τ s = α₁ s - (Real.pi : ℂ) := by simp only [τ, if_pos h]
          rw [hγ_left s ⟨hs.1.1, h⟩, hτs]
          set z := α₁ s - (Real.pi : ℂ)
          have hαeq : α₁ s = z + (Real.pi : ℂ) := by simp [z]
          have hzt : zTan (α₁ s) = zTan z := by
            rw [hαeq]; simp [zTan, Complex.sin_add_pi, Complex.cos_add_pi, neg_div_neg_eq]
          have ⟨_, hΩz, hphiz⟩ := hball z (by rwa [← hτs])
          have hdiff := exp_neg_phi0_mul_diff_eq hΩz
          rw [hphiz] at hdiff
          have hwneg : wStarNeg (zTan z) =
              wStar (zTan z) - Complex.exp ((a0 : ℂ) * z) * (2 * Complex.I * (y0 : ℂ)) := by
            have hmul := congr_arg (fun w => Complex.exp ((a0 : ℂ) * z) * w) hdiff
            have hcan : Complex.exp ((a0 : ℂ) * z) * Complex.exp (-(a0 : ℂ) * z) = 1 := by
              rw [← Complex.exp_add]; simp
            rw [← mul_assoc, hcan, one_mul] at hmul
            linear_combination -hmul
          have hexp_a1 : Complex.exp ((a0 : ℂ) * α₁ s) = 3 * Complex.exp ((a0 : ℂ) * z) := by
            rw [hαeq, mul_add, Complex.exp_add]
            have hexppi : Complex.exp ((a0 : ℂ) * (Real.pi : ℂ)) = 3 := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, exp_a0_pi]; norm_num
            rw [hexppi, mul_comm]
          rw [hzt, hwneg, hexp_a1]
          refine Prod.ext rfl ?_
          ring
        · have hτs : τ s = α₂ s := by simp only [τ, if_neg h]
          rw [hγ_right s ⟨le_of_not_ge h, hs.1.2⟩, hτs]
    · -- Case s₀ > 1/2
      have hopen : IsOpen {t : ℂ | Complex.cos t ≠ 0 ∧ zTan t ∈ DomPlus} := by
        have h1 : IsOpen {t : ℂ | Complex.cos t ≠ 0} := isOpen_ne.preimage Complex.continuous_cos
        have h2 : ContinuousOn zTan {t : ℂ | Complex.cos t ≠ 0} :=
          Complex.continuous_sin.continuousOn.div Complex.continuous_cos.continuousOn (fun _ ht => ht)
        exact h2.isOpen_inter_preimage h1 isOpen_DomPlus
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen (α₂ s₀) (hα₂_ok s₀ ⟨hgt.le, hs₀.2⟩)
      obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.continuousAt_iff.mp (hα₂_cont.continuousAt (x := s₀)) r hr
      let δ := min δ₁ (s₀ - 1 / 2)
      have hδ : 0 < δ := lt_min hδ₁ (by linarith)
      refine ⟨δ, hδ, r, hr,
        fun z => (zTan (α₂ s₀ + z),
          wStar (zTan (α₂ s₀ + z)) + Complex.exp ((a0 : ℂ) * (α₂ s₀ + z)) * (4 * Complex.I * (y0 : ℂ))),
        fun s => α₂ s - α₂ s₀, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [add_zero, γ, if_neg (not_le.mpr hgt)]
      · intro z hz
        have hz' : α₂ s₀ + z ∈ Metric.ball (α₂ s₀) r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        have ⟨hc', hd'⟩ := hrsub hz'
        exact hasDerivAt_flowPlus_shift hc' hd'
      · exact (hα₂_cont.sub continuous_const).continuousOn
      · simp
      · intro s hs
        have hdist : dist s s₀ < δ := hs.2
        have hd1 : dist s s₀ < δ₁ := hdist.trans_le (min_le_left _ _)
        have hd2 : |s - s₀| < s₀ - 1 / 2 := by
          simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
        have hsr : ¬ s ≤ 1 / 2 := by linarith [(abs_lt.mp hd2).1]
        refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hδ₁sub hd1, ?_⟩
        simp only [γ, if_neg hsr, add_sub_cancel]
  · -- γ 0 = (0, wStar 0)
    rw [hγ_left 0 ⟨le_rfl, by norm_num⟩]
    have hdiff0 : wStar 0 - wStarNeg 0 = 2 * Complex.I * (y0 : ℂ) := by
      have h := exp_neg_phi0_mul_diff_eq (z := 0) (Or.inr (by simp))
      simpa [phi0] using h
    simp only [α₁, mul_zero, Real.sin_zero, Complex.ofReal_zero, sub_zero, zTan, Complex.sin_zero,
      Complex.cos_zero, zero_div, Complex.exp_zero, one_mul]
    refine Prod.ext rfl ?_
    linear_combination -hdiff0
  · -- γ 1 = (x, wStar x + exp(a0 * arctan x) * (4 * 3^n) * I * y0)
    rw [hγ_right 1 ⟨by norm_num, le_rfl⟩]
    have hα₂1 : α₂ 1 = (((n : ℝ) * Real.pi + Real.arctan x : ℝ) : ℂ) := by
      simp only [α₂]; norm_num [Real.sin_pi]
    rw [hα₂1]
    have htan_real : zTan ((((n : ℝ) * Real.pi + Real.arctan x : ℝ) : ℂ)) = (x : ℂ) := by
      simp only [zTan, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_div]
      congr 1
      rw [add_comm, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi,
        mul_div_mul_left _ _ (pow_ne_zero n (by norm_num)), ← Real.tan_eq_sin_div_cos,
        Real.tan_arctan]
    have hexp_n : Complex.exp ((a0 : ℂ) * (((n : ℝ) * Real.pi + Real.arctan x : ℝ) : ℂ)) =
        (((3 : ℝ) ^ n : ℝ) : ℂ) * Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul]
      congr 1
      rw [show a0 * ((n : ℝ) * Real.pi + Real.arctan x) =
          (n : ℝ) * (a0 * Real.pi) + a0 * Real.arctan x by ring, Real.exp_add, Real.exp_nat_mul,
        exp_a0_pi]
    rw [htan_real, hexp_n]
    refine Prod.ext rfl ?_
    push_cast
    ring

private lemma poly_eq_zero_of_inf_roots (q : Polynomial ℂ) (seq : ℕ → ℂ)
    (hinj : Function.Injective seq) (hroot : ∀ n : ℕ, Polynomial.eval (seq n) q = 0) : q = 0 := by
  by_contra hqne
  have hroots : ∀ n : ℕ, seq n ∈ q.roots := fun n =>
    (Polynomial.mem_roots hqne).mpr (hroot n)
  have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hinj
  have hsub : Set.range seq ⊆ (q.roots.toFinset : Set ℂ) := by
    rintro _ ⟨n, rfl⟩
    exact Multiset.mem_toFinset.mpr (hroots n)
  exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)

private lemma eval_swap_finSuccEquiv (F : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    Polynomial.eval w
        (((MvPolynomial.finSuccEquiv ℂ 1)
          ((MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)) F)).map
          (MvPolynomial.eval (fun _ : Fin 1 => z))) =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else w) F := by
  let sw := MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
  let e1 := MvPolynomial.finSuccEquiv ℂ 1
  let e := sw.toRingEquiv.trans e1.toRingEquiv
  let lhsHom : MvPolynomial (Fin 2) ℂ →+* ℂ :=
    ((Polynomial.evalRingHom w).comp
      (Polynomial.mapRingHom (MvPolynomial.eval (fun _ : Fin 1 => z)))).comp e.toRingHom
  have hhom : lhsHom = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else w) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have h1 : sw (MvPolynomial.C a) = MvPolynomial.C a := by simp [sw]
      have h2 : e1 (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := e1.commutes a
      show Polynomial.eval w ((e1 (sw (MvPolynomial.C a))).map (MvPolynomial.eval (fun _ : Fin 1 => z))) =
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else w) (MvPolynomial.C a)
      rw [h1, h2, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
    · intro i
      show Polynomial.eval w ((e1 (sw (MvPolynomial.X i))).map (MvPolynomial.eval (fun _ : Fin 1 => z))) =
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else w) (MvPolynomial.X i)
      fin_cases i
      · have h1 : sw (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X (1 : Fin 2) := by simp [sw]
        have h2 : e1 (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
          simpa [e1] using MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (j := (0 : Fin 1))
        change Polynomial.eval w ((e1 (sw (MvPolynomial.X (0 : Fin 2)))).map _) = _
        rw [h1, h2, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]
        simp
      · have h1 : sw (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by simp [sw]
        have h2 : e1 (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by
          simp [e1, MvPolynomial.finSuccEquiv_X_zero]
        change Polynomial.eval w ((e1 (sw (MvPolynomial.X (1 : Fin 2)))).map _) = _
        rw [h1, h2, Polynomial.map_X, Polynomial.eval_X, MvPolynomial.eval_X]
        simp
  exact RingHom.congr_fun hhom F

private lemma not_isAlgebraicLeaf_p0 : ¬ IsAlgebraicLeaf (Leaf X0 (0, wStar 0)) := by
  rintro ⟨F, hFne, hFvan⟩
  set P : Polynomial (MvPolynomial (Fin 1) ℂ) :=
    (MvPolynomial.finSuccEquiv ℂ 1) ((MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)) F)
  have hP_eval : ∀ (z w : ℂ),
      Polynomial.eval w (P.map (MvPolynomial.eval (fun _ : Fin 1 => z))) =
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else w) F :=
    fun z w => eval_swap_finSuccEquiv F z w
  have hP_zero_real : ∀ x : ℝ, P.map (MvPolynomial.eval (fun _ : Fin 1 => (x : ℂ))) = 0 := by
    intro x
    let seq : ℕ → ℂ := fun n =>
      wStar (x : ℂ) +
        Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
          ((4 * (3 : ℝ) ^ n : ℝ) : ℂ) * Complex.I * (y0 : ℂ)
    have hq_eval : ∀ n : ℕ,
        Polynomial.eval (seq n) (P.map (MvPolynomial.eval (fun _ : Fin 1 => (x : ℂ)))) = 0 := by
      intro n
      rw [hP_eval]
      exact hFvan ((x : ℂ), seq n) (branch_point_mem_leaf x n)
    have hinj : Function.Injective seq := by
      intro m n hmn
      have hsub : Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
            ((4 * (3 : ℝ) ^ m : ℝ) : ℂ) * Complex.I * (y0 : ℂ) =
          Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
            ((4 * (3 : ℝ) ^ n : ℝ) : ℂ) * Complex.I * (y0 : ℂ) :=
        add_left_cancel hmn
      have hexp_ne : Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hy0_ne : (y0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr y0_ne_zero
      have h1 : Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
            ((4 * (3 : ℝ) ^ m : ℝ) : ℂ) * Complex.I =
          Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
            ((4 * (3 : ℝ) ^ n : ℝ) : ℂ) * Complex.I :=
        mul_right_cancel₀ hy0_ne hsub
      have h2 : Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
            ((4 * (3 : ℝ) ^ m : ℝ) : ℂ) =
          Complex.exp ((a0 : ℂ) * ((Real.arctan x : ℝ) : ℂ)) *
            ((4 * (3 : ℝ) ^ n : ℝ) : ℂ) :=
        mul_right_cancel₀ Complex.I_ne_zero h1
      have h3 : ((4 * (3 : ℝ) ^ m : ℝ) : ℂ) = ((4 * (3 : ℝ) ^ n : ℝ) : ℂ) :=
        mul_left_cancel₀ hexp_ne h2
      have h4 : (4 : ℝ) * (3 : ℝ) ^ m = 4 * (3 : ℝ) ^ n := Complex.ofReal_injective h3
      have h5 : (3 : ℝ) ^ m = (3 : ℝ) ^ n := by linarith
      have h6 : (3 : ℕ) ^ m = (3 : ℕ) ^ n := by exact_mod_cast h5
      exact Nat.pow_right_injective (by norm_num) h6
    exact poly_eq_zero_of_inf_roots _ seq hinj hq_eval
  have hP_eq_zero : P = 0 := by
    ext k
    simp only [Polynomial.coeff_zero]
    set c : MvPolynomial (Fin 1) ℂ := P.coeff k
    set u : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) c
    have hu_eval : ∀ z : ℂ, Polynomial.eval z u = MvPolynomial.eval (fun _ : Fin 1 => z) c := by
      intro z
      have hhom : (Polynomial.evalRingHom z).comp
          (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))).toRingHom =
          MvPolynomial.eval (fun _ : Fin 1 => z) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp
        · intro i; fin_cases i; simp
      simpa [u] using RingHom.congr_fun hhom c
    have hu_roots_val : ∀ n : ℕ, Polynomial.eval ((n : ℝ) : ℂ) u = 0 := by
      intro n
      rw [hu_eval]
      have h := congr_arg (fun p => p.coeff k) (hP_zero_real (n : ℝ))
      simpa [c, Polynomial.coeff_map] using h
    have hu_zero : u = 0 :=
      poly_eq_zero_of_inf_roots u (fun n : ℕ => ((n : ℝ) : ℂ))
        (fun m n h => by
          have : (m : ℝ) = (n : ℝ) := Complex.ofReal_injective h
          exact_mod_cast this)
        hu_roots_val
    have hinv : c = Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) u := by
      dsimp only [u]
      have hhom : (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).comp
          (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) =
          AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i; simp
      exact (AlgHom.congr_fun hhom c).symm
    rw [hinv, hu_zero, map_zero]
  have hsw0 : (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)) F = 0 :=
    (MvPolynomial.finSuccEquiv ℂ 1).injective (by simpa [P] using hP_eq_zero)
  exact hFne ((MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).injective (by simpa using hsw0))

end OMA.P_mo_414554

theorem OMA.solution : type_of% @OMA.S_mo_414554.main := by
  refine ⟨OMA.P_mo_414554.P0, OMA.P_mo_414554.Q0, OMA.P_mo_414554.isRelPrime_P0_Q0,
    (0, OMA.P_mo_414554.wStar 0), ?_, ?_, ?_⟩
  · rw [OMA.P_mo_414554.evalVec_P0_Q0]; exact OMA.P_mo_414554.isComplexLimitCycle_p0
  · rw [OMA.P_mo_414554.evalVec_P0_Q0]; exact OMA.P_mo_414554.leaf_disjoint_real
  · rw [OMA.P_mo_414554.evalVec_P0_Q0]; exact OMA.P_mo_414554.not_isAlgebraicLeaf_p0


