import OMAReductions.R_Transcendental_transcendental_gamma_one_div_four_R1
import Mathlib

-- Step Transcendental.transcendental_gamma_one_div_four.R1.H1: consequence of the merged root proof proofs/Transcendental.transcendental_gamma_one_div_four.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_Transcendental_transcendental_gamma_one_div_four.
-- Problem: Transcendental.transcendental_gamma_one_div_four (known)
-- Credit: @apullin
-- G. V. Chudnovsky, Contributions to the Theory of Transcendental Numbers, 1984.
-- N. I. Fel’dman, Approximation of Certain Transcendental Numbers I, 1951.
-- M. Waldschmidt, Les travaux de G. V. Chudnovsky sur les nombres transcendants,
-- Séminaire Bourbaki, exp. 488, 1976; and Transcendance de périodes, arXiv:math/0502582.
-- The arithmetic core is adapted for this Mathlib pin from Mikhail Hogrefe’s Azurite,
-- https://github.com/mhogrefe/azurite/tree/10646727469d3059f7c27761c47fb7108735f238/Azurite/Theory
-- Copyright © 2026 Mikhail Hogrefe. Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0 (included in LICENSE-AZURITE)

-- Verified from sol62 (Round 0):

/-! The lemniscatic beta integral, its square lattice normalization,
and the values of the Eisenstein series at the square lattice. -/

namespace GammaQuarter

open Real MeasureTheory Set

theorem beta_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)) =
      Gamma s * Gamma t / Gamma (s + t) := by
  apply Complex.ofReal_injective
  push_cast
  have hb := Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ)
    (by simpa using hs) (by simpa using ht)
  simp only [← Complex.Gamma_ofReal, Complex.ofReal_add, ← hb, Complex.betaIntegral]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change 0 < x ∧ x < 1 at hx
  push_cast [Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  rfl

theorem integral_power_substitution (n : ℕ) (hn : 0 < n) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, n * x ^ (n - 1) * g (x ^ n)) = ∫ x in (0 : ℝ)..1, g x := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => x ^ n)
    (f' := fun x : ℝ => (n : ℝ) * x ^ (n - 1)) (g := g)
    (by fun_prop) (fun x _ => hasDerivAt_pow n x)
    (fun x hx => by
      have hx' : 0 < x := by simpa using hx.1
      positivity)
  simpa only [smul_eq_mul, Function.comp_apply, zero_pow hn.ne', one_pow] using h

noncomputable def lemniscaticIntegral : ℝ :=
  ∫ x in (0 : ℝ)..1, (√(1 - x ^ 4))⁻¹

-- The beta substitution underlying (2.6) in Waldschmidt, Transcendance de périodes,
-- arXiv:math/0502582, written in the coordinate for the curve y² = 1 - x⁴.
theorem four_mul_lemniscaticIntegral :
    4 * lemniscaticIntegral = Gamma (1 / 4) * √π / Gamma (3 / 4) := by
  let b : ℝ → ℝ := fun u => u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)
  have hb : (∫ x in (0 : ℝ)..1, b x) = Gamma (1 / 4) * √π / Gamma (3 / 4) := by
    simpa only [Gamma_one_half_eq, show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num]
      using beta_eq_gamma (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  rw [← hb, ← integral_power_substitution 4 (by decide) b, lemniscaticIntegral,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := hx
  have hbase : 0 ≤ 1 - x ^ (4 : ℕ) :=
    sub_nonneg.mpr (pow_le_one₀ hx₀.le hx₁.le)
  have hexp : (x ^ (4 : ℕ)) ^ (1 / 4 - 1 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
    rw [show x ^ (4 : ℕ) = x ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hx₀.le,
      show (4 * (1 / 4 - 1) : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hx₀.le]
    norm_num
  simp only [b, Nat.cast_ofNat, show 4 - 1 = (3 : ℕ) by decide, hexp,
    show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num,
    Real.rpow_neg hbase, ← Real.sqrt_eq_rpow]
  have hn : x ^ (3 : ℕ) ≠ 0 := pow_ne_zero _ hx₀.ne'
  rw [← mul_assoc, mul_assoc 4, mul_inv_cancel₀ hn, mul_one]

theorem pi_mul_lemniscaticIntegral_sq :
    π * lemniscaticIntegral ^ 2 = (Gamma (1 / 4)) ^ 4 / 32 := by
  have hd := Gamma_mul_Gamma_add_half (1 / 4)
  rw [show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num,
    show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← sqrt_eq_rpow, Gamma_one_half_eq] at hd
  have hb : 4 * lemniscaticIntegral * Gamma (3 / 4) = Gamma (1 / 4) * √π :=
    (eq_div_iff (Gamma_pos_of_pos (by norm_num)).ne').mp four_mul_lemniscaticIntegral
  have he : 4 * lemniscaticIntegral * √π * √2 = (Gamma (1 / 4)) ^ 2 := by
    apply mul_right_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne'
    calc
      (4 * lemniscaticIntegral * √π * √2) * √π =
          4 * lemniscaticIntegral * (√π * √2 * √π) := by ring
      _ = 4 * lemniscaticIntegral * (Gamma (1 / 4) * Gamma (3 / 4)) := by rw [hd]
      _ = (4 * lemniscaticIntegral * Gamma (3 / 4)) * Gamma (1 / 4) := by ring
      _ = (Gamma (1 / 4)) ^ 2 * √π := by rw [hb]; ring
  calc
    π * lemniscaticIntegral ^ 2 = (4 * lemniscaticIntegral * √π * √2) ^ 2 / 32 := by
      simp only [mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = _ := by rw [he]; ring

end GammaQuarter

namespace GammaQuarter

open Complex EisensteinSeries ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

noncomputable section

theorem S_smul_upper_I : ModularGroup.S • (UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.ext_iff]
  change (-Complex.I)⁻¹ = Complex.I
  simp [Complex.inv_I]

-- Waldschmidt, Transcendance de périodes, arXiv:math/0502582, §3, specialization at i.
theorem G2_at_I : G2 UpperHalfPlane.I = (Real.pi : ℂ) := by
  have h := G2_S_transform UpperHalfPlane.I
  rw [S_smul_upper_I, UpperHalfPlane.coe_I, Complex.I_sq] at h
  simp only [inv_neg, inv_one, neg_one_mul, mul_div_cancel_right₀ _ Complex.I_ne_zero] at h
  linear_combination h / 2

theorem E6_at_I : E₆ UpperHalfPlane.I = 0 := by
  have hmem : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' E₆ hmem UpperHalfPlane.I
  have hi : Complex.I ^ (6 : ℤ) = -1 := by
    change Complex.I ^ ((6 : ℕ) : ℤ) = -1
    rw [zpow_natCast, show (6 : ℕ) = 4 + 2 by decide, pow_add, Complex.I_pow_four, Complex.I_sq,
      one_mul]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) UpperHalfPlane.I =
      Complex.I := ModularGroup.denom_S _
  rw [← ModularGroup.sl_moeb, S_smul_upper_I, hd, hi, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h

-- Standard square lattice normalization: cf. Chudnovsky, arXiv:2610.26539, §2.1.
def squarePeriods (r : ℝ) (hr : r ≠ 0) : PeriodPair where
  ω₁ := r
  ω₂ := (r : ℂ) * Complex.I
  indep := LinearIndependent.pair_iff.mpr fun a b h => by
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    simp [Complex.mul_re, Complex.mul_im] at h₁ h₂
    exact ⟨h₁.resolve_right hr, h₂.resolve_right hr⟩

private def squareReindex (r : ℝ) (hr : r ≠ 0) :
    (Fin 2 → ℤ) ≃ (squarePeriods r hr).lattice :=
  (finTwoArrowEquiv ℤ).trans
    ((Equiv.prodComm ℤ ℤ).trans (squarePeriods r hr).latticeEquivProd.symm.toEquiv)

private theorem squareReindex_coe (r : ℝ) (hr : r ≠ 0) (v : Fin 2 → ℤ) :
    ((squareReindex r hr v : (squarePeriods r hr).lattice) : ℂ) =
      (r : ℂ) * (v 0 * Complex.I + v 1) := by
  change (((squarePeriods r hr).latticeEquivProd.symm (v 1, v 0)) : ℂ) = _
  rw [PeriodPair.latticeEquiv_symm_apply]
  change (v 1 : ℂ) * r + v 0 * (r * Complex.I) = _
  ring

theorem squarePeriods_G (r : ℝ) (hr : r ≠ 0) (k : ℕ) (hk : 3 ≤ k) :
    (r : ℂ) ^ k * (squarePeriods r hr).G k =
      2 * riemannZeta k * E hk UpperHalfPlane.I := by
  rw [PeriodPair.G, ← (squareReindex r hr).tsum_eq, ← tsum_mul_left]
  have h : ∀ v : Fin 2 → ℤ,
      (r : ℂ) ^ k * ((squareReindex r hr v : ℂ) ^ k)⁻¹ =
        eisSummand k v UpperHalfPlane.I := by
    intro v
    rw [squareReindex_coe, mul_pow, mul_inv_rev, mul_left_comm]
    simp [eisSummand, UpperHalfPlane.coe_I, ofReal_ne_zero.mpr hr, zpow_neg]
  rw [tsum_congr h, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]
  have hE : E hk UpperHalfPlane.I =
      (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k UpperHalfPlane.I := rfl
  rw [hE]
  ring

theorem squarePeriods_g3 (r : ℝ) (hr : r ≠ 0) : (squarePeriods r hr).g₃ = 0 := by
  have h := squarePeriods_G r hr 6 (by decide)
  change _ = 2 * riemannZeta 6 * E₆ UpperHalfPlane.I at h
  rw [E6_at_I, mul_zero] at h
  rw [PeriodPair.g₃, (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (ofReal_ne_zero.mpr hr)),
    mul_zero]

theorem squarePeriods_g2 (r : ℝ) (hr : r ≠ 0) :
    3 * (r : ℂ) ^ 4 * (squarePeriods r hr).g₂ =
      4 * (Real.pi : ℂ) ^ 4 * E₄ UpperHalfPlane.I := by
  have h := squarePeriods_G r hr 4 (by decide)
  change _ = 2 * riemannZeta 4 * E₄ UpperHalfPlane.I at h
  rw [riemannZeta_four] at h
  unfold PeriodPair.g₂
  linear_combination 180 * h

open scoped ArithmeticFunction.sigma

private theorem q_at_I :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (UpperHalfPlane.I : ℂ)) =
      (Real.exp (-2 * Real.pi) : ℂ) := by
  rw [Complex.ofReal_exp, UpperHalfPlane.coe_I, mul_assoc, Complex.I_mul_I]
  congr 1
  push_cast
  ring

theorem E4_at_I_positive_real :
    ∃ a : ℝ, 0 < a ∧ E₄ UpperHalfPlane.I = (a : ℂ) := by
  let s : ℝ := ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ)
  have hs : 0 ≤ s := tsum_nonneg fun n => by positivity
  refine ⟨1 + 240 * s, by linarith, ?_⟩
  have h := EisensteinSeries.q_expansion_riemannZeta (k := 4) (by decide) (by decide)
    UpperHalfPlane.I
  change E₄ UpperHalfPlane.I = _ at h
  rw [h, q_at_I]
  norm_num only [Nat.cast_ofNat]
  rw [riemannZeta_four]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoef :
      (((Real.pi : ℂ) ^ 4 / 90)⁻¹ * (-2 * (Real.pi : ℂ) * Complex.I) ^ 4 / 6) = 240 := by
    rw [mul_pow, Complex.I_pow_four, mul_one, mul_pow]
    field_simp
    ring
  rw [hcoef]
  simp only [ofReal_add, ofReal_one, ofReal_mul, ofReal_ofNat, s, ofReal_tsum, ofReal_pow,
    ofReal_natCast, zpow_natCast]

theorem exists_squarePeriods_g2_four :
    ∃ (r : ℝ) (hr : 0 < r), (squarePeriods r hr.ne').g₂ = 4 := by
  obtain ⟨a, ha, hE⟩ := E4_at_I_positive_real
  let u : ℝ := Real.pi ^ 4 * a / 3
  have hu : 0 < u := by dsimp [u]; positivity
  let r := Real.sqrt (Real.sqrt u)
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : r ^ 4 = u := by
    change Real.sqrt (Real.sqrt u) ^ 4 = u
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hu.le]
  refine ⟨r, hr, ?_⟩
  have hc' : (r : ℂ) ^ 4 = (Real.pi : ℂ) ^ 4 * a / 3 := by exact_mod_cast hc
  have hy := squarePeriods_g2 r hr.ne'
  rw [hE, hc'] at hy
  have hz : (Real.pi : ℂ) ^ 4 * (a : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)) (ofReal_ne_zero.mpr ha.ne')
  apply mul_left_cancel₀ hz
  linear_combination hy

open Set Filter
open scoped Topology

private theorem latticeCompl_connected (L : PeriodPair) :
    IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  let : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.symm.toEquiv
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank]
    norm_num [Complex.finrank_real_complex]
  exact ((Set.to_countable (L.lattice : Set ℂ)).isConnected_compl_of_one_lt_rank hr).isPreconnected

private theorem not_derivWeierstrassP_zero_on (L : PeriodPair) :
    ¬ (∀ z ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP z = 0) := by
  classical
  intro hd
  have had : (L.lattice : Set ℂ)ᶜ.EqOn (deriv L.weierstrassP) 0 := by
    rw [L.deriv_weierstrassP]
    exact fun _ hx => hd _ hx
  obtain ⟨c, hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (latticeCompl_connected L) L.differentiableOn_weierstrassP had
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ (L.lattice : Set ℂ)ᶜ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with z hz hn
    exact fun h => hz ⟨h, hn⟩
  have h := meromorphicOrderAt_congr (hnear.mono hc)
  rw [L.order_weierstrassP 0 (zero_mem _), meromorphicOrderAt_const] at h
  split at h <;> norm_num at h

-- Differentiate the cubic and extend across isolated zeros of ℘′ by analyticity.
-- See Chudnovsky, arXiv:2610.26539, §2.2.
theorem deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  let f : ℂ → ℂ := fun w => 2 * deriv L.derivWeierstrassP w - 12 * L.weierstrassP w ^ 2 + L.g₂
  have ha := L.analyticOnNhd_derivWeierstrassP
  have hf : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ := by
    intro w hw
    exact ((analyticAt_const.mul (ha.deriv w hw)).sub
      (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP w hw).pow 2))).add analyticAt_const
  have hm : ∀ w ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP w * f w = 0 := by
    intro w hw
    have hx : HasDerivAt L.weierstrassP (L.derivWeierstrassP w) w := by
      rw [← L.deriv_weierstrassP]
      exact (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt
    have hy := (ha w hw).differentiableAt.hasDerivAt
    have hnear : (fun t => L.derivWeierstrassP t ^ 2) =ᶠ[𝓝 w]
        fun t => 4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ :=
      Filter.Eventually.mono (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
        fun t ht => L.derivWeierstrassP_sq t ht
    have hd := ((hy.pow 2).congr_of_eventuallyEq hnear.symm).unique
      ((((hx.pow 3).const_mul 4).sub (hx.const_mul L.g₂)).sub_const L.g₃)
    dsimp [f]
    norm_num at hd
    linear_combination hd
  have he := Or.resolve_left (ha.eq_zero_or_eq_zero_of_mul_eq_zero hf hm (latticeCompl_connected L))
    (not_derivWeierstrassP_zero_on L)
  have h := he z hz
  dsimp [f] at h
  linear_combination h / 2

private def flipFirst : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
  (finTwoArrowEquiv ℤ).trans
    (((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).trans (finTwoArrowEquiv ℤ).symm)

private theorem squareReindex_conj (r : ℝ) (hr : r ≠ 0) (v : Fin 2 → ℤ) :
    conj (squareReindex r hr v : ℂ) = (squareReindex r hr (flipFirst v) : ℂ) := by
  rw [squareReindex_coe, squareReindex_coe]
  change conj ((r : ℂ) * (v 0 * Complex.I + v 1)) =
    (r : ℂ) * (((-v 0 : ℤ) : ℂ) * Complex.I + v 1)
  simp

private theorem squarePeriods_conj_tsum {r : ℝ} {hr : r ≠ 0} (g : ℂ → ℂ)
    (hg : ∀ w, conj (g w) = g (conj w)) :
    conj (∑' l : (squarePeriods r hr).lattice, g l) =
      ∑' l : (squarePeriods r hr).lattice, g l := by
  rw [← (squareReindex r hr).tsum_eq (fun l : (squarePeriods r hr).lattice => g l)]
  calc
    _ = ∑' v, g (squareReindex r hr (flipFirst v) : ℂ) := by
      rw [Complex.conj_tsum]
      exact tsum_congr fun v => by rw [hg, squareReindex_conj]
    _ = _ := flipFirst.tsum_eq (fun v => g (squareReindex r hr v : ℂ))

theorem squarePeriods_weierstrassP_real (r x : ℝ) (hr : r ≠ 0) :
    (↑((squarePeriods r hr).weierstrassP x).re : ℂ) =
      (squarePeriods r hr).weierstrassP x := by
  apply Complex.conj_eq_iff_re.mp
  unfold PeriodPair.weierstrassP
  exact squarePeriods_conj_tsum (fun l => 1 / ((x : ℂ) - l) ^ 2 - 1 / l ^ 2)
    (fun w => by simp)

theorem squarePeriods_derivWeierstrassP_real (r x : ℝ) (hr : r ≠ 0) :
    (↑((squarePeriods r hr).derivWeierstrassP x).re : ℂ) =
      (squarePeriods r hr).derivWeierstrassP x := by
  apply Complex.conj_eq_iff_re.mp
  unfold PeriodPair.derivWeierstrassP
  rw [map_neg, squarePeriods_conj_tsum (fun l => 2 / ((x : ℂ) - l) ^ 3) (fun w => by simp [map_ofNat])]

theorem ofReal_not_mem_squarePeriods {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo 0 r) :
    (x : ℂ) ∉ (squarePeriods r hr.ne').lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  change (m : ℂ) * r + n * ((r : ℂ) * Complex.I) = x at hmn
  have he := congrArg Complex.re hmn
  simp [Complex.mul_re, Complex.mul_im] at he
  have hm : (0 : ℝ) < m := pos_of_mul_pos_left (he.symm ▸ hx.1) hr.le
  have hmI : 0 < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact hx.2.not_ge (by simpa [he] using mul_le_mul_of_nonneg_right hm1 hr.le)

def realW (L : PeriodPair) (x : ℝ) : ℝ :=
  (L.weierstrassP x).re

def realWp (L : PeriodPair) (x : ℝ) : ℝ :=
  (L.derivWeierstrassP x).re

theorem realW_hasDerivAt (L : PeriodPair) {x : ℝ} (hx : (x : ℂ) ∉ L.lattice) :
    HasDerivAt (realW L) (realWp L x) x := by
  have hw := (L.analyticOnNhd_weierstrassP (x : ℂ) hx).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at hw
  exact hw.real_of_complex

theorem realW_tendsto_atTop (L : PeriodPair) :
    Tendsto (realW L) (𝓝[>] (0 : ℝ)) atTop := by
  have hreg : ContinuousAt (fun x : ℝ => (L.weierstrassPExcept 0 x).re) 0 := by
    have h := (L.analyticAt_weierstrassPExcept 0).continuousAt
    have hz : ContinuousAt (fun x : ℝ => (x : ℂ)) 0 := continuous_ofReal.continuousAt
    have hc : ContinuousAt (fun z : ℂ => L.weierstrassPExcept 0 z) ((0 : ℝ) : ℂ) := by
      simpa using h
    have ht : ContinuousAt (fun x : ℝ => L.weierstrassPExcept 0 (x : ℂ)) 0 :=
      ContinuousAt.comp hc hz
    exact ContinuousAt.comp continuous_re.continuousAt ht
  have hpow : Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [Function.comp_def, one_div] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have ht := hreg.continuousWithinAt.tendsto.add_atTop hpow
  refine ht.congr fun x => ?_
  have hx := congrArg Complex.re (L.weierstrassPExcept_add (0 : L.lattice) (x : ℂ))
  simpa [realW, ← Complex.ofReal_pow, ← Complex.ofReal_div] using hx

theorem realWp_sq_normalized {r : ℝ} (hr : 0 < r) (hg₂ : (squarePeriods r hr.ne').g₂ = 4)
    {x : ℝ} (hx : x ∈ Ioo 0 r) :
    realWp (squarePeriods r hr.ne') x ^ 2 =
      4 * realW (squarePeriods r hr.ne') x ^ 3 - 4 * realW (squarePeriods r hr.ne') x := by
  apply Complex.ofReal_injective
  push_cast
  unfold realWp realW
  rw [squarePeriods_weierstrassP_real, squarePeriods_derivWeierstrassP_real]
  have h := (squarePeriods r hr.ne').derivWeierstrassP_sq x (ofReal_not_mem_squarePeriods hr hx)
  simpa [hg₂, squarePeriods_g3] using h

theorem realWp_hasDerivAt_normalized {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) {x : ℝ} (hx : x ∈ Ioo 0 r) :
    HasDerivAt (realWp (squarePeriods r hr.ne'))
      (6 * realW (squarePeriods r hr.ne') x ^ 2 - 2) x := by
  let L := squarePeriods r hr.ne'
  have hz : (x : ℂ) ∉ L.lattice := ofReal_not_mem_squarePeriods hr hx
  have hd := (L.analyticOnNhd_derivWeierstrassP x hz).differentiableAt.hasDerivAt
  rw [deriv_derivWeierstrassP L hz, show L.g₂ = 4 from hg₂] at hd
  have hreal : ((6 * (L.weierstrassP x) ^ 2 - 4 / 2).re) = 6 * realW L x ^ 2 - 2 := by
    rw [← squarePeriods_weierstrassP_real r x hr.ne']
    change ((6 * (((realW L x) : ℝ) : ℂ) ^ 2 - 4 / 2).re) = _
    rw [show (4 / 2 : ℂ) = 2 by norm_num]
    norm_cast
  have hdR : HasDerivAt (realWp L) (6 * (L.weierstrassP x) ^ 2 - 4 / 2).re x :=
    hd.real_of_complex
  rw [hreal] at hdR
  exact hdR

theorem realWp_half_eq_zero {r : ℝ} (hr : 0 < r) :
    realWp (squarePeriods r hr.ne') (r / 2) = 0 := by
  let L := squarePeriods r hr.ne'
  let l : L.lattice := ⟨L.ω₁, L.ω₁_mem_lattice⟩
  have h := L.derivWeierstrassP_add_coe (-((r / 2 : ℝ) : ℂ)) l
  have hh : -((r / 2 : ℝ) : ℂ) + (l : ℂ) = ((r / 2 : ℝ) : ℂ) := by
    change -((r / 2 : ℝ) : ℂ) + (r : ℂ) = _
    push_cast
    ring
  rw [hh, L.derivWeierstrassP_neg] at h
  change (L.derivWeierstrassP _).re = 0
  rw [CharZero.eq_neg_self_iff.mp h]
  rfl

theorem one_le_realW_normalized {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) {x : ℝ} (hx : x ∈ Ioo 0 r) :
    1 ≤ realW (squarePeriods r hr.ne') x := by
  let L := squarePeriods r hr.ne'
  let W := realW L
  change 1 ≤ W x
  by_contra! hwx
  have hlim := realW_tendsto_atTop L
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 x ∧ 1 ≤ W t :=
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
      (tendsto_atTop.mp hlim 1)
  obtain ⟨t, ht, htw⟩ := he.exists
  have hc : ContinuousOn W (Icc t x) := fun z hz =>
    (realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr
      ⟨ht.1.trans_le hz.1, hz.2.trans_lt hx.2⟩)).continuousAt.continuousWithinAt
  let a : ℝ := (max 0 (W x) + 1) / 2
  have hap : 0 < a := by dsimp [a]; linarith [le_max_left 0 (W x)]
  have ha1 : a < 1 := by
    dsimp [a]
    linarith [max_lt (show (0 : ℝ) < 1 by norm_num) hwx]
  have hav : a ∈ Icc (W x) (W t) := by
    refine ⟨?_, ha1.le.trans htw⟩
    dsimp [a]
    linarith [le_max_right 0 (W x)]
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' ht.2.le hc hav
  have hn : z ∈ Ioo 0 r := ⟨ht.1.trans_le hz.1, hz.2.trans_lt hx.2⟩
  have heq' : W z = a := heq
  have hpoly := realWp_sq_normalized hr hg₂ hn
  change realWp L z ^ 2 = 4 * W z ^ 3 - 4 * W z at hpoly
  rw [heq'] at hpoly
  have hfac : 0 < (4 * a) * (1 - a ^ 2) := by
    have hs : a ^ 2 < 1 := by nlinarith [mul_pos hap (sub_pos.mpr ha1)]
    positivity
  nlinarith [sq_nonneg (realWp L z)]

theorem squarePeriods_real_branch {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) :
    realW (squarePeriods r hr.ne') (r / 2) = 1 ∧
      ∀ x ∈ Ioo 0 (r / 2),
        1 < realW (squarePeriods r hr.ne') x ∧ realWp (squarePeriods r hr.ne') x < 0 := by
  let L := squarePeriods r hr.ne'
  have hhalf : r / 2 ∈ Ioo 0 r := ⟨by positivity, by linarith⟩
  have hq : realWp L (r / 2) = 0 := realWp_half_eq_zero hr
  have hw : realW L (r / 2) = 1 := by
    have hge := one_le_realW_normalized hr hg₂ hhalf
    have hcur := realWp_sq_normalized hr hg₂ hhalf
    change realWp L (r / 2) ^ 2 = 4 * realW L (r / 2) ^ 3 - 4 * realW L (r / 2) at hcur
    rw [hq] at hcur
    by_contra! hne
    have hbig : 1 < realW L (r / 2) := lt_of_le_of_ne hge (Ne.symm hne)
    have hpos : 0 < 4 * realW L (r / 2) * (realW L (r / 2) ^ 2 - 1) := by
      apply mul_pos (mul_pos (by norm_num) (by linarith))
      nlinarith [mul_pos (show 0 < realW L (r / 2) by linarith) (sub_pos.mpr hbig)]
    nlinarith
  have hmon : StrictMonoOn (realWp L) (Ioo 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun z hz =>
      (realWp_hasDerivAt_normalized hr hg₂ hz).continuousAt.continuousWithinAt) ?_
    rw [isOpen_Ioo.interior_eq]
    intro z hz
    rw [(realWp_hasDerivAt_normalized hr hg₂ hz).deriv]
    nlinarith [one_le_realW_normalized hr hg₂ hz, sq_nonneg (realW L z - 1)]
  have hneg : ∀ x ∈ Ioo 0 (r / 2), realWp L x < 0 := by
    intro x hx
    have hx' : x ∈ Ioo 0 r := ⟨hx.1, hx.2.trans hhalf.2⟩
    simpa only [hq] using hmon hx' hhalf hx.2
  have hant : StrictAntiOn (realW L) (Ioc 0 (r / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun z hz =>
      (realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr
        ⟨hz.1, hz.2.trans_lt hhalf.2⟩)).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioc]
    intro z hz
    rw [(realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr
      ⟨hz.1, hz.2.trans hhalf.2⟩)).deriv]
    exact hneg z hz
  exact ⟨hw, fun x hx => ⟨hw ▸ hant (Ioo_subset_Ioc_self hx) ⟨hhalf.1, le_rfl⟩ hx.2,
    hneg x hx⟩⟩

-- In the coordinate 1/√℘, the normalized real branch has the derivative √(1 - u⁴).
-- The source of the coordinate choice is Chudnovsky, arXiv:2610.26539, §2.3.
theorem squarePeriods_half_eq_lemniscaticIntegral {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) :
    r / 2 = lemniscaticIntegral := by
  let L := squarePeriods r hr.ne'
  let W := realW L
  let u : ℝ → ℝ := fun t => (Real.sqrt (W t))⁻¹
  obtain ⟨hhalf, hbranch⟩ := squarePeriods_real_branch hr hg₂
  change W (r / 2) = 1 at hhalf
  have h₀ : u 0 = 0 := by simp [u, W, realW]
  have h₁ : u (r / 2) = 1 := by simp [u, hhalf]
  have hle : 0 ≤ r / 2 := by positivity
  have hC : ContinuousOn u (uIcc 0 (r / 2)) := by
    rw [uIcc_of_le hle]
    intro t ht
    rcases ht.1.eq_or_lt with he | he
    · subst t
      apply (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      have hs : Tendsto Real.sqrt atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2, fun a ha => ?_⟩
        exact (le_abs_self b).trans (Real.sqrt_sq_eq_abs b ▸ Real.sqrt_le_sqrt ha)
      have htend := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (hs.comp (realW_tendsto_atTop L))
      simpa only [ContinuousWithinAt, h₀, Function.comp_def, u, W] using htend
    · have ht' : t ∈ Ioo 0 r := ⟨he, by linarith [ht.2]⟩
      have hW := (realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr ht')).continuousAt
      have hWpos : 0 < W t := zero_lt_one.trans_le (one_le_realW_normalized hr hg₂ ht')
      exact ((hW.sqrt).inv₀ (Real.sqrt_pos.mpr hWpos).ne').continuousWithinAt
  have hu : ∀ t ∈ Ioo 0 (r / 2), u t ∈ Ioo 0 1 := by
    intro t ht
    have how : 1 < W t := (hbranch t ht).1
    have hs : 1 < Real.sqrt (W t) := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) how
    exact ⟨inv_pos.mpr (zero_lt_one.trans hs), inv_lt_one_of_one_lt₀ hs⟩
  have hD : ∀ t ∈ Ioo 0 (r / 2),
      HasDerivAt u (Real.sqrt (1 - u t ^ 4)) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 r := ⟨ht.1, by linarith [ht.2]⟩
    have hp : 0 < W t := zero_lt_one.trans (hbranch t ht).1
    let s := Real.sqrt (W t)
    have hs : 0 < s := Real.sqrt_pos.mpr hp
    have hsq : s ^ 2 = W t := Real.sq_sqrt hp.le
    let q := realWp L t
    have hq : q < 0 := (hbranch t ht).2
    have hd := ((realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr ht')).sqrt hp.ne').inv hs.ne'
    have hd' : HasDerivAt u (-(q / (2 * s)) / s ^ 2) t := hd
    suffices he : -(q / (2 * s)) / s ^ 2 = Real.sqrt (1 - u t ^ 4) by rwa [← he]
    have hpos : 0 ≤ -(q / (2 * s)) / s ^ 2 :=
      div_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hq.le (by positivity))) (sq_nonneg s)
    apply (sq_eq_sq₀ hpos (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (hu t ht).1.le (hu t ht).2.le))]
    have hcurve := realWp_sq_normalized hr hg₂ ht'
    change q ^ 2 = 4 * W t ^ 3 - 4 * W t at hcurve
    rw [← hsq] at hcurve
    change (-(q / (2 * s)) / s ^ 2) ^ 2 = 1 - s⁻¹ ^ 4
    calc
      _ = q ^ 2 / (4 * s ^ 6) := by field_simp [hs.ne']; ring
      _ = _ := by rw [hcurve]; field_simp [hs.ne']
  have hlocal : min (0 : ℝ) (r / 2) = 0 ∧ max (0 : ℝ) (r / 2) = r / 2 :=
    ⟨min_eq_left hle, max_eq_right hle⟩
  have hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := u) (f' := fun t => Real.sqrt (1 - u t ^ 4))
    (g := fun v => (Real.sqrt (1 - v ^ 4))⁻¹) hC
    (by simpa only [hlocal.1, hlocal.2] using hD)
    (fun t _ => Real.sqrt_nonneg _)
  rw [h₀, h₁, ← lemniscaticIntegral] at hc
  rw [← hc]
  calc
    r / 2 = ∫ _ in (0 : ℝ)..(r / 2), (1 : ℝ) := by simp
    _ = _ := ?_
  apply intervalIntegral.integral_congr_Ioo_of_le hle
  intro t ht
  have hpos : 0 < 1 - u t ^ 4 :=
    sub_pos.mpr (pow_lt_one₀ (hu t ht).1.le (hu t ht).2 (by decide))
  exact (inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne').symm

theorem lemniscaticIntegral_pos : 0 < lemniscaticIntegral := by
  have hp : 0 < Real.Gamma (1 / 4) * Real.sqrt Real.pi / Real.Gamma (3 / 4) := by positivity
  rw [← four_mul_lemniscaticIntegral] at hp
  linarith

theorem squarePeriods_lemniscatic_g2 :
    (squarePeriods (2 * lemniscaticIntegral)
      (mul_pos two_pos lemniscaticIntegral_pos).ne').g₂ = 4 := by
  obtain ⟨r, hr, hg⟩ := exists_squarePeriods_g2_four
  have h := squarePeriods_half_eq_lemniscaticIntegral hr hg
  have he : r = 2 * lemniscaticIntegral := by linarith
  subst r
  exact hg

end

end GammaQuarter

-- Adapted from Azurite.Theory.Chudnovsky.Zeta
section

open Module Filter
open scoped Topology

namespace Azurite.Chudnovsky

open PeriodPair

variable (L : PeriodPair)

noncomputable def zetaTerm (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2

theorem zetaTerm_eq {l z : ℂ} (hl : l ≠ 0) (hz : z ≠ l) :
    zetaTerm l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  unfold zetaTerm
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  field_simp
  ring

theorem zetaTerm_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖zetaTerm l s‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hsl : s ≠ l := by rintro rfl; linarith
  rw [zetaTerm_eq hl hsl, norm_div, norm_mul, norm_pow, norm_pow]
  have h1 : ‖l‖ / 2 ≤ ‖s - l‖ := by
    have := norm_sub_norm_le l s
    rw [norm_sub_rev] at this
    linarith
  have h2 : ‖l‖ ^ (-3 : ℝ) = (‖l‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hl0.le]
    norm_cast
  have hsl0 : 0 < ‖s - l‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsl)
  rw [h2, div_le_iff₀ (by positivity)]
  have h3 : ‖s‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs.le 2
  calc ‖s‖ ^ 2 ≤ r ^ 2 := h3
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by
        field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖s - l‖) := by gcongr

noncomputable def zetaExcept (l₀ : ℂ) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l.1 = l₀ then 0 else zetaTerm l z

noncomputable def weierstrassZeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaTerm l z

theorem hasSumLocallyUniformly_zetaExcept (l₀ : ℂ) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) (z : ℂ) => if l.1 = l₀ then 0 else zetaTerm l z)
      (zetaExcept L l₀) := by
  refine L.hasSumLocallyUniformly_aux (u := fun r l => 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ)) _
    (fun _ _ => (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr =>
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · simp only [norm_zero]
    positivity
  · exact zetaTerm_bound r hr s hs l h

theorem differentiableAt_zetaTerm {l z : ℂ} (hz : z ≠ l) :
    DifferentiableAt ℂ (zetaTerm l) z := by
  unfold zetaTerm
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  fun_prop (disch := assumption)

theorem differentiableOn_zetaExcept (l₀ : ℂ) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {l₀})ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s => .fun_sum fun i _ => ?_) L.isOpen_compl_lattice_sdiff
  split_ifs with h
  · simp
  · intro x hx
    refine (differentiableAt_zetaTerm ?_).differentiableWithinAt
    rintro rfl
    exact hx ⟨i.2, h⟩

theorem hasDerivAt_zetaTerm {l z : ℂ} (hz : z ≠ l) :
    HasDerivAt (zetaTerm l) (-(1 / (z - l) ^ 2 - 1 / l ^ 2)) z := by
  unfold zetaTerm
  have hzl : z - l ≠ 0 := sub_ne_zero.mpr hz
  have h1 : HasDerivAt (fun z : ℂ => 1 / (z - l)) (-(1 / (z - l) ^ 2)) z := by
    refine ((hasDerivAt_const z (1 : ℂ)).fun_div
      ((hasDerivAt_id z).sub_const l) hzl).congr_deriv ?_
    simp [neg_div]
  have h2 : HasDerivAt (fun z : ℂ => z / l ^ 2) (1 / l ^ 2) z := by
    simpa using (hasDerivAt_id z).div_const (l ^ 2)
  exact ((h1.add_const (1 / l)).add h2).congr_deriv (by ring)

theorem eqOn_deriv_zetaExcept (l₀ : ℂ) :
    Set.EqOn (deriv (zetaExcept L l₀)) (fun z => -(L.weierstrassPExcept l₀ z))
      (L.lattice \ {l₀})ᶜ := by
  refine ((hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s => ?_) L.isOpen_compl_lattice_sdiff).unique ?_
  · refine .fun_sum fun i _ => ?_
    split_ifs with h
    · simp
    · intro x hx
      refine (differentiableAt_zetaTerm ?_).differentiableWithinAt
      rintro rfl
      exact hx ⟨i.2, h⟩
  · refine ((L.hasSumLocallyUniformly_weierstrassPExcept l₀).tendstoLocallyUniformlyOn.neg).congr
      ?_
    intro s x hx
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [deriv_fun_sum]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · simp
      · have hxi : x ≠ i.1 := by
          rintro rfl
          exact hx ⟨i.2, h⟩
        exact (hasDerivAt_zetaTerm hxi).deriv.symm
    · intro i _
      split_ifs with h
      · simp
      · have hxi : x ≠ i.1 := by
          rintro rfl
          exact hx ⟨i.2, h⟩
        exact differentiableAt_zetaTerm hxi

theorem hasSum_zetaExcept (l₀ : ℂ) (z : ℂ) :
    HasSum (fun l : L.lattice => if l.1 = l₀ then 0 else zetaTerm l z) (zetaExcept L l₀ z) :=
  (hasSumLocallyUniformly_zetaExcept L l₀).hasSum

theorem zetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    zetaExcept L l₀ z + zetaTerm l₀ z = weierstrassZeta L z := by
  trans zetaExcept L l₀ z + ∑' i : L.lattice, if i.1 = l₀.1 then zetaTerm l₀ z else 0
  · congr 1
    rw [tsum_eq_single l₀]
    · simp
    · intro b hb
      rw [if_neg (fun h => hb (Subtype.ext h))]
  rw [zetaExcept, weierstrassZeta, ← Summable.tsum_add]
  · congr with w
    split_ifs with h
    · rw [zero_add, ← h]
    · rw [add_zero]
  · exact ⟨_, hasSum_zetaExcept L _ _⟩
  · exact summable_of_hasFiniteSupport ((Set.finite_singleton l₀).subset (by
      intro i hi
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
      exact Subtype.ext hi.1))

theorem zetaExcept_of_notMem (l₀ : ℂ) (hl : l₀ ∉ L.lattice) :
    zetaExcept L l₀ = weierstrassZeta L := by
  funext z
  unfold zetaExcept weierstrassZeta
  congr with l
  have hn : (l : ℂ) ≠ l₀ := fun h => hl (h ▸ l.2)
  rw [if_neg hn]

theorem differentiableOn_weierstrassZeta :
    DifferentiableOn ℂ (weierstrassZeta L) L.latticeᶜ := by
  rw [← zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice]
  convert differentiableOn_zetaExcept L (L.ω₁ / 2) using 2
  simp [L.ω₁_div_two_notMem_lattice]

theorem deriv_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (weierstrassZeta L) z = -(L.weierstrassP z) := by
  have h := eqOn_deriv_zetaExcept L (L.ω₁ / 2) (x := z) (fun h => hz h.1)
  rw [zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice,
    L.weierstrassPExcept_of_notMem _ L.ω₁_div_two_notMem_lattice] at h
  exact h

theorem hasDerivAt_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (weierstrassZeta L) (-(L.weierstrassP z)) z := by
  rw [← deriv_weierstrassZeta L hz]
  exact ((differentiableOn_weierstrassZeta L).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

theorem weierstrassZeta_neg (z : ℂ) : weierstrassZeta L (-z) = -weierstrassZeta L z := by
  simp only [weierstrassZeta]
  rw [← (Equiv.neg L.lattice).tsum_eq, ← tsum_neg]
  congr with l
  simp only [Equiv.neg_apply, NegMemClass.coe_neg, zetaTerm]
  rw [show -z - -(l : ℂ) = -(z - l) by ring]
  simp only [one_div, inv_neg, even_two, Even.neg_pow, neg_div]
  ring

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.QuasiPeriod
section

open Module Filter
open scoped Topology

namespace Azurite.Chudnovsky

open PeriodPair

variable (L : PeriodPair)

theorem isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (countable_of_Lindelof_of_discrete (X := L.lattice))).2

theorem isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl

theorem add_coe_notMem {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) : z + l ∉ L.lattice :=
  fun h => hz (by simpa using sub_mem h l.2)

noncomputable def quasiPeriod (l : ℂ) : ℂ :=
  weierstrassZeta L (L.ω₁ / 2 + l) - weierstrassZeta L (L.ω₁ / 2)

theorem weierstrassZeta_add_coe (l : L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrassZeta L (z + l) = weierstrassZeta L z + quasiPeriod L l := by
  have hd : ∀ x ∈ (L.lattice : Set ℂ)ᶜ,
      DifferentiableAt ℂ (weierstrassZeta L) x := fun x hx =>
    (differentiableOn_weierstrassZeta L).differentiableAt ((isOpen_compl_lattice L).mem_nhds hx)
  have key := (isOpen_compl_lattice L).eqOn_of_deriv_eq (isPreconnected_compl_lattice L)
    (f := fun z => weierstrassZeta L (z + l))
    (g := fun z => weierstrassZeta L z + quasiPeriod L l)
    (fun x hx => by
      have := (hd (x + l) (add_coe_notMem L hx l)).comp x
        (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z + (l : ℂ)) x)
      exact this.differentiableWithinAt)
    (fun x hx => ((hd x hx).add_const _).differentiableWithinAt)
    (fun x hx => by
      rw [deriv_comp_add_const, deriv_add_const, deriv_weierstrassZeta L hx,
        deriv_weierstrassZeta L (add_coe_notMem L hx l), L.weierstrassP_add_coe])
    (x := L.ω₁ / 2) L.ω₁_div_two_notMem_lattice (by simp [quasiPeriod])
  exact key hz

theorem quasiPeriod_add (l l' : L.lattice) :
    quasiPeriod L (l + l' : ℂ) = quasiPeriod L l + quasiPeriod L l' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := weierstrassZeta_add_coe L l h0
  have h2 := weierstrassZeta_add_coe L l' (add_coe_notMem L h0 l)
  have h3 := weierstrassZeta_add_coe L (l + l') h0
  rw [Submodule.coe_add, ← add_assoc, h2, h1] at h3
  linear_combination -h3

noncomputable def quasiPeriodHom : L.lattice →+ ℂ where
  toFun l := quasiPeriod L l
  map_zero' := by simp [quasiPeriod]
  map_add' l l' := by
    rw [Submodule.coe_add]
    exact quasiPeriod_add L l l'

theorem quasiPeriod_int_combo (m n : ℤ) :
    quasiPeriod L (m * L.ω₁ + n * L.ω₂) = m * quasiPeriod L L.ω₁ + n * quasiPeriod L L.ω₂ := by
  have h := map_add (quasiPeriodHom L) (m • ⟨L.ω₁, L.ω₁_mem_lattice⟩)
    (n • ⟨L.ω₂, L.ω₂_mem_lattice⟩)
  rw [map_zsmul, map_zsmul] at h
  simpa [quasiPeriodHom, zsmul_eq_mul] using h

theorem quasiPeriod_eq_two_mul_zeta_half (l : L.lattice) (hl : (l : ℂ) / 2 ∉ L.lattice) :
    quasiPeriod L l = 2 * weierstrassZeta L ((l : ℂ) / 2) := by
  have hneg : -((l : ℂ) / 2) ∉ L.lattice := fun h => hl (by simpa using neg_mem h)
  have h := weierstrassZeta_add_coe L l hneg
  rw [show -((l : ℂ) / 2) + l = (l : ℂ) / 2 by ring, weierstrassZeta_neg] at h
  linear_combination -h

theorem weierstrassZeta_half_add (m n : ℤ) :
    weierstrassZeta L (L.ω₁ / 2 + (m * L.ω₁ + n * L.ω₂))
      = quasiPeriod L L.ω₁ / 2 + (m * quasiPeriod L L.ω₁ + n * quasiPeriod L L.ω₂) := by
  have hmem : (m : ℂ) * L.ω₁ + n * L.ω₂ ∈ L.lattice := L.mem_lattice.mpr ⟨m, n, rfl⟩
  have h := weierstrassZeta_add_coe L ⟨_, hmem⟩ L.ω₁_div_two_notMem_lattice
  rw [h, quasiPeriod_int_combo,
    quasiPeriod_eq_two_mul_zeta_half L ⟨L.ω₁, L.ω₁_mem_lattice⟩ L.ω₁_div_two_notMem_lattice]
  ring

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.EtaG2
section

open UpperHalfPlane hiding I
open EisensteinSeries SummationFilter Filter

namespace Azurite.Chudnovsky

noncomputable def pairOf (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him := congrArg Complex.im h
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.one_im, mul_zero, Complex.ofReal_im, Complex.one_re, zero_mul, add_zero,
      Complex.zero_im, zero_add] at him
    have ht : t = 0 := by
      rcases mul_eq_zero.mp him with h1 | h1
      · exact h1
      · exact absurd h1 (ne_of_gt τ.im_pos)
    subst ht
    have hre := congrArg Complex.re h
    simpa using hre

@[simp] theorem pairOf_ω₁ (τ : ℍ) : (pairOf τ).ω₁ = 1 := rfl
@[simp] theorem pairOf_ω₂ (τ : ℍ) : (pairOf τ).ω₂ = τ := rfl

theorem hasSum_weierstrassZeta (L : PeriodPair) (z : ℂ) :
    HasSum (fun l : L.lattice => zetaTerm l z) (weierstrassZeta L z) := by
  have h := hasSum_zetaExcept L (L.ω₁ / 2) z
  rw [zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice] at h
  refine h.congr_fun fun l => ?_
  have hn : (l : ℂ) ≠ L.ω₁ / 2 := fun h => L.ω₁_div_two_notMem_lattice (h ▸ l.2)
  rw [if_neg hn]

noncomputable def halfPoint (τ : ℍ) : ℍ := ⟨(τ : ℂ) / 2, by
  have := τ.im_pos
  simp only [Complex.div_ofNat_im]
  exact div_pos this (by norm_num)⟩

@[simp] theorem coe_halfPoint (τ : ℍ) : ((halfPoint τ : ℍ) : ℂ) = (τ : ℂ) / 2 := rfl

theorem tsum_telescope (τ : ℍ) (m : ℤ) :
    ∑' n : ℤ, (1 / ((m : ℂ) * τ + n) - 1 / (m * τ + n + 1)) = 0 := by
  rw [← tsum_eq_of_summable_unconditional (L := symmetricIco ℤ)
    (summable_right_one_div_linear_sub_one_div_linear_succ τ m)]
  exact tsum_symmetricIco_linear_sub_linear_add_one_eq_zero τ m

theorem quasiPeriod_one_eq_G2 (τ : ℍ) : quasiPeriod (pairOf τ) 1 = G2 τ := by
  set L := pairOf τ with hL
  set z₀ : ℂ := (τ : ℂ) / 2 with hz₀
  have hz₀L : z₀ ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have h1mem : (1 : ℂ) ∈ L.lattice := L.ω₁_mem_lattice
  
  have hη := weierstrassZeta_add_coe L ⟨1, h1mem⟩ hz₀L
  have hsum : HasSum (fun l : L.lattice => zetaTerm l (z₀ + 1) - zetaTerm l z₀)
      (quasiPeriod L 1) := by
    have := (hasSum_weierstrassZeta L (z₀ + 1)).sub (hasSum_weierstrassZeta L z₀)
    rwa [show weierstrassZeta L (z₀ + 1) - weierstrassZeta L z₀ = quasiPeriod L 1 by
      rw [show (z₀ + 1 : ℂ) = z₀ + ((⟨1, h1mem⟩ : L.lattice) : ℂ) from rfl, hη]; ring] at this
  
  let e : ℤ × ℤ ≃ L.lattice := (Equiv.prodComm ℤ ℤ).trans L.latticeEquivProd.symm.toEquiv
  have he : ∀ p : ℤ × ℤ, ((e p : L.lattice) : ℂ) = (p.1 : ℂ) * τ + p.2 := by
    intro p
    have := L.latticeEquiv_symm_apply (p.2, p.1)
    simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, LinearEquiv.coe_toEquiv]
    rw [this]
    simp [hL]
    ring
  have hsum' : HasSum (fun p : ℤ × ℤ => zetaTerm (e p) (z₀ + 1) - zetaTerm (e p) z₀)
      (quasiPeriod L 1) := (e.hasSum_iff (f := fun l : L.lattice =>
        zetaTerm l (z₀ + 1) - zetaTerm l z₀)).mpr hsum
  
  let B : ℤ × ℤ → ℂ := fun p =>
    1 / (z₀ + 1 - ((p.1 : ℂ) * τ + p.2)) - 1 / (z₀ - ((p.1 : ℂ) * τ + p.2))
  have hterm : ∀ p : ℤ × ℤ, zetaTerm (e p) (z₀ + 1) - zetaTerm (e p) z₀
      = eisSummand 2 ![p.1, p.2] τ + B p := by
    intro p
    simp only [zetaTerm, he, B, eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (z₀ + 1) / ((p.1 : ℂ) * τ + p.2) ^ 2 - z₀ / ((p.1 : ℂ) * τ + p.2) ^ 2
        = ((p.1 : ℂ) * τ + p.2) ^ (-2 : ℤ) := by
      rw [← sub_div, add_sub_cancel_left, one_div, zpow_neg, zpow_ofNat]
    linear_combination e1
  have hsumT : Summable fun p : ℤ × ℤ => eisSummand 2 ![p.1, p.2] τ + B p :=
    hsum'.summable.congr hterm
  have hBeq : ∀ (m n : ℤ), B (m, n) = -(1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + (-n : ℤ))
      - 1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + (-n : ℤ) + 1)) := by
    intro m n
    simp only [B, coe_halfPoint, hz₀]
    push_cast
    rw [neg_sub]
    congr 2 <;> ring
  have hFs : ∀ m : ℤ, Summable fun n : ℤ =>
      1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + n)
        - 1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + n + 1) := fun m =>
    summable_right_one_div_linear_sub_one_div_linear_succ (halfPoint τ) (1 - 2 * m)
  have hBs : ∀ m : ℤ, Summable fun n : ℤ => B (m, n) := fun m => by
    have := ((Equiv.neg ℤ).summable_iff.mpr (hFs m)).neg
    refine this.congr fun n => ?_
    rw [hBeq m n]
    simp
  have hB0 : ∀ m : ℤ, ∑' n : ℤ, B (m, n) = 0 := fun m => by
    have h1 := tsum_telescope (halfPoint τ) (1 - 2 * m)
    have h2 := (Equiv.neg ℤ).tsum_eq (fun n : ℤ =>
      1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + n)
        - 1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + n + 1))
    rw [h1] at h2
    have h3 : ∑' n : ℤ, B (m, n) = -∑' n : ℤ,
        (1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + ((Equiv.neg ℤ) n : ℤ))
          - 1 / (((1 - 2 * m : ℤ) : ℂ) * (halfPoint τ : ℍ) + ((Equiv.neg ℤ) n : ℤ) + 1)) := by
      rw [← tsum_neg]
      exact tsum_congr fun n => by rw [hBeq m n]; rfl
    rw [h3, h2, neg_zero]
  
  have hinner : ∀ m : ℤ, ∑' n : ℤ, (eisSummand 2 ![m, n] τ + B (m, n)) = e2Summand m τ := by
    intro m
    rw [(e2Summand_summable m τ).tsum_add (hBs m), hB0, add_zero]
    rfl
  have htot : quasiPeriod L 1 = ∑' m : ℤ, e2Summand m τ := by
    rw [← (hsum'.congr_fun fun p => (hterm p).symm).tsum_eq,
      hsumT.tsum_prod' (fun m => (e2Summand_summable m τ).add (hBs m))]
    exact tsum_congr hinner
  have hsummable : Summable fun m : ℤ => e2Summand m τ := by
    have := hsumT.prod
    exact this.congr hinner
  rw [htot, G2, tsum_eq_of_summable_unconditional (L := symmetricIcc ℤ) hsummable]

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Values
section

open Module Filter
open scoped Topology

namespace Azurite.Chudnovsky

open PeriodPair

variable (L : PeriodPair)

theorem derivWeierstrassP_half : L.derivWeierstrassP (L.ω₁ / 2) = 0 := by
  have h1 := L.derivWeierstrassP_neg (L.ω₁ / 2)
  have h2 := L.derivWeierstrassP_add_coe (-(L.ω₁ / 2)) ⟨L.ω₁, L.ω₁_mem_lattice⟩
  rw [show -(L.ω₁ / 2) + L.ω₁ = L.ω₁ / 2 by ring] at h2
  rw [h1] at h2
  have : 2 * L.derivWeierstrassP (L.ω₁ / 2) = 0 := by linear_combination h2
  simpa using this

noncomputable def halfValue : ℂ := L.weierstrassP (L.ω₁ / 2)

theorem weierstrassP_half_add (l : L.lattice) :
    L.weierstrassP (L.ω₁ / 2 + l) = halfValue L := L.weierstrassP_add_coe _ l

theorem derivWeierstrassP_half_add (l : L.lattice) :
    L.derivWeierstrassP (L.ω₁ / 2 + l) = 0 := by
  rw [L.derivWeierstrassP_add_coe, derivWeierstrassP_half]

theorem derivWeierstrassP_not_eqOn_zero :
    ¬ ∀ z ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP z = 0 := by
  intro h0
  
  have hd : DifferentiableOn ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hconst := (isOpen_compl_lattice L).eqOn_of_deriv_eq (isPreconnected_compl_lattice L)
    (f := L.weierstrassP) (g := fun _ => L.weierstrassP (L.ω₁ / 2)) hd
    (differentiableOn_const _)
    (fun x hx => by
      rw [L.deriv_weierstrassP, deriv_const]
      exact h0 x hx)
    (x := L.ω₁ / 2) L.ω₁_div_two_notMem_lattice rfl
  
  have hev : L.weierstrassP =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => L.weierstrassP (L.ω₁ / 2) := by
    have hnhds := L.compl_lattice_sdiff_singleton_mem_nhds 0
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [hnhds] with z hz hz0
    exact hconst fun hmem => hz ⟨hmem, hz0⟩
  have hord := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr hev] at hord
  classical
  rw [meromorphicOrderAt_const] at hord
  split_ifs at hord
  · exact absurd hord (by decide)
  · exact absurd hord (by decide)

theorem deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hU := isOpen_compl_lattice L
  have hP : AnalyticOnNhd ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP
  have hP' : AnalyticOnNhd ℂ L.derivWeierstrassP (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_derivWeierstrassP
  have hP'' : AnalyticOnNhd ℂ (deriv L.derivWeierstrassP) (L.lattice : Set ℂ)ᶜ := hP'.deriv
  
  have hprod : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP x
      * (2 * deriv L.derivWeierstrassP x - 12 * L.weierstrassP x ^ 2 + L.g₂) = 0 := by
    intro x hx
    have hev : (fun w => L.derivWeierstrassP w ^ 2)
        =ᶠ[𝓝 x] fun w => 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃ := by
      filter_upwards [hU.mem_nhds hx] with w hw
      exact L.derivWeierstrassP_sq w hw
    have h1 := hev.deriv_eq
    have dP : HasDerivAt L.weierstrassP (L.derivWeierstrassP x) x := by
      have := (hP x hx).differentiableAt.hasDerivAt
      rwa [L.deriv_weierstrassP] at this
    have dP' : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP x) x :=
      (hP' x hx).differentiableAt.hasDerivAt
    have e1 : deriv (fun w => L.derivWeierstrassP w ^ 2) x
        = 2 * L.derivWeierstrassP x * deriv L.derivWeierstrassP x := by
      have h2 : HasDerivAt (fun w => L.derivWeierstrassP w ^ 2)
          (((2 : ℕ) : ℂ) * L.derivWeierstrassP x ^ (2 - 1) * deriv L.derivWeierstrassP x) x :=
        dP'.pow 2
      rw [h2.deriv]
      norm_num
    have e2 : deriv (fun w => 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃) x
        = 12 * L.weierstrassP x ^ 2 * L.derivWeierstrassP x - L.g₂ * L.derivWeierstrassP x := by
      have h3 : HasDerivAt (fun w => 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃)
          (4 * (((3 : ℕ) : ℂ) * L.weierstrassP x ^ (3 - 1) * L.derivWeierstrassP x)
            - L.g₂ * L.derivWeierstrassP x) x :=
        (((dP.pow 3).const_mul 4).sub (dP.const_mul L.g₂)).sub_const L.g₃
      rw [h3.deriv]
      norm_num
      ring
    rw [e1, e2] at h1
    linear_combination h1
  have hfac : AnalyticOnNhd ℂ
      (fun x => 2 * deriv L.derivWeierstrassP x - 12 * L.weierstrassP x ^ 2 + L.g₂)
      (L.lattice : Set ℂ)ᶜ := fun x hx =>
    ((analyticAt_const.mul (hP'' x hx)).sub (analyticAt_const.mul ((hP x hx).pow 2))).add
      analyticAt_const
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hP' hfac hprod
    (isPreconnected_compl_lattice L) with h | h
  · exact absurd h (derivWeierstrassP_not_eqOn_zero L)
  · have := h z hz
    linear_combination this / 2

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.CM
section

open UpperHalfPlane hiding I
open EisensteinSeries ModularGroup Filter
open scoped Real

namespace Azurite.Chudnovsky

section Homogeneity

variable (L : PeriodPair)

theorem mul_mem_lattice {c : ℂ} (h₁ : c * L.ω₁ ∈ L.lattice) (h₂ : c * L.ω₂ ∈ L.lattice) {l : ℂ}
    (hl : l ∈ L.lattice) : c * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
  have : c * (m * L.ω₁ + n * L.ω₂) = m • (c * L.ω₁) + n • (c * L.ω₂) := by
    simp only [zsmul_eq_mul]
    ring
  rw [this]
  exact add_mem (zsmul_mem h₁ m) (zsmul_mem h₂ n)

variable {L} {c : ℂ} (hc0 : c ≠ 0) (hc : ∀ l ∈ L.lattice, c * l ∈ L.lattice)
  (hc' : ∀ l ∈ L.lattice, c⁻¹ * l ∈ L.lattice)

noncomputable def mulEquiv (hc0 : c ≠ 0) (hc : ∀ l ∈ L.lattice, c * l ∈ L.lattice)
    (hc' : ∀ l ∈ L.lattice, c⁻¹ * l ∈ L.lattice) : L.lattice ≃ L.lattice where
  toFun l := ⟨c * l, hc l l.2⟩
  invFun l := ⟨c⁻¹ * l, hc' l l.2⟩
  left_inv l := by
    apply Subtype.ext
    simp [hc0]
  right_inv l := by
    apply Subtype.ext
    simp [hc0]

include hc0 in
theorem zetaTerm_mul (l z : ℂ) : zetaTerm (c * l) (c * z) = c⁻¹ * zetaTerm l z := by
  unfold zetaTerm
  have e1 : 1 / (c * z - c * l) = c⁻¹ * (1 / (z - l)) := by
    rw [← mul_sub, one_div, mul_inv, one_div]
  have e2 : 1 / (c * l) = c⁻¹ * (1 / l) := by rw [one_div, mul_inv, one_div]
  have e3 : c * z / (c * l) ^ 2 = c⁻¹ * (z / l ^ 2) := by
    rw [mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    field_simp
  rw [e1, e2, e3]
  ring

include hc0 hc hc' in

theorem weierstrassZeta_mul (z : ℂ) :
    weierstrassZeta L (c * z) = c⁻¹ * weierstrassZeta L z := by
  unfold weierstrassZeta
  rw [← (mulEquiv hc0 hc hc').tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun l => zetaTerm_mul hc0 l z

include hc0 hc hc' in

theorem weierstrassP_mul (z : ℂ) :
    L.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  rw [← (mulEquiv hc0 hc hc').tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [mulEquiv, Equiv.coe_fn_mk]
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, mul_inv, mul_inv, one_div, one_div]
  ring

include hc0 hc hc' in

include hc0 hc hc' in

theorem quasiPeriod_mul (l : L.lattice) :
    quasiPeriod L (c * l) = c⁻¹ * quasiPeriod L l := by
  have hz : c * (L.ω₁ / 2) ∉ L.lattice := fun h => by
    have := hc' _ h
    rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
    exact L.ω₁_div_two_notMem_lattice this
  have h1 := weierstrassZeta_add_coe L ⟨c * l, hc l l.2⟩ hz
  have h2 := weierstrassZeta_add_coe L l L.ω₁_div_two_notMem_lattice
  rw [show c * (L.ω₁ / 2) + ((⟨c * l, hc l l.2⟩ : L.lattice) : ℂ) = c * (L.ω₁ / 2 + l) by
    simp only; ring, weierstrassZeta_mul hc0 hc hc', weierstrassZeta_mul hc0 hc hc', h2] at h1
  simp only at h1
  linear_combination -h1

end Homogeneity

noncomputable abbrev latI : PeriodPair := pairOf UpperHalfPlane.I

theorem latI_mul_I {l : ℂ} (hl : l ∈ latI.lattice) : Complex.I * l ∈ latI.lattice := by
  refine mul_mem_lattice latI ?_ ?_ hl
  · rw [pairOf_ω₁, mul_one]
    exact latI.ω₂_mem_lattice
  · rw [pairOf_ω₂, coe_I, Complex.I_mul_I]
    exact neg_mem latI.ω₁_mem_lattice

theorem latI_mul_I_inv {l : ℂ} (hl : l ∈ latI.lattice) : Complex.I⁻¹ * l ∈ latI.lattice := by
  refine mul_mem_lattice latI ?_ ?_ hl
  · rw [pairOf_ω₁, mul_one, Complex.inv_I]
    exact neg_mem latI.ω₂_mem_lattice
  · rw [pairOf_ω₂, coe_I, inv_mul_cancel₀ Complex.I_ne_zero]
    exact latI.ω₁_mem_lattice

theorem quasiPeriod_latI_one : quasiPeriod latI 1 = π := by
  rw [quasiPeriod_one_eq_G2, GammaQuarter.G2_at_I]

theorem quasiPeriod_latI_I : quasiPeriod latI Complex.I = -Complex.I * π := by
  have h := quasiPeriod_mul Complex.I_ne_zero (fun l hl => latI_mul_I hl)
    (fun l hl => latI_mul_I_inv hl) (⟨1, latI.ω₁_mem_lattice⟩ : latI.lattice)
  simp only [mul_one] at h
  rw [h, quasiPeriod_latI_one, Complex.inv_I]

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Feldman.Hermite
section

namespace Azurite.Feldman

open Complex Metric Set Filter Topology

theorem exists_eq_prod_mul : ∀ (s : Multiset ℂ) {F : ℂ → ℂ}, Differentiable ℂ F →
    (∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c) →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (s.map fun b => z - b).prod * G z := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro F hF _
    exact ⟨F, hF, fun z => by simp⟩
  | cons b s ih =>
    intro F hF h
    have hFb : F b = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      intro h0
      have := h b
      rw [h0, Multiset.count_cons_self] at this
      simp at this
    have hG₁ : Differentiable ℂ (dslope F b) := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ b))).mpr
        hF.differentiableOn
    have heq : ∀ z, F z = (z - b) * dslope F b z := fun z => by
      have := sub_smul_dslope F b z
      rw [hFb, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hfun : F = (· - b) * dslope F b := funext heq
    have hord : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt (dslope F b) c := by
      intro c
      have hmul : analyticOrderAt F c
          = analyticOrderAt (· - b) c + analyticOrderAt (dslope F b) c := by
        conv_lhs => rw [hfun]
        exact analyticOrderAt_mul (by fun_prop) (hG₁.analyticAt c)
      have hc := h c
      rw [hmul] at hc
      by_cases hcb : c = b
      · subst hcb
        rw [Multiset.count_cons_self, analyticOrderAt_id_sub_const_self] at hc
        push_cast at hc
        rw [add_comm] at hc
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp hc
      · rw [Multiset.count_cons_of_ne hcb, analyticOrderAt_id_sub_const_of_ne hcb, zero_add]
          at hc
        exact hc
    obtain ⟨G, hG, hGeq⟩ := ih hG₁ hord
    refine ⟨G, hG, fun z => ?_⟩
    rw [heq z, hGeq z, Multiset.map_cons, Multiset.prod_cons]
    ring

theorem norm_prod_sub (s : Multiset ℂ) (w : ℂ) :
    ‖(s.map fun b => w - b).prod‖ = (s.map fun b => ‖w - b‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, Multiset.map_cons,
      Multiset.prod_cons]

theorem pow_card_le_prod_norm_sub (s : Multiset ℂ) (w : ℂ) {d : ℝ} (hd : 0 < d)
    (h : ∀ b ∈ s, d ≤ ‖w - b‖) : d ^ Multiset.card s ≤ (s.map fun b => ‖w - b‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, mul_comm]
    exact mul_le_mul (h b (Multiset.mem_cons_self b s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc)) (by positivity)
      (hd.le.trans (h b (Multiset.mem_cons_self b s)))

theorem norm_le_of_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F) (s : Multiset ℂ)
    (hs : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c) {r M d : ℝ} (hd : 0 < d)
    (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖F w‖ ≤ M)
    (hdist : ∀ w ∈ sphere (0 : ℂ) r, ∀ b ∈ s, d ≤ ‖w - b‖) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ * d ^ Multiset.card s ≤ (s.map fun b => ‖z - b‖).prod * M := by
  obtain ⟨G, hG, hGeq⟩ := exists_eq_prod_mul s hF hs
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hM0 : 0 ≤ M := by
    have hw : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (norm_nonneg _).trans (hM _ hw)
  have hnp : ∀ w : ℂ, ‖(s.map fun b => w - b).prod‖ = (s.map fun b => ‖w - b‖).prod :=
    norm_prod_sub s
  
  have hGs : ∀ w ∈ sphere (0 : ℂ) r, ‖G w‖ ≤ M / d ^ Multiset.card s := by
    intro w hw
    have hprod : d ^ Multiset.card s ≤ (s.map fun b => ‖w - b‖).prod :=
      pow_card_le_prod_norm_sub s w hd (hdist w hw)
    have h1 := hM w hw
    rw [hGeq w, norm_mul, hnp] at h1
    rw [le_div_iff₀ (by positivity)]
    calc ‖G w‖ * d ^ Multiset.card s ≤ ‖G w‖ * (s.map fun b => ‖w - b‖).prod :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = (s.map fun b => ‖w - b‖).prod * ‖G w‖ := mul_comm _ _
      _ ≤ M := h1
  have hGz : ‖G z‖ ≤ M / d ^ Multiset.card s := by
    rcases hr.eq_or_lt with h0 | h0
    · have hz0 : z = 0 := by
        rw [← norm_eq_zero]
        exact le_antisymm (h0 ▸ hz) (norm_nonneg _)
      exact hGs z (by rw [mem_sphere_zero_iff_norm, hz0, norm_zero, h0])
    · exact norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
        hG.diffContOnCl (fun w hw => hGs w (frontier_ball_subset_sphere hw))
        (by rw [closure_ball _ h0.ne']; exact mem_closedBall_zero_iff.mpr hz)
  rw [hGeq z, norm_mul, hnp]
  have hpz : 0 ≤ (s.map fun b => ‖z - b‖).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg _
  calc (s.map fun b => ‖z - b‖).prod * ‖G z‖ * d ^ Multiset.card s
      = (s.map fun b => ‖z - b‖).prod * (‖G z‖ * d ^ Multiset.card s) := by ring
    _ ≤ (s.map fun b => ‖z - b‖).prod * M := by
        refine mul_le_mul_of_nonneg_left ?_ hpz
        rw [← le_div_iff₀ (by positivity)]
        exact hGz

noncomputable def taylorAt (g : ℂ → ℂ) (a : ℂ) (T : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range T, (z - a) ^ i / i.factorial * iteratedDeriv i g a

theorem differentiable_taylorAt (g : ℂ → ℂ) (a : ℂ) (T : ℕ) :
    Differentiable ℂ (taylorAt g a T) := by
  unfold taylorAt
  fun_prop

theorem exists_taylor_remainder {g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (T : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F a ∧ ∀ z, g z = taylorAt g a T z + (z - a) ^ T * F z := by
  have hg₀ : AnalyticAt ℂ (fun w => g (a + w)) 0 := by
    have h1 : AnalyticAt ℂ (fun w : ℂ => a + w) 0 := by fun_prop
    exact AnalyticAt.comp_of_eq hg h1 (by simp)
  obtain ⟨F₀, hF₀, hF⟩ := hg₀.exists_eq_sum_add_pow_mul T
  refine ⟨fun z => F₀ (z - a), ?_, fun z => ?_⟩
  · have h1 : AnalyticAt ℂ (fun z : ℂ => z - a) a := by fun_prop
    exact AnalyticAt.comp_of_eq hF₀ h1 (by simp)
  · have := hF (z - a)
    rw [show a + (z - a) = z by ring] at this
    rw [this]
    unfold taylorAt
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, iteratedDeriv_comp_const_add]
    simp

def VanishTo (T : ℕ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝 a, f z = (z - a) ^ T * g z

theorem VanishTo.add {T : ℕ} {a : ℂ} {f₁ f₂ : ℂ → ℂ} (h₁ : VanishTo T a f₁)
    (h₂ : VanishTo T a f₂) : VanishTo T a fun z => f₁ z + f₂ z := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with z h1 h2
  rw [h1, h2]
  ring

theorem VanishTo.sub {T : ℕ} {a : ℂ} {f₁ f₂ : ℂ → ℂ} (h₁ : VanishTo T a f₁)
    (h₂ : VanishTo T a f₂) : VanishTo T a fun z => f₁ z - f₂ z := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨fun z => g₁ z - g₂ z, hg₁.sub hg₂, ?_⟩
  filter_upwards [e₁, e₂] with z h1 h2
  rw [h1, h2]
  ring

theorem VanishTo.sum {T : ℕ} {a : ℂ} {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, VanishTo T a (f i)) : VanishTo T a fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun z => by simp⟩
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := h1.add h2
    simpa only [Finset.sum_insert hi] using this

theorem VanishTo.le_order {T : ℕ} {a : ℂ} {f : ℂ → ℂ} (h : VanishTo T a f)
    (hf : AnalyticAt ℂ f a) : (T : ℕ∞) ≤ analyticOrderAt f a := by
  obtain ⟨g, hg, e⟩ := h
  exact (natCast_le_analyticOrderAt hf).mpr ⟨g, hg, by simpa only [smul_eq_mul] using e⟩

section Hermite

variable {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℂ) (T : ℕ)

noncomputable def hermQ (x : ι) (z : ℂ) : ℂ := ∏ x' ∈ I.erase x, (z - a x') ^ T

theorem differentiable_hermQ (x : ι) : Differentiable ℂ (hermQ I a T x) := by
  unfold hermQ
  fun_prop

noncomputable def hermV (φ : ℂ → ℂ) (x : ι) : ℂ → ℂ :=
  taylorAt (fun z => taylorAt φ (a x) T z / hermQ I a T x z) (a x) T

noncomputable def hermH (φ : ℂ → ℂ) (z : ℂ) : ℂ := ∑ x ∈ I, hermQ I a T x z * hermV I a T φ x z

theorem differentiable_hermH (φ : ℂ → ℂ) : Differentiable ℂ (hermH I a T φ) := by
  unfold hermH
  have h1 : ∀ x, Differentiable ℂ (hermV I a T φ x) := fun x => differentiable_taylorAt _ _ _
  have h2 : ∀ x, Differentiable ℂ (hermQ I a T x) := differentiable_hermQ I a T
  fun_prop

theorem vanishTo_sub_hermH {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {x : ι} (hx : x ∈ I)
    (hQ : hermQ I a T x (a x) ≠ 0) :
    VanishTo T (a x) fun z => φ z - hermH I a T φ z := by
  
  obtain ⟨F₁, hF₁, e₁⟩ := exists_taylor_remainder (hφ.analyticAt (a x)) T
  have h1 : VanishTo T (a x) fun z => φ z - taylorAt φ (a x) T z :=
    ⟨F₁, hF₁, Filter.Eventually.of_forall fun z => by dsimp only; rw [e₁ z]; ring⟩
  
  have hψ : AnalyticAt ℂ (fun z => taylorAt φ (a x) T z / hermQ I a T x z) (a x) :=
    ((differentiable_taylorAt φ (a x) T).analyticAt _).div
      ((differentiable_hermQ I a T x).analyticAt _) hQ
  obtain ⟨F₂, hF₂, e₂⟩ := exists_taylor_remainder hψ T
  have h2 : VanishTo T (a x) fun z =>
      taylorAt φ (a x) T z - hermQ I a T x z * hermV I a T φ x z := by
    refine ⟨fun z => hermQ I a T x z * F₂ z,
      ((differentiable_hermQ I a T x).analyticAt _).mul hF₂, ?_⟩
    have hne : ∀ᶠ z in 𝓝 (a x), hermQ I a T x z ≠ 0 :=
      (differentiable_hermQ I a T x).continuous.continuousAt.eventually_ne hQ
    filter_upwards [hne] with z hz
    have e := e₂ z
    have hτ : taylorAt φ (a x) T z
        = hermQ I a T x z * (taylorAt φ (a x) T z / hermQ I a T x z) := by
      rw [mul_div_cancel₀ _ hz]
    rw [hτ, e]
    unfold hermV
    ring
  
  have h3 : VanishTo T (a x) fun z =>
      ∑ x' ∈ I.erase x, hermQ I a T x' z * hermV I a T φ x' z := by
    refine VanishTo.sum _ fun x' hx' => ?_
    have hmem : x ∈ I.erase x' :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hx').symm, hx⟩
    refine ⟨fun z => (∏ x'' ∈ (I.erase x').erase x, (z - a x'') ^ T) * hermV I a T φ x' z,
      ?_, Filter.Eventually.of_forall fun z => ?_⟩
    · have hd : Differentiable ℂ fun z : ℂ =>
          (∏ x'' ∈ (I.erase x').erase x, (z - a x'') ^ T) * hermV I a T φ x' z := by
        have h1 : Differentiable ℂ (hermV I a T φ x') := differentiable_taylorAt _ _ _
        fun_prop
      exact hd.analyticAt _
    · unfold hermQ
      dsimp only
      rw [← Finset.mul_prod_erase (I.erase x') (fun x'' => (z - a x'') ^ T) hmem]
      ring
  have := (h1.add h2).sub h3
  refine (show (fun z => φ z - hermH I a T φ z) = _ from ?_) ▸ this
  funext z
  unfold hermH
  rw [← Finset.add_sum_erase I _ hx]
  ring

variable {I a T}

theorem norm_taylorAt_le {φ : ℂ → ℂ} {c : ℂ} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i < T, ‖iteratedDeriv i φ c‖ ≤ δ) {ξ : ℂ} (hξ : ‖ξ - c‖ ≤ ρ) :
    ‖taylorAt φ c T ξ‖ ≤ δ * Real.exp ρ := by
  unfold taylorAt
  calc ‖∑ i ∈ Finset.range T, (ξ - c) ^ i / i.factorial * iteratedDeriv i φ c‖
      ≤ ∑ i ∈ Finset.range T, ρ ^ i / i.factorial * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hξ i) (Nat.cast_nonneg _))
          (hδ i (Finset.mem_range.mp hi)) (norm_nonneg _) (by positivity)
    _ = δ * ∑ i ∈ Finset.range T, ρ ^ i / i.factorial := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ δ * Real.exp ρ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hρ T) hδ0

theorem norm_hermH_le {φ : ℂ → ℂ} {ρ D δ L : ℝ} (hρ : 0 < ρ) (hD0 : 0 < D)
    (hD : ∀ x ∈ I, ∀ ξ ∈ closedBall (a x) ρ, D ≤ ‖hermQ I a T x ξ‖) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ I, ∀ i < T, ‖iteratedDeriv i φ (a x)‖ ≤ δ) (hL : ρ ≤ L) {w : ℂ}
    (hw : ∀ x ∈ I, ‖w - a x‖ ≤ L) :
    ‖hermH I a T φ w‖ ≤ I.card
      * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T)) := by
  have hL0 : 0 ≤ L := hρ.le.trans hL
  have hB : 1 ≤ L / ρ := (one_le_div hρ).mpr hL
  set C : ℝ := δ * Real.exp ρ / D with hC
  have hC0 : 0 ≤ C := by positivity
  unfold hermH
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [norm_mul]
  
  have hQw : ‖hermQ I a T x w‖ ≤ L ^ (T * (I.card - 1)) := by
    unfold hermQ
    have hpow : L ^ (T * (I.card - 1)) = ∏ _x' ∈ I.erase x, L ^ T := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hx, ← pow_mul]
    rw [norm_prod, hpow]
    refine Finset.prod_le_prod (fun x' _ => norm_nonneg ((w - a x') ^ T)) fun x' hx' => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw x' (Finset.mem_of_mem_erase hx')) T
  
  set ψ : ℂ → ℂ := fun z => taylorAt φ (a x) T z / hermQ I a T x z with hψ
  have hQne : ∀ ξ ∈ closedBall (a x) ρ, hermQ I a T x ξ ≠ 0 := fun ξ hξ h0 => by
    have := hD x hx ξ hξ
    rw [h0, norm_zero] at this
    linarith
  have hdiff : DifferentiableOn ℂ ψ (closedBall (a x) ρ) := fun ξ hξ =>
    (((differentiable_taylorAt φ (a x) T).differentiableAt).div
      ((differentiable_hermQ I a T x).differentiableAt) (hQne ξ hξ)).differentiableWithinAt
  have hsphere : ∀ ξ ∈ sphere (a x) ρ, ‖ψ ξ‖ ≤ C := by
    intro ξ hξ
    have hξ' : ξ ∈ closedBall (a x) ρ := sphere_subset_closedBall hξ
    rw [hψ, norm_div]
    exact div_le_div₀ (by positivity)
      (norm_taylorAt_le hρ.le hδ0 (hδ x hx) (by simpa [dist_eq_norm] using hξ')) hD0
      (hD x hx ξ hξ')
  have hcauchy : ∀ j, ‖iteratedDeriv j ψ (a x)‖ ≤ j.factorial * C / ρ ^ j := fun j =>
    norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ
      (hdiff.diffContOnCl_ball subset_rfl) hsphere
  
  have hVw : ‖hermV I a T φ x w‖ ≤ T * C * (L / ρ) ^ T := by
    unfold hermV taylorAt
    calc ‖∑ j ∈ Finset.range T, (w - a x) ^ j / j.factorial * iteratedDeriv j ψ (a x)‖
        ≤ ∑ _j ∈ Finset.range T, C * (L / ρ) ^ T := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          have hj' := Finset.mem_range.mp hj
          have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
          have h1 : ‖w - a x‖ ^ j / j.factorial * ‖iteratedDeriv j ψ (a x)‖
              ≤ ‖w - a x‖ ^ j / j.factorial * (j.factorial * C / ρ ^ j) :=
            mul_le_mul_of_nonneg_left (hcauchy j) (by positivity)
          have h2 : ‖w - a x‖ ^ j / j.factorial * (j.factorial * C / ρ ^ j)
              = C * (‖w - a x‖ / ρ) ^ j := by
            rw [div_pow]
            field_simp
          have h3 : (‖w - a x‖ / ρ) ^ j ≤ (L / ρ) ^ T :=
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (hw x hx) hρ.le) j).trans
              (pow_le_pow_right₀ hB hj'.le)
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h3 hC0)
      _ = T * C * (L / ρ) ^ T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  exact mul_le_mul hQw hVw (norm_nonneg _) (by positivity)

theorem prod_norm_sub_le_pow (s : Multiset ℂ) (z : ℂ) {L : ℝ} (h : ∀ b ∈ s, ‖z - b‖ ≤ L) :
    (s.map fun b => ‖z - b‖).prod ≤ L ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, mul_comm]
    have hprod : 0 ≤ (s.map fun b => ‖z - b‖).prod :=
      Multiset.prod_nonneg fun y hy => by
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg _
    exact mul_le_mul (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))
      (h b (Multiset.mem_cons_self b s)) (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (h b (Multiset.mem_cons_self b s))) _)

theorem norm_le_of_small_jets {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hinj : Set.InjOn a I)
    {ρ D δ L r d M Lz : ℝ} (hρ : 0 < ρ) (hD0 : 0 < D)
    (hD : ∀ x ∈ I, ∀ ξ ∈ closedBall (a x) ρ, D ≤ ‖hermQ I a T x ξ‖) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ I, ∀ i < T, ‖iteratedDeriv i φ (a x)‖ ≤ δ) (hL : ρ ≤ L)
    (hLr : ∀ w : ℂ, ‖w‖ ≤ r → ∀ x ∈ I, ‖w - a x‖ ≤ L) (hd : 0 < d)
    (hdr : ∀ w ∈ sphere (0 : ℂ) r, ∀ x ∈ I, d ≤ ‖w - a x‖)
    (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖φ w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r)
    (hLz : ∀ x ∈ I, ‖z - a x‖ ≤ Lz) :
    ‖φ z‖ ≤ I.card * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T))
      + (Lz / d) ^ (T * I.card) * (M + I.card
        * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T))) := by
  set E : ℝ := I.card * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T))
    with hE
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hH : ∀ w : ℂ, ‖w‖ ≤ r → ‖hermH I a T φ w‖ ≤ E := fun w hw =>
    norm_hermH_le hρ hD0 hD hδ0 hδ hL (hLr w hw)
  set F : ℂ → ℂ := fun z => φ z - hermH I a T φ z with hF
  have hFd : Differentiable ℂ F := hφ.sub (differentiable_hermH I a T φ)
  set s : Multiset ℂ := T • (I.val.map a) with hs
  have hnd : (I.val.map a).Nodup :=
    Multiset.Nodup.map_on (fun x hx y hy h => hinj hx hy h) I.nodup
  have hcount : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c := by
    intro c
    rw [hs, Multiset.count_nsmul]
    by_cases hc : c ∈ I.val.map a
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hc
      rw [Multiset.count_eq_one_of_mem hnd hc, mul_one]
      have hQ : hermQ I a T x (a x) ≠ 0 := fun h0 => by
        have := hD x hx (a x) (mem_closedBall_self hρ.le)
        rw [h0, norm_zero] at this
        linarith
      exact (vanishTo_sub_hermH I a T hφ hx hQ).le_order (hFd.analyticAt _)
    · rw [Multiset.count_eq_zero_of_notMem hc, mul_zero]
      simp
  have hcard : Multiset.card s = T * I.card := by
    rw [hs, Multiset.card_nsmul, Multiset.card_map, Finset.card_val]
  have hmem : ∀ b ∈ s, ∃ x ∈ I, a x = b := fun b hb => by
    have := Multiset.mem_of_mem_nsmul hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp this
    exact ⟨x, hx, rfl⟩
  have hFs : ∀ w ∈ sphere (0 : ℂ) r, ‖F w‖ ≤ M + E := fun w hw => by
    have hwn : ‖w‖ ≤ r := (mem_sphere_zero_iff_norm.mp hw).le
    exact (norm_sub_le _ _).trans (add_le_add (hM w hw) (hH w hwn))
  have hME : 0 ≤ M + E := by
    have hw : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (norm_nonneg _).trans (hFs _ hw)
  have hmain := norm_le_of_zeros hFd s hcount hd hFs
    (fun w hw b hb => by
      obtain ⟨x, hx, rfl⟩ := hmem b hb
      exact hdr w hw x hx) hz
  have hprod := prod_norm_sub_le_pow s z (L := Lz) fun b hb => by
    obtain ⟨x, hx, rfl⟩ := hmem b hb
    exact hLz x hx
  rw [hcard] at hmain hprod
  have hFz : ‖F z‖ ≤ (Lz / d) ^ (T * I.card) * (M + E) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact hmain.trans (mul_le_mul_of_nonneg_right hprod hME)
  have hφz : φ z = F z + hermH I a T φ z := by rw [hF]; ring
  rw [hφz]
  exact (norm_add_le _ _).trans (by linarith [hH z hz])

end Hermite

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Chudnovsky.Schwarz
section

namespace Azurite.Chudnovsky

open Complex Metric Set Filter Topology Azurite.Feldman

theorem exists_eq_prod_mul_on {V : Set ℂ} (hV : IsOpen V) : ∀ (s : Multiset ℂ) {F : ℂ → ℂ},
    DifferentiableOn ℂ F V → (∀ b ∈ s, b ∈ V) →
    (∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G V ∧ ∀ z, F z = (s.map fun b => z - b).prod * G z := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro F hF _ _
    exact ⟨F, hF, fun z => by simp⟩
  | cons b s ih =>
    intro F hF hsV h
    have hbV : b ∈ V := hsV b (Multiset.mem_cons_self b s)
    have hFb : F b = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      intro h0
      have := h b
      rw [h0, Multiset.count_cons_self] at this
      simp at this
    have hG₁ : DifferentiableOn ℂ (dslope F b) V :=
      (differentiableOn_dslope (hV.mem_nhds hbV)).mpr hF
    have heq : ∀ z, F z = (z - b) * dslope F b z := fun z => by
      have := sub_smul_dslope F b z
      rw [hFb, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hfun : F = (· - b) * dslope F b := funext heq
    have hord : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt (dslope F b) c := by
      intro c
      by_cases hcV : c ∈ V
      · have hmul : analyticOrderAt F c
            = analyticOrderAt (· - b) c + analyticOrderAt (dslope F b) c := by
          conv_lhs => rw [hfun]
          exact analyticOrderAt_mul (by fun_prop) (hG₁.analyticAt (hV.mem_nhds hcV))
        have hc := h c
        rw [hmul] at hc
        by_cases hcb : c = b
        · subst hcb
          rw [Multiset.count_cons_self, analyticOrderAt_id_sub_const_self] at hc
          push_cast at hc
          rw [add_comm] at hc
          exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp hc
        · rw [Multiset.count_cons_of_ne hcb, analyticOrderAt_id_sub_const_of_ne hcb, zero_add]
            at hc
          exact hc
      · have : c ∉ s := fun hc => hcV (hsV c (Multiset.mem_cons_of_mem hc))
        rw [Multiset.count_eq_zero_of_notMem this]
        simp
    obtain ⟨G, hG, hGeq⟩ := ih hG₁ (fun c hc => hsV c (Multiset.mem_cons_of_mem hc)) hord
    refine ⟨G, hG, fun z => ?_⟩
    rw [heq z, hGeq z, Multiset.map_cons, Multiset.prod_cons]
    ring

theorem norm_le_of_zeros_on {U V : Set ℂ} (hU : Bornology.IsBounded U) (hV : IsOpen V)
    (hUV : closure U ⊆ V) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F V) (s : Multiset ℂ)
    (hsV : ∀ b ∈ s, b ∈ V) (hs : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c) {M d : ℝ}
    (hd : 0 < d) (hM : ∀ w ∈ frontier U, ‖F w‖ ≤ M)
    (hdist : ∀ w ∈ frontier U, ∀ b ∈ s, d ≤ ‖w - b‖) {z : ℂ} (hz : z ∈ closure U) :
    ‖F z‖ * d ^ Multiset.card s ≤ (s.map fun b => ‖z - b‖).prod * M := by
  obtain ⟨G, hG, hGeq⟩ := exists_eq_prod_mul_on hV s hF hsV hs
  have hnp : ∀ w : ℂ, ‖(s.map fun b => w - b).prod‖ = (s.map fun b => ‖w - b‖).prod :=
    norm_prod_sub s
  have hGs : ∀ w ∈ frontier U, ‖G w‖ ≤ M / d ^ Multiset.card s := by
    intro w hw
    have hprod : d ^ Multiset.card s ≤ (s.map fun b => ‖w - b‖).prod :=
      pow_card_le_prod_norm_sub s w hd (hdist w hw)
    have h1 := hM w hw
    rw [hGeq w, norm_mul, hnp] at h1
    rw [le_div_iff₀ (by positivity)]
    calc ‖G w‖ * d ^ Multiset.card s ≤ ‖G w‖ * (s.map fun b => ‖w - b‖).prod :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = (s.map fun b => ‖w - b‖).prod * ‖G w‖ := mul_comm _ _
      _ ≤ M := h1
  have hdc : DiffContOnCl ℂ G U :=
    ⟨hG.mono (subset_closure.trans hUV), hG.continuousOn.mono hUV⟩
  have hGz : ‖G z‖ ≤ M / d ^ Multiset.card s :=
    norm_le_of_forall_mem_frontier_norm_le hU hdc hGs hz
  rw [hGeq z, norm_mul, hnp]
  have hpz : 0 ≤ (s.map fun b => ‖z - b‖).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg _
  calc (s.map fun b => ‖z - b‖).prod * ‖G z‖ * d ^ Multiset.card s
      = (s.map fun b => ‖z - b‖).prod * (‖G z‖ * d ^ Multiset.card s) := by ring
    _ ≤ (s.map fun b => ‖z - b‖).prod * M := by
        refine mul_le_mul_of_nonneg_left ?_ hpz
        rw [← le_div_iff₀ (by positivity)]
        exact hGz

theorem norm_le_of_zeros_finset {U V : Set ℂ} (hU : Bornology.IsBounded U) (hV : IsOpen V)
    (hUV : closure U ⊆ V) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F V) (Z : Finset ℂ) (N : ℕ)
    (hZV : ∀ b ∈ Z, b ∈ V) (hZ : ∀ b ∈ Z, (N : ℕ∞) ≤ analyticOrderAt F b) {M d : ℝ}
    (hd : 0 < d) (hM : ∀ w ∈ frontier U, ‖F w‖ ≤ M)
    (hdist : ∀ w ∈ frontier U, ∀ b ∈ Z, d ≤ ‖w - b‖) {z : ℂ} (hz : z ∈ closure U) :
    ‖F z‖ * d ^ (N * Z.card) ≤ (∏ b ∈ Z, ‖z - b‖) ^ N * M := by
  classical
  have h := norm_le_of_zeros_on hU hV hUV hF (N • Z.val)
    (fun b hb => hZV b (Finset.mem_val.mp (Multiset.mem_of_mem_nsmul hb)))
    (fun c => by
      rw [Multiset.count_nsmul]
      by_cases hc : c ∈ Z
      · rw [Multiset.count_eq_one_of_mem Z.nodup (Finset.mem_val.mpr hc), mul_one]
        exact hZ c hc
      · rw [Multiset.count_eq_zero_of_notMem (fun h => hc (Finset.mem_val.mp h))]
        simp)
    hd hM (fun w hw b hb => hdist w hw b (Finset.mem_val.mp (Multiset.mem_of_mem_nsmul hb))) hz
  rw [Multiset.card_nsmul, Multiset.map_nsmul, Multiset.prod_nsmul] at h
  exact h

theorem exists_extension {f : ℂ → ℂ} {V : Set ℂ} (S : Finset ℂ)
    (hf : ∀ z ∈ V, z ∉ S → DifferentiableAt ℂ f z)
    (hS : ∀ s ∈ S, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g s ∧ ∀ᶠ z in 𝓝[≠] s, f z = g z) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F V ∧ ∀ z, z ∉ S → F z = f z := by
  classical
  choose! g hg hfg using hS
  refine ⟨fun z => if z ∈ S then g z z else f z, fun z hz => ?_, fun z hz => by simp [hz]⟩
  have hSc : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
  by_cases hzS : z ∈ S
  · 
    have hev : (fun w => if w ∈ S then g w w else f w) =ᶠ[𝓝 z] g z := by
      have h1 : ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
        have hcl : IsClosed ((S.erase z : Finset ℂ) : Set ℂ) := (S.erase z).finite_toSet.isClosed
        have hz' : z ∈ (((S.erase z : Finset ℂ) : Set ℂ))ᶜ := by simp
        have h2 : ∀ᶠ w in 𝓝 z, w ∈ (((S.erase z : Finset ℂ) : Set ℂ))ᶜ :=
          hcl.isOpen_compl.mem_nhds hz'
        filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwz
        intro hwS
        exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, hwS⟩))
      have h3 : ∀ᶠ w in 𝓝[≠] z, (if w ∈ S then g w w else f w) = g z w := by
        filter_upwards [h1, hfg z hzS] with w hw hfw
        simp only [hw, ↓reduceIte, hfw]
      rw [eventually_nhdsWithin_iff] at h3
      filter_upwards [h3] with w hw
      by_cases hwz : w = z
      · subst hwz
        simp [hzS]
      · exact hw hwz
    exact ((hev.differentiableAt_iff).mpr (hg z hzS)).differentiableWithinAt
  · have hev : (fun w => if w ∈ S then g w w else f w) =ᶠ[𝓝 z] f := by
      filter_upwards [hSc.isOpen_compl.mem_nhds (by simpa using hzS)] with w hw
      have hw' : w ∉ S := by simpa using hw
      simp only [hw', ↓reduceIte]
    exact ((hev.differentiableAt_iff).mpr (hf z hz hzS)).differentiableWithinAt

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Bounds
section

namespace Azurite.Chudnovsky

open Complex Set Metric Filter Topology UpperHalfPlane

variable (τ : ℍ)

noncomputable def coB (z : ℂ) : ℝ := z.im / (τ : ℂ).im

noncomputable def coA (z : ℂ) : ℝ := z.re - coB τ z * (τ : ℂ).re

theorem im_ne_zero : (τ : ℂ).im ≠ 0 := ne_of_gt τ.im_pos

theorem coord_eq (z : ℂ) : z = coA τ z + coB τ z * τ := by
  have h := im_ne_zero τ
  apply Complex.ext
  · simp [coA, coB]
  · simp only [coB, add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
    field_simp

theorem coB_add_mul (x y : ℝ) : coB τ (x + y * τ) = y := by
  have h := im_ne_zero τ
  simp only [coB, add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
  field_simp

theorem coA_add_mul (x y : ℝ) : coA τ (x + y * τ) = x := by
  rw [coA, coB_add_mul]
  simp

theorem coB_sub (z w : ℂ) : coB τ (z - w) = coB τ z - coB τ w := by
  simp only [coB, sub_im]
  ring

theorem coA_sub (z w : ℂ) : coA τ (z - w) = coA τ z - coA τ w := by
  simp only [coA, coB_sub, sub_re]
  ring

theorem continuous_coB : Continuous (coB τ) := by
  unfold coB
  fun_prop

theorem continuous_coA : Continuous (coA τ) := by
  unfold coA
  have := continuous_coB τ
  fun_prop

variable {τ}

theorem norm_sq_coord (hn : ‖(τ : ℂ)‖ = 1) (a b : ℝ) :
    ‖(a : ℂ) + b * τ‖ ^ 2 = a ^ 2 + 2 * a * b * (τ : ℂ).re + b ^ 2 := by
  have h1 : (τ : ℂ).re ^ 2 + (τ : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (τ : ℂ)
    rw [hn, Complex.normSq_apply] at this
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im, zero_add]
  linear_combination b ^ 2 * h1

theorem abs_coA_le (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) (z : ℂ) :
    |coA τ z| ≤ 2 * ‖z‖ := by
  have h := norm_sq_coord hn (coA τ z) (coB τ z)
  rw [← coord_eq τ z] at h
  have hr2 : (τ : ℂ).re ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hr
    nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2 |> fun h' => abs_le.mpr ⟨?_, h'⟩
  all_goals nlinarith [sq_nonneg (coB τ z + (τ : ℂ).re * coA τ z), norm_nonneg z,
    sq_nonneg (coA τ z)]

theorem abs_coB_le (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) (z : ℂ) :
    |coB τ z| ≤ 2 * ‖z‖ := by
  have h := norm_sq_coord hn (coA τ z) (coB τ z)
  rw [← coord_eq τ z] at h
  have hr2 : (τ : ℂ).re ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hr
    nlinarith
  have hsq : coB τ z ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    nlinarith [sq_nonneg (coA τ z + (τ : ℂ).re * coB τ z), sq_nonneg (coB τ z)]
  exact abs_le_of_sq_le_sq hsq (by positivity)

theorem norm_le_coord (hn : ‖(τ : ℂ)‖ = 1) (z : ℂ) : ‖z‖ ≤ |coA τ z| + |coB τ z| := by
  conv_lhs => rw [coord_eq τ z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hn, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

variable (τ)

def Upar (K : ℕ) : Set ℂ := {z | |coA τ z| < K + 1 / 2 ∧ |coB τ z| < K + 1 / 2}

def Ucl (K : ℕ) : Set ℂ := {z | |coA τ z| ≤ K + 1 / 2 ∧ |coB τ z| ≤ K + 1 / 2}

theorem isOpen_Upar (K : ℕ) : IsOpen (Upar τ K) :=
  (isOpen_lt (continuous_abs.comp (continuous_coA τ)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_coB τ)) continuous_const)

theorem isClosed_Ucl (K : ℕ) : IsClosed (Ucl τ K) :=
  (isClosed_le (continuous_abs.comp (continuous_coA τ)) continuous_const).inter
    (isClosed_le (continuous_abs.comp (continuous_coB τ)) continuous_const)

theorem Upar_subset_Ucl (K : ℕ) : Upar τ K ⊆ Ucl τ K := fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem closure_Upar_subset (K : ℕ) : closure (Upar τ K) ⊆ Ucl τ K :=
  closure_minimal (Upar_subset_Ucl τ K) (isClosed_Ucl τ K)

variable {τ}

theorem norm_le_of_mem_Ucl (hn : ‖(τ : ℂ)‖ = 1) {K : ℕ} {z : ℂ} (hz : z ∈ Ucl τ K) :
    ‖z‖ ≤ 2 * K + 1 := by
  have := norm_le_coord hn z
  have h1 := hz.1
  have h2 := hz.2
  linarith

theorem isBounded_Upar (hn : ‖(τ : ℂ)‖ = 1) (K : ℕ) : Bornology.IsBounded (Upar τ K) :=
  (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * K + 1)).subset fun _ hz =>
    mem_closedBall_zero_iff.mpr (norm_le_of_mem_Ucl hn (Upar_subset_Ucl τ K hz))

theorem frontier_Upar {K : ℕ} {z : ℂ} (hz : z ∈ frontier (Upar τ K)) :
    z ∈ Ucl τ K ∧ (|coA τ z| = K + 1 / 2 ∨ |coB τ z| = K + 1 / 2) := by
  rw [frontier, (isOpen_Upar τ K).interior_eq] at hz
  have hcl := closure_Upar_subset τ K hz.1
  refine ⟨hcl, ?_⟩
  by_contra hne
  push Not at hne
  exact hz.2 ⟨lt_of_le_of_ne hcl.1 hne.1, lt_of_le_of_ne hcl.2 hne.2⟩

theorem mem_lattice_pairOf {z : ℂ} : z ∈ (pairOf τ).lattice ↔ ∃ m n : ℤ, z = m + n * τ := by
  rw [PeriodPair.mem_lattice]
  simp [eq_comm]

theorem half_le_abs_sub_int {x : ℝ} {K : ℕ} (hx : |x| = K + 1 / 2) (m : ℤ) :
    1 / 2 ≤ |x - m| := by
  rcases (abs_eq (by positivity)).mp hx with h | h
  · have h1 : (1 : ℝ) ≤ |((2 * (K : ℤ) + 1 - 2 * m : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega)
    have h2 : x - m = ((2 * (K : ℤ) + 1 - 2 * m : ℤ) : ℝ) / 2 := by
      rw [h]; push_cast; ring
    rw [h2, abs_div, abs_two]
    linarith
  · have h1 : (1 : ℝ) ≤ |((-(2 * (K : ℤ) + 1) - 2 * m : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega)
    have h2 : x - m = ((-(2 * (K : ℤ) + 1) - 2 * m : ℤ) : ℝ) / 2 := by
      rw [h]; push_cast; ring
    rw [h2, abs_div, abs_two]
    linarith

theorem far_of_frontier (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) {K : ℕ} {z : ℂ}
    (hz : z ∈ frontier (Upar τ K)) : ∀ l ∈ (pairOf τ).lattice, 1 / 4 ≤ ‖z - l‖ := by
  intro l hl
  obtain ⟨m, n, rfl⟩ := mem_lattice_pairOf.mp hl
  have hA : coA τ (z - (m + n * τ)) = coA τ z - m := by
    rw [coA_sub]
    have := coA_add_mul τ (m : ℝ) (n : ℝ)
    push_cast at this
    rw [this]
  have hB : coB τ (z - (m + n * τ)) = coB τ z - n := by
    rw [coB_sub]
    have := coB_add_mul τ (m : ℝ) (n : ℝ)
    push_cast at this
    rw [this]
  rcases (frontier_Upar hz).2 with h | h
  · have h1 := half_le_abs_sub_int h m
    have h2 := abs_coA_le hn hr (z - (m + n * τ))
    rw [hA] at h2
    linarith
  · have h1 := half_le_abs_sub_int h n
    have h2 := abs_coB_le hn hr (z - (m + n * τ))
    rw [hB] at h2
    linarith

theorem norm_ge_of_frontier (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) {K : ℕ} {z : ℂ}
    (hz : z ∈ frontier (Upar τ K)) : (K : ℝ) / 2 ≤ ‖z‖ := by
  rcases (frontier_Upar hz).2 with h | h
  · have := abs_coA_le hn hr z
    linarith
  · have := abs_coB_le hn hr z
    linarith

variable (τ)

noncomputable def latS (K : ℕ) : Finset ℂ :=
  ((Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K)).image
    fun x => (x.1 : ℂ) + x.2 * τ

theorem card_latS_le (K : ℕ) : (latS τ K).card ≤ (2 * K + 1) ^ 2 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc]
  have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [this]
  ring

variable {τ}

theorem latS_subset_lattice {K : ℕ} {s : ℂ} (hs : s ∈ latS τ K) : s ∈ (pairOf τ).lattice := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
  exact mem_lattice_pairOf.mpr ⟨x.1, x.2, rfl⟩

theorem norm_le_of_mem_latS (hn : ‖(τ : ℂ)‖ = 1) {K : ℕ} {s : ℂ} (hs : s ∈ latS τ K) :
    ‖s‖ ≤ 2 * K := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hn, mul_one, Complex.norm_intCast, Complex.norm_intCast]
  have h1 : |(x.1 : ℝ)| ≤ K := abs_le.mpr ⟨by exact_mod_cast hx.1.1, by exact_mod_cast hx.1.2⟩
  have h2 : |(x.2 : ℝ)| ≤ K := abs_le.mpr ⟨by exact_mod_cast hx.2.1, by exact_mod_cast hx.2.2⟩
  linarith

theorem mem_latS_of_mem_Ucl {K : ℕ} {l : ℂ} (hl : l ∈ (pairOf τ).lattice) (hU : l ∈ Ucl τ K) :
    l ∈ latS τ K := by
  obtain ⟨m, n, rfl⟩ := mem_lattice_pairOf.mp hl
  have hA : coA τ (m + n * τ) = m := by
    have := coA_add_mul τ (m : ℝ) (n : ℝ)
    push_cast at this
    exact this
  have hB : coB τ (m + n * τ) = n := by
    have := coB_add_mul τ (m : ℝ) (n : ℝ)
    push_cast at this
    exact this
  have h1 := abs_le.mp hU.1
  have h2 := abs_le.mp hU.2
  rw [hA] at h1
  rw [hB] at h2
  have hint : ∀ j : ℤ, -((K : ℝ) + 1 / 2) ≤ j → (j : ℝ) ≤ K + 1 / 2 → -(K : ℤ) ≤ j ∧ j ≤ K := by
    intro j hj1 hj2
    constructor
    · have : ((-(K : ℤ) - 1 : ℤ) : ℝ) < j := by push_cast; linarith
      have : -(K : ℤ) - 1 < j := by exact_mod_cast this
      omega
    · have : (j : ℝ) < (K : ℤ) + 1 := by push_cast; linarith
      have : j < (K : ℤ) + 1 := by exact_mod_cast this
      omega
  refine Finset.mem_image.mpr ⟨(m, n), ?_, rfl⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨hint m h1.1 h1.2, hint n h2.1 h2.2⟩

theorem closure_Upar_subset_compl (K : ℕ) :
    closure (Upar τ K) ⊆ (((pairOf τ).lattice : Set ℂ) \ (latS τ K : Set ℂ))ᶜ := by
  intro z hz hmem
  exact hmem.2 (Finset.mem_coe.mpr (mem_latS_of_mem_Ucl hmem.1 (closure_Upar_subset τ K hz)))

variable (τ)

def Far (z : ℂ) : Prop := ∀ l ∈ (pairOf τ).lattice, 1 / 4 ≤ ‖z - l‖

variable {τ}

theorem Far.notMem {z : ℂ} (h : Far τ z) : z ∉ (pairOf τ).lattice := fun hz => by
  have := h z hz
  rw [sub_self, norm_zero] at this
  norm_num at this

theorem Far.sub_coe {z l : ℂ} (h : Far τ z) (hl : l ∈ (pairOf τ).lattice) : Far τ (z - l) :=
  fun l' hl' => by
    rw [sub_sub]
    exact h _ (add_mem hl hl')

variable (τ)

def fundFar : Set ℂ := Ucl τ 0 ∩ {z | Far τ z}

noncomputable def nearest (z : ℂ) : ℂ := (round (coA τ z) : ℤ) + (round (coB τ z) : ℤ) * τ

theorem nearest_mem (z : ℂ) : nearest τ z ∈ (pairOf τ).lattice :=
  mem_lattice_pairOf.mpr ⟨_, _, rfl⟩

variable {τ}

theorem isCompact_fundFar (hn : ‖(τ : ℂ)‖ = 1) : IsCompact (fundFar τ) := by
  have hcl : IsClosed {z | Far τ z} := by
    have : {z | Far τ z} = ⋂ l ∈ ((pairOf τ).lattice : Set ℂ), {z : ℂ | 1 / 4 ≤ ‖z - l‖} := by
      ext z
      simp [Far]
    rw [this]
    exact isClosed_biInter fun l _ => isClosed_le continuous_const (by fun_prop)
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_Ucl τ 0).inter hcl) ?_
  exact (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * (0 : ℕ) + 1)).subset fun z hz =>
    mem_closedBall_zero_iff.mpr (norm_le_of_mem_Ucl hn hz.1)

theorem sub_nearest_mem {z : ℂ} (hz : Far τ z) : z - nearest τ z ∈ fundFar τ := by
  refine ⟨⟨?_, ?_⟩, hz.sub_coe (nearest_mem τ z)⟩
  · have h := coA_add_mul τ ((round (coA τ z) : ℤ) : ℝ) ((round (coB τ z) : ℤ) : ℝ)
    push_cast at h
    rw [coA_sub, nearest, h]
    simpa using abs_sub_round (coA τ z)
  · have h := coB_add_mul τ ((round (coA τ z) : ℤ) : ℝ) ((round (coB τ z) : ℤ) : ℝ)
    push_cast at h
    rw [coB_sub, nearest, h]
    simpa using abs_sub_round (coB τ z)

theorem fundFar_subset : fundFar τ ⊆ ((pairOf τ).lattice : Set ℂ)ᶜ := fun _ hz => hz.2.notMem

theorem exists_weierstrassP_bound (hn : ‖(τ : ℂ)‖ = 1) :
    ∃ C : ℝ, ∀ z, Far τ z → ‖(pairOf τ).weierstrassP z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_fundFar hn).exists_bound_of_continuousOn
    ((pairOf τ).differentiableOn_weierstrassP.continuousOn.mono fundFar_subset)
  refine ⟨C, fun z hz => ?_⟩
  have h := (pairOf τ).weierstrassP_add_coe (z - nearest τ z) ⟨_, nearest_mem τ z⟩
  simp only [sub_add_cancel] at h
  rw [h]
  exact hC _ (sub_nearest_mem hz)

theorem abs_round_le (x : ℝ) : |((round x : ℤ) : ℝ)| ≤ |x| + 1 / 2 := by
  have h := abs_sub_round x
  have h2 : |((round x : ℤ) : ℝ)| ≤ |x| + |x - round x| := by
    have := abs_sub_abs_le_abs_sub ((round x : ℤ) : ℝ) x
    rw [abs_sub_comm] at this
    linarith
  linarith

theorem exists_weierstrassZeta_bound (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, Far τ z → ‖weierstrassZeta (pairOf τ) z‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨C, hC⟩ := (isCompact_fundFar hn).exists_bound_of_continuousOn
    ((differentiableOn_weierstrassZeta (pairOf τ)).continuousOn.mono fundFar_subset)
  set η₁ := quasiPeriod (pairOf τ) 1 with hη₁
  set η₂ := quasiPeriod (pairOf τ) τ with hη₂
  refine ⟨|C| + 2 * (‖η₁‖ + ‖η₂‖), by positivity, fun z hz => ?_⟩
  have hmem := sub_nearest_mem hz
  have h := weierstrassZeta_add_coe (pairOf τ) ⟨_, nearest_mem τ z⟩ (fundFar_subset hmem)
  simp only [sub_add_cancel] at h
  have hq : quasiPeriod (pairOf τ) (nearest τ z)
      = (round (coA τ z) : ℤ) * η₁ + (round (coB τ z) : ℤ) * η₂ := by
    have := quasiPeriod_int_combo (pairOf τ) (round (coA τ z)) (round (coB τ z))
    simpa [nearest] using this
  rw [h, hq]
  have h1 : |((round (coA τ z) : ℤ) : ℝ)| ≤ 2 * ‖z‖ + 1 / 2 := by
    linarith [abs_round_le (coA τ z), abs_coA_le hn hr z]
  have h2 : |((round (coB τ z) : ℤ) : ℝ)| ≤ 2 * ‖z‖ + 1 / 2 := by
    linarith [abs_round_le (coB τ z), abs_coB_le hn hr z]
  have h0 : ‖weierstrassZeta (pairOf τ) (z - nearest τ z)‖ ≤ |C| :=
    (hC _ hmem).trans (le_abs_self C)
  have hz0 := norm_nonneg z
  calc ‖weierstrassZeta (pairOf τ) (z - nearest τ z)
        + ((round (coA τ z) : ℤ) * η₁ + (round (coB τ z) : ℤ) * η₂)‖
      ≤ |C| + (|((round (coA τ z) : ℤ) : ℝ)| * ‖η₁‖ + |((round (coB τ z) : ℤ) : ℝ)| * ‖η₂‖) := by
        refine (norm_add_le _ _).trans (add_le_add h0 ((norm_add_le _ _).trans ?_))
        rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    _ ≤ |C| + ((2 * ‖z‖ + 1 / 2) * ‖η₁‖ + (2 * ‖z‖ + 1 / 2) * ‖η₂‖) := by
        gcongr
    _ ≤ (|C| + 2 * (‖η₁‖ + ‖η₂‖)) * (1 + ‖z‖) := by
        nlinarith [abs_nonneg C, norm_nonneg η₁, norm_nonneg η₂]

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.AuxFunction
section

namespace Azurite.Chudnovsky

open Complex Set Metric Filter Topology UpperHalfPlane

variable (L : PeriodPair)

noncomputable def poleE (S : Finset ℂ) (z : ℂ) : ℂ := ∏ l ∈ S, (z - l)

theorem differentiable_poleE (S : Finset ℂ) : Differentiable ℂ (poleE S) := by
  unfold poleE
  fun_prop

theorem norm_poleE_le {S : Finset ℂ} {z : ℂ} {X : ℝ} (h : ∀ l ∈ S, ‖z - l‖ ≤ X) :
    ‖poleE S z‖ ≤ X ^ S.card := by
  rw [poleE, norm_prod]
  calc ∏ l ∈ S, ‖z - l‖ ≤ ∏ _l ∈ S, X :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) h
    _ = X ^ S.card := by rw [Finset.prod_const]

theorem le_norm_poleE {S : Finset ℂ} {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ l ∈ S, δ ≤ ‖z - l‖) :
    δ ^ S.card ≤ ‖poleE S z‖ := by
  rw [poleE, norm_prod]
  calc δ ^ S.card = ∏ _l ∈ S, δ := by rw [Finset.prod_const]
    _ ≤ ∏ l ∈ S, ‖z - l‖ := Finset.prod_le_prod (fun _ _ => hδ) h

theorem exists_pExt (S : Finset ℂ) (hS : ∀ s ∈ S, s ∈ L.lattice) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F ((L.lattice : Set ℂ) \ S)ᶜ ∧
      ∀ z, z ∉ L.lattice → F z = poleE S z ^ 2 * L.weierstrassP z := by
  classical
  have key : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F ((L.lattice : Set ℂ) \ S)ᶜ ∧
      ∀ z, z ∉ S → F z = poleE S z ^ 2 * L.weierstrassP z := by
    refine exists_extension (f := fun z => poleE S z ^ 2 * L.weierstrassP z) S ?_ ?_
    · intro z hzV hzS
      have hzL : z ∉ L.lattice := fun h => hzV ⟨h, by simpa using hzS⟩
      have h1 := L.differentiableOn_weierstrassP.differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hzL)
      have h2 := (differentiable_poleE S).differentiableAt (x := z)
      exact (h2.pow 2).mul h1
    · intro s hs
      refine ⟨fun z => poleE (S.erase s) z ^ 2
        * ((z - s) ^ 2 * (L.weierstrassPExcept s z - 1 / s ^ 2) + 1), ?_, ?_⟩
      · have h1 : DifferentiableAt ℂ (L.weierstrassPExcept s) s :=
          (L.differentiableOn_weierstrassPExcept s).differentiableAt
            (L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
        have h2 := (differentiable_poleE (S.erase s)).differentiableAt (x := s)
        fun_prop
      · refine eventually_nhdsWithin_of_forall fun z hz => ?_
        have hzs : z - s ≠ 0 := sub_ne_zero.mpr hz
        have hE : poleE S z = (z - s) * poleE (S.erase s) z :=
          (Finset.mul_prod_erase S (fun l => z - l) hs).symm
        have hP := L.weierstrassPExcept_add ⟨s, hS s hs⟩ z
        simp only at hP
        show poleE S z ^ 2 * L.weierstrassP z = _
        rw [hE, ← hP]
        field_simp
        ring
  obtain ⟨F, hF, hFeq⟩ := key
  exact ⟨F, hF, fun z hz => hFeq z fun h => hz (hS z h)⟩

theorem exists_qExt (S : Finset ℂ) (hS : ∀ s ∈ S, s ∈ L.lattice) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F ((L.lattice : Set ℂ) \ S)ᶜ ∧
      ∀ z, z ∉ L.lattice → F z = poleE S z * weierstrassZeta L z := by
  classical
  have key : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F ((L.lattice : Set ℂ) \ S)ᶜ ∧
      ∀ z, z ∉ S → F z = poleE S z * weierstrassZeta L z := by
    refine exists_extension (f := fun z => poleE S z * weierstrassZeta L z) S ?_ ?_
    · intro z hzV hzS
      have hzL : z ∉ L.lattice := fun h => hzV ⟨h, by simpa using hzS⟩
      have h1 := (differentiableOn_weierstrassZeta L).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hzL)
      have h2 := (differentiable_poleE S).differentiableAt (x := z)
      exact h2.mul h1
    · intro s hs
      refine ⟨fun z => poleE (S.erase s) z
        * ((z - s) * (zetaExcept L s z + 1 / s + z / s ^ 2) + 1), ?_, ?_⟩
      · have h1 : DifferentiableAt ℂ (zetaExcept L s) s :=
          (differentiableOn_zetaExcept L s).differentiableAt
            (L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
        have h2 := (differentiable_poleE (S.erase s)).differentiableAt (x := s)
        fun_prop
      · refine eventually_nhdsWithin_of_forall fun z hz => ?_
        have hzs : z - s ≠ 0 := sub_ne_zero.mpr hz
        have hE : poleE S z = (z - s) * poleE (S.erase s) z :=
          (Finset.mul_prod_erase S (fun l => z - l) hs).symm
        have hP := zetaExcept_add L ⟨s, hS s hs⟩ z
        simp only [zetaTerm] at hP
        show poleE S z * weierstrassZeta L z = _
        rw [hE, ← hP]
        field_simp
        ring
  obtain ⟨F, hF, hFeq⟩ := key
  exact ⟨F, hF, fun z hz => hFeq z fun h => hz (hS z h)⟩

noncomputable def PhiC (Lc : ℕ) (c : ℕ → ℕ → ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range Lc, ∑ j ∈ Finset.range Lc, ∑ k ∈ Finset.range Lc,
    c i j k * (2 * z) ^ i * L.weierstrassP z ^ j * (2 * weierstrassZeta L z) ^ k

theorem differentiableOn_PhiC (Lc : ℕ) (c : ℕ → ℕ → ℕ → ℂ) :
    DifferentiableOn ℂ (PhiC L Lc c) (L.lattice : Set ℂ)ᶜ := by
  have h1 := L.differentiableOn_weierstrassP
  have h2 := differentiableOn_weierstrassZeta L
  unfold PhiC
  fun_prop

theorem exists_psi (S : Finset ℂ) (hS : ∀ s ∈ S, s ∈ L.lattice) (Lc : ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ ((L.lattice : Set ℂ) \ S)ᶜ ∧
      ∀ z, z ∉ L.lattice → Ψ z = poleE S z ^ (3 * Lc) * PhiC L Lc c z := by
  obtain ⟨P, hP, hPeq⟩ := exists_pExt L S hS
  obtain ⟨Q, hQ, hQeq⟩ := exists_qExt L S hS
  have hE : DifferentiableOn ℂ (poleE S) ((L.lattice : Set ℂ) \ S)ᶜ :=
    (differentiable_poleE S).differentiableOn
  refine ⟨fun z => ∑ i ∈ Finset.range Lc, ∑ j ∈ Finset.range Lc, ∑ k ∈ Finset.range Lc,
    c i j k * (2 * z) ^ i * P z ^ j * (2 * Q z) ^ k * poleE S z ^ (3 * Lc - 2 * j - k), ?_, ?_⟩
  · fun_prop
  · intro z hz
    simp only [PhiC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => ?_
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have e : poleE S z ^ (3 * Lc)
        = poleE S z ^ (2 * j) * poleE S z ^ k * poleE S z ^ (3 * Lc - 2 * j - k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hPeq z hz, hQeq z hz, e, pow_mul]
    ring

theorem norm_PhiC_le (Lc : ℕ) (c : ℕ → ℕ → ℕ → ℂ) {A₀ X Y W : ℝ} (hA : ∀ i j k, ‖c i j k‖ ≤ A₀)
    {z : ℂ} (hX1 : 1 ≤ X) (hY1 : 1 ≤ Y) (hW1 : 1 ≤ W) (hX : ‖2 * z‖ ≤ X)
    (hY : ‖L.weierstrassP z‖ ≤ Y) (hW : ‖2 * weierstrassZeta L z‖ ≤ W) :
    ‖PhiC L Lc c z‖ ≤ Lc ^ 3 * (A₀ * (X * Y * W) ^ Lc) := by
  have hA0 : 0 ≤ A₀ := (norm_nonneg _).trans (hA 0 0 0)
  unfold PhiC
  calc _ ≤ ∑ _i ∈ Finset.range Lc, ∑ _j ∈ Finset.range Lc, ∑ _k ∈ Finset.range Lc,
        A₀ * (X * Y * W) ^ Lc := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)))
        have hi' := (Finset.mem_range.mp hi).le
        have hj' := (Finset.mem_range.mp hj).le
        have hk' := (Finset.mem_range.mp hk).le
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, mul_pow, mul_pow]
        have h1 : ‖2 * z‖ ^ i ≤ X ^ Lc :=
          (pow_le_pow_left₀ (norm_nonneg _) hX i).trans (pow_le_pow_right₀ hX1 hi')
        have h2 : ‖L.weierstrassP z‖ ^ j ≤ Y ^ Lc :=
          (pow_le_pow_left₀ (norm_nonneg _) hY j).trans (pow_le_pow_right₀ hY1 hj')
        have h3 : ‖2 * weierstrassZeta L z‖ ^ k ≤ W ^ Lc :=
          (pow_le_pow_left₀ (norm_nonneg _) hW k).trans (pow_le_pow_right₀ hW1 hk')
        calc ‖c i j k‖ * ‖2 * z‖ ^ i * ‖L.weierstrassP z‖ ^ j * ‖2 * weierstrassZeta L z‖ ^ k
            ≤ A₀ * X ^ Lc * Y ^ Lc * W ^ Lc := by gcongr; exact hA i j k
          _ = A₀ * (X ^ Lc * Y ^ Lc * W ^ Lc) := by ring
    _ = Lc ^ 3 * (A₀ * (X * Y * W) ^ Lc) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem order_psi {S : Finset ℂ} {Lc : ℕ} {c : ℕ → ℕ → ℕ → ℂ} {Ψ : ℂ → ℂ}
    (hΨ : ∀ z, z ∉ L.lattice → Ψ z = poleE S z ^ (3 * Lc) * PhiC L Lc c z) {b : ℂ}
    (hb : b ∉ L.lattice) {N : ℕ} (h : ∀ ν < N, iteratedDeriv ν (PhiC L Lc c) b = 0) :
    (N : ℕ∞) ≤ analyticOrderAt Ψ b := by
  have hU := L.isClosed_lattice.isOpen_compl.mem_nhds hb
  have hΦ : AnalyticAt ℂ (PhiC L Lc c) b := (differentiableOn_PhiC L Lc c).analyticAt hU
  have hE : AnalyticAt ℂ (fun z => poleE S z ^ (3 * Lc)) b :=
    ((differentiable_poleE S).pow _).analyticAt b
  have hev : Ψ =ᶠ[𝓝 b] (fun z => poleE S z ^ (3 * Lc)) * PhiC L Lc c := by
    filter_upwards [hU] with z hz
    exact hΨ z hz
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hE hΦ]
  exact le_add_left ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΦ).mpr h)

variable {τ : ℍ}

theorem schwarz_PhiC (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) {C₁ C₂ : ℝ}
    (hC₁ : ∀ z, Far τ z → ‖(pairOf τ).weierstrassP z‖ ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ z, Far τ z → ‖weierstrassZeta (pairOf τ) z‖ ≤ C₂ * (1 + ‖z‖)) (Lc : ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) {A₀ : ℝ} (hA : ∀ i j k, ‖c i j k‖ ≤ A₀) (Z : Finset ℂ) (N : ℕ)
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀)
    (hZ : ∀ b ∈ Z, b ∉ (pairOf τ).lattice ∧ ‖b‖ ≤ r₀ ∧
      ∀ ν < N, iteratedDeriv ν (PhiC (pairOf τ) Lc c) b = 0)
    (K : ℕ) (hK0 : 4 * r₀ + 1 ≤ K) (hK1 : 4 * r₁ ≤ K) {z : ℂ} (hz : Far τ z)
    (hzr : ‖z‖ ≤ r₁) :
    ‖PhiC (pairOf τ) Lc c z‖ * ((K : ℝ) / 4) ^ (N * Z.card)
      ≤ (r₀ + r₁) ^ (N * Z.card) * ((16 * (K : ℝ) + 4) ^ ((2 * K + 1) ^ 2 * (3 * Lc))
        * (Lc ^ 3 * (A₀ * ((4 * K + 2) * max 1 C₁ * max 1 (4 * C₂ * (K + 1))) ^ Lc))) := by
  set L := pairOf τ with hL
  set S := latS τ K with hSdef
  have hS : ∀ s ∈ S, s ∈ L.lattice := fun s hs => latS_subset_lattice hs
  obtain ⟨Ψ, hΨd, hΨeq⟩ := exists_psi L S hS Lc c
  have hA0 : 0 ≤ A₀ := (norm_nonneg _).trans (hA 0 0 0)
  have hK1' : (1 : ℝ) ≤ K := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) / 4 := by linarith
  have hr₁ : 0 ≤ r₁ := (norm_nonneg z).trans hzr
  set e := (2 * K + 1) ^ 2 * (3 * Lc) with he
  set B : ℝ := (4 * K + 2) * max 1 C₁ * max 1 (4 * C₂ * (K + 1)) with hB
  have hcard : S.card ≤ (2 * K + 1) ^ 2 := card_latS_le τ K
  
  have hM : ∀ w ∈ frontier (Upar τ K),
      ‖Ψ w‖ ≤ (4 * (K : ℝ) + 1) ^ e * (Lc ^ 3 * (A₀ * B ^ Lc)) := by
    intro w hw
    have hfar : Far τ w := far_of_frontier hn hr hw
    have hwn : ‖w‖ ≤ 2 * K + 1 := norm_le_of_mem_Ucl hn (frontier_Upar hw).1
    rw [hΨeq w hfar.notMem, norm_mul, norm_pow]
    have hE : ‖poleE S w‖ ≤ (4 * (K : ℝ) + 1) ^ (2 * K + 1) ^ 2 := by
      refine (norm_poleE_le (X := 4 * (K : ℝ) + 1) fun l hl => ?_).trans
        (pow_le_pow_right₀ (by linarith) hcard)
      have := norm_le_of_mem_latS hn hl
      linarith [norm_sub_le w l]
    have hΦ : ‖PhiC L Lc c w‖ ≤ Lc ^ 3 * (A₀ * B ^ Lc) := by
      refine norm_PhiC_le L Lc c hA (by linarith) (le_max_left _ _) (le_max_left _ _) ?_
        ((hC₁ w hfar).trans (le_max_right _ _)) ?_
      · rw [norm_mul, Complex.norm_ofNat]
        linarith
      · rw [norm_mul, Complex.norm_ofNat]
        refine le_trans ?_ (le_max_right _ _)
        have := hC₂ w hfar
        nlinarith
    calc ‖poleE S w‖ ^ (3 * Lc) * ‖PhiC L Lc c w‖
        ≤ ((4 * (K : ℝ) + 1) ^ (2 * K + 1) ^ 2) ^ (3 * Lc) * (Lc ^ 3 * (A₀ * B ^ Lc)) := by
          gcongr
      _ = (4 * (K : ℝ) + 1) ^ e * (Lc ^ 3 * (A₀ * B ^ Lc)) := by rw [← pow_mul]
  have hdist : ∀ w ∈ frontier (Upar τ K), ∀ b ∈ Z, (K : ℝ) / 4 ≤ ‖w - b‖ := by
    intro w hw b hb
    have h1 := norm_ge_of_frontier hn hr hw
    have h2 := (hZ b hb).2.1
    have h3 := norm_sub_norm_le w b
    linarith
  have hzU : z ∈ closure (Upar τ K) := by
    refine subset_closure ⟨?_, ?_⟩
    · have := abs_coA_le hn hr z
      linarith
    · have := abs_coB_le hn hr z
      linarith
  have hsch := norm_le_of_zeros_finset (isBounded_Upar hn K) L.isOpen_compl_lattice_sdiff
    (closure_Upar_subset_compl K) hΨd Z N (fun b hb h => (hZ b hb).1 h.1)
    (fun b hb => order_psi L hΨeq (hZ b hb).1 (hZ b hb).2.2) hKpos hM hdist hzU
  
  have hprod : (∏ b ∈ Z, ‖z - b‖) ^ N ≤ (r₀ + r₁) ^ (N * Z.card) := by
    rw [mul_comm N, pow_mul]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_ N
    calc ∏ b ∈ Z, ‖z - b‖ ≤ ∏ _b ∈ Z, (r₀ + r₁) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b hb => by
            have := (hZ b hb).2.1
            linarith [norm_sub_le z b]
      _ = (r₀ + r₁) ^ Z.card := by rw [Finset.prod_const]
  have hElow : ((1 : ℝ) / 4) ^ e ≤ ‖poleE S z‖ ^ (3 * Lc) := by
    have h1 : ((1 : ℝ) / 4) ^ S.card ≤ ‖poleE S z‖ :=
      le_norm_poleE (by norm_num) fun l hl => hz l (hS l hl)
    have h2 : ((1 : ℝ) / 4) ^ (2 * K + 1) ^ 2 ≤ (1 / 4) ^ S.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    calc ((1 : ℝ) / 4) ^ e = (((1 : ℝ) / 4) ^ (2 * K + 1) ^ 2) ^ (3 * Lc) := by rw [← pow_mul]
      _ ≤ ‖poleE S z‖ ^ (3 * Lc) := pow_le_pow_left₀ (by positivity) (h2.trans h1) _
  rw [hΨeq z hz.notMem, norm_mul, norm_pow] at hsch
  have hM0 : 0 ≤ (4 * (K : ℝ) + 1) ^ e * (Lc ^ 3 * (A₀ * B ^ Lc)) := by positivity
  have h4 : (0 : ℝ) < (4 : ℝ) ^ e := by positivity
  have key : (1 / 4 : ℝ) ^ e * (‖PhiC L Lc c z‖ * ((K : ℝ) / 4) ^ (N * Z.card))
      ≤ (r₀ + r₁) ^ (N * Z.card) * ((4 * (K : ℝ) + 1) ^ e * (Lc ^ 3 * (A₀ * B ^ Lc))) := by
    calc (1 / 4 : ℝ) ^ e * (‖PhiC L Lc c z‖ * ((K : ℝ) / 4) ^ (N * Z.card))
        ≤ ‖poleE S z‖ ^ (3 * Lc) * (‖PhiC L Lc c z‖ * ((K : ℝ) / 4) ^ (N * Z.card)) :=
          mul_le_mul_of_nonneg_right hElow (by positivity)
      _ = ‖poleE S z‖ ^ (3 * Lc) * ‖PhiC L Lc c z‖ * ((K : ℝ) / 4) ^ (N * Z.card) := by ring
      _ ≤ (∏ b ∈ Z, ‖z - b‖) ^ N * ((4 * (K : ℝ) + 1) ^ e * (Lc ^ 3 * (A₀ * B ^ Lc))) := hsch
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod hM0
  have h16 : (16 * (K : ℝ) + 4) ^ e = 4 ^ e * (4 * (K : ℝ) + 1) ^ e := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h16]
  have hquarter : (1 / 4 : ℝ) ^ e * 4 ^ e = 1 := by
    rw [← mul_pow]
    norm_num
  calc ‖PhiC L Lc c z‖ * ((K : ℝ) / 4) ^ (N * Z.card)
      = 4 ^ e * ((1 / 4 : ℝ) ^ e * (‖PhiC L Lc c z‖ * ((K : ℝ) / 4) ^ (N * Z.card))) := by
        rw [← mul_assoc, mul_comm ((4 : ℝ) ^ e), hquarter, one_mul]
    _ ≤ 4 ^ e * ((r₀ + r₁) ^ (N * Z.card)
          * ((4 * (K : ℝ) + 1) ^ e * (Lc ^ 3 * (A₀ * B ^ Lc)))) :=
        mul_le_mul_of_nonneg_left key h4.le
    _ = _ := by ring

theorem half_far (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) (m n : ℤ) :
    ∀ l ∈ (pairOf τ).lattice, 3 / 8 ≤ ‖(1 / 2 + m + n * τ : ℂ) - l‖ := by
  intro l hl
  obtain ⟨m', n', rfl⟩ := mem_lattice_pairOf.mp hl
  have hr2 : (τ : ℂ).re ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hr
    nlinarith
  set a : ℝ := 1 / 2 + (m - m') with ha
  set b : ℝ := n - n' with hb
  have heq : (1 / 2 + m + n * τ : ℂ) - (m' + n' * τ) = (a : ℂ) + b * τ := by
    rw [ha, hb]
    push_cast
    ring
  have hsq := norm_sq_coord hn a b
  have ha2 : 1 / 4 ≤ a ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((1 + 2 * (m - m') : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (1 + 2 * (m - m')) ^ 2 := by
        have h0 : (1 + 2 * (m - m') : ℤ) ≠ 0 := by omega
        have := Int.one_le_abs h0
        nlinarith [sq_abs (1 + 2 * (m - m') : ℤ), abs_nonneg (1 + 2 * (m - m') : ℤ)]
      exact_mod_cast this
    have h2 : ((1 + 2 * (m - m') : ℤ) : ℝ) = 2 * a := by
      rw [ha]
      push_cast
      ring
    rw [h2] at h1
    nlinarith
  rw [heq]
  by_contra hlt
  push Not at hlt
  have h0 := norm_nonneg ((a : ℂ) + b * τ)
  have : ‖(a : ℂ) + b * τ‖ ^ 2 < (3 / 8) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (b + (τ : ℂ).re * a), sq_nonneg a]

theorem far_of_near {w z : ℂ} (hw : ∀ l ∈ (pairOf τ).lattice, 3 / 8 ≤ ‖w - l‖)
    (hz : ‖z - w‖ ≤ 1 / 8) : Far τ z := fun l hl => by
  have h1 := hw l hl
  have h2 : ‖w - l‖ ≤ ‖z - l‖ + ‖z - w‖ := by
    have := norm_sub_le (z - l) (z - w)
    rwa [sub_sub_sub_cancel_left] at this
  linarith

theorem cauchy_PhiC (hn : ‖(τ : ℂ)‖ = 1) (hr : |(τ : ℂ).re| ≤ 1 / 2) {C₁ C₂ : ℝ}
    (hC₁ : ∀ z, Far τ z → ‖(pairOf τ).weierstrassP z‖ ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ z, Far τ z → ‖weierstrassZeta (pairOf τ) z‖ ≤ C₂ * (1 + ‖z‖)) (Lc : ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) {A₀ : ℝ} (hA : ∀ i j k, ‖c i j k‖ ≤ A₀) (Z : Finset ℂ) (N : ℕ)
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀)
    (hZ : ∀ b ∈ Z, b ∉ (pairOf τ).lattice ∧ ‖b‖ ≤ r₀ ∧
      ∀ ν < N, iteratedDeriv ν (PhiC (pairOf τ) Lc c) b = 0)
    (K : ℕ) (hK0 : 4 * r₀ + 1 ≤ K) (hK1 : 4 * r₁ ≤ K) {w : ℂ}
    (hw : ∀ l ∈ (pairOf τ).lattice, 3 / 8 ≤ ‖w - l‖) (hwr : ‖w‖ + 1 / 8 ≤ r₁) (n : ℕ) :
    ‖iteratedDeriv n (PhiC (pairOf τ) Lc c) w‖ * ((K : ℝ) / 4) ^ (N * Z.card)
      ≤ n.factorial * 8 ^ n * ((r₀ + r₁) ^ (N * Z.card)
        * ((16 * (K : ℝ) + 4) ^ ((2 * K + 1) ^ 2 * (3 * Lc))
        * (Lc ^ 3 * (A₀ * ((4 * K + 2) * max 1 C₁ * max 1 (4 * C₂ * (K + 1))) ^ Lc)))) := by
  set G : ℝ := (r₀ + r₁) ^ (N * Z.card) * ((16 * (K : ℝ) + 4) ^ ((2 * K + 1) ^ 2 * (3 * Lc))
        * (Lc ^ 3 * (A₀ * ((4 * K + 2) * max 1 C₁ * max 1 (4 * C₂ * (K + 1))) ^ Lc))) with hG
  have hKpos : (0 : ℝ) < (K : ℝ) / 4 := by linarith
  have hd : (0 : ℝ) < ((K : ℝ) / 4) ^ (N * Z.card) := by positivity
  have hsph : ∀ z ∈ sphere w (1 / 8 : ℝ),
      ‖PhiC (pairOf τ) Lc c z‖ ≤ G / ((K : ℝ) / 4) ^ (N * Z.card) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hfar : Far τ z := far_of_near hw hz.le
    have hzr : ‖z‖ ≤ r₁ := by
      have := norm_sub_norm_le z w
      linarith
    rw [le_div_iff₀ hd]
    exact schwarz_PhiC hn hr hC₁ hC₂0 hC₂ Lc c hA Z N hr₀ hZ K hK0 hK1 hfar hzr
  have hsub : closedBall w (1 / 8 : ℝ) ⊆ ((pairOf τ).lattice : Set ℂ)ᶜ := fun z hz =>
    (far_of_near hw (mem_closedBall_iff_norm.mp hz)).notMem
  have hdc : DiffContOnCl ℂ (PhiC (pairOf τ) Lc c) (ball w (1 / 8 : ℝ)) :=
    ⟨(differentiableOn_PhiC _ Lc c).mono (ball_subset_closedBall.trans hsub),
      (differentiableOn_PhiC _ Lc c).continuousOn.mono
        (closure_ball_subset_closedBall.trans hsub)⟩
  have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hdc hsph
  calc ‖iteratedDeriv n (PhiC (pairOf τ) Lc c) w‖ * ((K : ℝ) / 4) ^ (N * Z.card)
      ≤ n.factorial * (G / ((K : ℝ) / 4) ^ (N * Z.card)) / (1 / 8) ^ n
        * ((K : ℝ) / 4) ^ (N * Z.card) := mul_le_mul_of_nonneg_right hc hd.le
    _ = n.factorial * 8 ^ n * G := by
        have h8 : ((1 : ℝ) / 8) ^ n * 8 ^ n = 1 := by
          rw [← mul_pow]
          norm_num
        have h8' : (1 : ℝ) / (1 / 8) ^ n = 8 ^ n := by
          rw [one_div_pow, one_div_one_div]
        have hne := hd.ne'
        rw [div_eq_mul_one_div _ (((1 : ℝ) / 8) ^ n), h8']
        field_simp

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Derivation
section

namespace Azurite.Chudnovsky

open MvPolynomial

section ml1

variable {σ : Type*}

noncomputable def ml1 (p : MvPolynomial σ ℤ) : ℝ := ∑ s ∈ p.support, |((p.coeff s : ℤ) : ℝ)|

theorem ml1_nonneg (p : MvPolynomial σ ℤ) : 0 ≤ ml1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem ml1_eq_sum_of_subset {p : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    ml1 p = ∑ s ∈ S, |((p.coeff s : ℤ) : ℝ)| := by
  refine Finset.sum_subset h fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs]
  simp

@[simp] theorem ml1_zero : ml1 (0 : MvPolynomial σ ℤ) = 0 := by simp [ml1]

theorem ml1_add_le (p q : MvPolynomial σ ℤ) : ml1 (p + q) ≤ ml1 p + ml1 q := by
  classical
  rw [ml1_eq_sum_of_subset (MvPolynomial.support_add (p := p) (q := q)),
    ml1_eq_sum_of_subset (Finset.subset_union_left (s₂ := q.support)),
    ml1_eq_sum_of_subset (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [MvPolynomial.coeff_add]
  push_cast
  exact abs_add_le _ _

theorem ml1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ml1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ml1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ml1_add_le _ _).trans (by gcongr)

theorem ml1_monomial_le (s : σ →₀ ℕ) (a : ℤ) : ml1 (monomial s a) ≤ |(a : ℝ)| := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · simp [ml1, support_monomial, ha]

theorem ml1_mul_le (p q : MvPolynomial σ ℤ) : ml1 (p * q) ≤ ml1 p * ml1 q := by
  classical
  calc ml1 (p * q)
      = ml1 (∑ s ∈ p.support, ∑ t ∈ q.support, monomial (s + t) (p.coeff s * q.coeff t)) := by
        conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
        simp only [MvPolynomial.monomial_mul]
    _ ≤ ∑ s ∈ p.support, ∑ t ∈ q.support, |((p.coeff s : ℤ) : ℝ)| * |((q.coeff t : ℤ) : ℝ)| := by
        refine (ml1_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (ml1_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (ml1_monomial_le _ _).trans (le_of_eq ?_)
        push_cast
        exact abs_mul _ _
    _ = ml1 p * ml1 q := by rw [ml1, ml1, Finset.sum_mul_sum]

theorem ml1_smul_le (a : ℤ) (p : MvPolynomial σ ℤ) : ml1 (a • p) ≤ |(a : ℝ)| * ml1 p := by
  rw [← C_mul']
  refine (ml1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (ml1_nonneg p))
  exact ml1_monomial_le 0 a

def mdeg (s : σ →₀ ℕ) : ℕ := s.sum fun _ e => e

theorem mdeg_le_totalDegree {p : MvPolynomial σ ℤ} {s : σ →₀ ℕ} (h : s ∈ p.support) :
    mdeg s ≤ p.totalDegree := le_totalDegree h

theorem mdeg_sub_single [DecidableEq σ] {s : σ →₀ ℕ} {i : σ} (hi : i ∈ s.support) :
    mdeg (s - Finsupp.single i 1) + 1 = mdeg s := by
  have h1 : Finsupp.single i 1 ≤ s := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h2 : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le h1).symm
  conv_rhs => rw [h2]
  unfold mdeg
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

variable (f : σ → MvPolynomial σ ℤ)

theorem totalDegree_mkDerivation_le (hf : ∀ i, (f i).totalDegree ≤ 2) (p : MvPolynomial σ ℤ) :
    (mkDerivation ℤ f p).totalDegree ≤ p.totalDegree + 1 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [mkDerivation_monomial]
  refine (totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (monomial (s - Finsupp.single i 1) ((s i : ℕ) : ℤ)).totalDegree
      ≤ mdeg (s - Finsupp.single i 1) := totalDegree_monomial_le _ _
  have h2 := mdeg_sub_single hi
  have h3 := mdeg_le_totalDegree hs
  have h4 := hf i
  omega

theorem ml1_mkDerivation_le {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, ml1 (f i) ≤ K)
    (p : MvPolynomial σ ℤ) : ml1 (mkDerivation ℤ f p) ≤ K * p.totalDegree * ml1 p := by
  classical
  have hmono : ∀ s ∈ p.support, ml1 (mkDerivation ℤ f (monomial s (p.coeff s)))
      ≤ K * p.totalDegree * |((p.coeff s : ℤ) : ℝ)| := by
    intro s hs
    rw [mkDerivation_monomial]
    refine (ml1_smul_le _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [Finsupp.sum]
    refine (ml1_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ s.support,
        ml1 (monomial (s - Finsupp.single i 1) ((s i : ℕ) : ℤ) • f i) ≤ K * (s i : ℕ) := by
      intro i _
      rw [smul_eq_mul, mul_comm K]
      refine (ml1_mul_le _ _).trans (mul_le_mul ?_ (hf i) (ml1_nonneg _) (by positivity))
      refine (ml1_monomial_le _ _).trans (le_of_eq ?_)
      push_cast
      exact abs_of_nonneg (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have := mdeg_le_totalDegree hs
    unfold mdeg at this
    rw [Finsupp.sum] at this
    exact_mod_cast this
  conv_lhs => rw [p.as_sum, map_sum]
  refine (ml1_sum_le _ _).trans ((Finset.sum_le_sum hmono).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, ml1]

variable {f}

theorem totalDegree_iterate_le (hf : ∀ i, (f i).totalDegree ≤ 2) (p : MvPolynomial σ ℤ)
    (n : ℕ) : ((mkDerivation ℤ f)^[n] p).totalDegree ≤ p.totalDegree + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := totalDegree_mkDerivation_le f hf ((mkDerivation ℤ f)^[n] p)
    omega

theorem ml1_iterate_le {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, ml1 (f i) ≤ K)
    (hf2 : ∀ i, (f i).totalDegree ≤ 2) (p : MvPolynomial σ ℤ) (n : ℕ) :
    ml1 ((mkDerivation ℤ f)^[n] p) ≤ (K * (p.totalDegree + n : ℕ)) ^ n * ml1 p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (ml1_mkDerivation_le f hK hf _).trans ?_
    have hdeg := totalDegree_iterate_le hf2 p n
    have h1 : K * (((mkDerivation ℤ f)^[n] p).totalDegree : ℝ)
        ≤ K * (p.totalDegree + (n + 1) : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg.trans (by omega)) hK
    have h2 : (K * (p.totalDegree + n : ℕ)) ^ n ≤ (K * (p.totalDegree + (n + 1) : ℕ)) ^ n :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hK) _
    calc K * ((mkDerivation ℤ f)^[n] p).totalDegree * ml1 ((mkDerivation ℤ f)^[n] p)
        ≤ K * (p.totalDegree + (n + 1) : ℕ) * ((K * (p.totalDegree + (n + 1) : ℕ)) ^ n * ml1 p) :=
          mul_le_mul h1 (ih.trans (mul_le_mul_of_nonneg_right h2 (ml1_nonneg p)))
            (ml1_nonneg _) (by positivity)
      _ = (K * (p.totalDegree + (n + 1) : ℕ)) ^ (n + 1) * ml1 p := by ring

end ml1

noncomputable def dGen (c : ℤ) : Fin 6 → MvPolynomial (Fin 6) ℤ :=
  ![C 2, X 2, monomial (Finsupp.single 1 2) 6 + monomial (Finsupp.single 4 2) (-c),
    monomial (Finsupp.single 1 1) (-2), 0, 0]

noncomputable def dD (c : ℤ) :
    Derivation ℤ (MvPolynomial (Fin 6) ℤ) (MvPolynomial (Fin 6) ℤ) := mkDerivation ℤ (dGen c)

theorem totalDegree_dGen_le (c : ℤ) (i : Fin 6) : (dGen c i).totalDegree ≤ 2 := by
  have hm : ∀ (j : Fin 6) (k : ℕ) (a : ℤ), k ≤ 2 →
      (monomial (Finsupp.single j k) a).totalDegree ≤ 2 := fun j k a hk =>
    (totalDegree_monomial_le _ _).trans (by rw [Finsupp.sum_single_index rfl]; exact hk)
  fin_cases i
  · show (C 2 : MvPolynomial (Fin 6) ℤ).totalDegree ≤ 2
    rw [totalDegree_C]; omega
  · show (X 2 : MvPolynomial (Fin 6) ℤ).totalDegree ≤ 2
    rw [totalDegree_X]; omega
  · exact (totalDegree_add _ _).trans (max_le (hm _ _ _ le_rfl) (hm _ _ _ le_rfl))
  · exact hm _ _ _ (by omega)
  · show (0 : MvPolynomial (Fin 6) ℤ).totalDegree ≤ 2
    simp
  · show (0 : MvPolynomial (Fin 6) ℤ).totalDegree ≤ 2
    simp

theorem ml1_dGen_le {c : ℤ} (hc : |c| ≤ 2) (i : Fin 6) : ml1 (dGen c i) ≤ 8 := by
  have hc' : |(c : ℝ)| ≤ 2 := by exact_mod_cast hc
  fin_cases i
  · exact (ml1_monomial_le 0 2).trans (by norm_num)
  · exact (ml1_monomial_le (Finsupp.single 2 1) 1).trans (by norm_num)
  · refine (ml1_add_le _ _).trans ?_
    have h1 := ml1_monomial_le (Finsupp.single (1 : Fin 6) 2) 6
    have h2 := ml1_monomial_le (Finsupp.single (4 : Fin 6) 2) (-c)
    push_cast at h1 h2
    rw [abs_neg] at h2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h1
    linarith
  · refine (ml1_monomial_le _ _).trans ?_
    push_cast
    rw [abs_neg]
    norm_num
  · show ml1 (0 : MvPolynomial (Fin 6) ℤ) ≤ 8
    simp
  · show ml1 (0 : MvPolynomial (Fin 6) ℤ) ≤ 8
    simp

theorem totalDegree_dD_iterate_le (c : ℤ) (p : MvPolynomial (Fin 6) ℤ) (n : ℕ) :
    ((dD c)^[n] p).totalDegree ≤ p.totalDegree + n :=
  totalDegree_iterate_le (totalDegree_dGen_le c) p n

theorem ml1_dD_iterate_le {c : ℤ} (hc : |c| ≤ 2) (p : MvPolynomial (Fin 6) ℤ) (n : ℕ) :
    ml1 ((dD c)^[n] p) ≤ (8 * (p.totalDegree + n : ℕ)) ^ n * ml1 p :=
  ml1_iterate_le (by norm_num) (ml1_dGen_le hc) (totalDegree_dGen_le c) p n

variable (L : PeriodPair)

noncomputable def pt (e ϖ z : ℂ) : Fin 6 → ℂ :=
  ![2 * z, L.weierstrassP z, L.derivWeierstrassP z, 2 * weierstrassZeta L z, e, ϖ]

variable {L} {e ϖ : ℂ} {c : ℤ}

theorem hasDerivAt_pt (hg : L.g₂ = 2 * c * e ^ 2) {z : ℂ} (hz : z ∉ L.lattice) (i : Fin 6) :
    HasDerivAt (fun w => pt L e ϖ w i) (aeval (pt L e ϖ z) (dGen c i)) z := by
  have hU := (isOpen_compl_lattice L).mem_nhds hz
  fin_cases i
  · show HasDerivAt (fun w => 2 * w) (aeval (pt L e ϖ z) (C 2)) z
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  · show HasDerivAt L.weierstrassP (aeval (pt L e ϖ z) (X 2)) z
    have h := (L.differentiableOn_weierstrassP.differentiableAt hU).hasDerivAt
    rw [L.deriv_weierstrassP] at h
    simpa [pt] using h
  · show HasDerivAt L.derivWeierstrassP (aeval (pt L e ϖ z)
      (monomial (Finsupp.single 1 2) 6 + monomial (Finsupp.single 4 2) (-c))) z
    have h := (L.differentiableOn_derivWeierstrassP.differentiableAt hU).hasDerivAt
    rw [deriv_derivWeierstrassP L hz, hg] at h
    refine h.congr_deriv ?_
    simp [pt, aeval_monomial]
    ring
  · show HasDerivAt (fun w => 2 * weierstrassZeta L w) (aeval (pt L e ϖ z)
      (monomial (Finsupp.single 1 1) (-2))) z
    refine ((hasDerivAt_weierstrassZeta L hz).const_mul (2 : ℂ)).congr_deriv ?_
    simp [pt, aeval_monomial]
  · show HasDerivAt (fun _ => e) (aeval (pt L e ϖ z) (0 : MvPolynomial (Fin 6) ℤ)) z
    simpa using hasDerivAt_const z e
  · show HasDerivAt (fun _ => ϖ) (aeval (pt L e ϖ z) (0 : MvPolynomial (Fin 6) ℤ)) z
    simpa using hasDerivAt_const z ϖ

theorem hasDerivAt_aeval (hg : L.g₂ = 2 * c * e ^ 2) {z : ℂ} (hz : z ∉ L.lattice)
    (Q : MvPolynomial (Fin 6) ℤ) :
    HasDerivAt (fun w => aeval (pt L e ϖ w) Q) (aeval (pt L e ϖ z) (dD c Q)) z := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have h0 : dD c (C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (dD c).map_algebraMap a
    rw [h0, map_zero]
    simpa using hasDerivAt_const z ((a : ℂ))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hasDerivAt_pt (ϖ := ϖ) hg hz i)
    have hD : dD c (X i) = dGen c i := mkDerivation_X _ _ _
    simp only [map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul, hD]
    exact h.congr_deriv (by ring)

theorem iteratedDeriv_aeval (hg : L.g₂ = 2 * c * e ^ 2) (Q : MvPolynomial (Fin 6) ℤ) (n : ℕ)
    {z : ℂ} (hz : z ∉ L.lattice) :
    iteratedDeriv n (fun w => aeval (pt L e ϖ w) Q) z = aeval (pt L e ϖ z) ((dD c)^[n] Q) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv n (fun w => aeval (pt L e ϖ w) Q)
        =ᶠ[nhds z] fun w => aeval (pt L e ϖ w) ((dD c)^[n] Q) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_aeval hg hz _).deriv

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Feldman.Interpolation
section

namespace Azurite.Feldman

open Polynomial Finset

noncomputable def l1 (P : ℂ[X]) : ℝ := ∑ i ∈ P.support, ‖P.coeff i‖

theorem l1_nonneg (P : ℂ[X]) : 0 ≤ l1 P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem l1_eq_sum_range {P : ℂ[X]} {n : ℕ} (h : P.natDegree < n) :
    l1 P = ∑ i ∈ range n, ‖P.coeff i‖ := by
  unfold l1
  refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · exact mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt h)
  · rw [notMem_support_iff.mp hi, norm_zero]

theorem norm_coeff_le_l1 (P : ℂ[X]) (i : ℕ) : ‖P.coeff i‖ ≤ l1 P := by
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ‖P.coeff i‖) (fun _ _ => norm_nonneg _) hi
  · rw [notMem_support_iff.mp hi, norm_zero]
    exact l1_nonneg P

theorem l1_zero : l1 0 = 0 := by simp [l1]

theorem l1_add_le (P Q : ℂ[X]) : l1 (P + Q) ≤ l1 P + l1 Q := by
  set n := max P.natDegree Q.natDegree + 1 with hn
  have h1 : P.natDegree < n := by omega
  have h2 : Q.natDegree < n := by omega
  have h3 : (P + Q).natDegree < n := (natDegree_add_le P Q).trans_lt (by omega)
  rw [l1_eq_sum_range h1, l1_eq_sum_range h2, l1_eq_sum_range h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [coeff_add]
    exact norm_add_le _ _

theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (by linarith)

theorem l1_C_mul (c : ℂ) (P : ℂ[X]) : l1 (C c * P) = ‖c‖ * l1 P := by
  have h1 : (C c * P).natDegree < P.natDegree + 1 :=
    (natDegree_C_mul_le c P).trans_lt (Nat.lt_succ_self _)
  rw [l1_eq_sum_range h1, l1_eq_sum_range (Nat.lt_succ_self _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, norm_mul]

theorem l1_smul (c : ℂ) (P : ℂ[X]) : l1 (c • P) = ‖c‖ * l1 P := by
  rw [smul_eq_C_mul, l1_C_mul]

theorem l1_X_pow_mul (n : ℕ) (P : ℂ[X]) : l1 (X ^ n * P) = l1 P := by
  have h1 : (X ^ n * P).natDegree < n + (P.natDegree + 1) := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    omega
  rw [l1_eq_sum_range h1, l1_eq_sum_range (Nat.lt_succ_self _), Finset.sum_range_add]
  have h0 : ∑ i ∈ range n, ‖(X ^ n * P).coeff i‖ = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [coeff_X_pow_mul', if_neg (by have := mem_range.mp hi; omega), norm_zero]
  rw [h0, zero_add]
  exact Finset.sum_congr rfl fun i _ => by
    rw [coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem l1_mul_le (P Q : ℂ[X]) : l1 (P * Q) ≤ l1 P * l1 Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (l1_sum_le _ _).trans ?_
  unfold l1
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc]
  exact (l1_C_mul _ _).trans (by rw [l1_X_pow_mul]; rfl)

theorem l1_one : l1 (1 : ℂ[X]) = 1 := by
  rw [l1_eq_sum_range (n := 1) (by simp)]
  simp

theorem l1_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    l1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))

theorem l1_X_sub_C_le (b : ℂ) : l1 (X - C b) ≤ 1 + ‖b‖ := by
  rw [l1_eq_sum_range (n := 2) (by rw [natDegree_X_sub_C]; omega)]
  simp [Finset.sum_range_succ, coeff_X, coeff_C]
  linarith

theorem l1_derivative_le {P : ℂ[X]} {n : ℕ} (h : P.natDegree ≤ n) :
    l1 (derivative P) ≤ n * l1 P := by
  have h1 : (derivative P).natDegree < n + 1 :=
    (natDegree_derivative_le P).trans_lt (by omega)
  rw [l1_eq_sum_range h1, l1_eq_sum_range (n := n + 1 + 1) (by omega), Finset.mul_sum,
    Finset.sum_range_succ' _ (n + 1)]
  have hstep : ∑ i ∈ range (n + 1), ‖(derivative P).coeff i‖
      ≤ ∑ i ∈ range (n + 1), (n : ℝ) * ‖P.coeff (i + 1)‖ := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [coeff_derivative, norm_mul, mul_comm]
    by_cases hi' : i + 1 ≤ n
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast hi'
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have : 0 ≤ (n : ℝ) * ‖P.coeff 0‖ := by positivity
  linarith

theorem l1_le_l1_comp {P : ℂ[X]} {c : ℂ} (hc : 1 ≤ ‖c‖) : l1 P ≤ l1 (P.comp (C c * X)) := by
  have h1 : (P.comp (C c * X)).natDegree < P.natDegree + 1 := by
    refine natDegree_comp_le.trans_lt ?_
    have : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    calc P.natDegree * (C c * X).natDegree ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ this
      _ < P.natDegree + 1 := by omega
  rw [l1_eq_sum_range h1, l1_eq_sum_range (Nat.lt_succ_self _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [comp_C_mul_X_coeff, norm_mul, norm_pow]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hc)

theorem prod_erase_weight (x : ℕ) : ∀ m, x + 1 ≤ m →
    ∏ j ∈ (range m).erase x, ((1 + j : ℝ) / |(x : ℝ) - j|) = (m.choose (x + 1) : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have he : (range (x + 1)).erase x = range x := by
      rw [range_add_one, erase_insert (by simp)]
    rw [he, Nat.choose_self, Nat.cast_one, Finset.prod_div_distrib]
    have hnum : ∏ j ∈ range x, (1 + j : ℝ) = ∏ j ∈ range x, |(x : ℝ) - j| := by
      rw [← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [abs_of_nonneg (by
        have : (j : ℝ) ≤ x := by exact_mod_cast hj'.le
        linarith), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hnum]
    refine div_self (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hj' := mem_range.mp hj
    have : (j : ℝ) < x := by exact_mod_cast hj'
    exact abs_ne_zero.mpr (by linarith)
  | succ m hm ih =>
    have he : (range (m + 1)).erase x = insert m ((range m).erase x) := by
      rw [range_add_one, erase_insert_of_ne (by omega)]
    rw [he, Finset.prod_insert (by simp), ih]
    have hxm : (x : ℝ) < m := by exact_mod_cast hm
    rw [abs_of_neg (by linarith)]
    have hid := Nat.choose_mul_succ_eq m (x + 1)
    have hid' : (m.choose (x + 1) : ℝ) * (m + 1) = ((m + 1).choose (x + 1) : ℝ) * (m - x) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hid
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
      rw [this, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]
    linarith

theorem l1_lagrange_basis_le {m x : ℕ} (hx : x < m) :
    l1 (Lagrange.basis (range m) (fun j : ℕ => (j : ℂ)) x) ≤ (m.choose (x + 1) : ℝ) := by
  rw [← prod_erase_weight x m hx]
  unfold Lagrange.basis
  refine (l1_prod_le _ _).trans (Finset.prod_le_prod (fun _ _ => l1_nonneg _) fun j _ => ?_)
  unfold Lagrange.basisDivisor
  rw [l1_C_mul, norm_inv]
  dsimp only
  have hn : ‖(x : ℂ) - (j : ℂ)‖ = |(x : ℝ) - j| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hn, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  refine (l1_X_sub_C_le _).trans (le_of_eq ?_)
  rw [Complex.norm_natCast]

theorem l1_le_of_eval_le {A : ℂ[X]} {m : ℕ} (hdeg : A.natDegree < m) {ε : ℝ}
    (h : ∀ x < m, ‖A.eval (x : ℂ)‖ ≤ ε) : l1 A ≤ m * 2 ^ m * ε := by
  have hinj : Set.InjOn (fun j : ℕ => (j : ℂ)) (range m : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have hd : A.degree < (range m).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0 (by omega))
  rw [Lagrange.eq_interpolate hinj hd, Lagrange.interpolate_apply]
  refine (l1_sum_le _ _).trans ?_
  calc ∑ i ∈ range m, l1 (C (A.eval (i : ℂ)) * Lagrange.basis (range m) (fun j : ℕ => (j : ℂ)) i)
      ≤ ∑ _i ∈ range m, ε * 2 ^ m := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [l1_C_mul]
        have hi' := mem_range.mp hi
        refine mul_le_mul (h i hi') ((l1_lagrange_basis_le hi').trans ?_) (l1_nonneg _) hε
        exact_mod_cast Nat.choose_le_two_pow m (i + 1)
    _ = m * 2 ^ m * ε := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
        ring

noncomputable def shiftD (l : ℂ) : Module.End ℂ ℂ[X] := derivative + l • (1 : Module.End ℂ ℂ[X])

theorem shiftD_apply (l : ℂ) (P : ℂ[X]) : shiftD l P = derivative P + l • P := rfl

theorem natDegree_shiftD_le (l : ℂ) {P : ℂ[X]} {d : ℕ} (h : P.natDegree ≤ d) :
    (shiftD l P).natDegree ≤ d := by
  rw [shiftD_apply]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_derivative_le P).trans (by omega))
    ((natDegree_smul_le l P).trans h))

theorem natDegree_shiftD_pow_le (l : ℂ) {P : ℂ[X]} {d : ℕ} (h : P.natDegree ≤ d) (s : ℕ) :
    ((shiftD l ^ s) P).natDegree ≤ d := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact natDegree_shiftD_le l ih

theorem l1_neg (P : ℂ[X]) : l1 (-P) = l1 P := by
  have : -P = (-1 : ℂ) • P := by simp
  rw [this, l1_smul]
  simp

theorem l1_negD_pow_le {A : ℂ[X]} {d : ℕ} (h : A.natDegree ≤ d) (t : ℕ) :
    (((-derivative : Module.End ℂ ℂ[X]) ^ t) A).natDegree ≤ d ∧
      l1 (((-derivative : Module.End ℂ ℂ[X]) ^ t) A) ≤ (d : ℝ) ^ t * l1 A := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply]
    refine ⟨?_, ?_⟩
    · rw [natDegree_neg]
      exact (natDegree_derivative_le _).trans (by omega)
    · rw [l1_neg, pow_succ]
      calc l1 (derivative (((-derivative : Module.End ℂ ℂ[X]) ^ t) A))
          ≤ d * l1 (((-derivative : Module.End ℂ ℂ[X]) ^ t) A) := l1_derivative_le ih.1
        _ ≤ d * ((d : ℝ) ^ t * l1 A) := mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg d)
        _ = (d : ℝ) ^ t * d * l1 A := by ring

theorem moment_eq (l : ℂ) (s : ℕ) (P : ℂ[X]) :
    l ^ s • P = ∑ t ∈ range (s + 1),
      s.choose t • (((-derivative : Module.End ℂ ℂ[X]) ^ t) ((shiftD l ^ (s - t)) P)) := by
  have hc : Commute (-derivative : Module.End ℂ ℂ[X]) (shiftD l) := by
    unfold shiftD
    have h1 : Commute (derivative : Module.End ℂ ℂ[X]) (l • (1 : Module.End ℂ ℂ[X])) :=
      (Commute.one_right _).smul_right l
    exact ((Commute.refl _).add_right h1).neg_left
  have h := hc.add_pow s
  have hsum : (-derivative : Module.End ℂ ℂ[X]) + shiftD l = l • (1 : Module.End ℂ ℂ[X]) := by
    unfold shiftD
    abel
  rw [hsum, _root_.smul_pow, one_pow] at h
  have h2 := LinearMap.congr_fun h P
  rw [LinearMap.smul_apply, Module.End.one_apply] at h2
  rw [h2, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Module.End.mul_apply, Module.End.natCast_apply, Module.End.mul_apply, map_nsmul,
    map_nsmul]

theorem iteratedDeriv_expPoly (q : ℕ) (P : ℕ → ℂ[X]) (s : ℕ) :
    iteratedDeriv s (fun z : ℂ => ∑ l ∈ range q, Complex.exp (l * z) * (P l).eval z)
      = fun z => ∑ l ∈ range q,
          Complex.exp (l * z) * (((shiftD (l : ℂ)) ^ s) (P l)).eval z := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have hd : ∀ l ∈ range q, HasDerivAt
        (fun z : ℂ => Complex.exp (l * z) * (((shiftD (l : ℂ)) ^ s) (P l)).eval z)
        (Complex.exp (l * z) * (((shiftD (l : ℂ)) ^ (s + 1)) (P l)).eval z) z := by
      intro l _
      have h1 : HasDerivAt (fun z : ℂ => Complex.exp (l * z)) (Complex.exp (l * z) * (l * 1)) z :=
        ((hasDerivAt_id z).const_mul (l : ℂ)).cexp
      have h2 := h1.mul ((((shiftD (l : ℂ)) ^ s) (P l)).hasDerivAt z)
      refine h2.congr_deriv ?_
      rw [pow_succ', Module.End.mul_apply, shiftD_apply, eval_add, eval_smul, smul_eq_mul]
      ring
    exact (HasDerivAt.fun_sum hd).deriv

theorem l1_le_of_iteratedDeriv_le {q₀ q : ℕ} (P : ℕ → ℂ[X]) (hP : ∀ l, (P l).natDegree < q₀)
    {ε : ℝ}
    (hε : ∀ s < q, ∀ x < q₀, ‖iteratedDeriv s
      (fun z : ℂ => ∑ l ∈ range q, Complex.exp (l * z) * (P l).eval z)
      (2 * Real.pi * Complex.I * x)‖ ≤ ε) :
    ∀ l < q, l1 (P l) ≤ 2 ^ q * (1 + (q₀ : ℝ)) ^ q * (q₀ * 2 ^ q₀) * ε := by
  intro l hl
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero fun h => by have := hP 0; omega
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 (by omega) 0 hq₀)
  have hPd : ∀ l, (P l).natDegree ≤ q₀ - 1 := fun l => by have := hP l; omega
  
  set A : ℕ → ℂ[X] := fun s => ∑ l ∈ range q, ((shiftD (l : ℂ)) ^ s) (P l) with hA
  have hAd : ∀ s, (A s).natDegree ≤ q₀ - 1 := fun s =>
    natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_shiftD_pow_le _ (hPd l) s
  have hAval : ∀ s (x : ℕ), (A s).eval (2 * Real.pi * Complex.I * x)
      = iteratedDeriv s (fun z : ℂ => ∑ l ∈ range q, Complex.exp (l * z) * (P l).eval z)
        (2 * Real.pi * Complex.I * x) := by
    intro s x
    rw [iteratedDeriv_expPoly, hA, eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : Complex.exp ((l : ℂ) * (2 * Real.pi * Complex.I * x)) = 1 := by
      have := Complex.exp_nat_mul_two_pi_mul_I (l * x)
      rw [← this]
      congr 1
      push_cast
      ring
    rw [this, one_mul]
  
  set a : ℝ := q₀ * 2 ^ q₀ * ε with ha
  have ha0 : 0 ≤ a := by positivity
  have hAl1 : ∀ s < q, l1 (A s) ≤ a := by
    intro s hs
    have hc : (1 : ℝ) ≤ ‖(2 * Real.pi * Complex.I : ℂ)‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      nlinarith [Real.two_le_pi]
    refine (l1_le_l1_comp hc).trans ?_
    have hdeg : ((A s).comp (C (2 * Real.pi * Complex.I : ℂ) * X)).natDegree < q₀ := by
      refine natDegree_comp_le.trans_lt ?_
      have h1 : (C (2 * Real.pi * Complex.I : ℂ) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by simp)
      have h2 := hAd s
      calc (A s).natDegree * (C (2 * Real.pi * Complex.I : ℂ) * X).natDegree
          ≤ (A s).natDegree * 1 := Nat.mul_le_mul_left _ h1
        _ < q₀ := by omega
    refine l1_le_of_eval_le hdeg fun x hx => ?_
    rw [eval_comp, eval_mul, eval_C, eval_X, hAval]
    exact hε s hs x hx
  
  set Mo : ℕ → ℂ[X] := fun s => ∑ l ∈ range q, (l : ℂ) ^ s • P l with hMo
  set b : ℝ := (1 + (q₀ : ℝ)) ^ q * a with hb
  have hMl1 : ∀ s < q, l1 (Mo s) ≤ b := by
    intro s hs
    have hM : Mo s = ∑ t ∈ range (s + 1),
        s.choose t • (((-derivative : Module.End ℂ ℂ[X]) ^ t) (A (s - t))) := by
      rw [hMo, hA]
      simp only [moment_eq, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.smul_sum]
    rw [hM]
    refine (l1_sum_le _ _).trans ?_
    have hterm : ∀ t ∈ range (s + 1),
        l1 (s.choose t • (((-derivative : Module.End ℂ ℂ[X]) ^ t) (A (s - t))))
          ≤ (q₀ : ℝ) ^ t * 1 ^ (s - t) * s.choose t * a := by
      intro t ht
      have ht' := mem_range.mp ht
      rw [← Nat.cast_smul_eq_nsmul ℂ, l1_smul, Complex.norm_natCast, one_pow, mul_one]
      have h1 := (l1_negD_pow_le (hAd (s - t)) t).2
      have h2 := hAl1 (s - t) (by omega)
      have h3 : ((q₀ - 1 : ℕ) : ℝ) ^ t ≤ (q₀ : ℝ) ^ t :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le q₀ 1) t
      calc (s.choose t : ℝ) * l1 (((-derivative : Module.End ℂ ℂ[X]) ^ t) (A (s - t)))
          ≤ (s.choose t : ℝ) * (((q₀ - 1 : ℕ) : ℝ) ^ t * l1 (A (s - t))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ (s.choose t : ℝ) * ((q₀ : ℝ) ^ t * a) := by
            gcongr
            exact l1_nonneg _
        _ = (q₀ : ℝ) ^ t * s.choose t * a := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← add_pow, hb]
    refine mul_le_mul_of_nonneg_right ?_ ha0
    rw [add_comm]
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q₀]) hs.le
  
  have hinj : Set.InjOn (fun j : ℕ => (j : ℂ)) (range q : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  set ℓ : ℂ[X] := Lagrange.basis (range q) (fun j : ℕ => (j : ℂ)) l with hℓ
  have hℓdeg : ℓ.natDegree < q := by
    rw [hℓ, Lagrange.natDegree_basis hinj (mem_range.mpr hl), card_range]
    omega
  have hPl : P l = ∑ s ∈ range q, ℓ.coeff s • Mo s := by
    rw [hMo]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hev : ∀ j : ℕ, ∑ s ∈ range q, ℓ.coeff s * (j : ℂ) ^ s = ℓ.eval (j : ℂ) := fun j =>
      (eval_eq_sum_range' hℓdeg _).symm
    simp only [hev]
    rw [Finset.sum_eq_single l]
    · rw [hℓ, Lagrange.eval_basis_self hinj (mem_range.mpr hl), one_smul]
    · intro j hj hjl
      rw [hℓ, Lagrange.eval_basis_of_ne (Ne.symm hjl) hj, zero_smul]
    · intro h
      exact absurd (mem_range.mpr hl) h
  have hb0 : 0 ≤ b := by positivity
  rw [hPl]
  refine (l1_sum_le _ _).trans ?_
  calc ∑ s ∈ range q, l1 (ℓ.coeff s • Mo s) ≤ ∑ s ∈ range q, ‖ℓ.coeff s‖ * b := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [l1_smul]
        exact mul_le_mul_of_nonneg_left (hMl1 s (mem_range.mp hs)) (norm_nonneg _)
    _ = l1 ℓ * b := by rw [← Finset.sum_mul, l1_eq_sum_range hℓdeg]
    _ ≤ 2 ^ q * b := by
        refine mul_le_mul_of_nonneg_right ((l1_lagrange_basis_le hl).trans ?_) hb0
        exact_mod_cast Nat.choose_le_two_pow q (l + 1)
    _ = 2 ^ q * (1 + (q₀ : ℝ)) ^ q * (q₀ * 2 ^ q₀) * ε := by rw [hb, ha]; ring

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Feldman.Liouville
section

namespace Azurite.Feldman

open Polynomial

theorem one_le_prod_map {α : Type*} (s : Multiset α) (f : α → ℝ) (hf : ∀ a, 1 ≤ f a) :
    1 ≤ (s.map f).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a) ih

theorem prod_map_nonneg {α : Type*} (s : Multiset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ (s.map f).prod :=
  Multiset.prod_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hf a

theorem prod_map_le_prod_map {α : Type*} (s : Multiset α) (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hfg : ∀ a, f a ≤ g a) : (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg a) ih (prod_map_nonneg s f hf) ((hf a).trans (hfg a))

theorem prod_map_le_of_le {α : Type*} {s t : Multiset α} (h : s ≤ t) (f : α → ℝ)
    (hf : ∀ a, 1 ≤ f a) : (s.map f).prod ≤ (t.map f).prod := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.prod_add]
  exact le_mul_of_one_le_right (prod_map_nonneg s f fun a => zero_le_one.trans (hf a))
    (one_le_prod_map u f hf)

theorem prod_map_const_mul_pow {α : Type*} (s : Multiset α) (c : ℝ) (f : α → ℝ) (M : ℕ) :
    (s.map fun a => c * f a ^ M).prod = c ^ Multiset.card s * (s.map f).prod ^ M := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons]
    ring

theorem norm_prod_map {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).prod‖ = (s.map fun a => ‖f a‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, Multiset.map_cons,
      Multiset.prod_cons]

theorem mahlerMeasure_le_of_coeff_le (P : ℂ[X]) {H : ℝ} (hH : ∀ i, ‖P.coeff i‖ ≤ H) :
    P.mahlerMeasure ≤ (P.natDegree + 1) * H := by
  refine (mahlerMeasure_le_sum_norm_coeff P).trans ?_
  rw [Polynomial.sum_def]
  have h0 : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  calc ∑ i ∈ P.support, ‖P.coeff i‖ ≤ ∑ _i ∈ P.support, H := Finset.sum_le_sum fun i _ => hH i
    _ = P.support.card * H := by simp
    _ ≤ (P.natDegree + 1) * H := by
      have : (P.support.card : ℝ) ≤ P.natDegree + 1 := by
        exact_mod_cast P.card_supp_le_succ_natDegree
      gcongr

theorem norm_leadingCoeff_mul_prod_le (P : ℂ[X]) {H : ℝ} (hH : ∀ i, ‖P.coeff i‖ ≤ H)
    {s : Multiset ℂ} (hs : s ≤ P.roots) :
    ‖P.leadingCoeff‖ * (s.map fun a => ‖a‖).prod ≤ (P.natDegree + 1) * H := by
  refine le_trans ?_ (mahlerMeasure_le_of_coeff_le P hH)
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (prod_map_le_prod_map s _ _ (fun a => norm_nonneg a) fun a => le_max_right _ _).trans
    (prod_map_le_of_le hs _ fun a => le_max_left _ _)

theorem norm_leadingCoeff_mul_prod_one_add_le (P : ℂ[X]) {H : ℝ} (hH : ∀ i, ‖P.coeff i‖ ≤ H) :
    ‖P.leadingCoeff‖ * (P.roots.map fun a => 1 + ‖a‖).prod
      ≤ 2 ^ P.natDegree * ((P.natDegree + 1) * H) := by
  have h1 : (P.roots.map fun a => 1 + ‖a‖).prod
      ≤ (P.roots.map fun a => 2 * max 1 ‖a‖ ^ 1).prod :=
    prod_map_le_prod_map _ _ _ (fun a => by positivity) fun a => by
      rw [pow_one]
      rcases le_total 1 ‖a‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
  rw [prod_map_const_mul_pow, pow_one] at h1
  have h2 : (2 : ℝ) ^ Multiset.card P.roots ≤ 2 ^ P.natDegree :=
    pow_le_pow_right₀ (by norm_num) P.card_roots'
  have h3 := mahlerMeasure_le_of_coeff_le P hH
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots] at h3
  have h4 : 0 ≤ (P.roots.map fun a => max 1 ‖a‖).prod :=
    prod_map_nonneg _ _ fun a => by positivity
  calc ‖P.leadingCoeff‖ * (P.roots.map fun a => 1 + ‖a‖).prod
      ≤ ‖P.leadingCoeff‖
          * (2 ^ Multiset.card P.roots * (P.roots.map fun a => max 1 ‖a‖).prod) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 2 ^ Multiset.card P.roots
          * (‖P.leadingCoeff‖ * (P.roots.map fun a => max 1 ‖a‖).prod) := by ring
    _ ≤ 2 ^ P.natDegree * ((P.natDegree + 1) * H) :=
        mul_le_mul h2 h3 (mul_nonneg (norm_nonneg _) h4) (by positivity)

noncomputable abbrev toC (p : ℤ[X]) : ℂ[X] := p.map (Int.castRingHom ℂ)

theorem aeval_eq_eval_toC (p : ℤ[X]) (z : ℂ) : aeval z p = (toC p).eval z := by
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

theorem natDegree_toC (p : ℤ[X]) : (toC p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective p

theorem norm_coeff_toC (p : ℤ[X]) (i : ℕ) : ‖(toC p).coeff i‖ = |(p.coeff i : ℝ)| := by
  rw [coeff_map, eq_intCast, Complex.norm_intCast]

theorem norm_aeval_le (R : ℤ[X]) {M : ℕ} (hM : R.natDegree ≤ M) {A : ℝ}
    (hA : ∀ i, |(R.coeff i : ℝ)| ≤ A) (z : ℂ) :
    ‖aeval z R‖ ≤ (M + 1) * A * max 1 ‖z‖ ^ M := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hM)]
  calc ‖∑ i ∈ Finset.range (M + 1), R.coeff i • z ^ i‖
      ≤ ∑ _i ∈ Finset.range (M + 1), A * max 1 ‖z‖ ^ M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow]
        have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : ‖z‖ ^ i ≤ max 1 ‖z‖ ^ M :=
          (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) i).trans
            (pow_le_pow_right₀ (le_max_left _ _) hi')
        exact mul_le_mul (hA i) h1 (by positivity) ((abs_nonneg _).trans (hA i))
    _ = (M + 1) * A * max 1 ‖z‖ ^ M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem aeval_ne_zero_of_root {p R : ℤ[X]} (hp : Irreducible p) (hn : p.natDegree ≠ 0) {ξ : ℂ}
    (hξ : aeval ξ p = 0) (hR : aeval ξ R ≠ 0) {η : ℂ} (hη : aeval η p = 0) :
    aeval η R ≠ 0 := by
  have hprim : p.IsPrimitive := hp.isPrimitive hn
  have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hp
  have hev : ∀ (q : ℤ[X]) (z : ℂ), aeval z (q.map (Int.castRingHom ℚ)) = aeval z q := fun q z =>
    aeval_map_algebraMap ℚ z q
  have hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) := by
    rw [hq.coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    apply hR
    rw [← hev R ξ, hc, map_mul, hev p ξ, hξ, zero_mul]
  obtain ⟨u, v, huv⟩ := hcop
  intro h0
  have := congrArg (aeval η) huv
  rw [map_add, map_mul, map_mul, hev p η, hev R η, hη, h0, mul_zero, mul_zero, add_zero,
    map_one] at this
  exact zero_ne_one this

theorem liouville_int {p R : ℤ[X]} (hp : Irreducible p) (hn : p.natDegree ≠ 0) {ξ : ℂ}
    (hξ : aeval ξ p = 0) (hR : aeval ξ R ≠ 0) {M : ℕ} (hM : R.natDegree ≤ M) {A H : ℝ}
    (hA : ∀ i, |(R.coeff i : ℝ)| ≤ A) (hH : ∀ i, |(p.coeff i : ℝ)| ≤ H) :
    1 ≤ ‖aeval ξ R‖ * (((M + 1) * A) ^ (p.natDegree - 1) * ((p.natDegree + 1) * H) ^ M) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hsplit : (toC p).Splits := IsAlgClosed.splits _
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [← natDegree_toC, h, natDegree_zero])
  
  have hres := resultant_eq_prod_eval (toC p) (toC R) M (natDegree_map_le.trans hM) hsplit
  rw [natDegree_toC, resultant_map_map] at hres
  have hne : ((p.resultant R p.natDegree M : ℤ) : ℂ) ≠ 0 := by
    rw [eq_intCast] at hres
    rw [hres]
    refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp0)) (Multiset.prod_ne_zero ?_)
    intro h0
    obtain ⟨η, hη, hη0⟩ := Multiset.mem_map.mp h0
    have hη' : aeval η p = 0 := by
      rw [aeval_eq_eval_toC]
      exact (mem_roots hp0).mp hη
    exact aeval_ne_zero_of_root hp hn hξ hR hη' (by rw [aeval_eq_eval_toC]; exact hη0)
  have hge : (1 : ℝ) ≤ ‖((p.resultant R p.natDegree M : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (p.resultant R p.natDegree M : ℤ) ≠ 0 := fun h => hne (by rw [h, Int.cast_zero])
    exact_mod_cast Int.one_le_abs this
  rw [eq_intCast] at hres
  rw [hres, norm_mul, norm_pow] at hge
  
  have hmem : ξ ∈ (toC p).roots := by
    rw [mem_roots hp0, IsRoot, ← aeval_eq_eval_toC]
    exact hξ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : Multiset.card t = p.natDegree - 1 := by
    have := hsplit.natDegree_eq_card_roots
    rw [natDegree_toC, ht, Multiset.card_cons] at this
    omega
  have hnorm : ‖((toC p).roots.map (toC R).eval).prod‖
      = ‖aeval ξ R‖ * (t.map fun η => ‖aeval η R‖).prod := by
    rw [ht, Multiset.map_cons, Multiset.prod_cons, norm_mul, ← aeval_eq_eval_toC, norm_prod_map]
    simp only [aeval_eq_eval_toC]
  rw [hnorm] at hge
  
  have hrest : (t.map fun η => ‖aeval η R‖).prod
      ≤ ((M + 1) * A) ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M := by
    rw [← hcard, ← prod_map_const_mul_pow]
    exact prod_map_le_prod_map _ _ _ (fun η => norm_nonneg _) fun η => norm_aeval_le R hM hA η
  have hmahler : ‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod
      ≤ (p.natDegree + 1) * H := by
    have h1 := mahlerMeasure_le_of_coeff_le (toC p) (H := H)
      (fun i => by rw [norm_coeff_toC]; exact hH i)
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, natDegree_toC] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h1
    exact prod_map_le_of_le (by rw [ht]; exact Multiset.le_cons_self t ξ) _
      fun a => le_max_left _ _
  have ht0 : 0 ≤ (t.map fun η => max 1 ‖η‖).prod := prod_map_nonneg _ _ fun a => by positivity
  calc (1 : ℝ) ≤ ‖(toC p).leadingCoeff‖ ^ M
        * (‖aeval ξ R‖ * (t.map fun η => ‖aeval η R‖).prod) := hge
    _ ≤ ‖(toC p).leadingCoeff‖ ^ M * (‖aeval ξ R‖
        * (((M + 1) * A) ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M)) := by
        gcongr
    _ = ‖aeval ξ R‖ * (((M + 1) * A) ^ (p.natDegree - 1)
        * (‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod) ^ M) := by
        rw [mul_pow]; ring
    _ ≤ ‖aeval ξ R‖ * (((M + 1) * A) ^ (p.natDegree - 1) * ((p.natDegree + 1) * H) ^ M) := by
        gcongr

theorem max_one_norm_root_le {p : ℤ[X]} (hn : p.natDegree ≠ 0) {ξ : ℂ} (hξ : aeval ξ p = 0)
    {H : ℝ} (hH : ∀ i, |(p.coeff i : ℝ)| ≤ H) : max 1 ‖ξ‖ ≤ (p.natDegree + 1) * H := by
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [← natDegree_toC, h, natDegree_zero])
  have hmem : ξ ∈ (toC p).roots := by
    rw [mem_roots hp0, IsRoot, ← aeval_eq_eval_toC]
    exact hξ
  have hlc : 1 ≤ ‖(toC p).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective Int.cast_injective, eq_intCast, Complex.norm_intCast]
    have : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => hn (by rw [h, natDegree_zero])
    exact_mod_cast Int.one_le_abs this
  have h1 := prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc
  have h2 := mahlerMeasure_le_of_coeff_le (toC p) (H := H)
    (fun i => by rw [norm_coeff_toC]; exact hH i)
  rw [natDegree_toC] at h2
  have h3 := prod_map_le_of_le (Multiset.singleton_le.mpr hmem) (fun a : ℂ => max 1 ‖a‖)
    fun a => le_max_left _ _
  rw [Multiset.map_singleton, Multiset.prod_singleton] at h3
  linarith

theorem abs_coeff_mul_le {P Q : ℤ[X]} {M : ℕ} (hP : P.natDegree ≤ M) {A B : ℝ}
    (hA : ∀ i, |(P.coeff i : ℝ)| ≤ A) (hB : ∀ i, |(Q.coeff i : ℝ)| ≤ B) (k : ℕ) :
    |((P * Q).coeff k : ℝ)| ≤ (M + 1) * A * B := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  calc |∑ i ∈ Finset.range (k + 1), (P.coeff i : ℝ) * (Q.coeff (k - i) : ℝ)|
      ≤ ∑ i ∈ Finset.range (k + 1), (if i ≤ M then A * B else 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        split_ifs with h
        · rw [abs_mul]
          exact mul_le_mul (hA i) (hB _) (abs_nonneg _) hA0
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
    _ = ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i ≤ M), A * B := by
        rw [Finset.sum_filter]
    _ ≤ ∑ _i ∈ Finset.range (M + 1), A * B :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2)) fun _ _ _ => by positivity
    _ = (M + 1) * A * B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem liouville_gaussian {p Q₁ Q₂ : ℤ[X]} (hp : Irreducible p) (hn : p.natDegree ≠ 0)
    {ξ : ℂ} (hξ : aeval ξ p = 0) (hβ : aeval ξ Q₁ + Complex.I * aeval ξ Q₂ ≠ 0) {M : ℕ}
    (h₁ : Q₁.natDegree ≤ M) (h₂ : Q₂.natDegree ≤ M) {A H : ℝ} (hA1 : 1 ≤ A)
    (hA₁ : ∀ i, |(Q₁.coeff i : ℝ)| ≤ A) (hA₂ : ∀ i, |(Q₂.coeff i : ℝ)| ≤ A)
    (hH : ∀ i, |(p.coeff i : ℝ)| ≤ H) :
    1 ≤ ‖aeval ξ Q₁ + Complex.I * aeval ξ Q₂‖ * (2 * (M + 1) * A
      * ((2 * M + 1) * (2 * (M + 1) * A ^ 2)) ^ (p.natDegree - 1)
      * ((p.natDegree + 1) * H) ^ (3 * M)) := by
  set B : ℝ := (p.natDegree + 1) * H with hB
  have hroot := max_one_norm_root_le hn hξ hH
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hroot
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set X : ℝ := ((2 * M + 1) * (2 * (M + 1) * A ^ 2)) ^ (p.natDegree - 1) with hX
  have hX0 : 0 ≤ X := by positivity
  by_cases hβ' : aeval ξ Q₁ - Complex.I * aeval ξ Q₂ = 0
  · 
    have he : aeval ξ Q₁ + Complex.I * aeval ξ Q₂ = 2 * aeval ξ Q₁ := by
      linear_combination -hβ'
    rw [he] at hβ ⊢
    have hQ : aeval ξ Q₁ ≠ 0 := fun h => hβ (by rw [h, mul_zero])
    have hL := liouville_int hp hn hξ hQ h₁ hA₁ hH
    rw [← hB] at hL
    have hx : ((M + 1) * A) ^ (p.natDegree - 1) ≤ X := by
      apply pow_le_pow_left₀ (by positivity)
      have hAA : A ≤ A ^ 2 := by nlinarith
      calc (M + 1) * A ≤ 1 * (2 * (M + 1) * A ^ 2) := by nlinarith
        _ ≤ (2 * M + 1) * (2 * (M + 1) * A ^ 2) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hb : B ^ M ≤ B ^ (3 * M) := pow_le_pow_right₀ hB1 (by omega)
    rw [norm_mul, Complex.norm_ofNat]
    have hQn : 0 ≤ ‖aeval ξ Q₁‖ := norm_nonneg _
    have hbig : (1 : ℝ) ≤ 2 * (M + 1) * A := by nlinarith
    calc (1 : ℝ) ≤ ‖aeval ξ Q₁‖ * (((M + 1) * A) ^ (p.natDegree - 1) * B ^ M) := hL
      _ ≤ ‖aeval ξ Q₁‖ * (X * B ^ (3 * M)) := by gcongr
      _ ≤ 2 * ‖aeval ξ Q₁‖ * (2 * (M + 1) * A * X * B ^ (3 * M)) := by
        have h0 : 0 ≤ X * B ^ (3 * M) := by positivity
        have h1 : X * B ^ (3 * M) ≤ 2 * (M + 1) * A * X * B ^ (3 * M) := by
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (M + 1) * A - 1) h0]
        nlinarith [mul_nonneg hQn h0, mul_le_mul_of_nonneg_left h1 hQn]
  · 
    have he : aeval ξ (Q₁ * Q₁ + Q₂ * Q₂)
        = (aeval ξ Q₁ + Complex.I * aeval ξ Q₂) * (aeval ξ Q₁ - Complex.I * aeval ξ Q₂) := by
      rw [map_add, map_mul, map_mul]
      linear_combination (aeval ξ Q₂) ^ 2 * Complex.I_sq
    have hR : aeval ξ (Q₁ * Q₁ + Q₂ * Q₂) ≠ 0 := by
      rw [he]
      exact mul_ne_zero hβ hβ'
    have hdeg : (Q₁ * Q₁ + Q₂ * Q₂).natDegree ≤ 2 * M :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
        (natDegree_mul_le.trans (by omega)))
    have hcoeff : ∀ i, |((Q₁ * Q₁ + Q₂ * Q₂).coeff i : ℝ)| ≤ 2 * (M + 1) * A ^ 2 := fun i => by
      rw [coeff_add]
      push_cast
      have e1 := abs_coeff_mul_le h₁ hA₁ hA₁ i
      have e2 := abs_coeff_mul_le h₂ hA₂ hA₂ i
      have := abs_add_le ((Q₁ * Q₁).coeff i : ℝ) ((Q₂ * Q₂).coeff i : ℝ)
      nlinarith
    have hL := liouville_int hp hn hξ hR hdeg hcoeff hH
    rw [he, norm_mul, ← hB] at hL
    push_cast at hL
    rw [← hX] at hL
    
    have hβn : ‖aeval ξ Q₁ - Complex.I * aeval ξ Q₂‖ ≤ 2 * (M + 1) * A * B ^ M := by
      have e1 := norm_aeval_le Q₁ h₁ hA₁ ξ
      have e2 := norm_aeval_le Q₂ h₂ hA₂ ξ
      have e3 : max 1 ‖ξ‖ ^ M ≤ B ^ M := pow_le_pow_left₀ (by positivity) hroot M
      have e4 : ‖aeval ξ Q₁ - Complex.I * aeval ξ Q₂‖ ≤ ‖aeval ξ Q₁‖ + ‖aeval ξ Q₂‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
      have e5 : (M + 1) * A * max 1 ‖ξ‖ ^ M ≤ (M + 1) * A * B ^ M := by gcongr
      linarith
    have hn0 : 0 ≤ ‖aeval ξ Q₁ + Complex.I * aeval ξ Q₂‖ := norm_nonneg _
    calc (1 : ℝ) ≤ ‖aeval ξ Q₁ + Complex.I * aeval ξ Q₂‖
          * ‖aeval ξ Q₁ - Complex.I * aeval ξ Q₂‖ * (X * B ^ (2 * M)) := hL
      _ ≤ ‖aeval ξ Q₁ + Complex.I * aeval ξ Q₂‖ * (2 * (M + 1) * A * B ^ M)
          * (X * B ^ (2 * M)) := by gcongr
      _ = ‖aeval ξ Q₁ + Complex.I * aeval ξ Q₂‖ * (2 * (M + 1) * A * X * B ^ (3 * M)) := by
        rw [show 3 * M = M + 2 * M by ring, pow_add]
        ring

theorem prod_map_le_prod_map_of_mem {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) : (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg a (Multiset.mem_cons_self a s))
      (ih fun b hb => hfg b (Multiset.mem_cons_of_mem hb)) (prod_map_nonneg s f hf)
      ((hf a).trans (hfg a (Multiset.mem_cons_self a s)))

theorem abs_coeff_derivative_le {p : ℤ[X]} {H : ℝ} (hH : ∀ i, |(p.coeff i : ℝ)| ≤ H) (i : ℕ) :
    |((derivative p).coeff i : ℝ)| ≤ p.natDegree * H := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ p.natDegree
  · push_cast
    rw [abs_mul, mul_comm]
    have h1 : |((i : ℝ) + 1)| ≤ p.natDegree := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hi
    exact mul_le_mul h1 (hH _) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [zero_mul, Int.cast_zero, abs_zero]
    positivity

theorem norm_aeval_ge_dist_root {p : ℤ[X]} (hp : Irreducible p) (hn : p.natDegree ≠ 0)
    {ξ ζ : ℂ} (hξ : aeval ξ p = 0) (hnear : ∀ η, aeval η p = 0 → ‖ζ - ξ‖ ≤ ‖ζ - η‖) {H : ℝ}
    (hH : ∀ i, |(p.coeff i : ℝ)| ≤ H) :
    ‖ζ - ξ‖ ≤ ‖aeval ζ p‖ * (2 ^ (p.natDegree - 1)
      * (p.natDegree * (p.natDegree * H)) ^ (p.natDegree - 1)
      * ((p.natDegree + 1) * H) ^ (p.natDegree - 1)) := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hsplit : (toC p).Splits := IsAlgClosed.splits _
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [← natDegree_toC, h, natDegree_zero])
  have hmem : ξ ∈ (toC p).roots := by
    rw [mem_roots hp0, IsRoot, ← aeval_eq_eval_toC]
    exact hξ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : Multiset.card t = p.natDegree - 1 := by
    have := hsplit.natDegree_eq_card_roots
    rw [natDegree_toC, ht, Multiset.card_cons] at this
    omega
  
  set q : ℂ[X] := C (toC p).leadingCoeff * (t.map fun a => X - C a).prod with hq
  have hfac : toC p = (X - C ξ) * q := by
    conv_lhs => rw [hsplit.eq_prod_roots, ht, Multiset.map_cons, Multiset.prod_cons]
    rw [hq]
    ring
  have hqeval : ∀ z : ℂ, q.eval z = (toC p).leadingCoeff * (t.map fun a => z - a).prod := by
    intro z
    rw [hq, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have hval : aeval ζ p = (ζ - ξ) * q.eval ζ := by
    rw [aeval_eq_eval_toC, hfac, eval_mul, eval_sub, eval_X, eval_C]
  have hder : aeval ξ (derivative p) = q.eval ξ := by
    have hfac' : map (Int.castRingHom ℂ) p = (X - C ξ) * q := hfac
    rw [aeval_eq_eval_toC, toC, ← derivative_map, hfac', derivative_mul]
    simp
  
  have hhalf : ‖q.eval ξ‖ ≤ 2 ^ (p.natDegree - 1) * ‖q.eval ζ‖ := by
    rw [hqeval, hqeval, norm_mul, norm_mul, norm_prod_map, norm_prod_map]
    have h1 : (t.map fun a => ‖ξ - a‖).prod ≤ (t.map fun a => 2 * ‖ζ - a‖ ^ 1).prod :=
      prod_map_le_prod_map_of_mem _ _ _ (fun a => norm_nonneg _) fun a ha => by
        have hroot : aeval a p = 0 := by
          rw [aeval_eq_eval_toC]
          exact (mem_roots hp0).mp (by rw [ht]; exact Multiset.mem_cons_of_mem ha)
        have h2 := hnear a hroot
        have h3 : ‖ξ - a‖ ≤ ‖ζ - ξ‖ + ‖ζ - a‖ := by
          have := norm_sub_le (ζ - a) (ζ - ξ)
          rw [show ζ - a - (ζ - ξ) = ξ - a by ring] at this
          linarith
        rw [pow_one]
        linarith
    rw [prod_map_const_mul_pow, pow_one, hcard] at h1
    calc ‖(toC p).leadingCoeff‖ * (t.map fun a => ‖ξ - a‖).prod
        ≤ ‖(toC p).leadingCoeff‖ * (2 ^ (p.natDegree - 1) * (t.map fun a => ‖ζ - a‖).prod) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = 2 ^ (p.natDegree - 1) * (‖(toC p).leadingCoeff‖ * (t.map fun a => ‖ζ - a‖).prod) := by
          ring
  
  have hsep : aeval ξ (derivative p) ≠ 0 := by
    have hq' : Irreducible (p.map (Int.castRingHom ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hp.isPrimitive hn)).mp hp
    have h1 : aeval ξ (p.map (Int.castRingHom ℚ)) = 0 := by
      rw [show aeval ξ (p.map (Int.castRingHom ℚ)) = aeval ξ p from aeval_map_algebraMap ℚ ξ p]
      exact hξ
    have h2 := hq'.separable.aeval_derivative_ne_zero h1
    rwa [derivative_map,
      show aeval ξ ((derivative p).map (Int.castRingHom ℚ)) = aeval ξ (derivative p) from
        aeval_map_algebraMap ℚ ξ (derivative p)] at h2
  have hL := liouville_int hp hn hξ hsep (M := p.natDegree - 1) (natDegree_derivative_le p)
    (abs_coeff_derivative_le hH) hH
  have hcast : (((p.natDegree - 1 : ℕ) : ℝ) + 1) = p.natDegree := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hcast, hder] at hL
  set Lb : ℝ := (p.natDegree * (p.natDegree * H)) ^ (p.natDegree - 1)
    * ((p.natDegree + 1) * H) ^ (p.natDegree - 1) with hLb
  have hLb0 : 0 ≤ Lb := by positivity
  rw [hval, norm_mul]
  have hd0 : 0 ≤ ‖ζ - ξ‖ := norm_nonneg _
  calc ‖ζ - ξ‖ = ‖ζ - ξ‖ * 1 := (mul_one _).symm
    _ ≤ ‖ζ - ξ‖ * (‖q.eval ξ‖ * Lb) := mul_le_mul_of_nonneg_left hL hd0
    _ ≤ ‖ζ - ξ‖ * (2 ^ (p.natDegree - 1) * ‖q.eval ζ‖ * Lb) := by gcongr
    _ = ‖ζ - ξ‖ * ‖q.eval ζ‖ * (2 ^ (p.natDegree - 1)
          * (p.natDegree * (p.natDegree * H)) ^ (p.natDegree - 1)
          * ((p.natDegree + 1) * H) ^ (p.natDegree - 1)) := by
        rw [hLb]; ring

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Feldman.ExpPoly
section

namespace Azurite.Feldman

open Polynomial Finset

theorem l1_shiftD_le {P : ℂ[X]} {d : ℕ} (h : P.natDegree ≤ d) (l : ℂ) :
    l1 (shiftD l P) ≤ (d + ‖l‖) * l1 P := by
  rw [shiftD_apply]
  refine (l1_add_le _ _).trans ?_
  rw [l1_smul, add_mul]
  exact add_le_add (l1_derivative_le h) le_rfl

theorem l1_shiftD_pow_le {P : ℂ[X]} {d : ℕ} (h : P.natDegree ≤ d) (l : ℂ) (s : ℕ) :
    l1 ((shiftD l ^ s) P) ≤ (d + ‖l‖) ^ s * l1 P := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ, mul_assoc, mul_comm ((d + ‖l‖) ^ s),
      mul_assoc]
    refine (l1_shiftD_le (natDegree_shiftD_pow_le l h s) l).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm]
    exact ih

theorem norm_eval_le_l1 {P : ℂ[X]} {d : ℕ} (h : P.natDegree ≤ d) {z : ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) : ‖P.eval z‖ ≤ l1 P * R ^ d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), l1_eq_sum_range (Nat.lt_succ_of_le h),
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg z) hz i).trans
    (pow_le_pow_right₀ hR hi')) (norm_nonneg _)

theorem norm_pow_sub_pow_le {u v : ℂ} {R : ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (k : ℕ) :
    ‖u ^ k - v ^ k‖ ≤ ‖u - v‖ * (k * R ^ (k - 1)) := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  induction k with
  | zero => simp
  | succ k ih =>
    have e : u ^ (k + 1) - v ^ (k + 1) = u * (u ^ k - v ^ k) + (u - v) * v ^ k := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Nat.add_sub_cancel]
    have h1 : ‖u‖ * ‖u ^ k - v ^ k‖ ≤ R * (‖u - v‖ * (k * R ^ (k - 1))) :=
      mul_le_mul hu ih (norm_nonneg _) hR
    have h2 : ‖u - v‖ * ‖v‖ ^ k ≤ ‖u - v‖ * R ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv k) (norm_nonneg _)
    have h3 : R * (‖u - v‖ * (k * R ^ (k - 1))) ≤ ‖u - v‖ * (k * R ^ k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : R * R ^ (k - 1) = R ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        exact le_of_eq (by rw [← this]; ring)
    push_cast
    linarith

theorem norm_eval_sub_le {P : ℂ[X]} {d : ℕ} (h : P.natDegree ≤ d) {u v : ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖P.eval u - P.eval v‖ ≤ ‖u - v‖ * (d * (l1 P * R ^ d)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), eval_eq_sum_range' (Nat.lt_succ_of_le h),
    ← Finset.sum_sub_distrib, l1_eq_sum_range (Nat.lt_succ_of_le h), Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [← mul_sub, norm_mul]
  have h1 := norm_pow_sub_pow_le hu hv i
  have h2 : (i : ℝ) * R ^ (i - 1) ≤ d * R ^ d :=
    mul_le_mul (by exact_mod_cast hi') (pow_le_pow_right₀ hR (by omega)) (by positivity)
      (Nat.cast_nonneg d)
  calc ‖P.coeff i‖ * ‖u ^ i - v ^ i‖ ≤ ‖P.coeff i‖ * (‖u - v‖ * (d * R ^ d)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
          (norm_nonneg _)
    _ = ‖u - v‖ * (d * (‖P.coeff i‖ * R ^ d)) := by ring

noncomputable def shiftDZ (l : ℤ) : Module.End ℤ ℤ[X] := derivative + l • (1 : Module.End ℤ ℤ[X])

theorem toC_shiftDZ (l : ℤ) (P : ℤ[X]) : toC (shiftDZ l P) = shiftD (l : ℂ) (toC P) := by
  unfold shiftDZ toC
  rw [shiftD_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Polynomial.map_add, derivative_map]
  congr 1
  rw [zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast, smul_eq_C_mul]
  simp

theorem toC_shiftDZ_pow (l : ℤ) (s : ℕ) (P : ℤ[X]) :
    toC ((shiftDZ l ^ s) P) = (shiftD (l : ℂ) ^ s) (toC P) := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', Module.End.mul_apply, toC_shiftDZ, ih, pow_succ',
      Module.End.mul_apply]

def reI (j : ℕ) : ℤ := if j % 4 = 0 then 1 else if j % 4 = 2 then -1 else 0

def imI (j : ℕ) : ℤ := if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0

theorem I_pow_eq (j : ℕ) : Complex.I ^ j = (reI j : ℂ) + Complex.I * (imI j : ℂ) := by
  have h4 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  conv_lhs => rw [← Nat.div_add_mod j 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  unfold reI imI
  interval_cases h : j % 4 <;> simp [pow_succ]

theorem abs_reI_le (j : ℕ) : |reI j| ≤ 1 := by
  unfold reI
  split_ifs <;> simp

theorem abs_imI_le (j : ℕ) : |imI j| ≤ 1 := by
  unfold imI
  split_ifs <;> simp

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Chudnovsky.Transfer
section

namespace Azurite.Chudnovsky

open Polynomial Matrix Finset

noncomputable def evX (ϖ : ℂ) : ℤ[X] →+* ℂ := (aeval ϖ : ℤ[X] →ₐ[ℤ] ℂ).toRingHom

theorem evX_apply (ϖ : ℂ) (q : ℤ[X]) : evX ϖ q = aeval ϖ q := rfl

noncomputable def ev2 (ϖ e : ℂ) : ℤ[X][X] →+* ℂ := eval₂RingHom (evX ϖ) e

theorem ev2_eq_sum (ϖ e : ℂ) {M : ℤ[X][X]} {D : ℕ} (hD : M.natDegree ≤ D) :
    ev2 ϖ e M = ∑ k ∈ range (D + 1), evX ϖ (M.coeff k) * e ^ k := by
  unfold ev2
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]

noncomputable def compMat (R : ℤ[X][X]) (d : ℕ) : Matrix (Fin d) (Fin d) ℤ[X] :=
  fun i j => if (i : ℕ) + 1 < d then (if (j : ℕ) = i + 1 then R.coeff d else 0)
    else -R.coeff j

variable {ϖ e : ℂ} {R : ℤ[X][X]} {d : ℕ}

noncomputable def powVec (e : ℂ) (d : ℕ) : Fin d → ℂ := fun j => e ^ (j : ℕ)

theorem compMat_mulVec (hd : R.natDegree = d) (hR : ev2 ϖ e R = 0) :
    ((compMat R d).map (evX ϖ)) *ᵥ powVec e d = (evX ϖ (R.coeff d) * e) • powVec e d := by
  refine _root_.funext fun i => ?_
  simp only [mulVec, dotProduct, Matrix.map_apply, powVec, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) + 1 < d
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin d)]
    · simp only [compMat, hi, ↓reduceIte]
      rw [pow_succ]
      ring
    · intro j _ hj
      have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
      simp only [compMat, hi, hne, ↓reduceIte, map_zero, zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  · have hid : (i : ℕ) + 1 = d := by have := i.isLt; omega
    have hsum := ev2_eq_sum ϖ e (M := R) (D := d) hd.le
    rw [hR, Finset.sum_range_succ] at hsum
    have hfin : ∑ j : Fin d, evX ϖ (compMat R d i j) * e ^ (j : ℕ)
        = -∑ k ∈ range d, evX ϖ (R.coeff k) * e ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => evX ϖ (R.coeff k) * e ^ k) d,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [compMat, hi, ↓reduceIte, map_neg, neg_mul]
    rw [hfin]
    have hpow : e * e ^ (i : ℕ) = e ^ d := by rw [← pow_succ', hid]
    rw [mul_assoc, hpow]
    linear_combination hsum

theorem pow_mulVec_of_eigen {A : Matrix (Fin d) (Fin d) ℂ} {b : Fin d → ℂ} {c : ℂ}
    (h : A *ᵥ b = c • b) (k : ℕ) : (A ^ k) *ᵥ b = c ^ k • b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

noncomputable def transM (R M : ℤ[X][X]) (d D : ℕ) : Matrix (Fin d) (Fin d) ℤ[X] :=
  ∑ k ∈ range (D + 1), (M.coeff k * R.coeff d ^ (D - k)) • (compMat R d) ^ k

theorem map_transM (ϖ : ℂ) (R M : ℤ[X][X]) (d D : ℕ) :
    (transM R M d D).map (evX ϖ)
      = ∑ k ∈ range (D + 1), (evX ϖ (M.coeff k) * evX ϖ (R.coeff d) ^ (D - k))
          • ((compMat R d).map (evX ϖ)) ^ k := by
  have h := map_sum (RingHom.mapMatrix (evX ϖ) : Matrix (Fin d) (Fin d) ℤ[X] →+* _)
    (fun k => (M.coeff k * R.coeff d ^ (D - k)) • (compMat R d) ^ k) (range (D + 1))
  simp only [RingHom.mapMatrix_apply] at h
  rw [transM, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := map_pow (RingHom.mapMatrix (evX ϖ) : Matrix (Fin d) (Fin d) ℤ[X] →+* _)
    (compMat R d) k
  simp only [RingHom.mapMatrix_apply] at h2
  rw [← h2]
  ext i j
  simp [Matrix.map_apply, Matrix.smul_apply]

theorem transM_mulVec (hd : R.natDegree = d) (hR : ev2 ϖ e R = 0) {M : ℤ[X][X]} {D : ℕ}
    (hD : M.natDegree ≤ D) :
    ((transM R M d D).map (evX ϖ)) *ᵥ powVec e d
      = (evX ϖ (R.coeff d) ^ D * ev2 ϖ e M) • powVec e d := by
  rw [map_transM, Matrix.sum_mulVec, ev2_eq_sum ϖ e hD, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Matrix.smul_mulVec, pow_mulVec_of_eigen (compMat_mulVec hd hR) k, smul_smul]
  congr 1
  rw [mul_pow, show evX ϖ (R.coeff d) ^ D = evX ϖ (R.coeff d) ^ (D - k) * evX ϖ (R.coeff d) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk']]
  ring

theorem det_transM_ne_zero (hd : R.natDegree = d) (hR : ev2 ϖ e R = 0)
    (hδ : evX ϖ (R.coeff d) ≠ 0)
    (hmin : ∀ c : ℤ[X][X], c ≠ 0 → c.natDegree < d → ev2 ϖ e c ≠ 0) {M : ℤ[X][X]} {D : ℕ}
    (hD : M.natDegree ≤ D) (hM : ev2 ϖ e M ≠ 0) : (transM R M d D).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := (exists_vecMul_eq_zero_iff (M := transM R M d D)).mpr hdet
  
  have h1 : (fun j => evX ϖ (c j)) ᵥ* ((transM R M d D).map (evX ϖ)) = 0 := by
    refine _root_.funext fun j => ?_
    have := congrArg (evX ϖ) (congrFun hc j)
    simp only [vecMul, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at this
    simpa [vecMul, dotProduct, Matrix.map_apply] using this
  have h2 := dotProduct_mulVec (fun j => evX ϖ (c j)) ((transM R M d D).map (evX ϖ)) (powVec e d)
  rw [h1, zero_dotProduct, transM_mulVec hd hR hD, dotProduct_smul, smul_eq_mul] at h2
  have h3 : (fun j => evX ϖ (c j)) ⬝ᵥ powVec e d = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hδ) hM)
    · exact h
  
  set P : ℤ[X][X] := ∑ j : Fin d, C (c j) * X ^ (j : ℕ) with hP
  have hPdeg : P.natDegree < d := by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        exact absurd (_root_.funext fun j : Fin 0 => Fin.elim0 j) hc0
      · exact h0
    have : P.natDegree ≤ d - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
    omega
  have hPcoeff : ∀ j : Fin d, P.coeff j = c j := by
    intro j
    rw [hP, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg (fun h => hij (Fin.ext h.symm))]
    · intro h
      exact absurd (mem_univ _) h
  have hP0 : P ≠ 0 := by
    intro h0
    apply hc0
    refine _root_.funext fun j => ?_
    rw [← hPcoeff j, h0, coeff_zero]
    rfl
  have hPev : ev2 ϖ e P = 0 := by
    rw [hP, map_sum]
    simp only [map_mul, map_pow]
    have : ∀ j : Fin d, ev2 ϖ e (C (c j)) * ev2 ϖ e X ^ (j : ℕ) = evX ϖ (c j) * e ^ (j : ℕ) := by
      intro j
      simp [ev2]
    simp only [this]
    exact h3
  exact hmin P hP0 hPdeg hPev

theorem evX_det_transM (hd : R.natDegree = d) (hd1 : 0 < d) (hR : ev2 ϖ e R = 0) {M : ℤ[X][X]}
    {D : ℕ} (hD : M.natDegree ≤ D) :
    evX ϖ (transM R M d D).det
      = evX ϖ (R.coeff d) ^ D * ev2 ϖ e M
        * (adjugate ((transM R M d D).map (evX ϖ)) *ᵥ powVec e d) ⟨0, hd1⟩ := by
  have h1 : evX ϖ (transM R M d D).det = ((transM R M d D).map (evX ϖ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h2 := congrArg (fun A => A *ᵥ powVec e d) (adjugate_mul ((transM R M d D).map (evX ϖ)))
  simp only [← mulVec_mulVec, transM_mulVec hd hR hD, mulVec_smul, smul_mulVec, one_mulVec] at h2
  have h3 := congrFun h2 ⟨0, hd1⟩
  simp only [Pi.smul_apply, smul_eq_mul, powVec, pow_zero, mul_one] at h3
  rw [h1, ← h3]

open Azurite.Feldman

def Sz (g : ℕ) (B : ℝ) (q : ℤ[X]) : Prop := q.natDegree ≤ g ∧ l1 (toC q) ≤ B

theorem Sz.nonneg {g : ℕ} {B : ℝ} {q : ℤ[X]} (h : Sz g B q) : 0 ≤ B := (l1_nonneg _).trans h.2

theorem Sz.mono {g g' : ℕ} {B B' : ℝ} {q : ℤ[X]} (h : Sz g B q) (hg : g ≤ g') (hB : B ≤ B') :
    Sz g' B' q := ⟨h.1.trans hg, h.2.trans hB⟩

theorem Sz.mul {g₁ g₂ : ℕ} {B₁ B₂ : ℝ} {p q : ℤ[X]} (hp : Sz g₁ B₁ p) (hq : Sz g₂ B₂ q) :
    Sz (g₁ + g₂) (B₁ * B₂) (p * q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), ?_⟩
  rw [toC, Polynomial.map_mul]
  exact (l1_mul_le _ _).trans (mul_le_mul hp.2 hq.2 (l1_nonneg _) hp.nonneg)

theorem Sz.neg {g : ℕ} {B : ℝ} {q : ℤ[X]} (h : Sz g B q) : Sz g B (-q) := by
  refine ⟨by rw [natDegree_neg]; exact h.1, ?_⟩
  rw [toC, Polynomial.map_neg, l1_neg]
  exact h.2

theorem Sz.zero (g : ℕ) {B : ℝ} (hB : 0 ≤ B) : Sz g B 0 := by
  refine ⟨by simp, ?_⟩
  rw [toC, Polynomial.map_zero, l1_zero]
  exact hB

theorem Sz.one : Sz 0 1 (1 : ℤ[X]) := by
  refine ⟨by simp, ?_⟩
  rw [toC, Polynomial.map_one, l1_one]

theorem Sz.sum {ι : Type*} (s : Finset ι) {f : ι → ℤ[X]} {g : ℕ} {B : ℝ}
    (h : ∀ i ∈ s, Sz g B (f i)) : Sz g (s.card * B) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, ?_⟩
  rw [toC, Polynomial.map_sum]
  refine (l1_sum_le _ _).trans ?_
  calc ∑ i ∈ s, l1 (map (Int.castRingHom ℂ) (f i)) ≤ ∑ _i ∈ s, B :=
        Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

theorem Sz.pow {g : ℕ} {B : ℝ} {q : ℤ[X]} (h : Sz g B q) (k : ℕ) : Sz (k * g) (B ^ k) (q ^ k) := by
  induction k with
  | zero => simpa using Sz.one
  | succ k ih =>
    have := ih.mul h
    rw [pow_succ, pow_succ]
    exact this.mono (by ring_nf; exact le_rfl) le_rfl

theorem Sz.prod {ι : Type*} (s : Finset ι) {f : ι → ℤ[X]} {g : ℕ} {B : ℝ}
    (h : ∀ i ∈ s, Sz g B (f i)) : Sz (s.card * g) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sz.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).mono (by ring_nf; exact le_rfl) (by rw [pow_succ]; ring_nf; exact le_rfl)

theorem Sz.norm_evX_le {g : ℕ} {B : ℝ} {q : ℤ[X]} (h : Sz g B q) (ϖ : ℂ) :
    ‖evX ϖ q‖ ≤ B * max 1 ‖ϖ‖ ^ g := by
  rw [evX_apply, aeval_eq_eval_toC]
  have hd : (toC q).natDegree ≤ g := by rw [natDegree_toC]; exact h.1
  refine (norm_eval_le_l1 hd (le_max_left _ _) (le_max_right _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right h.2 (by positivity)

def MSz {d : ℕ} (g : ℕ) (B : ℝ) (A : Matrix (Fin d) (Fin d) ℤ[X]) : Prop :=
  ∀ i j, Sz g B (A i j)

theorem MSz.mul {d : ℕ} {g₁ g₂ : ℕ} {B₁ B₂ : ℝ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℤ[X]}
    (h₁ : MSz g₁ B₁ A₁) (h₂ : MSz g₂ B₂ A₂) : MSz (g₁ + g₂) (d * (B₁ * B₂)) (A₁ * A₂) := by
  intro i j
  rw [Matrix.mul_apply]
  have := Sz.sum (Finset.univ : Finset (Fin d)) (f := fun l => A₁ i l * A₂ l j)
    (fun l _ => (h₁ i l).mul (h₂ l j))
  simpa using this

theorem MSz.one (d : ℕ) : MSz 0 1 (1 : Matrix (Fin d) (Fin d) ℤ[X]) := by
  intro i j
  by_cases hij : i = j
  · rw [hij, Matrix.one_apply_eq]
    exact Sz.one
  · rw [Matrix.one_apply_ne hij]
    exact Sz.zero 0 zero_le_one

theorem MSz.pow {d : ℕ} (hd : 0 < d) {g : ℕ} {B : ℝ} {A : Matrix (Fin d) (Fin d) ℤ[X]}
    (h : MSz g B A) (k : ℕ) : MSz (k * g) ((d * B) ^ k) (A ^ k) := by
  have hB : 0 ≤ B := (h ⟨0, hd⟩ ⟨0, hd⟩).nonneg
  induction k with
  | zero => simpa using MSz.one d
  | succ k ih =>
    have := ih.mul h
    rw [pow_succ]
    intro i j
    exact (this i j).mono (by ring_nf; exact le_rfl) (le_of_eq (by ring))

theorem MSz_compMat {R : ℤ[X][X]} {d ρ : ℕ} {lam : ℝ} (hρ : ∀ j, (R.coeff j).natDegree ≤ ρ)
    (hlam : ∀ j, l1 (toC (R.coeff j)) ≤ lam) : MSz ρ lam (compMat R d) := by
  have hl0 : 0 ≤ lam := (l1_nonneg _).trans (hlam 0)
  intro i j
  unfold compMat
  split_ifs
  · exact ⟨hρ d, hlam d⟩
  · exact Sz.zero ρ hl0
  · exact Sz.neg ⟨hρ j, hlam j⟩

theorem MSz_transM {R M : ℤ[X][X]} {d D ρ gM : ℕ} {lam LM : ℝ} (hd : 0 < d)
    (hρ : ∀ j, (R.coeff j).natDegree ≤ ρ) (hlam : ∀ j, l1 (toC (R.coeff j)) ≤ lam)
    (hlam1 : 1 ≤ lam) (hgM : ∀ k, (M.coeff k).natDegree ≤ gM)
    (hLM : ∀ k, l1 (toC (M.coeff k)) ≤ LM) :
    MSz (gM + D * ρ) ((D + 1 : ℕ) * (LM * (d * lam) ^ D)) (transM R M d D) := by
  have hLM0 : 0 ≤ LM := (l1_nonneg _).trans (hLM 0)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdl : (1 : ℝ) ≤ d * lam := by nlinarith
  intro i j
  unfold transM
  rw [Matrix.sum_apply]
  have hterm : ∀ k ∈ range (D + 1), Sz (gM + D * ρ) (LM * (d * lam) ^ D)
      (((M.coeff k * R.coeff d ^ (D - k)) • (compMat R d) ^ k) i j) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Matrix.smul_apply, smul_eq_mul]
    have h1 : Sz gM LM (M.coeff k) := ⟨hgM k, hLM k⟩
    have h2 : Sz ((D - k) * ρ) (lam ^ (D - k)) (R.coeff d ^ (D - k)) :=
      Sz.pow ⟨hρ d, hlam d⟩ _
    have h3 := (MSz_compMat (d := d) hρ hlam).pow hd k i j
    refine ((h1.mul h2).mul h3).mono ?_ ?_
    · have : (D - k) * ρ + k * ρ = D * ρ := by rw [← Nat.add_mul, Nat.sub_add_cancel hk']
      omega
    · have hl : lam ^ (D - k) ≤ (d * lam) ^ (D - k) :=
        pow_le_pow_left₀ (by linarith) (by nlinarith) _
      calc LM * lam ^ (D - k) * (d * lam) ^ k ≤ LM * (d * lam) ^ (D - k) * (d * lam) ^ k := by
            gcongr
        _ = LM * (d * lam) ^ D := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk']
  have := Sz.sum (range (D + 1)) hterm
  rwa [card_range] at this

theorem Sz_det {d : ℕ} {g : ℕ} {B : ℝ} {A : Matrix (Fin d) (Fin d) ℤ[X]}
    (h : MSz g B A) : Sz (d * g) (d.factorial * B ^ d) A.det := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      Sz (d * g) (B ^ d) (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := by
    intro σ _
    have hp := Sz.prod (Finset.univ : Finset (Fin d)) (f := fun i => A (σ i) i)
      (fun i _ => h (σ i) i)
    rw [Finset.card_univ, Fintype.card_fin] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]
      exact hp
    · rw [hs, Units.neg_smul, one_smul]
      exact hp.neg
  have := Sz.sum _ hterm
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this

theorem norm_det_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {B : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A.det‖ ≤ d.factorial * B ^ d := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ B ^ d := by
    intro σ _
    have hp : ‖∏ i, A (σ i) i‖ ≤ B ^ d := by
      rw [norm_prod]
      calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin d, B :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => h (σ i) i
        _ = B ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]
      exact hp
    · rw [hs, Units.neg_smul, one_smul, norm_neg]
      exact hp
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem norm_adjugate_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {B : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ B) (i j : Fin d) :
    ‖adjugate A i j‖ ≤ d.factorial * (max 1 B) ^ d := by
  rw [adjugate_apply]
  refine norm_det_le _ fun i' j' => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [norm_one]
      exact le_max_left _ _
    · rw [norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  · exact (h i' j').trans (le_max_right _ _)

theorem transfer {ϖ e : ℂ} {R : ℤ[X][X]} {d : ℕ} (hd : R.natDegree = d) (hd1 : 0 < d)
    (hR : ev2 ϖ e R = 0) (hδ : evX ϖ (R.coeff d) ≠ 0)
    (hmin : ∀ c : ℤ[X][X], c ≠ 0 → c.natDegree < d → ev2 ϖ e c ≠ 0) {ρ : ℕ} {lam : ℝ}
    (hρ : ∀ j, (R.coeff j).natDegree ≤ ρ) (hlam : ∀ j, l1 (toC (R.coeff j)) ≤ lam)
    (hlam1 : 1 ≤ lam) {M : ℤ[X][X]} {D gM : ℕ} {LM : ℝ} (hD : M.natDegree ≤ D)
    (hM : ev2 ϖ e M ≠ 0) (hgM : ∀ k, (M.coeff k).natDegree ≤ gM)
    (hLM : ∀ k, l1 (toC (M.coeff k)) ≤ LM) :
    ∃ 𝒟 : ℤ[X], 𝒟 ≠ 0 ∧ 𝒟.natDegree ≤ d * (gM + D * ρ)
      ∧ l1 (toC 𝒟) ≤ d.factorial * ((D + 1 : ℕ) * (LM * (d * lam) ^ D)) ^ d
      ∧ ‖evX ϖ 𝒟‖ ≤ ‖evX ϖ (R.coeff d)‖ ^ D * ‖ev2 ϖ e M‖
          * (d * (d.factorial
            * (max 1 ((D + 1 : ℕ) * (LM * (d * lam) ^ D) * max 1 ‖ϖ‖ ^ (gM + D * ρ))) ^ d)
            * max 1 ‖e‖ ^ d) := by
  have hsz := MSz_transM (R := R) (M := M) (D := D) hd1 hρ hlam hlam1 hgM hLM
  have hdet := Sz_det hsz
  refine ⟨(transM R M d D).det, det_transM_ne_zero hd hR hδ hmin hD hM, hdet.1, hdet.2, ?_⟩
  rw [evX_det_transM hd hd1 hR hD, norm_mul, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  
  set B : ℝ := (D + 1 : ℕ) * (LM * (d * lam) ^ D) * max 1 ‖ϖ‖ ^ (gM + D * ρ) with hB
  have hentry : ∀ i j, ‖((transM R M d D).map (evX ϖ)) i j‖ ≤ B := fun i j => by
    rw [Matrix.map_apply]
    exact (hsz i j).norm_evX_le ϖ
  have hadj := norm_adjugate_le _ hentry
  simp only [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  have hE1 : (1 : ℝ) ≤ max 1 ‖e‖ := le_max_left _ _
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      ‖adjugate ((transM R M d D).map (evX ϖ)) ⟨0, hd1⟩ j * powVec e d j‖
        ≤ d.factorial * (max 1 B) ^ d * max 1 ‖e‖ ^ d := by
    intro j _
    rw [norm_mul, powVec, norm_pow]
    refine mul_le_mul (hadj _ j) ?_ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hE1 j.isLt.le)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Feldman.Auxiliary
section

namespace Azurite.Feldman

open Polynomial Finset

def idxJ (q₀ q n : ℕ) : Finset (ℕ × ℕ × ℕ) := range q₀ ×ˢ range q ×ˢ range n

theorem card_idxJ (q₀ q n : ℕ) : (idxJ q₀ q n).card = q₀ * (q * n) := by
  simp [idxJ]

noncomputable def coefC (n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (k l : ℕ) : ℂ :=
  ∑ τ ∈ range n, (y (k, l, τ) : ℂ) * ξ ^ τ

noncomputable def auxP (q₀ n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (l : ℕ) : ℂ[X] :=
  ∑ k ∈ range q₀, C (coefC n y ξ k l) * X ^ k

noncomputable def auxF (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (z : ℂ) : ℂ :=
  ∑ l ∈ range q, Complex.exp (l * z) * (auxP q₀ n y ξ l).eval z

noncomputable def auxV (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (s x : ℕ) (w : ℂ) : ℂ :=
  ∑ l ∈ range q, (-1 : ℂ) ^ (l * x)
    * (((shiftD (l : ℂ)) ^ s) (auxP q₀ n y ξ l)).eval (Complex.I * x * w)

variable {q₀ q n : ℕ} {y : ℕ × ℕ × ℕ → ℤ} {ξ : ℂ}

theorem auxV_pi (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (s x : ℕ) :
    auxV q₀ q n y ξ s x Real.pi
      = iteratedDeriv s (auxF q₀ q n y ξ) (Complex.I * x * Real.pi) := by
  unfold auxF
  rw [iteratedDeriv_expPoly]
  unfold auxV
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have h : (l : ℂ) * (Complex.I * x * Real.pi) = ((l * x : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

theorem differentiable_auxF (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) :
    Differentiable ℂ (auxF q₀ q n y ξ) := by
  unfold auxF
  fun_prop

theorem natDegree_auxP_le (q₀ n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (l : ℕ) :
    (auxP q₀ n y ξ l).natDegree ≤ q₀ - 1 := by
  unfold auxP
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have := mem_range.mp hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem norm_coefC_le {Cb : ℝ} (hy : ∀ j, |(y j : ℝ)| ≤ Cb) (hξ : ‖ξ‖ ≤ 5) (k l : ℕ) :
    ‖coefC n y ξ k l‖ ≤ n * (Cb * 5 ^ n) := by
  unfold coefC
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hy (0, 0, 0))
  calc ‖∑ τ ∈ range n, (y (k, l, τ) : ℂ) * ξ ^ τ‖ ≤ ∑ _τ ∈ range n, Cb * 5 ^ n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
        rw [norm_mul, Complex.norm_intCast, norm_pow]
        have hτ' := (mem_range.mp hτ).le
        exact mul_le_mul (hy _) ((pow_le_pow_left₀ (norm_nonneg _) hξ τ).trans
          (pow_le_pow_right₀ (by norm_num) hτ')) (by positivity) hCb
    _ = n * (Cb * 5 ^ n) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

theorem l1_X_pow (k : ℕ) : l1 (X ^ k : ℂ[X]) = 1 := by
  have := l1_X_pow_mul k (1 : ℂ[X])
  rwa [mul_one, l1_one] at this

theorem l1_auxP_le {Cb : ℝ} (hy : ∀ j, |(y j : ℝ)| ≤ Cb) (hξ : ‖ξ‖ ≤ 5) (l : ℕ) :
    l1 (auxP q₀ n y ξ l) ≤ q₀ * (n * (Cb * 5 ^ n)) := by
  unfold auxP
  refine (l1_sum_le _ _).trans ?_
  calc ∑ k ∈ range q₀, l1 (C (coefC n y ξ k l) * X ^ k)
      ≤ ∑ _k ∈ range q₀, (n * (Cb * 5 ^ n) : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [l1_C_mul, l1_X_pow, mul_one]
        exact norm_coefC_le hy hξ k l
    _ = q₀ * (n * (Cb * 5 ^ n)) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

theorem l1_shift_auxP_le {Cb : ℝ} (hy : ∀ j, |(y j : ℝ)| ≤ Cb) (hξ : ‖ξ‖ ≤ 5) {l : ℕ}
    (hl : l < q) (s : ℕ) :
    l1 (((shiftD (l : ℂ)) ^ s) (auxP q₀ n y ξ l))
      ≤ ((q₀ : ℝ) + q) ^ s * (q₀ * (n * (Cb * 5 ^ n))) := by
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hy (0, 0, 0))
  refine (l1_shiftD_pow_le (natDegree_auxP_le q₀ n y ξ l) (l : ℂ) s).trans ?_
  have h1 : (((q₀ - 1 : ℕ) : ℝ) + ‖(l : ℂ)‖) ≤ (q₀ : ℝ) + q := by
    rw [Complex.norm_natCast]
    have : ((q₀ - 1 : ℕ) : ℝ) ≤ q₀ := by exact_mod_cast Nat.sub_le q₀ 1
    have : (l : ℝ) ≤ q := by exact_mod_cast hl.le
    linarith
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 s) (l1_auxP_le hy hξ l)
    (l1_nonneg _) (by positivity)

theorem norm_auxV_le {Cb : ℝ} (hy : ∀ j, |(y j : ℝ)| ≤ Cb) (hξ : ‖ξ‖ ≤ 5) (s x : ℕ) {w : ℂ}
    {R : ℝ} (hR : 1 ≤ R) (hw : x * ‖w‖ ≤ R) :
    ‖auxV q₀ q n y ξ s x w‖
      ≤ q * (((q₀ : ℝ) + q) ^ s * (q₀ * (n * (Cb * 5 ^ n))) * R ^ q₀) := by
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hy (0, 0, 0))
  have hR0 : 0 ≤ R := by linarith
  unfold auxV
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ =>
    ((q₀ : ℝ) + q) ^ s * (q₀ * (n * (Cb * 5 ^ n))) * R ^ q₀) fun l hl => ?_).trans
    (le_of_eq (by rw [Finset.sum_const, card_range, nsmul_eq_mul]))
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hz : ‖Complex.I * x * w‖ ≤ R := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    exact hw
  refine (norm_eval_le_l1 (natDegree_shiftD_pow_le _ (natDegree_auxP_le q₀ n y ξ l) s) hR
    hz).trans ?_
  exact mul_le_mul (l1_shift_auxP_le hy hξ (mem_range.mp hl) s)
    (pow_le_pow_right₀ hR (Nat.sub_le _ _)) (by positivity) (by positivity)

theorem norm_auxV_sub_le {Cb : ℝ} (hy : ∀ j, |(y j : ℝ)| ≤ Cb) (hξ : ‖ξ‖ ≤ 5) (s x : ℕ)
    {w₁ w₂ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hw₁ : x * ‖w₁‖ ≤ R) (hw₂ : x * ‖w₂‖ ≤ R) :
    ‖auxV q₀ q n y ξ s x w₁ - auxV q₀ q n y ξ s x w₂‖
      ≤ ‖w₁ - w₂‖ * (x * (q * (q₀ * (((q₀ : ℝ) + q) ^ s * (q₀ * (n * (Cb * 5 ^ n)))
        * R ^ q₀)))) := by
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hy (0, 0, 0))
  have hR0 : 0 ≤ R := by linarith
  unfold auxV
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l ∈ range q,
      ‖(-1 : ℂ) ^ (l * x) * (((shiftD (l : ℂ)) ^ s) (auxP q₀ n y ξ l)).eval (Complex.I * x * w₁)
        - (-1 : ℂ) ^ (l * x)
          * (((shiftD (l : ℂ)) ^ s) (auxP q₀ n y ξ l)).eval (Complex.I * x * w₂)‖
      ≤ ‖w₁ - w₂‖ * (x * (q₀ * (((q₀ : ℝ) + q) ^ s * (q₀ * (n * (Cb * 5 ^ n))) * R ^ q₀))) := by
    intro l hl
    rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hz : ∀ w : ℂ, x * ‖w‖ ≤ R → ‖Complex.I * x * w‖ ≤ R := fun w hw => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
      exact hw
    have hd := natDegree_shiftD_pow_le (l : ℂ) (natDegree_auxP_le q₀ n y ξ l) s
    refine (norm_eval_sub_le hd hR (hz w₁ hw₁) (hz w₂ hw₂)).trans ?_
    have hdiff : ‖Complex.I * x * w₁ - Complex.I * x * w₂‖ = ‖w₁ - w₂‖ * x := by
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, mul_comm]
    rw [hdiff, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine mul_le_mul (by exact_mod_cast Nat.sub_le q₀ 1) ?_
      (mul_nonneg (l1_nonneg _) (pow_nonneg hR0 _)) (Nat.cast_nonneg _)
    exact mul_le_mul (l1_shift_auxP_le hy hξ (mem_range.mp hl) s)
      (pow_le_pow_right₀ hR (Nat.sub_le _ _)) (by positivity) (by positivity)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  ring

theorem norm_auxF_le {Cb : ℝ} (hy : ∀ j, |(y j : ℝ)| ≤ Cb) (hξ : ‖ξ‖ ≤ 5) {z : ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖auxF q₀ q n y ξ z‖ ≤ q * (Real.exp (q * R) * (q₀ * (n * (Cb * 5 ^ n)) * R ^ q₀)) := by
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hy (0, 0, 0))
  have hR0 : 0 ≤ R := by linarith
  unfold auxF
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ =>
    Real.exp (q * R) * (q₀ * (n * (Cb * 5 ^ n)) * R ^ q₀)) fun l hl => ?_).trans
    (le_of_eq (by rw [Finset.sum_const, card_range, nsmul_eq_mul]))
  rw [norm_mul]
  have hl' : (l : ℝ) ≤ q := by exact_mod_cast (mem_range.mp hl).le
  have h1 : ‖Complex.exp (l * z)‖ ≤ Real.exp (q * R) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul hl' hz (norm_nonneg _) (Nat.cast_nonneg _)
  have h2 : ‖(auxP q₀ n y ξ l).eval z‖ ≤ q₀ * (n * (Cb * 5 ^ n)) * R ^ q₀ :=
    (norm_eval_le_l1 (natDegree_auxP_le q₀ n y ξ l) hR hz).trans
      (mul_le_mul (l1_auxP_le hy hξ l) (pow_le_pow_right₀ hR (Nat.sub_le _ _))
        (by positivity) (by positivity))
  exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)

noncomputable def auxBeta (ξ : ℂ) (s x : ℕ) (w : ℂ) (j : ℕ × ℕ × ℕ) : ℂ :=
  ξ ^ j.2.2 * ((-1 : ℂ) ^ (j.2.1 * x)
    * (((shiftD (j.2.1 : ℂ)) ^ s) (X ^ j.1)).eval (Complex.I * x * w))

theorem auxV_eq_sum (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (s x : ℕ) (w : ℂ) :
    auxV q₀ q n y ξ s x w = ∑ j ∈ idxJ q₀ q n, (y j : ℂ) * auxBeta ξ s x w j := by
  unfold auxV auxP idxJ
  simp only [map_sum, ← smul_eq_C_mul, map_smul, eval_finsetSum, eval_smul, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold coefC auxBeta
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

noncomputable def auxE (s l k : ℕ) : ℤ[X] := ((shiftDZ (l : ℤ)) ^ s) (X ^ k)

theorem toC_auxE (s l k : ℕ) : toC (auxE s l k) = ((shiftD (l : ℂ)) ^ s) (X ^ k) := by
  unfold auxE
  rw [toC_shiftDZ_pow]
  simp [toC]

theorem natDegree_auxE_le (s l k : ℕ) : (auxE s l k).natDegree ≤ k := by
  rw [← natDegree_toC, toC_auxE]
  exact natDegree_shiftD_pow_le _ (natDegree_X_pow_le k) s

theorem sum_abs_coeff_auxE {q₀ : ℕ} (s l : ℕ) {k : ℕ} (hk : k < q₀) :
    ∑ j ∈ range q₀, |((auxE s l k).coeff j : ℝ)| ≤ ((k : ℝ) + l) ^ s := by
  have hdeg : (toC (auxE s l k)).natDegree < q₀ := by
    rw [natDegree_toC]
    exact (natDegree_auxE_le s l k).trans_lt hk
  have h1 : ∑ j ∈ range q₀, |((auxE s l k).coeff j : ℝ)| = l1 (toC (auxE s l k)) := by
    rw [l1_eq_sum_range hdeg]
    exact Finset.sum_congr rfl fun j _ => (norm_coeff_toC _ j).symm
  rw [h1, toC_auxE]
  have := l1_shiftD_pow_le (natDegree_X_pow_le (R := ℂ) k) (l : ℂ) s
  rwa [l1_X_pow, mul_one, Complex.norm_natCast] at this

noncomputable def auxQ (part : ℕ → ℤ) (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (s x : ℕ) : ℤ[X] :=
  ∑ jj ∈ idxJ q₀ q n, ∑ j ∈ range q₀,
    C (y jj * (-1) ^ (jj.2.1 * x) * (auxE s jj.2.1 jj.1).coeff j * (x : ℤ) ^ j * part j)
      * X ^ (jj.2.2 + j)

theorem auxV_eq_aeval (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (ξ : ℂ) (s x : ℕ) :
    auxV q₀ q n y ξ s x ξ
      = aeval ξ (auxQ reI q₀ q n y s x) + Complex.I * aeval ξ (auxQ imI q₀ q n y s x) := by
  rw [auxV_eq_sum]
  unfold auxQ
  simp only [map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun jj hjj => ?_
  rw [← Finset.sum_add_distrib]
  have hk : jj.1 < q₀ := by
    have := hjj
    simp only [idxJ, mem_product, mem_range] at this
    exact this.1
  unfold auxBeta
  rw [← toC_auxE, ← aeval_eq_eval_toC,
    aeval_eq_sum_range' ((natDegree_auxE_le s jj.2.1 jj.1).trans_lt hk), Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, aeval_X, eq_intCast, zsmul_eq_mul, map_intCast, map_natCast,
    map_neg, map_one]
  rw [mul_pow, mul_pow, I_pow_eq j]
  ring

theorem natDegree_auxQ_le (part : ℕ → ℤ) (q₀ q n : ℕ) (y : ℕ × ℕ × ℕ → ℤ) (s x : ℕ) :
    (auxQ part q₀ q n y s x).natDegree ≤ (n - 1) + (q₀ - 1) := by
  unfold auxQ
  refine natDegree_sum_le_of_forall_le _ _ fun jj hjj => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  simp only [idxJ, mem_product, mem_range] at hjj
  have := mem_range.mp hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem abs_coeff_auxQ_le {part : ℕ → ℤ} (hpart : ∀ j, |part j| ≤ 1) {Cb : ℝ}
    (hy : ∀ j, |(y j : ℝ)| ≤ Cb) (s x m : ℕ) :
    |((auxQ part q₀ q n y s x).coeff m : ℝ)|
      ≤ q₀ * (q * n) * (Cb * (((q₀ : ℝ) + q) ^ s * (max 1 x : ℝ) ^ q₀)) := by
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hy (0, 0, 0))
  unfold auxQ
  rw [finsetSum_coeff]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ =>
    Cb * (((q₀ : ℝ) + q) ^ s * (max 1 x : ℝ) ^ q₀)) fun jj hjj => ?_).trans
    (le_of_eq (by rw [Finset.sum_const, card_idxJ, nsmul_eq_mul]; push_cast; ring))
  simp only [idxJ, mem_product, mem_range] at hjj
  obtain ⟨hk, hl, -⟩ := hjj
  rw [finsetSum_coeff]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ range q₀,
      |((C (y jj * (-1) ^ (jj.2.1 * x) * (auxE s jj.2.1 jj.1).coeff j * (x : ℤ) ^ j * part j)
        * X ^ (jj.2.2 + j) : ℤ[X]).coeff m : ℝ)|
      ≤ Cb * (max 1 x : ℝ) ^ q₀ * |((auxE s jj.2.1 jj.1).coeff j : ℝ)| := by
    intro j hj
    have hj' := (mem_range.mp hj).le
    rw [coeff_C_mul_X_pow]
    split_ifs
    · push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_pow, Nat.abs_cast]
      have h1 : (x : ℝ) ^ j ≤ (max 1 x : ℝ) ^ q₀ :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) j).trans
          (pow_le_pow_right₀ (le_max_left _ _) hj')
      have h2 : |(part j : ℝ)| ≤ 1 := by exact_mod_cast hpart j
      have h3 := hy jj
      have h4 : 0 ≤ |((auxE s jj.2.1 jj.1).coeff j : ℝ)| := abs_nonneg _
      have h5 : (0 : ℝ) ≤ (x : ℝ) ^ j := by positivity
      calc |(y jj : ℝ)| * |((auxE s jj.2.1 jj.1).coeff j : ℝ)| * (x : ℝ) ^ j * |(part j : ℝ)|
          ≤ Cb * |((auxE s jj.2.1 jj.1).coeff j : ℝ)| * (max 1 x : ℝ) ^ q₀ * 1 := by
            gcongr
        _ = Cb * (max 1 x : ℝ) ^ q₀ * |((auxE s jj.2.1 jj.1).coeff j : ℝ)| := by ring
    · simp only [Int.cast_zero, abs_zero]
      positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hE := sum_abs_coeff_auxE s jj.2.1 hk
  have hE' : ((jj.1 : ℝ) + jj.2.1) ^ s ≤ ((q₀ : ℝ) + q) ^ s := by
    refine pow_le_pow_left₀ (by positivity) ?_ s
    have h1 : (jj.1 : ℝ) ≤ q₀ := by exact_mod_cast hk.le
    have h2 : (jj.2.1 : ℝ) ≤ q := by exact_mod_cast hl.le
    linarith
  calc Cb * (max 1 x : ℝ) ^ q₀ * ∑ j ∈ range q₀, |((auxE s jj.2.1 jj.1).coeff j : ℝ)|
      ≤ Cb * (max 1 x : ℝ) ^ q₀ * ((q₀ : ℝ) + q) ^ s :=
        mul_le_mul_of_nonneg_left (hE.trans hE') (by positivity)
    _ = Cb * (((q₀ : ℝ) + q) ^ s * (max 1 x : ℝ) ^ q₀) := by ring

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Feldman.Extrapolation
section

namespace Azurite.Feldman

open Complex Metric Finset

noncomputable def extE (X T : ℕ) (δ : ℝ) : ℝ :=
  ((X + 1 : ℕ) : ℝ) * ((10 * Real.pi * X) ^ (T * (X + 1 - 1))
    * (T * (δ * Real.exp (Real.pi / 2) / 1) * (10 * Real.pi * X / (Real.pi / 2)) ^ T))

theorem norm_node_sub (x x' : ℕ) :
    ‖Complex.I * (x : ℂ) * Real.pi - Complex.I * (x' : ℂ) * Real.pi‖
      = Real.pi * |(x : ℝ) - x'| := by
  have : Complex.I * (x : ℂ) * Real.pi - Complex.I * (x' : ℂ) * Real.pi
      = Complex.I * (((Real.pi * ((x : ℝ) - x') : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.pi_pos]

theorem norm_node (x : ℕ) : ‖Complex.I * (x : ℂ) * Real.pi‖ = Real.pi * x := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm]

theorem extrapolate {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {X T : ℕ} (hX : 1 ≤ X) {δ M : ℝ}
    (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ≤ X, ∀ i < T, ‖iteratedDeriv i φ (Complex.I * x * Real.pi)‖ ≤ δ)
    (hM : ∀ w : ℂ, ‖w‖ = 9 * Real.pi * X → ‖φ w‖ ≤ M) {z : ℂ}
    (hz : ‖z‖ ≤ 2 * Real.pi * X + 1) :
    ‖φ z‖ ≤ extE X T δ + (1 / 2) ^ (T * (X + 1)) * (M + extE X T δ) := by
  have hπ := Real.pi_pos
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hπX : (3 : ℝ) < Real.pi * X := by nlinarith
  set a : ℕ → ℂ := fun x => Complex.I * (x : ℂ) * Real.pi with ha
  have hmemI : ∀ x, x ∈ range (X + 1) ↔ x ≤ X := fun x => by
    rw [mem_range]
    omega
  have hxr : ∀ x ∈ range (X + 1), (x : ℝ) ≤ X := fun x hx => by
    exact_mod_cast (hmemI x).mp hx
  have hinj : Set.InjOn a (range (X + 1) : Set ℕ) := by
    intro x _ x' _ h
    have h0 : ‖a x - a x'‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [ha, norm_node_sub] at h0
    have : |(x : ℝ) - x'| = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hπ.ne'
      · exact h1
    have : (x : ℝ) = x' := by linarith [abs_eq_zero.mp this]
    exact_mod_cast this
  have hD : ∀ x ∈ range (X + 1), ∀ ξ ∈ closedBall (a x) (Real.pi / 2),
      (1 : ℝ) ≤ ‖hermQ (range (X + 1)) a T x ξ‖ := by
    intro x _ ξ hξ
    unfold hermQ
    rw [norm_prod]
    have h1 : (1 : ℝ) = ∏ _x' ∈ (range (X + 1)).erase x, (1 : ℝ) := by simp
    rw [h1]
    refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun x' hx' => ?_
    rw [norm_pow]
    refine one_le_pow₀ ?_
    have hne : x' ≠ x := Finset.ne_of_mem_erase hx'
    have hd : (1 : ℝ) ≤ |(x : ℝ) - x'| := by
      have : (x : ℤ) ≠ x' := by exact_mod_cast hne.symm
      have h2 : (1 : ℤ) ≤ |(x : ℤ) - x'| := Int.one_le_abs (sub_ne_zero.mpr this)
      exact_mod_cast h2
    have h3 : ‖a x - a x'‖ ≤ ‖a x - ξ‖ + ‖ξ - a x'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : ‖a x - ξ‖ ≤ Real.pi / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_closedBall.mp hξ
    rw [ha, norm_node_sub] at h3
    nlinarith
  have hnode : ∀ x ∈ range (X + 1), ‖a x‖ ≤ Real.pi * X := fun x hx => by
    rw [ha, norm_node]
    exact mul_le_mul_of_nonneg_left (hxr x hx) hπ.le
  have hmain := norm_le_of_small_jets (I := range (X + 1)) (a := a) (T := T) hφ hinj
    (ρ := Real.pi / 2) (D := 1) (δ := δ) (L := 10 * Real.pi * X) (r := 9 * Real.pi * X)
    (d := 8 * Real.pi * X) (M := M) (Lz := 4 * Real.pi * X) (by positivity) one_pos hD hδ0
    (fun x hx i hi => hδ x ((hmemI x).mp hx) i hi) (by nlinarith)
    (fun w hw x hx => (norm_sub_le _ _).trans (by linarith [hnode x hx]))
    (by positivity)
    (fun w hw x hx => by
      have h1 : ‖w‖ = 9 * Real.pi * X := mem_sphere_zero_iff_norm.mp hw
      have h2 := norm_sub_norm_le w (a x)
      linarith [hnode x hx])
    (fun w hw => hM w (mem_sphere_zero_iff_norm.mp hw)) (z := z) (by nlinarith)
    (fun x hx => (norm_sub_le _ _).trans (by nlinarith [hnode x hx]))
  have hratio : 4 * Real.pi * X / (8 * Real.pi * X) = 1 / 2 := by
    field_simp
    ring
  rw [hratio, card_range] at hmain
  exact hmain

theorem extrapolate_deriv {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {X T : ℕ} (hX : 1 ≤ X)
    {δ M : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ≤ X, ∀ i < T, ‖iteratedDeriv i φ (Complex.I * x * Real.pi)‖ ≤ δ)
    (hM : ∀ w : ℂ, ‖w‖ = 9 * Real.pi * X → ‖φ w‖ ≤ M) {x' : ℕ} (hx' : x' ≤ 2 * X) (σ : ℕ) :
    ‖iteratedDeriv σ φ (Complex.I * x' * Real.pi)‖
      ≤ σ.factorial * (extE X T δ + (1 / 2) ^ (T * (X + 1)) * (M + extE X T δ)) := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le σ one_pos
    (c := Complex.I * x' * Real.pi) hφ.diffContOnCl
    (C := extE X T δ + (1 / 2) ^ (T * (X + 1)) * (M + extE X T δ))
    (fun z hz => extrapolate hφ hX hδ0 hδ hM (by
      have h1 : ‖z - Complex.I * x' * Real.pi‖ = 1 := mem_sphere_iff_norm.mp hz
      have h2 : ‖z‖ ≤ ‖z - Complex.I * x' * Real.pi‖ + ‖Complex.I * (x' : ℂ) * Real.pi‖ := by
        have := norm_add_le (z - Complex.I * x' * Real.pi) (Complex.I * (x' : ℂ) * Real.pi)
        rwa [sub_add_cancel] at this
      rw [h1, norm_node] at h2
      have h3 : (x' : ℝ) ≤ 2 * X := by exact_mod_cast hx'
      nlinarith [Real.pi_pos]))
  rwa [one_pow, div_one] at h

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Feldman.Dirichlet
section

namespace Azurite.Feldman

open Finset

theorem box_index_bounds {N : ℕ} (hN : 0 < N) {t : ℝ} (h0 : 0 ≤ t) (hN' : t ≤ N) :
    (min (N - 1) ⌊t⌋₊ : ℕ) ≤ t ∧ t ≤ (min (N - 1) ⌊t⌋₊ : ℕ) + 1 := by
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hlt : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  rcases le_total ⌊t⌋₊ (N - 1) with h | h
  · rw [min_eq_right h]
    exact ⟨hfl, hlt.le⟩
  · rw [min_eq_left h]
    refine ⟨le_trans (by exact_mod_cast h) hfl, ?_⟩
    have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [this]
    exact hN'

theorem dirichlet_box {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ) (z N : ℕ) (A : ℝ)
    (hN : 0 < N) (hcard : N ^ Fintype.card ι < (z + 1) ^ Fintype.card κ)
    (hA : ∀ x : κ → ℕ, (∀ j, x j ≤ z) → ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ A) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ z) ∧
      ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ 2 * A / N := by
  classical
  
  set L : (κ → Fin (z + 1)) → ι → ℝ := fun x i => ∑ j, a i j * ((x j : ℕ) : ℝ) with hL
  have hLA : ∀ x i, |L x i| ≤ A := fun x i =>
    hA (fun j => (x j : ℕ)) (fun j => Nat.lt_succ_iff.mp (x j).isLt) i
  set t : (κ → Fin (z + 1)) → ι → ℝ := fun x i => (L x i + A) * N / (2 * A) with ht
  let φ : (κ → Fin (z + 1)) → (ι → Fin N) := fun x i =>
    ⟨min (N - 1) ⌊t x i⌋₊, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  have hc : Fintype.card (ι → Fin N) < Fintype.card (κ → Fin (z + 1)) := by
    simpa using hcard
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hc
  refine ⟨fun j => ((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro h
    apply hxy
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this
    exact Fin.ext (by omega)
  · intro j
    have h1 := (x j).isLt
    have h2 := (y j).isLt
    change |((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ)| ≤ (z : ℤ)
    rw [abs_le]
    constructor <;> omega
  · intro i
    have hdiff : ∑ j, a i j * (((((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ) : ℤ)) : ℝ) = L x i - L y i := by
      simp only [hL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hdiff]
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hLA x i)
    rcases hA0.eq_or_lt with hA' | hA'
    · have h1 := hLA x i
      have h2 := hLA y i
      rw [← hA'] at h1 h2 ⊢
      rw [abs_nonpos_iff.mp h1, abs_nonpos_iff.mp h2]
      simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hrange : ∀ w, 0 ≤ t w i ∧ t w i ≤ N := fun w => by
        have := abs_le.mp (hLA w i)
        simp only [ht]
        constructor
        · apply div_nonneg (mul_nonneg (by linarith) hNr.le) (by linarith)
        · rw [div_le_iff₀ (by linarith)]
          nlinarith
      have hk : (min (N - 1) ⌊t x i⌋₊ : ℕ) = min (N - 1) ⌊t y i⌋₊ := by
        have := congrFun hφ i
        simpa [φ] using this
      obtain ⟨hx1, hx2⟩ := box_index_bounds hN (hrange x).1 (hrange x).2
      obtain ⟨hy1, hy2⟩ := box_index_bounds hN (hrange y).1 (hrange y).2
      rw [hk] at hx1 hx2
      have habs : |t x i - t y i| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have he : L x i - L y i = (t x i - t y i) * (2 * A / N) := by
        simp only [ht]
        field_simp
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A / N)]
      calc |t x i - t y i| * (2 * A / N) ≤ 1 * (2 * A / N) := by gcongr
        _ = 2 * A / N := one_mul _

theorem dirichlet_box_rpow {r m : ℕ} (hm : 0 < m) (hmr : m ≤ r) (a : Fin m → Fin r → ℝ)
    (z : ℕ) (hz : 2 ≤ z) (A : ℝ)
    (hA : ∀ x : Fin r → ℕ, (∀ j, x j ≤ z) → ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ A) :
    ∃ x : Fin r → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ z) ∧
      ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ 2 * A / ((((z : ℝ) + 1) ^ r) ^ ((m : ℝ)⁻¹) - 2) := by
  set y : ℝ := (((z : ℝ) + 1) ^ r) ^ ((m : ℝ)⁻¹) with hy
  have hz1 : (3 : ℝ) ≤ (z : ℝ) + 1 := by
    have : (2 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hym : y ^ m = ((z : ℝ) + 1) ^ r := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hmR.ne',
      Real.rpow_one]
  have hy3 : 3 ≤ y := by
    have h1 : ((z : ℝ) + 1) ^ m ≤ ((z : ℝ) + 1) ^ r := pow_le_pow_right₀ (by linarith) hmr
    have h2 : (((z : ℝ) + 1) ^ m) ^ ((m : ℝ)⁻¹) = (z : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hmR.ne',
        Real.rpow_one]
    have h3 : (((z : ℝ) + 1) ^ m) ^ ((m : ℝ)⁻¹) ≤ y :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    linarith
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hfl' : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hfl3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy3)
  have hNcast : ((⌊y⌋₊ - 1 : ℕ) : ℝ) = (⌊y⌋₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hcard : (⌊y⌋₊ - 1) ^ m < (z + 1) ^ r := by
    have : (((⌊y⌋₊ - 1 : ℕ) : ℝ)) ^ m < ((z : ℝ) + 1) ^ r := by
      rw [← hym, hNcast]
      exact pow_lt_pow_left₀ (by linarith) (by
        have : (3 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hfl3
        linarith) hm.ne'
    exact_mod_cast this
  obtain ⟨x, hx0, hxz, hx⟩ := dirichlet_box a z (⌊y⌋₊ - 1) A (by omega)
    (by simpa using hcard) hA
  have hA0 : 0 ≤ A := by
    have := hA (fun _ => 0) (fun _ => Nat.zero_le _) ⟨0, hm⟩
    exact (abs_nonneg _).trans this
  refine ⟨x, hx0, hxz, fun i => (hx i).trans ?_⟩
  rw [hNcast]
  apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem dirichlet_box_finset {ι κ : Type*} (F : Finset ι) (J : Finset κ) (a : ι → κ → ℝ)
    (z N : ℕ) (A : ℝ) (hN : 0 < N) (hcard : N ^ F.card < (z + 1) ^ J.card)
    (hA : ∀ x : κ → ℕ, (∀ j, x j ≤ z) → ∀ i ∈ F, |∑ j ∈ J, a i j * (x j : ℝ)| ≤ A) :
    ∃ x : κ → ℤ, (∃ j ∈ J, x j ≠ 0) ∧ (∀ j, |x j| ≤ z) ∧
      ∀ i ∈ F, |∑ j ∈ J, a i j * (x j : ℝ)| ≤ 2 * A / N := by
  classical
  obtain ⟨x, hx0, hxz, hx⟩ := dirichlet_box (ι := F) (κ := J) (fun i j => a i j) z N A hN
    (by simpa using hcard)
    (fun x hxz i => by
      have := hA (fun j => if h : j ∈ J then x ⟨j, h⟩ else 0)
        (fun j => by
          by_cases h : j ∈ J
          · simpa [h] using hxz ⟨j, h⟩
          · simp [h]) i i.2
      rw [← Finset.sum_coe_sort J] at this
      simpa using this)
  refine ⟨fun j => if h : j ∈ J then x ⟨j, h⟩ else 0, ?_, fun j => ?_, fun i hi => ?_⟩
  · by_contra hall
    apply hx0
    funext j
    by_contra hj
    exact hall ⟨j, j.2, by simpa using hj⟩
  · by_cases h : j ∈ J
    · simpa [h] using hxz ⟨j, h⟩
    · simp [h]
  · have := hx ⟨i, hi⟩
    rw [← Finset.sum_coe_sort J]
    simpa using this

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Feldman.Theorem3
section

namespace Azurite.Feldman

open Polynomial Finset

theorem eq_zero_of_aeval_eq_zero {p R : ℤ[X]} (hp : Irreducible p) (hn : p.natDegree ≠ 0)
    {ξ : ℂ} (hξ : aeval ξ p = 0) (hR : aeval ξ R = 0) (hdeg : R.natDegree < p.natDegree) :
    R = 0 := by
  by_contra hR0
  have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hp.isPrimitive hn)).mp hp
  have hev : ∀ (q : ℤ[X]) (z : ℂ), aeval z (q.map (Int.castRingHom ℚ)) = aeval z q := fun q z =>
    aeval_map_algebraMap ℚ z q
  have hRq : R.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hR0
  by_cases hdvd : p.map (Int.castRingHom ℚ) ∣ R.map (Int.castRingHom ℚ)
  · have h1 := natDegree_le_of_dvd hdvd hRq
    rw [natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_map_eq_of_injective Int.cast_injective] at h1
    omega
  · obtain ⟨u, v, huv⟩ := (hq.coprime_iff_not_dvd).mpr hdvd
    have := congrArg (aeval ξ) huv
    rw [map_add, map_mul, map_mul, hev p ξ, hev R ξ, hξ, hR, mul_zero, mul_zero, add_zero,
      map_one] at this
    exact zero_ne_one this

structure Thm3Data where
  p : ℤ[X]
  ξ : ℂ
  H : ℝ
  N : ℕ
  q₀ : ℕ
  q : ℕ
  s₀ : ℕ
  x₀ : ℕ
  c : ℕ
  g : ℕ
  b : ℕ
  Φ : ℕ
  hp : Irreducible p
  hn : p.natDegree ≠ 0
  hξ : aeval ξ p = 0
  hH : ∀ i, |(p.coeff i : ℝ)| ≤ H
  hHN : (p.natDegree + 1) * H ≤ (2 : ℝ) ^ (N * b)
  hsmall : ‖ξ - Real.pi‖ * (2 : ℝ) ^ Φ < 1
  hsize : 64 * (q₀ + q + s₀ + p.natDegree) ≤ 2 ^ b
  hq₀ : 1 ≤ q₀
  hq : 1 ≤ q
  hx₀ : 1 ≤ x₀
  hqs : q ≤ s₀
  hx₀q : x₀ ≤ 2 * q₀
  h2 : g * (2 * s₀ * (x₀ + 1)) ≤ c * (q₀ * (q * p.natDegree))
  h3 : c + (3 * p.natDegree + 3 * b + b * s₀ + b * q₀)
      + (2 * p.natDegree * (c + (3 * p.natDegree + 3 * b + b * s₀ + b * q₀))
        + 2 * b * p.natDegree + 3 * (q₀ + p.natDegree) * (N * b)) + 4 ≤ g
  h4a : 42 * q ≤ s₀
  h4 : b * s₀ + c + (3 * p.natDegree + 3 * b + b * s₀ + b * q₀)
      + (2 * p.natDegree * (c + (3 * p.natDegree + 3 * b + b * s₀ + b * q₀))
        + 2 * b * p.natDegree + 3 * (q₀ + p.natDegree) * (N * b)) + 2 ≤ (s₀ - 42 * q) * x₀
  h5 : 2 * b * s₀ * q₀ + 2 * b * s₀ + c + (3 * p.natDegree + 3 * b + b * s₀ + b * q₀)
      + (2 * p.natDegree * (c + (3 * p.natDegree + 3 * b + b * s₀ + b * q₀))
        + 2 * b * p.natDegree + 3 * (q₀ + p.natDegree) * (N * b)) + 4 * b + 6 ≤ Φ
  h6 : q + b * q + q₀ + c + (3 * p.natDegree + 3 * b + b * s₀ + b * q₀) + 3 * b
      + p.natDegree * (b + c + N * b) + 1 ≤ Φ

namespace Thm3Data

variable (D : Thm3Data)

noncomputable abbrev n : ℕ := D.p.natDegree

noncomputable abbrev W : ℕ := 3 * D.n + 3 * D.b + D.b * D.s₀ + D.b * D.q₀

noncomputable abbrev Y : ℕ :=
  2 * D.n * (D.c + D.W) + 2 * D.b * D.n + 3 * (D.q₀ + D.n) * (D.N * D.b)

theorem n_pos : 1 ≤ D.n := Nat.one_le_iff_ne_zero.mpr D.hn

theorem cast_le_two_pow {a : ℕ} (h : a ≤ 64 * (D.q₀ + D.q + D.s₀ + D.n)) :
    (a : ℝ) ≤ (2 : ℝ) ^ D.b := by
  exact_mod_cast h.trans D.hsize

theorem eps_lt : ‖D.ξ - Real.pi‖ < 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ D.Φ := one_le_pow₀ (by norm_num)
  have h2 := D.hsmall
  nlinarith [norm_nonneg (D.ξ - Real.pi)]

theorem norm_ξ_le : ‖D.ξ‖ ≤ 5 := by
  have h1 : ‖D.ξ‖ ≤ ‖D.ξ - Real.pi‖ + ‖(Real.pi : ℂ)‖ := by
    have := norm_add_le (D.ξ - Real.pi) (Real.pi : ℂ)
    rwa [sub_add_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h1
  linarith [D.eps_lt, Real.pi_lt_four]

theorem eps_mul_lt {e : ℕ} (he : e ≤ D.Φ) : ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ e < 1 := by
  have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ D.Φ := pow_le_pow_right₀ (by norm_num) he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) D.hsmall

theorem five_pow_le (n : ℕ) : (5 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

theorem q₀_le : (D.q₀ : ℝ) ≤ (2 : ℝ) ^ D.b := D.cast_le_two_pow (by omega)
theorem q_le : (D.q : ℝ) ≤ (2 : ℝ) ^ D.b := D.cast_le_two_pow (by omega)
theorem s₀_le : (D.s₀ : ℝ) ≤ (2 : ℝ) ^ D.b := D.cast_le_two_pow (by omega)
theorem n_le : (D.n : ℝ) ≤ (2 : ℝ) ^ D.b := D.cast_le_two_pow (by omega)

theorem add_pow_le {s : ℕ} (hs : s ≤ D.s₀) :
    ((D.q₀ : ℝ) + D.q) ^ s ≤ ((2 : ℝ) ^ D.b) ^ D.s₀ := by
  have h1 : (D.q₀ : ℝ) + D.q ≤ (2 : ℝ) ^ D.b := by
    have := D.cast_le_two_pow (a := D.q₀ + D.q) (by omega)
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D.b := one_le_pow₀ (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) h1 s).trans (pow_le_pow_right₀ h2 hs)

theorem size_le {s : ℕ} (hs : s ≤ D.s₀) :
    (D.q : ℝ) * (((D.q₀ : ℝ) + D.q) ^ s * (D.q₀ * (D.n * ((2 : ℝ) ^ D.c * 5 ^ D.n)))
      * ((2 : ℝ) ^ D.b) ^ D.q₀) ≤ (2 : ℝ) ^ (D.c + D.W) := by
  have h1 := D.q_le
  have h2 := D.add_pow_le hs
  have h3 := D.q₀_le
  have h4 := D.n_le
  have h5 := five_pow_le D.n
  calc (D.q : ℝ) * (((D.q₀ : ℝ) + D.q) ^ s * (D.q₀ * (D.n * ((2 : ℝ) ^ D.c * 5 ^ D.n)))
        * ((2 : ℝ) ^ D.b) ^ D.q₀)
      ≤ (2 : ℝ) ^ D.b * (((2 : ℝ) ^ D.b) ^ D.s₀ * ((2 : ℝ) ^ D.b * ((2 : ℝ) ^ D.b
          * ((2 : ℝ) ^ D.c * (2 : ℝ) ^ (3 * D.n)))) * ((2 : ℝ) ^ D.b) ^ D.q₀) := by gcongr
    _ = (2 : ℝ) ^ (D.c + D.W) := by
        rw [← pow_mul, ← pow_mul]
        simp only [← pow_add]
        congr 1
        unfold W
        ring

variable {y : ℕ × ℕ × ℕ → ℤ}

theorem norm_auxV_le_two_pow (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) {s x : ℕ} (hs : s ≤ D.s₀)
    (hx : x ≤ 4 * D.q₀) {w : ℂ} (hw : ‖w‖ ≤ 5) :
    ‖auxV D.q₀ D.q D.n y D.ξ s x w‖ ≤ (2 : ℝ) ^ (D.c + D.W) := by
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ D.b := one_le_pow₀ (by norm_num)
  have hxw : (x : ℝ) * ‖w‖ ≤ (2 : ℝ) ^ D.b := by
    have h1 : (x : ℝ) ≤ 4 * D.q₀ := by exact_mod_cast hx
    have h2 := D.cast_le_two_pow (a := 20 * D.q₀) (by omega)
    push_cast at h2
    nlinarith [norm_nonneg w, Nat.cast_nonneg (α := ℝ) x]
  exact (norm_auxV_le hy D.norm_ξ_le s x hR hxw).trans (D.size_le hs)

theorem norm_auxV_pi_sub_le (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) {s x : ℕ} (hs : s ≤ D.s₀)
    (hx : x ≤ 4 * D.q₀) :
    ‖auxV D.q₀ D.q D.n y D.ξ s x Real.pi - auxV D.q₀ D.q D.n y D.ξ s x D.ξ‖
      ≤ ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ (D.c + D.W + 2 * D.b) := by
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ D.b := one_le_pow₀ (by norm_num)
  have h20 := D.cast_le_two_pow (a := 20 * D.q₀) (by omega)
  push_cast at h20
  have hx' : (x : ℝ) ≤ 4 * D.q₀ := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxw : ∀ w : ℂ, ‖w‖ ≤ 5 → (x : ℝ) * ‖w‖ ≤ (2 : ℝ) ^ D.b := fun w hw => by
    nlinarith [norm_nonneg w]
  have hπ : ‖(Real.pi : ℂ)‖ ≤ 5 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_four]
  refine (norm_auxV_sub_le hy D.norm_ξ_le s x hR (hxw _ hπ) (hxw _ D.norm_ξ_le)).trans ?_
  rw [norm_sub_rev]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hsize := D.size_le hs
  have hxb : (x : ℝ) ≤ (2 : ℝ) ^ D.b := by linarith
  have hq₀ := D.q₀_le
  have hnn : (0 : ℝ) ≤ ((D.q₀ : ℝ) + D.q) ^ s * (D.q₀ * (D.n * ((2 : ℝ) ^ D.c * 5 ^ D.n)))
      * ((2 : ℝ) ^ D.b) ^ D.q₀ := by positivity
  calc (x : ℝ) * (D.q * (D.q₀ * (((D.q₀ : ℝ) + D.q) ^ s
        * (D.q₀ * (D.n * ((2 : ℝ) ^ D.c * 5 ^ D.n))) * ((2 : ℝ) ^ D.b) ^ D.q₀)))
      = x * (D.q₀ * (D.q * (((D.q₀ : ℝ) + D.q) ^ s
        * (D.q₀ * (D.n * ((2 : ℝ) ^ D.c * 5 ^ D.n))) * ((2 : ℝ) ^ D.b) ^ D.q₀))) := by ring
    _ ≤ (2 : ℝ) ^ D.b * ((2 : ℝ) ^ D.b * (2 : ℝ) ^ (D.c + D.W)) := by
        gcongr
    _ = (2 : ℝ) ^ (D.c + D.W + 2 * D.b) := by
        simp only [← pow_add]
        congr 1
        ring

theorem exponent_liouville (b cw n q₀ N : ℕ) (hn : 1 ≤ n) :
    b + cw + (n - 1) * (2 * b + 2 * cw) + N * b * (3 * (q₀ + n))
      ≤ 2 * n * cw + 2 * b * n + 3 * (q₀ + n) * (N * b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (m * b), Nat.zero_le (m * cw)]

theorem abs_coeff_auxQ_le_two_pow {part : ℕ → ℤ} (hpart : ∀ j, |part j| ≤ 1)
    (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) {s x : ℕ} (hs : s ≤ D.s₀) (hx : x ≤ 4 * D.q₀)
    (m : ℕ) :
    |((auxQ part D.q₀ D.q D.n y s x).coeff m : ℝ)| ≤ (2 : ℝ) ^ (D.c + D.W) := by
  refine (abs_coeff_auxQ_le hpart hy s x m).trans ?_
  have h1 := D.q₀_le
  have h2 := D.q_le
  have h3 := D.n_le
  have h4 := D.add_pow_le hs
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ D.b := one_le_pow₀ (by norm_num)
  have h5 : (max 1 (x : ℝ)) ^ D.q₀ ≤ ((2 : ℝ) ^ D.b) ^ D.q₀ := by
    refine pow_le_pow_left₀ (by positivity) (max_le hR ?_) _
    exact D.cast_le_two_pow (hx.trans (by omega))
  calc (D.q₀ : ℝ) * (D.q * D.n) * ((2 : ℝ) ^ D.c
        * (((D.q₀ : ℝ) + D.q) ^ s * (max 1 (x : ℝ)) ^ D.q₀))
      ≤ (2 : ℝ) ^ D.b * ((2 : ℝ) ^ D.b * (2 : ℝ) ^ D.b) * ((2 : ℝ) ^ D.c
        * (((2 : ℝ) ^ D.b) ^ D.s₀ * ((2 : ℝ) ^ D.b) ^ D.q₀)) := by gcongr
    _ = (2 : ℝ) ^ (3 * D.b + D.c + D.b * D.s₀ + D.b * D.q₀) := by
        rw [← pow_mul, ← pow_mul]
        simp only [← pow_add]
        congr 1
        ring
    _ ≤ (2 : ℝ) ^ (D.c + D.W) := pow_le_pow_right₀ (by norm_num) (by unfold W; omega)

theorem auxV_ξ_eq_zero (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) {s x : ℕ} (hs : s ≤ D.s₀)
    (hx : x ≤ 4 * D.q₀) (hlt : ‖auxV D.q₀ D.q D.n y D.ξ s x D.ξ‖ * (2 : ℝ) ^ D.Y < 1) :
    auxV D.q₀ D.q D.n y D.ξ s x D.ξ = 0 := by
  by_contra hne
  rw [auxV_eq_aeval] at hne hlt
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ (D.c + D.W) := one_le_pow₀ (by norm_num)
  have hL := liouville_gaussian D.hp D.hn D.hξ hne (M := (D.n - 1) + (D.q₀ - 1))
    (natDegree_auxQ_le reI D.q₀ D.q D.n y s x) (natDegree_auxQ_le imI D.q₀ D.q D.n y s x)
    hA1 (D.abs_coeff_auxQ_le_two_pow abs_reI_le hy hs hx)
    (D.abs_coeff_auxQ_le_two_pow abs_imI_le hy hs hx) D.hH
  have hn1 := D.n_pos
  have hq₀1 := D.hq₀
  set Ml : ℕ := (D.n - 1) + (D.q₀ - 1) with hMl
  
  have t1 : 2 * ((Ml : ℝ) + 1) ≤ (2 : ℝ) ^ D.b := by
    have := D.cast_le_two_pow (a := 2 * (Ml + 1)) (by omega)
    push_cast at this
    exact this
  have t2 : 2 * (Ml : ℝ) + 1 ≤ (2 : ℝ) ^ D.b := by
    have := D.cast_le_two_pow (a := 2 * Ml + 1) (by omega)
    push_cast at this
    exact this
  have hH0 : 0 ≤ D.H := (abs_nonneg _).trans (D.hH 0)
  have hbase0 : (0 : ℝ) ≤ (D.p.natDegree + 1) * D.H := by positivity
  have t3 : (((D.p.natDegree : ℝ) + 1) * D.H) ^ (3 * Ml)
      ≤ ((2 : ℝ) ^ (D.N * D.b)) ^ (3 * (D.q₀ + D.n)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (D.N * D.b) := one_le_pow₀ (by norm_num)
    exact (pow_le_pow_left₀ hbase0 D.hHN _).trans (pow_le_pow_right₀ h1 (by omega))
  have hbig : 2 * ((Ml : ℝ) + 1) * (2 : ℝ) ^ (D.c + D.W)
      * ((2 * (Ml : ℝ) + 1) * (2 * ((Ml : ℝ) + 1) * ((2 : ℝ) ^ (D.c + D.W)) ^ 2))
        ^ (D.p.natDegree - 1)
      * (((D.p.natDegree : ℝ) + 1) * D.H) ^ (3 * Ml) ≤ (2 : ℝ) ^ D.Y := by
    calc 2 * ((Ml : ℝ) + 1) * (2 : ℝ) ^ (D.c + D.W)
          * ((2 * (Ml : ℝ) + 1) * (2 * ((Ml : ℝ) + 1) * ((2 : ℝ) ^ (D.c + D.W)) ^ 2))
            ^ (D.p.natDegree - 1)
          * (((D.p.natDegree : ℝ) + 1) * D.H) ^ (3 * Ml)
        ≤ (2 : ℝ) ^ D.b * (2 : ℝ) ^ (D.c + D.W)
          * ((2 : ℝ) ^ D.b * ((2 : ℝ) ^ D.b * ((2 : ℝ) ^ (D.c + D.W)) ^ 2))
            ^ (D.p.natDegree - 1)
          * ((2 : ℝ) ^ (D.N * D.b)) ^ (3 * (D.q₀ + D.n)) := by gcongr
      _ = (2 : ℝ) ^ (D.b + (D.c + D.W) + (D.n - 1) * (2 * D.b + 2 * (D.c + D.W))
            + D.N * D.b * (3 * (D.q₀ + D.n))) := by
          simp only [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ (2 : ℝ) ^ D.Y := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have := exponent_liouville D.b (D.c + D.W) D.n D.q₀ D.N hn1
          unfold Y
          omega
  have hnn := norm_nonneg (aeval D.ξ (auxQ reI D.q₀ D.q D.n y s x)
    + Complex.I * aeval D.ξ (auxQ imI D.q₀ D.q D.n y s x))
  have := mul_le_mul_of_nonneg_left hbig hnn
  linarith

theorem exp_nine_pi_le (k : ℕ) : Real.exp (9 * Real.pi * k) ≤ (2 : ℝ) ^ (42 * k) := by
  have h1 : 9 * Real.pi ≤ 42 * Real.log 2 := by
    have := Real.log_two_gt_d9
    have := Real.pi_lt_d2
    linarith
  have h2 : Real.exp (9 * Real.pi * k) ≤ Real.exp (42 * Real.log 2 * k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k))
  refine h2.trans (le_of_eq ?_)
  rw [show 42 * Real.log 2 * (k : ℝ) = ((42 * k : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]

def Zero (y : ℕ × ℕ × ℕ → ℤ) (X : ℕ) : Prop :=
  ∀ s < D.s₀, ∀ x ≤ X, auxV D.q₀ D.q D.n y D.ξ s x D.ξ = 0

theorem Zero.mono {X X' : ℕ} (h : D.Zero y X) (hX : X' ≤ X) : D.Zero y X' :=
  fun s hs x hx => h s hs x (hx.trans hX)

theorem norm_iteratedDeriv_le_of_zero (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) {X : ℕ}
    (hX : X ≤ 4 * D.q₀) (hZ : D.Zero y X) {i x : ℕ} (hi : i < D.s₀) (hx : x ≤ X) :
    ‖iteratedDeriv i (auxF D.q₀ D.q D.n y D.ξ) (Complex.I * x * Real.pi)‖
      ≤ ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ (D.c + D.W + 2 * D.b) := by
  rw [← auxV_pi]
  have := D.norm_auxV_pi_sub_le hy hi.le (hx.trans hX)
  rwa [hZ i hi x hx, sub_zero] at this

theorem norm_auxF_circle_le (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) {X : ℕ} (hX1 : 1 ≤ X)
    (hX : X ≤ 2 * D.q₀) {w : ℂ} (hw : ‖w‖ = 9 * Real.pi * X) :
    ‖auxF D.q₀ D.q D.n y D.ξ w‖ ≤ (2 : ℝ) ^ (42 * D.q * X + D.c + D.W) := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hR1 : (1 : ℝ) ≤ 9 * Real.pi * X := by nlinarith
  have hRb : 9 * Real.pi * X ≤ (2 : ℝ) ^ D.b := by
    have h1 : (X : ℝ) ≤ 2 * D.q₀ := by exact_mod_cast hX
    have h2 := D.cast_le_two_pow (a := 64 * D.q₀) (by omega)
    push_cast at h2
    nlinarith
  refine (norm_auxF_le hy D.norm_ξ_le hR1 hw.le).trans ?_
  have h1 := D.q_le
  have h3 := D.q₀_le
  have h4 := D.n_le
  have h5 := five_pow_le D.n
  have hexp : Real.exp (D.q * (9 * Real.pi * X)) ≤ (2 : ℝ) ^ (42 * (D.q * X)) := by
    have := exp_nine_pi_le (D.q * X)
    rw [show 9 * Real.pi * ((D.q * X : ℕ) : ℝ) = D.q * (9 * Real.pi * X) by push_cast; ring]
      at this
    exact this
  have hpow : (9 * Real.pi * X) ^ D.q₀ ≤ ((2 : ℝ) ^ D.b) ^ D.q₀ :=
    pow_le_pow_left₀ (by positivity) hRb _
  calc (D.q : ℝ) * (Real.exp (D.q * (9 * Real.pi * X))
        * (D.q₀ * (D.n * ((2 : ℝ) ^ D.c * 5 ^ D.n)) * (9 * Real.pi * X) ^ D.q₀))
      ≤ (2 : ℝ) ^ D.b * ((2 : ℝ) ^ (42 * (D.q * X))
        * ((2 : ℝ) ^ D.b * ((2 : ℝ) ^ D.b * ((2 : ℝ) ^ D.c * (2 : ℝ) ^ (3 * D.n)))
          * ((2 : ℝ) ^ D.b) ^ D.q₀)) := by gcongr
    _ = (2 : ℝ) ^ (D.b + 42 * (D.q * X) + 2 * D.b + D.c + 3 * D.n + D.b * D.q₀) := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ (2 : ℝ) ^ (42 * D.q * X + D.c + D.W) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have : 42 * (D.q * X) = 42 * D.q * X := by ring
        unfold W
        omega

theorem extE_le {X : ℕ} (hX1 : 1 ≤ X) (hX : X ≤ 2 * D.q₀) {δ : ℝ} (hδ : 0 ≤ δ) :
    extE X D.s₀ δ ≤ δ * (2 : ℝ) ^ (2 * D.b + 3 + D.b * D.s₀ * X + D.b * D.s₀) := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX2 : (X : ℝ) ≤ 2 * D.q₀ := by exact_mod_cast hX
  have h64 := D.cast_le_two_pow (a := 64 * D.q₀) (by omega)
  push_cast at h64
  have h10 : 10 * Real.pi * X ≤ (2 : ℝ) ^ D.b := by nlinarith
  have h20 : 10 * Real.pi * X / (Real.pi / 2) ≤ (2 : ℝ) ^ D.b := by
    have : 10 * Real.pi * X / (Real.pi / 2) = 20 * X := by
      field_simp
      ring
    rw [this]
    nlinarith
  have hX1' : ((X + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ D.b := D.cast_le_two_pow (by omega)
  have hs := D.s₀_le
  have hexp : Real.exp (Real.pi / 2) ≤ 8 := by
    have h1 : Real.exp (Real.pi / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hp1 : (10 * Real.pi * X) ^ (D.s₀ * (X + 1 - 1)) ≤ ((2 : ℝ) ^ D.b) ^ (D.s₀ * X) := by
    rw [Nat.add_sub_cancel]
    exact pow_le_pow_left₀ (by positivity) h10 _
  have hp2 : (10 * Real.pi * X / (Real.pi / 2)) ^ D.s₀ ≤ ((2 : ℝ) ^ D.b) ^ D.s₀ :=
    pow_le_pow_left₀ (by positivity) h20 _
  unfold extE
  calc ((X + 1 : ℕ) : ℝ) * ((10 * Real.pi * X) ^ (D.s₀ * (X + 1 - 1))
        * (D.s₀ * (δ * Real.exp (Real.pi / 2) / 1) * (10 * Real.pi * X / (Real.pi / 2)) ^ D.s₀))
      ≤ (2 : ℝ) ^ D.b * (((2 : ℝ) ^ D.b) ^ (D.s₀ * X)
        * ((2 : ℝ) ^ D.b * (δ * 8 / 1) * ((2 : ℝ) ^ D.b) ^ D.s₀)) := by gcongr
    _ = δ * (2 : ℝ) ^ (2 * D.b + 3 + D.b * D.s₀ * X + D.b * D.s₀) := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, div_one, ← pow_mul, ← pow_mul]
        simp only [pow_add]
        ring

theorem extE_nonneg (X T : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ extE X T δ := by
  unfold extE
  have := Real.pi_pos
  positivity

theorem zero_step (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) {X : ℕ} (hX₀ : D.x₀ ≤ X)
    (hX : X ≤ 2 * D.q₀) (hZ : D.Zero y X) : D.Zero y (2 * X) := by
  intro σ hσ x' hx'
  have hX1 : 1 ≤ X := D.hx₀.trans hX₀
  refine D.auxV_ξ_eq_zero hy hσ.le (hx'.trans (by omega)) ?_
  set ε : ℝ := ‖D.ξ - Real.pi‖ with hε
  have hε0 : 0 ≤ ε := norm_nonneg _
  set δ : ℝ := ε * (2 : ℝ) ^ (D.c + D.W + 2 * D.b) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hderiv := extrapolate_deriv (differentiable_auxF D.q₀ D.q D.n y D.ξ) hX1 hδ0
    (fun x hx i hi => D.norm_iteratedDeriv_le_of_zero hy (hX.trans (by omega)) hZ hi hx)
    (fun w hw => D.norm_auxF_circle_le hy hX1 hX hw) hx' σ
  rw [← auxV_pi] at hderiv
  have hE := D.extE_le hX1 hX hδ0
  have hE0 := extE_nonneg X D.s₀ hδ0
  
  have hfac : (σ.factorial : ℝ) ≤ (2 : ℝ) ^ (D.b * D.s₀) := by
    have h1 : σ.factorial ≤ D.s₀ ^ D.s₀ :=
      (Nat.factorial_le hσ.le).trans (Nat.factorial_le_pow D.s₀)
    have h2 : ((D.s₀ ^ D.s₀ : ℕ) : ℝ) ≤ ((2 : ℝ) ^ D.b) ^ D.s₀ := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) D.s₀_le _
    rw [pow_mul]
    exact (by exact_mod_cast h1 : (σ.factorial : ℝ) ≤ ((D.s₀ ^ D.s₀ : ℕ) : ℝ)).trans h2
  have hsub := D.norm_auxV_pi_sub_le hy hσ.le (x := x') (hx'.trans (by omega))
  rw [← hε, ← hδ] at hsub
  set Vπ := auxV D.q₀ D.q D.n y D.ξ σ x' Real.pi with hVπ
  set Vξ := auxV D.q₀ D.q D.n y D.ξ σ x' D.ξ with hVξ
  have hVle : ‖Vξ‖ ≤ ‖Vπ‖ + δ := by
    have h1 : ‖Vξ‖ ≤ ‖Vπ‖ + ‖Vπ - Vξ‖ := by
      have := norm_sub_le Vπ (Vπ - Vξ)
      rwa [sub_sub_cancel] at this
    linarith
  
  set P : ℝ := (2 : ℝ) ^ (D.b * D.s₀) with hP
  set Mb : ℝ := (2 : ℝ) ^ (42 * D.q * X + D.c + D.W) with hMb
  set EB : ℝ := δ * (2 : ℝ) ^ (2 * D.b + 3 + D.b * D.s₀ * X + D.b * D.s₀) with hEB
  set hh : ℝ := (1 / 2 : ℝ) ^ (D.s₀ * X) with hhh
  have hP0 : 0 < P := by positivity
  have hMb0 : 0 < Mb := by positivity
  have hEB0 : 0 ≤ EB := by positivity
  have hhh0 : 0 ≤ hh := by positivity
  have hhh1 : hh ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhle : (1 / 2 : ℝ) ^ (D.s₀ * (X + 1)) ≤ hh :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  have hVπ' : ‖Vπ‖ ≤ P * (2 * EB + hh * Mb) := by
    have h1 : extE X D.s₀ δ + (1 / 2 : ℝ) ^ (D.s₀ * (X + 1)) * (Mb + extE X D.s₀ δ)
        ≤ 2 * EB + hh * Mb := by
      have h2 : (1 / 2 : ℝ) ^ (D.s₀ * (X + 1)) * (Mb + extE X D.s₀ δ)
          ≤ hh * (Mb + EB) := mul_le_mul hhle (by linarith) (by positivity) hhh0
      nlinarith
    have h3 : 0 ≤ extE X D.s₀ δ + (1 / 2 : ℝ) ^ (D.s₀ * (X + 1)) * (Mb + extE X D.s₀ δ) := by
      positivity
    exact hderiv.trans (mul_le_mul hfac h1 h3 hP0.le)
  
  have hbx : D.b * D.s₀ * X ≤ 2 * D.b * D.s₀ * D.q₀ := by
    calc D.b * D.s₀ * X ≤ D.b * D.s₀ * (2 * D.q₀) := Nat.mul_le_mul_left _ hX
      _ = 2 * D.b * D.s₀ * D.q₀ := by ring
  have hE1 : D.b * D.s₀ + (D.c + D.W + 2 * D.b)
      + (2 * D.b + 3 + D.b * D.s₀ * X + D.b * D.s₀) + D.Y + 3 ≤ D.Φ := by
    have := D.h5
    change _ + D.c + D.W + D.Y + _ + _ ≤ _ at this
    linarith
  have hE3 : D.c + D.W + 2 * D.b + D.Y + 2 ≤ D.Φ := by
    have := D.h5
    change _ + D.c + D.W + D.Y + _ + _ ≤ _ at this
    omega
  have hE2 : D.b * D.s₀ + (42 * D.q * X + D.c + D.W) + D.Y + 2 ≤ D.s₀ * X := by
    have h4 := D.h4
    change D.b * D.s₀ + D.c + D.W + D.Y + 2 ≤ _ at h4
    have h1 : (D.s₀ - 42 * D.q) * D.x₀ ≤ (D.s₀ - 42 * D.q) * X := Nat.mul_le_mul_left _ hX₀
    have h2 : D.s₀ * X = (D.s₀ - 42 * D.q) * X + 42 * D.q * X := by
      rw [← Nat.add_mul, Nat.sub_add_cancel D.h4a]
    linarith
  
  have f1 : P * EB * (2 : ℝ) ^ D.Y < 1 / 8 := by
    have h1 := D.eps_mul_lt hE1
    rw [← hε] at h1
    have h2 : P * EB * (2 : ℝ) ^ D.Y * 8 = ε * (2 : ℝ) ^ (D.b * D.s₀ + (D.c + D.W + 2 * D.b)
        + (2 * D.b + 3 + D.b * D.s₀ * X + D.b * D.s₀) + D.Y + 3) := by
      rw [hP, hEB, hδ]
      simp only [pow_add]
      ring
    linarith
  have f3 : δ * (2 : ℝ) ^ D.Y < 1 / 4 := by
    have h1 := D.eps_mul_lt hE3
    rw [← hε] at h1
    have h2 : δ * (2 : ℝ) ^ D.Y * 4 = ε * (2 : ℝ) ^ (D.c + D.W + 2 * D.b + D.Y + 2) := by
      rw [hδ]
      simp only [pow_add]
      ring
    linarith
  have f2 : P * Mb * (2 : ℝ) ^ D.Y * hh ≤ 1 / 4 := by
    have h1 : hh ≤ (1 / 2 : ℝ) ^ (D.b * D.s₀ + (42 * D.q * X + D.c + D.W) + D.Y + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hE2
    have h2 : P * Mb * (2 : ℝ) ^ D.Y
        * (1 / 2 : ℝ) ^ (D.b * D.s₀ + (42 * D.q * X + D.c + D.W) + D.Y + 2) = 1 / 4 := by
      rw [hP, hMb, one_div, inv_pow]
      simp only [pow_add]
      field_simp
      ring
    calc P * Mb * (2 : ℝ) ^ D.Y * hh
        ≤ P * Mb * (2 : ℝ) ^ D.Y
          * (1 / 2 : ℝ) ^ (D.b * D.s₀ + (42 * D.q * X + D.c + D.W) + D.Y + 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 4 := h2
  have hY0 : (0 : ℝ) < (2 : ℝ) ^ D.Y := by positivity
  calc ‖Vξ‖ * (2 : ℝ) ^ D.Y ≤ (P * (2 * EB + hh * Mb) + δ) * (2 : ℝ) ^ D.Y :=
        mul_le_mul_of_nonneg_right (by linarith) hY0.le
    _ = 2 * (P * EB * (2 : ℝ) ^ D.Y) + P * Mb * (2 : ℝ) ^ D.Y * hh + δ * (2 : ℝ) ^ D.Y := by
        ring
    _ < 1 := by linarith

theorem sum_part_auxBeta (y : ℕ × ℕ × ℕ → ℤ) (s x : ℕ) (part : Bool) :
    ∑ j ∈ idxJ D.q₀ D.q D.n,
        (if part then (auxBeta D.ξ s x Real.pi j).re else (auxBeta D.ξ s x Real.pi j).im)
          * (y j : ℝ)
      = if part then (auxV D.q₀ D.q D.n y D.ξ s x Real.pi).re
        else (auxV D.q₀ D.q D.n y D.ξ s x Real.pi).im := by
  rw [auxV_eq_sum]
  cases part
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_im, mul_comm]
  · simp only [↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, mul_comm]

theorem exists_y : ∃ y : ℕ × ℕ × ℕ → ℤ, (∃ j ∈ idxJ D.q₀ D.q D.n, y j ≠ 0) ∧
    (∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c) ∧ D.Zero y D.x₀ := by
  have hn1 := D.n_pos
  set F : Finset ((ℕ × ℕ) × Bool) :=
    (range D.s₀ ×ˢ range (D.x₀ + 1)) ×ˢ (Finset.univ : Finset Bool) with hF
  have hFcard : F.card = D.s₀ * (D.x₀ + 1) * 2 := by simp [hF]
  have hJpos : 0 < (idxJ D.q₀ D.q D.n).card := by
    rw [card_idxJ]
    exact Nat.mul_pos D.hq₀ (Nat.mul_pos D.hq hn1)
  have hcard : (2 ^ D.g) ^ F.card < (2 ^ D.c + 1) ^ (idxJ D.q₀ D.q D.n).card := by
    have h1 : (2 ^ D.g) ^ F.card ≤ (2 ^ D.c) ^ (idxJ D.q₀ D.q D.n).card := by
      rw [← pow_mul, ← pow_mul, hFcard, card_idxJ]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have := D.h2
      calc D.g * (D.s₀ * (D.x₀ + 1) * 2) = D.g * (2 * D.s₀ * (D.x₀ + 1)) := by ring
        _ ≤ D.c * (D.q₀ * (D.q * D.n)) := this
    exact h1.trans_lt (Nat.pow_lt_pow_left (by omega) hJpos.ne')
  have hπ5 : ‖(Real.pi : ℂ)‖ ≤ 5 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hpartle : ∀ (z : ℂ) (part : Bool), |if part then z.re else z.im| ≤ ‖z‖ := fun z part => by
    cases part
    · simpa using Complex.abs_im_le_norm z
    · simpa using Complex.abs_re_le_norm z
  obtain ⟨y, hy0, hyz, hy⟩ := dirichlet_box_finset F (idxJ D.q₀ D.q D.n)
    (fun i j => if i.2 then (auxBeta D.ξ i.1.1 i.1.2 Real.pi j).re
      else (auxBeta D.ξ i.1.1 i.1.2 Real.pi j).im)
    (2 ^ D.c) (2 ^ D.g) ((2 : ℝ) ^ (D.c + D.W)) (by positivity) hcard
    (fun x hx i hi => by
      have hi' := hi
      simp only [hF, mem_product, mem_range, mem_univ, and_true] at hi'
      have h1 := D.sum_part_auxBeta (fun j => (x j : ℤ)) i.1.1 i.1.2 i.2
      simp only [Int.cast_natCast] at h1
      rw [h1]
      refine (hpartle _ _).trans (D.norm_auxV_le_two_pow (fun j => ?_) hi'.1.le
        (by have := D.hx₀q; omega) hπ5)
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hx j)
  have hyb : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c := fun j => by
    have := hyz j
    exact_mod_cast this
  refine ⟨y, hy0, hyb, fun s hs x hx => ?_⟩
  refine D.auxV_ξ_eq_zero hyb hs.le (by have := D.hx₀q; omega) ?_
  
  have hre := hy ((s, x), true) (by simp [hF, hs]; omega)
  have him := hy ((s, x), false) (by simp [hF, hs]; omega)
  rw [D.sum_part_auxBeta y s x true] at hre
  rw [D.sum_part_auxBeta y s x false] at him
  simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_pow, Nat.cast_ofNat] at hre him
  set Vπ := auxV D.q₀ D.q D.n y D.ξ s x Real.pi with hVπ
  set Vξ := auxV D.q₀ D.q D.n y D.ξ s x D.ξ with hVξ
  have hVπn : ‖Vπ‖ ≤ 4 * (2 : ℝ) ^ (D.c + D.W) / (2 : ℝ) ^ D.g := by
    have := Complex.norm_le_abs_re_add_abs_im Vπ
    have e : 4 * (2 : ℝ) ^ (D.c + D.W) / (2 : ℝ) ^ D.g
        = 2 * (2 : ℝ) ^ (D.c + D.W) / (2 : ℝ) ^ D.g
          + 2 * (2 : ℝ) ^ (D.c + D.W) / (2 : ℝ) ^ D.g := by ring
    linarith
  have hsub := D.norm_auxV_pi_sub_le hyb hs.le (x := x) (by have := D.hx₀q; omega)
  rw [← hVπ, ← hVξ] at hsub
  have hVle : ‖Vξ‖ ≤ ‖Vπ‖ + ‖Vπ - Vξ‖ := by
    have := norm_sub_le Vπ (Vπ - Vξ)
    rwa [sub_sub_cancel] at this
  have hE3 : D.c + D.W + 2 * D.b + D.Y + 2 ≤ D.Φ := by
    have := D.h5
    change _ + D.c + D.W + D.Y + _ + _ ≤ _ at this
    omega
  have f3 : ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ (D.c + D.W + 2 * D.b) * (2 : ℝ) ^ D.Y < 1 / 4 := by
    have h1 := D.eps_mul_lt hE3
    have h2 : ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ (D.c + D.W + 2 * D.b) * (2 : ℝ) ^ D.Y * 4
        = ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ (D.c + D.W + 2 * D.b + D.Y + 2) := by
      simp only [pow_add]
      ring
    linarith
  have f1 : 4 * (2 : ℝ) ^ (D.c + D.W) / (2 : ℝ) ^ D.g * (2 : ℝ) ^ D.Y ≤ 1 / 4 := by
    have h3 := D.h3
    change D.c + D.W + D.Y + 4 ≤ D.g at h3
    have h1 : (2 : ℝ) ^ (D.c + D.W + D.Y + 4) ≤ (2 : ℝ) ^ D.g :=
      pow_le_pow_right₀ (by norm_num) h3
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ (D.c + D.W + D.Y + 4) = 16 * ((2 : ℝ) ^ (D.c + D.W) * (2 : ℝ) ^ D.Y) := by
      simp only [pow_add]
      ring
    nlinarith
  have hY0 : (0 : ℝ) < (2 : ℝ) ^ D.Y := by positivity
  calc ‖Vξ‖ * (2 : ℝ) ^ D.Y
      ≤ (4 * (2 : ℝ) ^ (D.c + D.W) / (2 : ℝ) ^ D.g
          + ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ (D.c + D.W + 2 * D.b)) * (2 : ℝ) ^ D.Y :=
        mul_le_mul_of_nonneg_right (by linarith) hY0.le
    _ = 4 * (2 : ℝ) ^ (D.c + D.W) / (2 : ℝ) ^ D.g * (2 : ℝ) ^ D.Y
          + ‖D.ξ - Real.pi‖ * (2 : ℝ) ^ (D.c + D.W + 2 * D.b) * (2 : ℝ) ^ D.Y := by ring
    _ < 1 := by linarith

theorem false_of_zero (hy : ∀ j, |(y j : ℝ)| ≤ (2 : ℝ) ^ D.c)
    (hne : ∃ j ∈ idxJ D.q₀ D.q D.n, y j ≠ 0) (hZ : D.Zero y (2 * D.q₀)) : False := by
  obtain ⟨⟨k, l, τ⟩, hj, hyj⟩ := hne
  simp only [idxJ, mem_product, mem_range] at hj
  obtain ⟨hk, hl, hτ⟩ := hj
  have hn1 := D.n_pos
  set ε : ℝ := ‖D.ξ - Real.pi‖ with hε
  set δ : ℝ := ε * (2 : ℝ) ^ (D.c + D.W + 2 * D.b) with hδ
  
  have hL6 := l1_le_of_iteratedDeriv_le (q₀ := D.q₀) (q := D.q) (auxP D.q₀ D.n y D.ξ)
    (fun l => lt_of_le_of_lt (natDegree_auxP_le D.q₀ D.n y D.ξ l) (by have := D.hq₀; omega))
    (ε := δ) (fun s hs x hx => by
      have h1 := D.norm_iteratedDeriv_le_of_zero hy (X := 2 * D.q₀) (by omega) hZ
        (i := s) (x := 2 * x) (lt_of_lt_of_le hs D.hqs) (by omega)
      have e : (2 * Real.pi * Complex.I * x : ℂ) = Complex.I * ((2 * x : ℕ) : ℂ) * Real.pi := by
        push_cast
        ring
      rw [e]
      exact h1) l hl
  
  have hcoeff : (auxP D.q₀ D.n y D.ξ l).coeff k = coefC D.n y D.ξ k l := by
    unfold auxP
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range D.q₀) k, if_pos (mem_range.mpr hk)]
  have hCn : ‖coefC D.n y D.ξ k l‖
      ≤ 2 ^ D.q * (1 + (D.q₀ : ℝ)) ^ D.q * (D.q₀ * 2 ^ D.q₀) * δ := by
    rw [← hcoeff]
    exact (norm_coeff_le_l1 _ k).trans hL6
  
  set Rp : ℤ[X] := ∑ τ ∈ range D.n, C (y (k, l, τ)) * X ^ τ with hRp
  have hRval : aeval D.ξ Rp = coefC D.n y D.ξ k l := by
    rw [hRp]
    unfold coefC
    simp only [map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
  have hRdeg : Rp.natDegree ≤ D.n - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun τ hτ' => ?_
    have := mem_range.mp hτ'
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hRcoeff : ∀ m, Rp.coeff m = if m < D.n then y (k, l, m) else 0 := by
    intro m
    rw [hRp, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range D.n) m]
    simp only [mem_range]
  have hRh : ∀ m, |(Rp.coeff m : ℝ)| ≤ (2 : ℝ) ^ D.c := by
    intro m
    rw [hRcoeff]
    split_ifs
    · exact hy _
    · simp
  
  have hzero : aeval D.ξ Rp = 0 := by
    by_contra hR0
    have hL := liouville_int D.hp D.hn D.hξ hR0 hRdeg hRh D.hH
    rw [hRval] at hL
    have hcast : (((D.n - 1 : ℕ) : ℝ) + 1) = D.n := by
      rw [Nat.cast_sub hn1]
      simp
    rw [hcast] at hL
    have hH0 : 0 ≤ D.H := (abs_nonneg _).trans (D.hH 0)
    have hb1 : (1 : ℝ) ≤ (2 : ℝ) ^ D.b * (2 : ℝ) ^ D.c := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ D.b := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D.c := one_le_pow₀ (by norm_num)
      nlinarith
    have hNb1 : (1 : ℝ) ≤ (2 : ℝ) ^ (D.N * D.b) := one_le_pow₀ (by norm_num)
    have t1 : ((D.n : ℝ) * (2 : ℝ) ^ D.c) ^ (D.p.natDegree - 1)
        ≤ ((2 : ℝ) ^ D.b * (2 : ℝ) ^ D.c) ^ D.n :=
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right D.n_le (by positivity)) _).trans
        (pow_le_pow_right₀ hb1 (Nat.sub_le _ _))
    have t2 : (((D.p.natDegree : ℝ) + 1) * D.H) ^ (D.p.natDegree - 1)
        ≤ ((2 : ℝ) ^ (D.N * D.b)) ^ D.n :=
      (pow_le_pow_left₀ (by positivity) D.hHN _).trans
        (pow_le_pow_right₀ hNb1 (Nat.sub_le _ _))
    have t3 : (2 : ℝ) ^ D.q * (1 + (D.q₀ : ℝ)) ^ D.q * (D.q₀ * 2 ^ D.q₀)
        ≤ (2 : ℝ) ^ D.q * ((2 : ℝ) ^ D.b) ^ D.q * ((2 : ℝ) ^ D.b * 2 ^ D.q₀) := by
      have h1 : 1 + (D.q₀ : ℝ) ≤ (2 : ℝ) ^ D.b := by
        have := D.cast_le_two_pow (a := 1 + D.q₀) (by have := D.hq₀; omega)
        push_cast at this
        exact this
      have h2 := D.q₀_le
      gcongr
    have hε0 : 0 ≤ ε := norm_nonneg _
    have hδ0 : 0 ≤ δ := by positivity
    have hexp : (D.c + D.W + 2 * D.b) + (D.q + D.b * D.q + D.b + D.q₀)
        + D.n * (D.b + D.c + D.N * D.b) ≤ D.Φ := by
      have := D.h6
      change D.q + D.b * D.q + D.q₀ + D.c + D.W + 3 * D.b + D.n * (D.b + D.c + D.N * D.b) + 1
        ≤ D.Φ at this
      omega
    have hlt := D.eps_mul_lt hexp
    rw [← hε] at hlt
    have hbound : ‖coefC D.n y D.ξ k l‖ * (((D.n : ℝ) * (2 : ℝ) ^ D.c) ^ (D.p.natDegree - 1)
        * (((D.p.natDegree : ℝ) + 1) * D.H) ^ (D.p.natDegree - 1))
        ≤ ε * (2 : ℝ) ^ ((D.c + D.W + 2 * D.b) + (D.q + D.b * D.q + D.b + D.q₀)
          + D.n * (D.b + D.c + D.N * D.b)) := by
      calc ‖coefC D.n y D.ξ k l‖ * (((D.n : ℝ) * (2 : ℝ) ^ D.c) ^ (D.p.natDegree - 1)
            * (((D.p.natDegree : ℝ) + 1) * D.H) ^ (D.p.natDegree - 1))
          ≤ ((2 : ℝ) ^ D.q * ((2 : ℝ) ^ D.b) ^ D.q * ((2 : ℝ) ^ D.b * 2 ^ D.q₀) * δ)
            * (((2 : ℝ) ^ D.b * (2 : ℝ) ^ D.c) ^ D.n * ((2 : ℝ) ^ (D.N * D.b)) ^ D.n) := by
            refine mul_le_mul (hCn.trans (mul_le_mul_of_nonneg_right t3 hδ0))
              (mul_le_mul t1 t2 (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = ε * (2 : ℝ) ^ ((D.c + D.W + 2 * D.b) + (D.q + D.b * D.q + D.b + D.q₀)
              + D.n * (D.b + D.c + D.N * D.b)) := by
            rw [hδ]
            simp only [← pow_mul, ← pow_add]
            rw [show ε * (2 : ℝ) ^ (D.c + D.W + 2 * D.b + (D.q + D.b * D.q + D.b + D.q₀)
                + D.n * (D.b + D.c + D.N * D.b))
              = ε * ((2 : ℝ) ^ (D.c + D.W + 2 * D.b) * ((2 : ℝ) ^ (D.q + D.b * D.q + D.b + D.q₀)
                * (2 : ℝ) ^ (D.n * (D.b + D.c + D.N * D.b)))) by
                rw [← pow_add, ← pow_add]; ring_nf]
            have e1 : (2 : ℝ) ^ (D.q + D.b * D.q + D.b + D.q₀)
                = (2 : ℝ) ^ D.q * (2 : ℝ) ^ (D.b * D.q) * ((2 : ℝ) ^ D.b * (2 : ℝ) ^ D.q₀) := by
              simp only [pow_add]
              ring
            have e2 : (2 : ℝ) ^ (D.n * (D.b + D.c + D.N * D.b))
                = (2 : ℝ) ^ (D.b * D.n) * (2 : ℝ) ^ (D.c * D.n) * (2 : ℝ) ^ (D.N * D.b * D.n) := by
              rw [← pow_add, ← pow_add]
              congr 1
              ring
            rw [e1, e2]
            ring
    linarith
  
  have hR0 := eq_zero_of_aeval_eq_zero D.hp D.hn D.hξ hzero
    (lt_of_le_of_lt hRdeg (Nat.sub_lt hn1 one_pos))
  have := hRcoeff τ
  rw [hR0, coeff_zero, if_pos hτ] at this
  exact hyj this.symm

theorem false (D : Thm3Data) : False := by
  obtain ⟨y, hne, hy, hZ₀⟩ := D.exists_y
  have key : ∀ X, X ≤ 4 * D.q₀ → D.Zero y X := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      intro hX
      by_cases hXx : X ≤ D.x₀
      · exact Thm3Data.Zero.mono D hZ₀ hXx
      · have hx₀q := D.hx₀q
        have hx₀1 := D.hx₀
        set X' := max D.x₀ ((X + 1) / 2) with hX'
        have h1 : D.x₀ ≤ X' := le_max_left _ _
        have h2 : X' < X := max_lt (by omega) (by omega)
        have h3 : X' ≤ 2 * D.q₀ := max_le hx₀q (by omega)
        have h4 : X ≤ 2 * X' := by
          have : (X + 1) / 2 ≤ X' := le_max_right _ _
          omega
        exact Thm3Data.Zero.mono D (D.zero_step hy h1 h3 (ih X' h2 (by omega))) h4
  exact D.false_of_zero hy hne (key (2 * D.q₀) (by omega))

end Thm3Data

theorem feldman_theorem3 {p : ℤ[X]} (hp : Irreducible p) (hn : p.natDegree ≠ 0) {ξ : ℂ}
    (hξ : aeval ξ p = 0) {H : ℝ} (hH : ∀ i, |(p.coeff i : ℝ)| ≤ H) {N b : ℕ}
    (hnN : p.natDegree ≤ N) (hb1 : 1 ≤ b)
    (hHN : (p.natDegree + 1) * H ≤ (2 : ℝ) ^ (N * b)) (hb : 2 ^ 23 * (N * b) ≤ 2 ^ b) :
    1 ≤ ‖ξ - Real.pi‖
      * (2 : ℝ) ^ (4 * b * (84000 * N * b) * (29568 * p.natDegree * b)) := by
  by_contra hlt
  rw [not_le] at hlt
  set n := p.natDegree with hn_def
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hN1 : 1 ≤ N := hn1.trans hnN
  
  have pNbb : 1 ≤ N * b * b := Nat.mul_pos (Nat.mul_pos hN1 hb1) hb1
  have pnNb : 1 ≤ n * N * b := Nat.mul_pos (Nat.mul_pos hn1 hN1) hb1
  have e1 := Nat.mul_le_mul_right (N * b * b) hn1
  have e2 := Nat.mul_le_mul_left n pNbb
  have e3 := Nat.mul_le_mul_right b pnNb
  have e4 := Nat.mul_le_mul_left (n * b * b) hN1
  have e5a := Nat.mul_le_mul_left n hnN
  have e5 := Nat.mul_le_mul_left (n * N) (Nat.mul_pos hb1 hb1 : 1 ≤ b * b)
  have e6 := Nat.mul_le_mul_left (n * b) (Nat.mul_pos hN1 hb1 : 1 ≤ N * b)
  have e7 := Nat.mul_le_mul_right (b * b) (Nat.mul_le_mul_left n hnN)
  have e8 := Nat.mul_le_mul_left (n * N * b) hb1
  have e9 : 1 ≤ n * N * b * b := Nat.mul_pos pnNb hb1
  have e10 := Nat.mul_le_mul_left (N * b) (Nat.mul_pos hn1 hb1 : 1 ≤ n * b)
  have e11 := Nat.mul_le_mul_left (n * N * b * b) hb1
  have e12 := Nat.mul_le_mul_right b hnN
  have e13 : n ≤ N * b := hnN.trans (Nat.le_mul_of_pos_right N hb1)
  have hsub : 84000 * N * b - 42 * (1000 * N * b) = 42000 * N * b :=
    Nat.sub_eq_of_eq_add (by ring)
  refine Thm3Data.false
    { p := p, ξ := ξ, H := H, N := N
      q₀ := 29568 * n * b, q := 1000 * N * b, s₀ := 84000 * N * b, x₀ := 43 * n * b
      c := 429435 * N * b * b, g := 4 * n * (429435 * N * b * b), b := b
      Φ := 4 * b * (84000 * N * b) * (29568 * n * b)
      hp := hp, hn := hn, hξ := hξ, hH := hH, hHN := hHN, hsmall := hlt
      hsize := ?_, hq₀ := ?_, hq := ?_, hx₀ := ?_, hqs := ?_, hx₀q := ?_, h2 := ?_, h3 := ?_
      h4a := ?_, h4 := ?_, h5 := ?_, h6 := ?_ }
  · 
    refine le_trans ?_ hb
    linarith
  · nlinarith [Nat.mul_pos hn1 hb1]
  · nlinarith [Nat.mul_pos hN1 hb1]
  · nlinarith [Nat.mul_pos hn1 hb1]
  · nlinarith [Nat.mul_pos hN1 hb1]
  · nlinarith [Nat.mul_pos hn1 hb1]
  · 
    have key : 4 * n * (2 * (84000 * N * b) * (43 * n * b + 1))
        ≤ 29568 * n * b * (1000 * N * b * n) := by
      have h1 := Nat.mul_le_mul_left (n * N * b) (Nat.mul_pos hn1 hb1 : 1 ≤ n * b)
      linarith
    calc 4 * n * (429435 * N * b * b) * (2 * (84000 * N * b) * (43 * n * b + 1))
        = 429435 * N * b * b * (4 * n * (2 * (84000 * N * b) * (43 * n * b + 1))) := by ring
      _ ≤ 429435 * N * b * b * (29568 * n * b * (1000 * N * b * n)) :=
          Nat.mul_le_mul_left _ key
  · linarith
  · linarith
  · rw [hsub]
    linarith
  · have e14 := Nat.mul_le_mul_left (n * N * b * b) hb1
    linarith
  · have e14 := Nat.mul_le_mul_left (n * N * b * b) hb1
    linarith

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Feldman.Theorem4
section

namespace Azurite.Feldman

open Polynomial Finset

theorem one_le_mahlerMeasure_toC {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ (toC P).mahlerMeasure := by
  refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
  rw [toC, leadingCoeff_map_of_injective Int.cast_injective, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hP)

def kappa (N b : ℕ) : ℕ := 1 + b + 2 * N * b + 9934848000 * N * b ^ 3

theorem one_le_norm_aeval_pi_irreducible {p : ℤ[X]} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {N b : ℕ} (hnN : p.natDegree ≤ N) (hb1 : 1 ≤ b) {μ : ℝ}
    (hμ : (toC p).mahlerMeasure ≤ μ) (hsz : ((N : ℝ) + 1) * ((2 : ℝ) ^ N * μ) ≤ (2 : ℝ) ^ (N * b))
    (hb : 2 ^ 23 * (N * b) ≤ 2 ^ b) :
    1 ≤ ‖aeval (Real.pi : ℂ) p‖ * (2 : ℝ) ^ (kappa N b * p.natDegree) := by
  set n := p.natDegree with hn_def
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hp0' : p ≠ 0 := fun h => hn (by rw [hn_def, h, natDegree_zero])
  have hμ1 : 1 ≤ μ := (one_le_mahlerMeasure_toC hp0').trans hμ
  set H : ℝ := (2 : ℝ) ^ N * μ with hH_def
  have hH0 : 0 ≤ H := by positivity
  
  have hH : ∀ i, |(p.coeff i : ℝ)| ≤ H := by
    intro i
    rw [← norm_coeff_toC]
    refine (norm_coeff_le_choose_mul_mahlerMeasure i (toC p)).trans ?_
    rw [natDegree_toC]
    have h1 : ((p.natDegree.choose i : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
      have h2 : p.natDegree.choose i ≤ 2 ^ N :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hnN)
      exact_mod_cast h2
    exact mul_le_mul h1 hμ (mahlerMeasure_nonneg _) (by positivity)
  have hnNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hHN : ((n : ℝ) + 1) * H ≤ (2 : ℝ) ^ (N * b) :=
    (mul_le_mul_of_nonneg_right (by linarith) hH0).trans hsz
  
  have hsplit : (toC p).Splits := IsAlgClosed.splits _
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [hn_def, ← natDegree_toC, h, natDegree_zero])
  have hne : (toC p).roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    have := hsplit.natDegree_eq_card_roots
    rw [h0, natDegree_toC, Multiset.card_zero] at this
    exact hn this
  obtain ⟨ξ, hξmem, hmin⟩ := Finset.exists_min_image (toC p).roots.toFinset
    (fun η => ‖(Real.pi : ℂ) - η‖) hne
  have hroot : ∀ η : ℂ, aeval η p = 0 ↔ η ∈ (toC p).roots.toFinset := fun η => by
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, aeval_eq_eval_toC]
  have hξ : aeval ξ p = 0 := (hroot ξ).mpr hξmem
  have hL5 := norm_aeval_ge_dist_root hp hn hξ (ζ := (Real.pi : ℂ))
    (fun η hη => hmin η ((hroot η).mp hη)) hH
  have hT3 := feldman_theorem3 hp hn hξ hH hnN hb1 hHN hb
  rw [norm_sub_rev] at hT3
  
  have hnb : (n : ℝ) ≤ (2 : ℝ) ^ b := by
    have h1 : n ≤ 2 ^ b := by
      have : N ≤ 2 ^ 23 * (N * b) := by nlinarith [Nat.mul_le_mul_left N hb1]
      omega
    exact_mod_cast h1
  have hnH : (n : ℝ) * H ≤ (2 : ℝ) ^ (N * b) := by nlinarith
  have hb2 : (1 : ℝ) ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ (N * b) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (N * b) := one_le_pow₀ (by norm_num)
    nlinarith
  have hNb1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N * b) := one_le_pow₀ (by norm_num)
  have t1 : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have t2 : ((n : ℝ) * (n * H)) ^ (n - 1) ≤ ((2 : ℝ) ^ b * (2 : ℝ) ^ (N * b)) ^ n :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul hnb hnH (by positivity) (by positivity)) _).trans
      (pow_le_pow_right₀ hb2 (Nat.sub_le _ _))
  have t3 : (((n : ℝ) + 1) * H) ^ (n - 1) ≤ ((2 : ℝ) ^ (N * b)) ^ n :=
    (pow_le_pow_left₀ (by positivity) hHN _).trans (pow_le_pow_right₀ hNb1 (Nat.sub_le _ _))
  have hconst : (2 : ℝ) ^ (n - 1) * ((n : ℝ) * (n * H)) ^ (n - 1) * (((n : ℝ) + 1) * H) ^ (n - 1)
      ≤ (2 : ℝ) ^ (n + (b + N * b) * n + N * b * n) := by
    calc (2 : ℝ) ^ (n - 1) * ((n : ℝ) * (n * H)) ^ (n - 1) * (((n : ℝ) + 1) * H) ^ (n - 1)
        ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ b * (2 : ℝ) ^ (N * b)) ^ n * ((2 : ℝ) ^ (N * b)) ^ n := by
          gcongr
      _ = (2 : ℝ) ^ (n + (b + N * b) * n + N * b * n) := by
          simp only [← pow_mul, ← pow_add]
  have hpn := norm_nonneg (aeval (Real.pi : ℂ) p)
  have hΦ0 : (0 : ℝ) < (2 : ℝ) ^ (4 * b * (84000 * N * b) * (29568 * n * b)) := by positivity
  calc (1 : ℝ) ≤ ‖(Real.pi : ℂ) - ξ‖ * (2 : ℝ) ^ (4 * b * (84000 * N * b) * (29568 * n * b)) :=
        hT3
    _ ≤ ‖aeval (Real.pi : ℂ) p‖ * (2 : ℝ) ^ (n + (b + N * b) * n + N * b * n)
          * (2 : ℝ) ^ (4 * b * (84000 * N * b) * (29568 * n * b)) :=
        mul_le_mul_of_nonneg_right (hL5.trans (mul_le_mul_of_nonneg_left hconst hpn)) hΦ0.le
    _ = ‖aeval (Real.pi : ℂ) p‖ * (2 : ℝ) ^ (kappa N b * n) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        unfold kappa
        ring

theorem feldman_theorem4_mahler {N b : ℕ} (hb1 : 1 ≤ b) {μ : ℝ}
    (hsz : ((N : ℝ) + 1) * ((2 : ℝ) ^ N * μ) ≤ (2 : ℝ) ^ (N * b))
    (hb : 2 ^ 23 * (N * b) ≤ 2 ^ b) (P : ℤ[X]) :
    P ≠ 0 → P.natDegree ≤ N → (toC P).mahlerMeasure ≤ μ →
      1 ≤ ‖aeval (Real.pi : ℂ) P‖ * (2 : ℝ) ^ (kappa N b * P.natDegree) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => absurd rfl h
  | unit u hu =>
    intro _ _ _
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [natDegree_C, mul_zero, pow_zero, mul_one, aeval_C, eq_intCast, Complex.norm_intCast]
    have : |r| = 1 := Int.isUnit_iff_abs_eq.mp hr
    have h1 : |(r : ℝ)| = 1 := by exact_mod_cast this
    rw [h1]
  | mul a i ha hi ih =>
    intro _ hdeg hM
    have hi0 := hi.ne_zero
    have hdeg' : (i * a).natDegree = i.natDegree + a.natDegree := natDegree_mul hi0 ha
    have hMmul : (toC (i * a)).mahlerMeasure = (toC i).mahlerMeasure * (toC a).mahlerMeasure := by
      rw [toC, Polynomial.map_mul, mahlerMeasure_mul]
    have hMi1 := one_le_mahlerMeasure_toC hi0
    have hMa1 := one_le_mahlerMeasure_toC ha
    rw [hMmul] at hM
    have hMa : (toC a).mahlerMeasure ≤ μ := by nlinarith
    have hMi : (toC i).mahlerMeasure ≤ μ := by nlinarith
    have ha' := ih ha (by omega) hMa
    have hi' : 1 ≤ ‖aeval (Real.pi : ℂ) i‖ * (2 : ℝ) ^ (kappa N b * i.natDegree) := by
      by_cases hid : i.natDegree = 0
      · obtain ⟨c, hc⟩ : ∃ c : ℤ, i = C c := ⟨i.coeff 0, eq_C_of_natDegree_eq_zero hid⟩
        have hc0 : c ≠ 0 := fun h => hi0 (by rw [hc, h, C_0])
        rw [hid, mul_zero, pow_zero, mul_one, hc, aeval_C, eq_intCast, Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hc0
      · exact one_le_norm_aeval_pi_irreducible hi hid (by omega) hb1 hMi hsz hb
    rw [map_mul, norm_mul, hdeg', mul_add, pow_add]
    have h0 : 0 ≤ ‖aeval (Real.pi : ℂ) i‖ * (2 : ℝ) ^ (kappa N b * i.natDegree) := by positivity
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (‖aeval (Real.pi : ℂ) i‖ * (2 : ℝ) ^ (kappa N b * i.natDegree))
          * (‖aeval (Real.pi : ℂ) a‖ * (2 : ℝ) ^ (kappa N b * a.natDegree)) :=
          mul_le_mul hi' ha' zero_le_one h0
      _ = ‖aeval (Real.pi : ℂ) i‖ * ‖aeval (Real.pi : ℂ) a‖
          * ((2 : ℝ) ^ (kappa N b * i.natDegree) * (2 : ℝ) ^ (kappa N b * a.natDegree)) := by ring

theorem pi_measure {P : ℤ[X]} (hP : P ≠ 0) {t : ℕ} (ht : 1 ≤ t) (hdeg : P.natDegree ≤ t)
    (hH : ∀ i, |(P.coeff i : ℝ)| ≤ (2 : ℝ) ^ t) :
    1 ≤ ‖aeval (Real.pi : ℂ) P‖ * (2 : ℝ) ^ (kappa t (2 * Nat.size t + 30) * t) := by
  set b := 2 * Nat.size t + 30 with hb_def
  have hb1 : 1 ≤ b := by omega
  
  have hsize : t < 2 ^ Nat.size t := Nat.lt_size_self t
  have hb : 2 ^ 23 * (t * b) ≤ 2 ^ b := by
    have h1 : b ≤ 2 ^ (Nat.size t + 5) := by
      have : Nat.size t < 2 ^ Nat.size t := Nat.lt_two_pow_self
      have h2 : 2 ^ (Nat.size t + 5) = 32 * 2 ^ Nat.size t := by ring
      omega
    calc 2 ^ 23 * (t * b) ≤ 2 ^ 23 * (2 ^ Nat.size t * 2 ^ (Nat.size t + 5)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hsize.le h1)
      _ = 2 ^ (2 * Nat.size t + 28) := by ring
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  
  set μ : ℝ := ((t : ℝ) + 1) * (2 : ℝ) ^ t with hμ_def
  have hμ : (toC P).mahlerMeasure ≤ μ := by
    refine (mahlerMeasure_le_of_coeff_le (toC P) (H := (2 : ℝ) ^ t)
      (fun i => by rw [norm_coeff_toC]; exact hH i)).trans ?_
    rw [natDegree_toC]
    have : (P.natDegree : ℝ) ≤ t := by exact_mod_cast hdeg
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ht1 : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by
    have : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    exact_mod_cast this
  have hsz : ((t : ℝ) + 1) * ((2 : ℝ) ^ t * μ) ≤ (2 : ℝ) ^ (t * b) := by
    have h4 : (2 : ℝ) ^ (t * 4) ≤ (2 : ℝ) ^ (t * b) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    have h0 : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    calc ((t : ℝ) + 1) * ((2 : ℝ) ^ t * μ)
        ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ t * ((2 : ℝ) ^ t * (2 : ℝ) ^ t)) := by
          rw [hμ_def]
          gcongr
      _ = (2 : ℝ) ^ (t * 4) := by
          rw [pow_mul]
          ring
      _ ≤ (2 : ℝ) ^ (t * b) := h4
  have h := feldman_theorem4_mahler hb1 hsz hb P hP hdeg hμ
  have hmono : (2 : ℝ) ^ (kappa t b * P.natDegree) ≤ (2 : ℝ) ^ (kappa t b * t) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hdeg)
  exact h.trans (mul_le_mul_of_nonneg_left hmono (norm_nonneg _))

theorem transcendental_pi : Transcendental ℤ (Real.pi : ℂ) := by
  intro halg
  obtain ⟨P, hP, hroot⟩ := halg
  
  obtain ⟨h, hh⟩ : ∃ h : ℕ, ∀ i, |(P.coeff i : ℝ)| ≤ (2 : ℝ) ^ h := by
    obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i, (P.coeff i).natAbs ≤ B :=
      ⟨(range (P.natDegree + 1)).sup fun i => (P.coeff i).natAbs, fun i => by
        by_cases hi : i ≤ P.natDegree
        · exact Finset.le_sup (f := fun i => (P.coeff i).natAbs)
            (mem_range.mpr (Nat.lt_succ_of_le hi))
        · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
          simp⟩
    refine ⟨B, fun i => ?_⟩
    have h1 : (B : ℝ) ≤ (2 : ℝ) ^ B := by
      have : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
      exact_mod_cast this
    have h2 : |(P.coeff i : ℝ)| = ((P.coeff i).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]
    exact (by exact_mod_cast hB i : ((P.coeff i).natAbs : ℝ) ≤ B).trans h1
  set t := max 1 (max P.natDegree h) with ht
  have hm := pi_measure hP (t := t) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    (fun i => (hh i).trans (pow_le_pow_right₀ (by norm_num)
      ((le_max_right _ _).trans (le_max_right _ _))))
  rw [hroot, norm_zero, zero_mul] at hm
  exact absurd hm (by norm_num)

theorem transcendental_pi_real : Transcendental ℤ Real.pi := fun h =>
  transcendental_pi (h.algebraMap (A := ℂ))

end Azurite.Feldman

end

-- Adapted from Azurite.Theory.Chudnovsky.PairMeasure
section

namespace Azurite.Chudnovsky

open Polynomial Azurite.Feldman

def HasMeasure (ϖ : ℂ) (c : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ t → (∀ i, |(P.coeff i : ℝ)| ≤ 2 ^ t) →
    1 ≤ ‖aeval ϖ P‖ * (2 : ℝ) ^ (c * t ^ 2 * Nat.size t ^ 3)

theorem one_le_mul_two_pow_mono {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (h : 1 ≤ x * (2 : ℝ) ^ m)
    (hmn : m ≤ n) : 1 ≤ x * (2 : ℝ) ^ n :=
  h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hmn) hx)

theorem hasMeasure_pi : HasMeasure (Real.pi : ℂ) (2 ^ 49) := by
  intro t ht P hP hdeg hH
  refine one_le_mul_two_pow_mono (norm_nonneg _) (pi_measure hP ht hdeg hH) ?_
  set s := Nat.size t with hs
  have hs1 : 1 ≤ s := Nat.size_pos.mpr ht
  set b := 2 * s + 30 with hb
  set u := s ^ 3 with hu
  have hsu : s ≤ u := Nat.le_self_pow (by norm_num) s
  have htu : u ≤ t * u := Nat.le_mul_of_pos_left _ ht
  have hb32 : b ≤ 32 * s := by omega
  have hb3 : b ^ 3 ≤ 32768 * u := by
    calc b ^ 3 ≤ (32 * s) ^ 3 := Nat.pow_le_pow_left hb32 3
      _ = 32768 * u := by rw [hu]; ring
  have h1 : t * b ≤ 32 * (t * u) := by
    calc t * b ≤ t * (32 * u) := Nat.mul_le_mul_left t (by omega)
      _ = 32 * (t * u) := by ring
  have h2 : t * b ^ 3 ≤ 32768 * (t * u) := by
    calc t * b ^ 3 ≤ t * (32768 * u) := Nat.mul_le_mul_left t hb3
      _ = 32768 * (t * u) := by ring
  have hk : kappa t b ≤ 2 ^ 49 * (t * u) := by
    have : kappa t b = 1 + b + 2 * (t * b) + 9934848000 * (t * b ^ 3) := by
      unfold kappa; ring
    rw [this]
    norm_num
    omega
  calc kappa t b * t ≤ 2 ^ 49 * (t * u) * t := Nat.mul_le_mul_right t hk
    _ = 2 ^ 49 * t ^ 2 * s ^ 3 := by rw [hu]; ring

theorem size_mul_le (m n : ℕ) : Nat.size (m * n) ≤ Nat.size m + Nat.size n := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem natCast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast Nat.lt_two_pow_self.le

theorem HasMeasure.aeval_ne_zero {ϖ : ℂ} {c : ℕ} (h : HasMeasure ϖ c) {P : ℤ[X]} (hP : P ≠ 0) :
    aeval ϖ P ≠ 0 := by
  intro h0
  set t := P.natDegree + 1 + ⌈l1 (toC P)⌉₊ with ht
  have hH : ∀ i, |(P.coeff i : ℝ)| ≤ 2 ^ t := by
    intro i
    rw [← norm_coeff_toC]
    refine (norm_coeff_le_l1 _ i).trans ((Nat.le_ceil _).trans ?_)
    refine le_trans ?_ (natCast_le_two_pow t)
    exact_mod_cast (by omega : ⌈l1 (toC P)⌉₊ ≤ t)
  have := h t (by omega) P hP (by omega) hH
  rw [h0, norm_zero, zero_mul] at this
  linarith

theorem exists_nat_bounds (xs : List ℝ) : ∃ a : ℕ, 1 ≤ a ∧ ∀ x ∈ xs, x ≤ a ∧ x ≤ 2 ^ a := by
  induction xs with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha, h⟩ := ih
    refine ⟨a + ⌈x⌉₊, by omega, ?_⟩
    have hmono : (2 : ℝ) ^ a ≤ 2 ^ (a + ⌈x⌉₊) := pow_le_pow_right₀ one_le_two (by omega)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have h1 : y ≤ ((a + ⌈y⌉₊ : ℕ) : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast (by omega))
      exact ⟨h1, h1.trans (natCast_le_two_pow _)⟩
    · exact ⟨(h y hy).1.trans (by exact_mod_cast (by omega)), (h y hy).2.trans hmono⟩

theorem transfer_measure {ϖ e : ℂ} {c₀ : ℕ} (hϖ : HasMeasure ϖ c₀) {R : ℤ[X][X]} {d : ℕ}
    (hd : R.natDegree = d) (hd1 : 0 < d) (hR : ev2 ϖ e R = 0)
    (hmin : ∀ c : ℤ[X][X], c ≠ 0 → c.natDegree < d → ev2 ϖ e c ≠ 0) :
    ∃ c₁ : ℕ, ∀ T : ℕ, 1 ≤ T → ∀ M : ℤ[X][X], M.natDegree ≤ T →
      (∀ k, Sz T (2 ^ T) (M.coeff k)) → ev2 ϖ e M ≠ 0 →
        1 ≤ ‖ev2 ϖ e M‖ * (2 : ℝ) ^ (c₁ * T ^ 2 * Nat.size T ^ 3) := by
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hd
    omega
  have hlc : R.coeff d ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr hR0
  have hδ : evX ϖ (R.coeff d) ≠ 0 := hϖ.aeval_ne_zero hlc
  
  set ρ : ℕ := R.support.sup fun j => (R.coeff j).natDegree with hρdef
  set lam : ℝ := 1 + ∑ j ∈ R.support, l1 (toC (R.coeff j)) with hlamdef
  have hρ : ∀ j, (R.coeff j).natDegree ≤ ρ := by
    intro j
    by_cases hj : j ∈ R.support
    · exact Finset.le_sup (f := fun j => (R.coeff j).natDegree) hj
    · rw [notMem_support_iff.mp hj]
      simp
  have hsum0 : 0 ≤ ∑ j ∈ R.support, l1 (toC (R.coeff j)) :=
    Finset.sum_nonneg fun _ _ => l1_nonneg _
  have hlam1 : 1 ≤ lam := by linarith
  have hlam : ∀ j, l1 (toC (R.coeff j)) ≤ lam := by
    intro j
    by_cases hj : j ∈ R.support
    · have := Finset.single_le_sum (f := fun j => l1 (toC (R.coeff j)))
        (fun _ _ => l1_nonneg _) hj
      linarith
    · rw [notMem_support_iff.mp hj, toC, Polynomial.map_zero, l1_zero]
      linarith
  obtain ⟨a, ha1, hall⟩ := exists_nat_bounds
    [(ρ : ℝ), (d : ℝ), d * lam, max 1 ‖ϖ‖, max 1 ‖e‖, ‖evX ϖ (R.coeff d)‖, (d.factorial : ℝ)]
  have hρa : ρ ≤ a := by exact_mod_cast (hall ρ (by simp)).1
  have hda : d ≤ a := by exact_mod_cast (hall d (by simp)).1
  have hd2 : (d : ℝ) ≤ 2 ^ a := (hall d (by simp)).2
  have hdl : d * lam ≤ 2 ^ a := (hall _ (by simp)).2
  have hW : max 1 ‖ϖ‖ ≤ 2 ^ a := (hall _ (by simp)).2
  have hE : max 1 ‖e‖ ≤ 2 ^ a := (hall _ (by simp)).2
  have hδa : ‖evX ϖ (R.coeff d)‖ ≤ 2 ^ a := (hall _ (by simp)).2
  have hfa : (d.factorial : ℝ) ≤ 2 ^ a := (hall _ (by simp)).2
  set σ := Nat.size (4 * a ^ 2) + 1 with hσ
  refine ⟨9 * a ^ 3 + c₀ * (16 * a ^ 4 * σ ^ 3), fun T hT M hD hM hMne => ?_⟩
  have hgM : ∀ k, (M.coeff k).natDegree ≤ T := fun k => (hM k).1
  have hLM : ∀ k, l1 (toC (M.coeff k)) ≤ (2 : ℝ) ^ T := fun k => (hM k).2
  obtain ⟨𝒟, h0, hdeg, hl1, hval⟩ := transfer hd hd1 hR hδ hmin hρ hlam hlam1 hD hMne hgM hLM
  
  have haa : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
  have haa3 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha1 (by norm_num)
  have m1 : T ≤ a * T := Nat.le_mul_of_pos_left _ ha1
  have m2 : a * T ≤ a ^ 2 * T := Nat.mul_le_mul_right T haa
  have m3 : a ^ 2 * T ≤ a ^ 3 * T := Nat.mul_le_mul_right T haa3
  have m4 : a ≤ a * T := Nat.le_mul_of_pos_right _ hT
  have m5 : a ^ 2 ≤ a ^ 2 * T := Nat.le_mul_of_pos_right _ hT
  have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 ^ T := by exact_mod_cast Nat.lt_two_pow_self
  have h2a : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
  have hdl0 : (0 : ℝ) ≤ d * lam := by positivity
  set t := 4 * a ^ 2 * T with ht
  have ht1 : 1 ≤ t := by
    have : 1 ≤ a ^ 2 * T := Nat.mul_pos (by positivity) hT
    rw [ht]
    linarith
  
  have hinner : ((T + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ T * (d * lam) ^ T) ≤ 2 ^ (2 * T + a * T) := by
    calc ((T + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ T * (d * lam) ^ T)
        ≤ 2 ^ T * (2 ^ T * (2 ^ a) ^ T) := by gcongr
      _ = 2 ^ (2 * T + a * T) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
  have hinner1 : (1 : ℝ) ≤ 2 ^ (2 * T + a * T) := one_le_pow₀ one_le_two
  
  have hdeg' : 𝒟.natDegree ≤ t := by
    refine hdeg.trans ?_
    calc d * (T + T * ρ) ≤ a * (T + T * a) :=
          Nat.mul_le_mul hda (Nat.add_le_add_left (Nat.mul_le_mul_left T hρa) T)
      _ = a * T + a ^ 2 * T := by ring
      _ ≤ t := by rw [ht]; linarith
  have hl1' : l1 (toC 𝒟) ≤ (2 : ℝ) ^ t := by
    refine hl1.trans ?_
    calc (d.factorial : ℝ) * (((T + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ T * (d * lam) ^ T)) ^ d
        ≤ 2 ^ a * (2 ^ (2 * T + a * T)) ^ d := by gcongr
      _ ≤ 2 ^ a * (2 ^ (2 * T + a * T)) ^ a := by
          gcongr
      _ = 2 ^ (a + (2 * T + a * T) * a) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ t := by
          refine pow_le_pow_right₀ one_le_two ?_
          have : (2 * T + a * T) * a = 2 * (a * T) + a ^ 2 * T := by ring
          rw [this, ht]
          linarith
  have hH : ∀ i, |(𝒟.coeff i : ℝ)| ≤ 2 ^ t := fun i => by
    rw [← norm_coeff_toC]
    exact (norm_coeff_le_l1 _ i).trans hl1'
  have hmeas := hϖ t ht1 𝒟 h0 hdeg' hH
  rw [← evX_apply] at hmeas
  
  have hB : max 1 (((T + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ T * (d * lam) ^ T)
      * max 1 ‖ϖ‖ ^ (T + T * ρ)) ≤ 2 ^ (5 * a ^ 2 * T) := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    calc ((T + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ T * (d * lam) ^ T) * max 1 ‖ϖ‖ ^ (T + T * ρ)
        ≤ 2 ^ (2 * T + a * T) * (2 ^ a) ^ (T + T * ρ) := by gcongr
      _ ≤ 2 ^ (2 * T + a * T) * (2 ^ a) ^ (T + T * a) := by
          gcongr
      _ = 2 ^ (2 * T + a * T + a * (T + T * a)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (5 * a ^ 2 * T) := by
          refine pow_le_pow_right₀ one_le_two ?_
          have : a * (T + T * a) = a * T + a ^ 2 * T := by ring
          rw [this]
          linarith
  have hfac : (d : ℝ) * (d.factorial
      * (max 1 (((T + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ T * (d * lam) ^ T)
        * max 1 ‖ϖ‖ ^ (T + T * ρ))) ^ d) * max 1 ‖e‖ ^ d
      ≤ 2 ^ (2 * a + 5 * a ^ 3 * T + a ^ 2) := by
    calc _ ≤ (2 : ℝ) ^ a * (2 ^ a * (2 ^ (5 * a ^ 2 * T)) ^ d) * (2 ^ a) ^ d := by gcongr
      _ ≤ (2 : ℝ) ^ a * (2 ^ a * (2 ^ (5 * a ^ 2 * T)) ^ a) * (2 ^ a) ^ a := by
          gcongr
          exact one_le_pow₀ one_le_two
      _ = 2 ^ (2 * a + 5 * a ^ 3 * T + a ^ 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          ring
  have hup : ‖evX ϖ 𝒟‖ ≤ ‖ev2 ϖ e M‖ * 2 ^ (9 * a ^ 3 * T) := by
    refine hval.trans ?_
    calc ‖evX ϖ (R.coeff d)‖ ^ T * ‖ev2 ϖ e M‖ * _
        ≤ (2 ^ a) ^ T * ‖ev2 ϖ e M‖ * 2 ^ (2 * a + 5 * a ^ 3 * T + a ^ 2) := by gcongr
      _ = ‖ev2 ϖ e M‖ * 2 ^ (a * T + (2 * a + 5 * a ^ 3 * T + a ^ 2)) := by
          rw [← pow_mul, pow_add]
          ring
      _ ≤ ‖ev2 ϖ e M‖ * 2 ^ (9 * a ^ 3 * T) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two ?_) (norm_nonneg _)
          linarith
  
  have hsize : Nat.size t ≤ σ * Nat.size T := by
    have h1 := size_mul_le (4 * a ^ 2) T
    have h2 : 1 ≤ Nat.size T := Nat.size_pos.mpr hT
    calc Nat.size t ≤ Nat.size (4 * a ^ 2) + Nat.size T := h1
      _ ≤ Nat.size (4 * a ^ 2) * Nat.size T + Nat.size T :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h2) _
      _ = σ * Nat.size T := by rw [hσ]; ring
  have hexp : c₀ * t ^ 2 * Nat.size t ^ 3 ≤ c₀ * (16 * a ^ 4 * σ ^ 3) * T ^ 2 * Nat.size T ^ 3 := by
    calc c₀ * t ^ 2 * Nat.size t ^ 3 ≤ c₀ * t ^ 2 * (σ * Nat.size T) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 3)
      _ = c₀ * (16 * a ^ 4 * σ ^ 3) * T ^ 2 * Nat.size T ^ 3 := by rw [ht]; ring
  have hS1 : 1 ≤ Nat.size T ^ 3 := Nat.one_le_pow _ _ (Nat.size_pos.mpr hT)
  have hlin : 9 * a ^ 3 * T ≤ 9 * a ^ 3 * T ^ 2 * Nat.size T ^ 3 := by
    calc 9 * a ^ 3 * T ≤ 9 * a ^ 3 * (T ^ 2 * Nat.size T ^ 3) :=
          Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) T).trans
            (Nat.le_mul_of_pos_right _ hS1))
      _ = 9 * a ^ 3 * T ^ 2 * Nat.size T ^ 3 := by ring
  have hfinal : 1 ≤ ‖ev2 ϖ e M‖ * (2 : ℝ) ^ (9 * a ^ 3 * T + c₀ * t ^ 2 * Nat.size t ^ 3) := by
    calc (1 : ℝ) ≤ ‖evX ϖ 𝒟‖ * 2 ^ (c₀ * t ^ 2 * Nat.size t ^ 3) := hmeas
      _ ≤ ‖ev2 ϖ e M‖ * 2 ^ (9 * a ^ 3 * T) * 2 ^ (c₀ * t ^ 2 * Nat.size t ^ 3) := by gcongr
      _ = _ := by rw [pow_add]; ring
  refine one_le_mul_two_pow_mono (norm_nonneg _) hfinal ?_
  calc 9 * a ^ 3 * T + c₀ * t ^ 2 * Nat.size t ^ 3
      ≤ 9 * a ^ 3 * T ^ 2 * Nat.size T ^ 3
        + c₀ * (16 * a ^ 4 * σ ^ 3) * T ^ 2 * Nat.size T ^ 3 := Nat.add_le_add hlin hexp
    _ = (9 * a ^ 3 + c₀ * (16 * a ^ 4 * σ ^ 3)) * T ^ 2 * Nat.size T ^ 3 := by ring

theorem l1_toC_C (n : ℤ) : l1 (toC (C n)) = |(n : ℝ)| := by
  have h : toC (C n) = C (n : ℂ) * 1 := by simp [toC]
  rw [h, l1_C_mul, l1_one, mul_one, Complex.norm_intCast]

theorem Sz_C (n : ℤ) : Sz 0 |(n : ℝ)| (C n) := ⟨by simp, (l1_toC_C n).le⟩

theorem Sz.add {g : ℕ} {B₁ B₂ : ℝ} {p q : ℤ[X]} (hp : Sz g B₁ p) (hq : Sz g B₂ q) :
    Sz g (B₁ + B₂) (p + q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.1 hq.1), ?_⟩
  rw [toC, Polynomial.map_add]
  exact (l1_add_le _ _).trans (add_le_add hp.2 hq.2)

theorem ev2_map_C (ϖ e : ℂ) (S : ℤ[X]) : ev2 ϖ e (S.map C) = aeval e S := by
  unfold ev2
  rw [coe_eval₂RingHom, eval₂_map, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def BSz (T : ℕ) (M : ℤ[X][X]) : Prop := M.natDegree ≤ T ∧ ∀ k, Sz T (2 ^ T) (M.coeff k)

def PairMeasure (ϖ e τ : ℂ) (c : ℕ) : Prop :=
  ∀ T : ℕ, 1 ≤ T → ∀ A B : ℤ[X][X], BSz T A → BSz T B → ev2 ϖ e A + τ * ev2 ϖ e B ≠ 0 →
    1 ≤ ‖ev2 ϖ e A + τ * ev2 ϖ e B‖ * (2 : ℝ) ^ (c * T ^ 2 * Nat.size T ^ 3)

theorem Sz_coeff_mul {T : ℕ} {A B : ℤ[X][X]} (hA : BSz T A) (hB : BSz T B) (k : ℕ) :
    Sz (2 * T) ((2 * T + 1 : ℕ) * ((2 : ℝ) ^ T * 2 ^ T)) ((A * B).coeff k) := by
  by_cases hk : k ≤ 2 * T
  · rw [coeff_mul]
    have h := Sz.sum (Finset.HasAntidiagonal.antidiagonal k) (f := fun x => A.coeff x.1 * B.coeff x.2)
      (fun x _ => (hA.2 x.1).mul (hB.2 x.2))
    rw [Finset.Nat.card_antidiagonal] at h
    refine h.mono (by omega) ?_
    gcongr
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans_lt (by have := hA.1; have := hB.1; omega))]
    exact Sz.zero _ (by positivity)

theorem norm_ev2_le {T : ℕ} {M : ℤ[X][X]} (hM : BSz T M) (ϖ e : ℂ) :
    ‖ev2 ϖ e M‖ ≤ (T + 1 : ℕ) * ((2 : ℝ) ^ T * max 1 ‖ϖ‖ ^ T * max 1 ‖e‖ ^ T) := by
  rw [ev2_eq_sum ϖ e hM.1]
  refine (norm_sum_le _ _).trans ?_
  have hE : (1 : ℝ) ≤ max 1 ‖e‖ := le_max_left _ _
  have hterm : ∀ k ∈ Finset.range (T + 1), ‖evX ϖ (M.coeff k) * e ^ k‖
      ≤ (2 : ℝ) ^ T * max 1 ‖ϖ‖ ^ T * max 1 ‖e‖ ^ T := by
    intro k hk
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul, norm_pow]
    refine mul_le_mul ((hM.2 k).norm_evX_le ϖ) ?_ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hE hk')
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem ev2_C_C (ϖ e : ℂ) (n : ℤ) : ev2 ϖ e (C (C n)) = n := by
  simp [ev2, evX]

theorem pairMeasure_of {ϖ e τ τ' : ℂ} {p q : ℤ} (hp : τ + τ' = p) (hq : τ * τ' = q)
    (hp1 : |p| ≤ 1) (hq1 : |q| ≤ 1) (hτ : 1 ≤ ‖τ - τ'‖) (hτ' : ‖τ'‖ ≤ 1) {c₁ : ℕ}
    (h : ∀ T : ℕ, 1 ≤ T → ∀ M : ℤ[X][X], BSz T M → ev2 ϖ e M ≠ 0 →
      1 ≤ ‖ev2 ϖ e M‖ * (2 : ℝ) ^ (c₁ * T ^ 2 * Nat.size T ^ 3)) :
    ∃ c : ℕ, PairMeasure ϖ e τ c := by
  obtain ⟨a, ha1, hall⟩ := exists_nat_bounds [max 1 ‖ϖ‖, max 1 ‖e‖]
  have hW : max 1 ‖ϖ‖ ≤ 2 ^ a := (hall _ (by simp)).2
  have hE : max 1 ‖e‖ ≤ 2 ^ a := (hall _ (by simp)).2
  refine ⟨2304 * c₁ + 2 * a + 3, fun T hT A B hA hB hne => ?_⟩
  set vA := ev2 ϖ e A with hvA
  set vB := ev2 ϖ e B with hvB
  have hS1 : 1 ≤ Nat.size T := Nat.size_pos.mpr hT
  have hS3 : 1 ≤ Nat.size T ^ 3 := Nat.one_le_pow _ _ hS1
  have hTT : T ≤ T ^ 2 * Nat.size T ^ 3 :=
    (Nat.le_self_pow (by norm_num) T).trans (Nat.le_mul_of_pos_right _ hS3)
  set Nm : ℤ[X][X] := A * A + C (C p) * (A * B) + C (C q) * (B * B) with hNm
  have hNmval : ev2 ϖ e Nm = (vA + τ * vB) * (vA + τ' * vB) := by
    rw [hNm, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, ev2_C_C, ev2_C_C,
      ← hp, ← hq]
    ring
  by_cases hN0 : ev2 ϖ e Nm = 0
  · 
    rw [hNmval] at hN0
    have hconj : vA + τ' * vB = 0 := (mul_eq_zero.mp hN0).resolve_left hne
    have heq : vA + τ * vB = (τ - τ') * vB := by linear_combination hconj
    have hB0 : vB ≠ 0 := by
      intro h0
      apply hne
      rw [heq, h0, mul_zero]
    have h1 := h T hT B hB hB0
    have hle : ‖vB‖ ≤ ‖vA + τ * vB‖ := by
      rw [heq, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hτ
    refine one_le_mul_two_pow_mono (norm_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_right hle (by positivity))) ?_
    calc c₁ * T ^ 2 * Nat.size T ^ 3 ≤ (2304 * c₁ + 2 * a + 3) * (T ^ 2 * Nat.size T ^ 3) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = (2304 * c₁ + 2 * a + 3) * T ^ 2 * Nat.size T ^ 3 := by ring
  · 
    have hK : (3 : ℝ) * ((2 * T + 1 : ℕ) * ((2 : ℝ) ^ T * 2 ^ T)) ≤ 2 ^ (6 * T) := by
      have h3 : (3 : ℝ) ≤ 2 ^ (2 * T) := by
        calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * T) := pow_le_pow_right₀ one_le_two (by omega)
      have h4 : ((2 * T + 1 : ℕ) : ℝ) ≤ 2 ^ (2 * T) := by exact_mod_cast Nat.lt_two_pow_self
      calc (3 : ℝ) * ((2 * T + 1 : ℕ) * ((2 : ℝ) ^ T * 2 ^ T))
          ≤ 2 ^ (2 * T) * (2 ^ (2 * T) * (2 ^ T * 2 ^ T)) := by gcongr
        _ = 2 ^ (6 * T) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1
            ring
    have hpR : |(p : ℝ)| ≤ 1 := by exact_mod_cast hp1
    have hqR : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq1
    have hNsz : BSz (6 * T) Nm := by
      refine ⟨?_, fun k => ?_⟩
      · have h1 : (A * A).natDegree ≤ 2 * T := natDegree_mul_le.trans (by have := hA.1; omega)
        have h2 : (C (C p) * (A * B)).natDegree ≤ 2 * T :=
          (natDegree_C_mul_le _ _).trans
            (natDegree_mul_le.trans (by have := hA.1; have := hB.1; omega))
        have h3 : (C (C q) * (B * B)).natDegree ≤ 2 * T :=
          (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by have := hB.1; omega))
        have := (natDegree_add_le _ _).trans
          (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
        rw [hNm]
        omega
      · rw [hNm, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
        have s1 := Sz_coeff_mul hA hA k
        have s2 := (Sz_C p).mul (Sz_coeff_mul hA hB k)
        have s3 := (Sz_C q).mul (Sz_coeff_mul hB hB k)
        refine ((s1.add (s2.mono (by omega) le_rfl)).add (s3.mono (by omega) le_rfl)).mono
          (by omega) (le_trans ?_ hK)
        have hK0 : (0 : ℝ) ≤ (2 * T + 1 : ℕ) * ((2 : ℝ) ^ T * 2 ^ T) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hpR hK0, mul_le_mul_of_nonneg_right hqR hK0]
    have h1 := h (6 * T) (by omega) Nm hNsz hN0
    rw [hNmval, norm_mul] at h1
    
    have hconj : ‖vA + τ' * vB‖ ≤ 2 ^ (1 + 2 * T + 2 * (a * T)) := by
      have hb : ∀ {M : ℤ[X][X]}, BSz T M → ‖ev2 ϖ e M‖ ≤ 2 ^ (2 * T + 2 * (a * T)) := by
        intro M hM
        refine (norm_ev2_le hM ϖ e).trans ?_
        have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 ^ T := by exact_mod_cast Nat.lt_two_pow_self
        calc ((T + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ T * max 1 ‖ϖ‖ ^ T * max 1 ‖e‖ ^ T)
            ≤ 2 ^ T * (2 ^ T * (2 ^ a) ^ T * (2 ^ a) ^ T) := by gcongr
          _ = 2 ^ (2 * T + 2 * (a * T)) := by
              rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
              congr 1
              ring
      calc ‖vA + τ' * vB‖ ≤ ‖vA‖ + ‖τ'‖ * ‖vB‖ := (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ 2 ^ (2 * T + 2 * (a * T)) + 1 * 2 ^ (2 * T + 2 * (a * T)) :=
            add_le_add (hb hA) (mul_le_mul hτ' (hb hB) (norm_nonneg _) zero_le_one)
        _ = 2 ^ (1 + 2 * T + 2 * (a * T)) := by
            rw [add_assoc 1, pow_add 2 1]
            ring
    have hfinal : 1 ≤ ‖vA + τ * vB‖
        * (2 : ℝ) ^ (1 + 2 * T + 2 * (a * T) + c₁ * (6 * T) ^ 2 * Nat.size (6 * T) ^ 3) := by
      calc (1 : ℝ) ≤ ‖vA + τ * vB‖ * ‖vA + τ' * vB‖
            * 2 ^ (c₁ * (6 * T) ^ 2 * Nat.size (6 * T) ^ 3) := h1
        _ ≤ ‖vA + τ * vB‖ * 2 ^ (1 + 2 * T + 2 * (a * T))
            * 2 ^ (c₁ * (6 * T) ^ 2 * Nat.size (6 * T) ^ 3) := by gcongr
        _ = _ := by rw [pow_add _ (1 + 2 * T + 2 * (a * T))]; ring
    refine one_le_mul_two_pow_mono (norm_nonneg _) hfinal ?_
    have hsz : Nat.size (6 * T) ≤ 4 * Nat.size T := by
      have h6 : Nat.size 6 ≤ 3 := Nat.size_le.mpr (by norm_num)
      have := size_mul_le 6 T
      omega
    have hc : c₁ * (6 * T) ^ 2 * Nat.size (6 * T) ^ 3
        ≤ 2304 * c₁ * (T ^ 2 * Nat.size T ^ 3) := by
      calc c₁ * (6 * T) ^ 2 * Nat.size (6 * T) ^ 3 ≤ c₁ * (6 * T) ^ 2 * (4 * Nat.size T) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz 3)
        _ = 2304 * c₁ * (T ^ 2 * Nat.size T ^ 3) := by ring
    have haT : a * T ≤ a * (T ^ 2 * Nat.size T ^ 3) := Nat.mul_le_mul_left a hTT
    calc 1 + 2 * T + 2 * (a * T) + c₁ * (6 * T) ^ 2 * Nat.size (6 * T) ^ 3
        ≤ 3 * (T ^ 2 * Nat.size T ^ 3) + 2 * (a * (T ^ 2 * Nat.size T ^ 3))
          + 2304 * c₁ * (T ^ 2 * Nat.size T ^ 3) := by omega
      _ = (2304 * c₁ + 2 * a + 3) * T ^ 2 * Nat.size T ^ 3 := by ring

theorem exists_pairMeasure {ϖ e τ τ' : ℂ} {p q : ℤ} (hp : τ + τ' = p) (hq : τ * τ' = q)
    (hp1 : |p| ≤ 1) (hq1 : |q| ≤ 1) (hτ : 1 ≤ ‖τ - τ'‖) (hτ' : ‖τ'‖ ≤ 1) {c₀ : ℕ}
    (hϖ : HasMeasure ϖ c₀) {R : ℤ[X][X]} (hR0 : R ≠ 0) (hR : ev2 ϖ e R = 0) :
    ∃ c : ℕ, PairMeasure ϖ e τ c := by
  classical
  
  have hex : ∃ d : ℕ, ∃ R : ℤ[X][X], R ≠ 0 ∧ ev2 ϖ e R = 0 ∧ R.natDegree = d :=
    ⟨_, R, hR0, hR, rfl⟩
  obtain ⟨R', hR'0, hR', hd⟩ := Nat.find_spec hex
  set d := Nat.find hex with hddef
  have hmin : ∀ c : ℤ[X][X], c ≠ 0 → c.natDegree < d → ev2 ϖ e c ≠ 0 := by
    intro c hc hcd h0
    exact Nat.find_min hex hcd ⟨c, hc, h0, rfl⟩
  have hd1 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      rw [h0] at hd
      rw [eq_C_of_natDegree_eq_zero hd] at hR' hR'0
      have hc0 : R'.coeff 0 ≠ 0 := fun h => hR'0 (by rw [h, C_0])
      have : ev2 ϖ e (C (R'.coeff 0)) = aeval ϖ (R'.coeff 0) := by simp [ev2, evX]
      rw [this] at hR'
      exact hϖ.aeval_ne_zero hc0 hR'
    · exact h0
  obtain ⟨c₁, hc₁⟩ := transfer_measure hϖ hd hd1 hR' hmin
  exact pairMeasure_of hp hq hp1 hq1 hτ hτ' fun T hT M hM hne => hc₁ T hT M hM.1 hM.2 hne

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Rep
section

namespace Azurite.Chudnovsky

open MvPolynomial Azurite.Feldman

noncomputable def pt2 (ϖ e : ℂ) : Fin 2 → ℂ := ![ϖ, e]

def Rep (ϖ e τ : ℂ) (d : ℕ) (B : ℝ) (x : ℂ) : Prop :=
  ∃ A A' : MvPolynomial (Fin 2) ℤ, A.totalDegree ≤ d ∧ A'.totalDegree ≤ d ∧ ml1 A ≤ B / 3 ∧
    ml1 A' ≤ B / 3 ∧ x = aeval (pt2 ϖ e) A + τ * aeval (pt2 ϖ e) A'

variable {ϖ e τ : ℂ}

theorem Rep.nonneg {d : ℕ} {B : ℝ} {x : ℂ} (h : Rep ϖ e τ d B x) : 0 ≤ B := by
  obtain ⟨A, -, -, -, hA, -, -⟩ := h
  have := ml1_nonneg A
  linarith

theorem Rep.mono {d d' : ℕ} {B B' : ℝ} {x : ℂ} (h : Rep ϖ e τ d B x) (hd : d ≤ d')
    (hB : B ≤ B') : Rep ϖ e τ d' B' x := by
  obtain ⟨A, A', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', h1.trans hd, h2.trans hd, by linarith, by linarith, h5⟩

theorem Rep.zero (d : ℕ) {B : ℝ} (hB : 0 ≤ B) : Rep ϖ e τ d B 0 :=
  ⟨0, 0, by simp, by simp, by simpa using div_nonneg hB (by norm_num),
    by simpa using div_nonneg hB (by norm_num), by simp⟩

theorem Rep.add {d₁ d₂ : ℕ} {B₁ B₂ : ℝ} {x y : ℂ} (hx : Rep ϖ e τ d₁ B₁ x)
    (hy : Rep ϖ e τ d₂ B₂ y) : Rep ϖ e τ (max d₁ d₂) (B₁ + B₂) (x + y) := by
  obtain ⟨A, A', h1, h2, h3, h4, rfl⟩ := hx
  obtain ⟨C, C', k1, k2, k3, k4, rfl⟩ := hy
  refine ⟨A + C, A' + C', ?_, ?_, ?_, ?_, ?_⟩
  · exact (totalDegree_add _ _).trans (max_le_max h1 k1)
  · exact (totalDegree_add _ _).trans (max_le_max h2 k2)
  · have := ml1_add_le A C
    linarith
  · have := ml1_add_le A' C'
    linarith
  · simp only [map_add]
    ring

theorem Rep.sum {ι : Type*} (s : Finset ι) {d : ℕ} {B : ι → ℝ} {x : ι → ℂ}
    (h : ∀ i ∈ s, Rep ϖ e τ d (B i) (x i)) : Rep ϖ e τ d (∑ i ∈ s, B i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rep.zero d le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

theorem Rep.int_mul {d : ℕ} {B : ℝ} {x : ℂ} (hx : Rep ϖ e τ d B x) (n : ℤ) :
    Rep ϖ e τ d (|(n : ℝ)| * B) (n * x) := by
  obtain ⟨A, A', h1, h2, h3, h4, rfl⟩ := hx
  refine ⟨n • A, n • A', (totalDegree_smul_le _ _).trans h1, (totalDegree_smul_le _ _).trans h2,
    ?_, ?_, ?_⟩
  · refine (ml1_smul_le n A).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  · refine (ml1_smul_le n A').trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  · rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    ring

theorem Rep.mul {p q : ℤ} (hsq : τ ^ 2 = p * τ - q) (hp : |p| ≤ 1) (hq : |q| ≤ 1) {d₁ d₂ : ℕ}
    {B₁ B₂ : ℝ} {x y : ℂ} (hx : Rep ϖ e τ d₁ B₁ x) (hy : Rep ϖ e τ d₂ B₂ y) :
    Rep ϖ e τ (d₁ + d₂) (B₁ * B₂) (x * y) := by
  obtain ⟨A, A', h1, h2, h3, h4, rfl⟩ := hx
  obtain ⟨C, C', k1, k2, k3, k4, rfl⟩ := hy
  have hpR : |(p : ℝ)| ≤ 1 := by exact_mod_cast hp
  have hqR : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have a0 := ml1_nonneg A
  have a0' := ml1_nonneg A'
  have c0 := ml1_nonneg C
  have c0' := ml1_nonneg C'
  have hd : ∀ {P R : MvPolynomial (Fin 2) ℤ}, P.totalDegree ≤ d₁ → R.totalDegree ≤ d₂ →
      (P * R).totalDegree ≤ d₁ + d₂ := fun hP hR =>
    (totalDegree_mul _ _).trans (add_le_add hP hR)
  have hm : ∀ {P R : MvPolynomial (Fin 2) ℤ}, ml1 P ≤ B₁ / 3 → ml1 R ≤ B₂ / 3 →
      ml1 (P * R) ≤ B₁ * B₂ / 9 := fun {P R} hP hR => by
    refine (ml1_mul_le P R).trans ?_
    have := mul_le_mul hP hR (ml1_nonneg R) (by linarith [ml1_nonneg P])
    linarith
  have hB : 0 ≤ B₁ * B₂ / 9 := (ml1_nonneg _).trans (hm h3 k3)
  refine ⟨A * C - q • (A' * C'), A * C' + A' * C + p • (A' * C'), ?_, ?_, ?_, ?_, ?_⟩
  · exact (totalDegree_sub _ _).trans
      (max_le (hd h1 k1) ((totalDegree_smul_le _ _).trans (hd h2 k2)))
  · exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (hd h1 k2) (hd h2 k1))) ((totalDegree_smul_le _ _).trans (hd h2 k2)))
  · have e1 : A * C - q • (A' * C') = A * C + (-q) • (A' * C') := by
      rw [neg_smul, sub_eq_add_neg]
    rw [e1]
    refine (ml1_add_le _ _).trans ?_
    have s1 := ml1_smul_le (-q) (A' * C')
    push_cast at s1
    rw [abs_neg] at s1
    have s2 := hm h4 k4
    have s3 := hm h3 k3
    nlinarith [ml1_nonneg (A' * C')]
  · refine (ml1_add_le _ _).trans ?_
    have s0 := ml1_add_le (A * C') (A' * C)
    have s1 := ml1_smul_le p (A' * C')
    have s2 := hm h4 k4
    have s3 := hm h3 k4
    have s4 := hm h4 k3
    nlinarith [ml1_nonneg (A' * C')]
  · simp only [map_sub, map_add, map_mul, map_zsmul]
    simp only [zsmul_eq_mul]
    linear_combination (aeval (pt2 ϖ e) A' * aeval (pt2 ϖ e) C') * hsq

theorem Rep.of_pair (A A' : MvPolynomial (Fin 2) ℤ) {d : ℕ} {B : ℝ} (h1 : A.totalDegree ≤ d)
    (h2 : A'.totalDegree ≤ d) (h3 : 3 * ml1 A ≤ B) (h4 : 3 * ml1 A' ≤ B) :
    Rep ϖ e τ d B (aeval (pt2 ϖ e) A + τ * aeval (pt2 ϖ e) A') :=
  ⟨A, A', h1, h2, by linarith, by linarith, rfl⟩

theorem Rep.one : Rep ϖ e τ 0 3 1 := by
  have h := Rep.of_pair (ϖ := ϖ) (e := e) (τ := τ) (C 1) 0 (d := 0) (B := 3) (by simp) (by simp)
    (by
      have h1 : ml1 (C 1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
        simpa [C_apply] using ml1_monomial_le (σ := Fin 2) 0 1
      linarith) (by simp)
  simpa using h

theorem Rep.pow_mul {p q : ℤ} (hsq : τ ^ 2 = p * τ - q) (hp : |p| ≤ 1) (hq : |q| ≤ 1) {B : ℝ}
    {x : ℂ} (hx : Rep ϖ e τ 1 B x) {d n : ℕ} {P : ℂ} (hP : Rep ϖ e τ d (3 * B ^ n) P) (k : ℕ) :
    Rep ϖ e τ (d + k) (3 * B ^ (n + k)) (x ^ k * P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    have := hx.mul hsq hp hq ih
    have e1 : x ^ (k + 1) * P = x * (x ^ k * P) := by ring
    rw [e1]
    refine this.mono (by omega : 1 + (d + k) ≤ d + (k + 1)) (le_of_eq ?_)
    rw [← add_assoc, pow_succ]
    ring

theorem Rep.prod_pow {p q : ℤ} (hsq : τ ^ 2 = p * τ - q) (hp : |p| ≤ 1) (hq : |q| ≤ 1) {B : ℝ}
    {ι : Type*} {x : ι → ℂ} (hx : ∀ i, Rep ϖ e τ 1 B (x i)) (s : ι → ℕ) (I : Finset ι) :
    Rep ϖ e τ (∑ i ∈ I, s i) (3 * B ^ (∑ i ∈ I, s i)) (∏ i ∈ I, x i ^ s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Rep.one
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have := (hx a).pow_mul hsq hp hq ih (s a)
    rw [add_comm (s a)]
    exact this

theorem Rep_aeval {p q : ℤ} (hsq : τ ^ 2 = p * τ - q) (hp : |p| ≤ 1) (hq : |q| ≤ 1) {B : ℝ}
    (hB : 1 ≤ B) {σ : Type*} [Fintype σ] {x : σ → ℂ} (hx : ∀ i, Rep ϖ e τ 1 B (x i))
    (Q : MvPolynomial σ ℤ) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    Rep ϖ e τ d (3 * (ml1 Q * B ^ d)) (aeval x Q) := by
  rw [aeval_def, eval₂_eq']
  have hterm : ∀ s ∈ Q.support, Rep ϖ e τ d (|((Q.coeff s : ℤ) : ℝ)| * (3 * B ^ d))
      (algebraMap ℤ ℂ (Q.coeff s) * ∏ i, x i ^ s i) := by
    intro s hs
    have h1 := Rep.prod_pow hsq hp hq hx (fun i => s i) Finset.univ
    have hdeg : ∑ i, s i ≤ d := by
      have := (mdeg_le_totalDegree hs).trans hd
      unfold mdeg at this
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    have h2 := (h1.mono hdeg (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hB hdeg) (by norm_num))).int_mul (Q.coeff s)
    simpa using h2
  have := Rep.sum Q.support hterm
  refine this.mono le_rfl (le_of_eq ?_)
  rw [← Finset.sum_mul, ml1]
  ring

theorem Sz.sum' {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℤ} {g : ℕ} {B : ι → ℝ}
    (h : ∀ i ∈ s, Sz g (B i) (f i)) : Sz g (∑ i ∈ s, B i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sz.zero g le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mdeg_fin_two (s : Fin 2 →₀ ℕ) : mdeg s = s 0 + s 1 := by
  unfold mdeg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem l1_toC_C_mul_X_pow (a : ℤ) (i : ℕ) :
    l1 (toC (Polynomial.C a * Polynomial.X ^ i)) = |(a : ℝ)| := by
  have h : toC (Polynomial.C a * Polynomial.X ^ i)
      = Polynomial.C (a : ℂ) * Polynomial.X ^ i := by simp [toC]
  rw [h, l1_C_mul, l1_X_pow, mul_one, Complex.norm_intCast]

theorem exists_bivariate (ϖ e : ℂ) (A : MvPolynomial (Fin 2) ℤ) :
    ∃ M : Polynomial (Polynomial ℤ), ev2 ϖ e M = aeval (pt2 ϖ e) A ∧
      M.natDegree ≤ A.totalDegree ∧ ∀ k, Sz A.totalDegree (ml1 A) (M.coeff k) := by
  classical
  refine ⟨∑ s ∈ A.support,
    Polynomial.C (Polynomial.C (A.coeff s) * Polynomial.X ^ s 0) * Polynomial.X ^ s 1,
    ?_, ?_, ?_⟩
  · rw [map_sum, aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ev2 ϖ e (Polynomial.C (Polynomial.C (A.coeff s) * Polynomial.X ^ s 0)
        * Polynomial.X ^ s 1) = evX ϖ (Polynomial.C (A.coeff s) * Polynomial.X ^ s 0)
          * e ^ s 1 := by
      unfold ev2
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have h2 : evX ϖ (Polynomial.C (A.coeff s) * Polynomial.X ^ s 0)
        = ((A.coeff s : ℤ) : ℂ) * ϖ ^ s 0 := by
      rw [evX_apply]
      simp
    rw [h1, h2, Fin.prod_univ_two]
    simp [pt2]
    ring
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := mdeg_le_totalDegree hs
    rw [mdeg_fin_two] at this
    omega
  · intro k
    rw [Polynomial.finsetSum_coeff]
    refine Sz.sum' A.support (B := fun s => |((A.coeff s : ℤ) : ℝ)|) fun s hs => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · refine ⟨(Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_, (l1_toC_C_mul_X_pow _ _).le⟩
      have := mdeg_le_totalDegree hs
      rw [mdeg_fin_two] at this
      omega
    · exact Sz.zero _ (abs_nonneg _)

theorem Rep.dichotomy {cst : ℕ} (hm : PairMeasure ϖ e τ cst) {d T : ℕ} {B : ℝ} {x : ℂ}
    (h : Rep ϖ e τ d B x) (hT : 1 ≤ T) (hd : d ≤ T) (hB : B / 3 ≤ 2 ^ T) :
    x = 0 ∨ 1 ≤ ‖x‖ * (2 : ℝ) ^ (cst * T ^ 2 * Nat.size T ^ 3) := by
  obtain ⟨A, A', h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨M, hM, hMd, hMc⟩ := exists_bivariate ϖ e A
  obtain ⟨M', hM', hMd', hMc'⟩ := exists_bivariate ϖ e A'
  by_cases h0 : aeval (pt2 ϖ e) A + τ * aeval (pt2 ϖ e) A' = 0
  · exact Or.inl h0
  · right
    have := hm T hT M M'
      ⟨hMd.trans (h1.trans hd), fun k => (hMc k).mono (h1.trans hd) (h3.trans hB)⟩
      ⟨hMd'.trans (h2.trans hd), fun k => (hMc' k).mono (h2.trans hd) (h4.trans hB)⟩
      (by rwa [hM, hM'])
    rwa [hM, hM'] at this

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Start
section

namespace Azurite.Chudnovsky

open MvPolynomial UpperHalfPlane

structure CMData where
  
  τ : ℍ
  
  p : ℤ
  
  q : ℤ
  
  u : ℤ
  
  v : ℤ
  
  c : ℤ
  hn : ‖(τ : ℂ)‖ = 1
  hr : |(τ : ℂ).re| ≤ 1 / 2
  hsq : (τ : ℂ) ^ 2 = p * τ - q
  hp : |p| ≤ 1
  hq : |q| ≤ 1
  hη : quasiPeriod (pairOf τ) τ = (u + v * τ) * quasiPeriod (pairOf τ) 1
  hu : |u| ≤ 1
  hv : |v| ≤ 1
  hg : (pairOf τ).g₂ = 2 * c * halfValue (pairOf τ) ^ 2
  hc : |c| ≤ 2
  hα : (u : ℂ) + v * τ ≠ τ

namespace CMData

variable (D : CMData)

noncomputable abbrev L : PeriodPair := pairOf D.τ

noncomputable def ϖ : ℂ := quasiPeriod D.L 1

noncomputable def e : ℂ := halfValue D.L

noncomputable def wpt (m n : ℤ) : ℂ := 1 / 2 + m + n * D.τ

noncomputable def ptH (m n : ℤ) : Fin 6 → ℂ :=
  ![1 + 2 * m + 2 * n * D.τ, D.e, 0, D.ϖ * (1 + 2 * m + 2 * n * (D.u + D.v * D.τ)), D.e, D.ϖ]

theorem lat_mem (m n : ℤ) : (m : ℂ) + n * D.τ ∈ D.L.lattice :=
  mem_lattice_pairOf.mpr ⟨m, n, rfl⟩

theorem wpt_far (m n : ℤ) : ∀ l ∈ D.L.lattice, 3 / 8 ≤ ‖D.wpt m n - l‖ :=
  half_far D.hn D.hr m n

theorem wpt_notMem (m n : ℤ) : D.wpt m n ∉ D.L.lattice := fun h => by
  have := D.wpt_far m n _ h
  rw [sub_self, norm_zero] at this
  norm_num at this

theorem pt_wpt (m n : ℤ) : pt D.L D.e D.ϖ (D.wpt m n) = D.ptH m n := by
  have hw : D.wpt m n = D.L.ω₁ / 2 + ((⟨_, D.lat_mem m n⟩ : D.L.lattice) : ℂ) := by
    simp only [wpt, L, pairOf_ω₁]
    ring
  have h1 : 2 * D.wpt m n = 1 + 2 * m + 2 * n * D.τ := by
    rw [wpt]
    ring
  have h2 : D.L.weierstrassP (D.wpt m n) = D.e := by
    rw [hw, weierstrassP_half_add]
    rfl
  have h3 : D.L.derivWeierstrassP (D.wpt m n) = 0 := by
    rw [hw, derivWeierstrassP_half_add]
  have h4 : 2 * weierstrassZeta D.L (D.wpt m n)
      = D.ϖ * (1 + 2 * m + 2 * n * (D.u + D.v * D.τ)) := by
    have h := weierstrassZeta_half_add D.L m n
    simp only [L, pairOf_ω₁, pairOf_ω₂, mul_one] at h
    have hw' : D.wpt m n = 1 / 2 + ((m : ℂ) + n * D.τ) := by rw [wpt]; ring
    rw [hw']
    simp only [L]
    rw [h, D.hη]
    simp only [ϖ, L]
    ring
  rw [pt, ptH, h1, h2, h3, h4]

theorem norm_wpt_le {m n : ℤ} {H : ℝ} (hm : |(m : ℝ)| ≤ H) (hn : |(n : ℝ)| ≤ H) :
    ‖D.wpt m n‖ ≤ 1 / 2 + 2 * H := by
  unfold wpt
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(1 / 2 + m : ℂ)‖ ≤ 1 / 2 + |(m : ℝ)| := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_intCast]
    norm_num
  rw [norm_mul, D.hn, mul_one, Complex.norm_intCast]
  linarith

end CMData

theorem ml1_C_le {σ : Type*} (a : ℤ) : ml1 (C a : MvPolynomial σ ℤ) ≤ |(a : ℝ)| := by
  simpa [C_apply] using ml1_monomial_le (σ := σ) 0 a

theorem ml1_X_le {σ : Type*} (i : σ) : ml1 (X i : MvPolynomial σ ℤ) ≤ 1 :=
  (ml1_monomial_le (Finsupp.single i 1) 1).trans (by norm_num)

theorem ml1_X_pow_le {σ : Type*} (i : σ) (n : ℕ) : ml1 (X i ^ n : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact (ml1_monomial_le _ 1).trans (by norm_num)

theorem ml1_C_mul_X_le {σ : Type*} (a : ℤ) (i : σ) :
    ml1 (C a * X i : MvPolynomial σ ℤ) ≤ |(a : ℝ)| := by
  refine (ml1_mul_le _ _).trans ?_
  have h1 := ml1_C_le (σ := σ) a
  have h2 := ml1_X_le i
  have h0 := ml1_nonneg (C a : MvPolynomial σ ℤ)
  nlinarith [ml1_nonneg (X i : MvPolynomial σ ℤ)]

namespace CMData

variable (D : CMData)

theorem rep_ptH (m n : ℤ) (i : Fin 6) :
    Rep D.ϖ D.e D.τ 1 (3 * (1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)|)) (D.ptH m n i) := by
  have huR : |(D.u : ℝ)| ≤ 1 := by exact_mod_cast D.hu
  have hvR : |(D.v : ℝ)| ≤ 1 := by exact_mod_cast D.hv
  have hm0 := abs_nonneg (m : ℝ)
  have hn0 := abs_nonneg (n : ℝ)
  have hnu : |(n : ℝ) * D.u| ≤ |(n : ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right hn0 huR
  have hnv : |(n : ℝ) * D.v| ≤ |(n : ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right hn0 hvR
  have hdC : ∀ a : ℤ, (C a : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 := fun a => by
    rw [totalDegree_C]; omega
  have hdX : ∀ j : Fin 2, (X j : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 := fun j => by
    rw [totalDegree_X]
  have hdCX : ∀ (a : ℤ) (j : Fin 2), (C a * X j : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 :=
    fun a j => (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hd0 : (0 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 := by simp
  have hX1 : Rep D.ϖ D.e D.τ 1 (3 * (1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)|)) D.e := by
    have h := Rep.of_pair (ϖ := D.ϖ) (e := D.e) (τ := D.τ) (X 1) 0 (d := 1)
      (B := 3 * (1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)|)) (hdX 1) hd0
      (by have := ml1_X_le (1 : Fin 2); linarith) (by simp; linarith)
    simpa [pt2] using h
  have hX0 : Rep D.ϖ D.e D.τ 1 (3 * (1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)|)) D.ϖ := by
    have h := Rep.of_pair (ϖ := D.ϖ) (e := D.e) (τ := D.τ) (X 0) 0 (d := 1)
      (B := 3 * (1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)|)) (hdX 0) hd0
      (by have := ml1_X_le (0 : Fin 2); linarith) (by simp; linarith)
    simpa [pt2] using h
  fin_cases i
  · show Rep D.ϖ D.e D.τ 1 _ (1 + 2 * m + 2 * n * D.τ)
    have h := Rep.of_pair (ϖ := D.ϖ) (e := D.e) (τ := D.τ) (C (1 + 2 * m)) (C (2 * n)) (d := 1)
      (B := 3 * (1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)|)) (hdC _) (hdC _)
      (by
        have := ml1_C_le (σ := Fin 2) (1 + 2 * m)
        have h2 : |((1 + 2 * m : ℤ) : ℝ)| ≤ 1 + 2 * |(m : ℝ)| := by
          push_cast
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_mul, abs_two]
        linarith)
      (by
        have := ml1_C_le (σ := Fin 2) (2 * n)
        have h2 : |((2 * n : ℤ) : ℝ)| = 2 * |(n : ℝ)| := by
          push_cast
          rw [abs_mul, abs_two]
        linarith)
    have e1 : aeval (pt2 D.ϖ D.e) (C (1 + 2 * m) : MvPolynomial (Fin 2) ℤ)
        + D.τ * aeval (pt2 D.ϖ D.e) (C (2 * n) : MvPolynomial (Fin 2) ℤ)
        = 1 + 2 * m + 2 * n * D.τ := by
      simp
      ring
    rwa [e1] at h
  · exact hX1
  · exact Rep.zero 1 (by positivity)
  · show Rep D.ϖ D.e D.τ 1 _ (D.ϖ * (1 + 2 * m + 2 * n * (D.u + D.v * D.τ)))
    have h := Rep.of_pair (ϖ := D.ϖ) (e := D.e) (τ := D.τ) (C (1 + 2 * m + 2 * n * D.u) * X 0)
      (C (2 * n * D.v) * X 0) (d := 1)
      (B := 3 * (1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)|)) (hdCX _ _) (hdCX _ _)
      (by
        have := ml1_C_mul_X_le (1 + 2 * m + 2 * n * D.u) (0 : Fin 2)
        have h2 : |((1 + 2 * m + 2 * n * D.u : ℤ) : ℝ)| ≤ 1 + 2 * |(m : ℝ)| + 2 * |(n : ℝ)| := by
          push_cast
          refine (abs_add_three _ _ _).trans ?_
          rw [abs_one, abs_mul, abs_two, mul_assoc, abs_mul, abs_two]
          linarith
        linarith)
      (by
        have := ml1_C_mul_X_le (2 * n * D.v) (0 : Fin 2)
        have h2 : |((2 * n * D.v : ℤ) : ℝ)| ≤ 2 * |(n : ℝ)| := by
          push_cast
          rw [mul_assoc, abs_mul, abs_two]
          linarith
        linarith)
    have e1 : aeval (pt2 D.ϖ D.e) (C (1 + 2 * m + 2 * n * D.u) * X 0 : MvPolynomial (Fin 2) ℤ)
        + D.τ * aeval (pt2 D.ϖ D.e) (C (2 * n * D.v) * X 0 : MvPolynomial (Fin 2) ℤ)
        = D.ϖ * (1 + 2 * m + 2 * n * (D.u + D.v * D.τ)) := by
      simp [pt2]
      ring
    rwa [e1] at h
  · exact hX1
  · exact hX0

theorem norm_ptH_le {m n : ℤ} {H W : ℝ} (hH : 1 ≤ H) (hW : 1 ≤ W) (hm : |(m : ℝ)| ≤ H)
    (hn : |(n : ℝ)| ≤ H) (hϖ : ‖D.ϖ‖ ≤ W) (he : ‖D.e‖ ≤ W) (i : Fin 6) :
    ‖D.ptH m n i‖ ≤ 7 * H * W := by
  have huR : |(D.u : ℝ)| ≤ 1 := by exact_mod_cast D.hu
  have hvR : |(D.v : ℝ)| ≤ 1 := by exact_mod_cast D.hv
  have hHW : H ≤ H * W := le_mul_of_one_le_right (by linarith) hW
  have hWH : W ≤ H * W := le_mul_of_one_le_left (by linarith) hH
  have h0 : ‖(1 + 2 * m + 2 * n * D.τ : ℂ)‖ ≤ 1 + 2 * H + 2 * H := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
      linarith
    · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast, D.hn]
      linarith
  fin_cases i
  · show ‖(1 + 2 * m + 2 * n * D.τ : ℂ)‖ ≤ _
    linarith
  · show ‖D.e‖ ≤ _
    linarith
  · show ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    positivity
  · show ‖D.ϖ * (1 + 2 * m + 2 * n * (D.u + D.v * D.τ))‖ ≤ _
    rw [norm_mul]
    have h3 : ‖(1 + 2 * m + 2 * n * (D.u + D.v * D.τ) : ℂ)‖ ≤ 1 + 2 * H + 2 * H * 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
        linarith
      · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
        have : ‖(D.u + D.v * D.τ : ℂ)‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, D.hn, Complex.norm_intCast, Complex.norm_intCast]
          linarith
        have hn0 := abs_nonneg (n : ℝ)
        nlinarith
    calc ‖D.ϖ‖ * ‖(1 + 2 * m + 2 * n * (D.u + D.v * D.τ) : ℂ)‖ ≤ W * (1 + 2 * H + 2 * H * 2) :=
          mul_le_mul hϖ h3 (norm_nonneg _) (by linarith)
      _ ≤ 7 * H * W := by nlinarith
  · show ‖D.e‖ ≤ _
    linarith
  · show ‖D.ϖ‖ ≤ _
    linarith

end CMData

def idx (Lc J : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range Lc ×ˢ Finset.range Lc ×ˢ Finset.range Lc ×ˢ Finset.range J

theorem card_idx (Lc J : ℕ) : (idx Lc J).card = Lc ^ 3 * J := by
  simp only [idx, Finset.card_product, Finset.card_range]
  ring

noncomputable def monoQ (x : ℕ × ℕ × ℕ × ℕ) : MvPolynomial (Fin 6) ℤ :=
  X 0 ^ x.1 * X 1 ^ x.2.1 * X 3 ^ x.2.2.1 * X 5 ^ x.2.2.2

noncomputable def polyQ (Lc J : ℕ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) : MvPolynomial (Fin 6) ℤ :=
  ∑ x ∈ idx Lc J, a x • monoQ x

noncomputable def coefC (ϖ : ℂ) (J : ℕ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) (i j k : ℕ) : ℂ :=
  ∑ l ∈ Finset.range J, (a (i, j, k, l) : ℂ) * ϖ ^ l

theorem aeval_monoQ (L : PeriodPair) (e ϖ z : ℂ) (x : ℕ × ℕ × ℕ × ℕ) :
    aeval (pt L e ϖ z) (monoQ x) = (2 * z) ^ x.1 * L.weierstrassP z ^ x.2.1
      * (2 * weierstrassZeta L z) ^ x.2.2.1 * ϖ ^ x.2.2.2 := by
  simp only [monoQ, map_mul, map_pow, aeval_X]
  rfl

theorem aeval_polyQ (L : PeriodPair) (e ϖ z : ℂ) (Lc J : ℕ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) :
    aeval (pt L e ϖ z) (polyQ Lc J a) = PhiC L Lc (coefC ϖ J a) z := by
  simp only [polyQ, PhiC, coefC, idx, map_sum, Finset.sum_product, map_zsmul,
    aeval_monoQ, Finset.sum_mul]
  simp only [zsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem totalDegree_monoQ_le (x : ℕ × ℕ × ℕ × ℕ) :
    (monoQ x).totalDegree ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2 := by
  unfold monoQ
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
  exact (totalDegree_X_pow _ _).le

theorem ml1_mul_le_one {σ : Type*} {P Q : MvPolynomial σ ℤ} (hP : ml1 P ≤ 1) (hQ : ml1 Q ≤ 1) :
    ml1 (P * Q) ≤ 1 :=
  (ml1_mul_le P Q).trans ((mul_le_mul hP hQ (ml1_nonneg Q) zero_le_one).trans_eq (one_mul 1))

theorem ml1_monoQ_le (x : ℕ × ℕ × ℕ × ℕ) : ml1 (monoQ x) ≤ 1 :=
  ml1_mul_le_one (ml1_mul_le_one (ml1_mul_le_one (ml1_X_pow_le _ _) (ml1_X_pow_le _ _))
    (ml1_X_pow_le _ _)) (ml1_X_pow_le _ _)

theorem mem_idx {Lc J : ℕ} {x : ℕ × ℕ × ℕ × ℕ} :
    x ∈ idx Lc J ↔ x.1 < Lc ∧ x.2.1 < Lc ∧ x.2.2.1 < Lc ∧ x.2.2.2 < J := by
  simp [idx]

theorem totalDegree_polyQ_le (Lc J : ℕ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) :
    (polyQ Lc J a).totalDegree ≤ 3 * Lc + J := by
  unfold polyQ
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have := mem_idx.mp hx
  have := totalDegree_monoQ_le x
  refine (totalDegree_smul_le _ _).trans ?_
  omega

theorem ml1_polyQ_le (Lc J : ℕ) {a : ℕ × ℕ × ℕ × ℕ → ℤ} {Am : ℝ}
    (ha : ∀ x, |(a x : ℝ)| ≤ Am) : ml1 (polyQ Lc J a) ≤ Lc ^ 3 * J * Am := by
  have hAm : 0 ≤ Am := (abs_nonneg _).trans (ha (0, 0, 0, 0))
  unfold polyQ
  refine (ml1_sum_le _ _).trans ?_
  calc ∑ x ∈ idx Lc J, ml1 (a x • monoQ x) ≤ ∑ _x ∈ idx Lc J, Am :=
        Finset.sum_le_sum fun x _ => (ml1_smul_le _ _).trans (by
          have := ml1_monoQ_le x
          have h2 := ha x
          nlinarith [ml1_nonneg (monoQ x), abs_nonneg (a x : ℝ)])
    _ = Lc ^ 3 * J * Am := by
        rw [Finset.sum_const, card_idx, nsmul_eq_mul]
        push_cast
        ring

theorem norm_coefC_le {ϖ : ℂ} {W : ℝ} (hW1 : 1 ≤ W) (hW : ‖ϖ‖ ≤ W) (J : ℕ)
    {a : ℕ × ℕ × ℕ × ℕ → ℤ} {Am : ℝ} (ha : ∀ x, |(a x : ℝ)| ≤ Am) (i j k : ℕ) :
    ‖coefC ϖ J a i j k‖ ≤ J * (Am * W ^ J) := by
  have hAm : 0 ≤ Am := (abs_nonneg _).trans (ha (0, 0, 0, 0))
  unfold coefC
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.range J, ‖(a (i, j, k, l) : ℂ) * ϖ ^ l‖ ≤ ∑ _l ∈ Finset.range J, Am * W ^ J :=
        Finset.sum_le_sum fun l hl => by
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          exact mul_le_mul (ha _) ((pow_le_pow_left₀ (norm_nonneg _) hW l).trans
            (pow_le_pow_right₀ hW1 (Finset.mem_range.mp hl).le)) (by positivity) hAm
    _ = J * (Am * W ^ J) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem iterate_polyQ (c : ℤ) (n Lc J : ℕ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) :
    (dD c)^[n] (polyQ Lc J a) = ∑ x ∈ idx Lc J, a x • (dD c)^[n] (monoQ x) := by
  have h : ∀ P, (dD c)^[n] P
      = (((dD c : MvPolynomial (Fin 6) ℤ →ₗ[ℤ] MvPolynomial (Fin 6) ℤ)) ^ n) P := fun P =>
    (Module.End.pow_apply (dD c : Module.End ℤ (MvPolynomial (Fin 6) ℤ)) n P).symm
  simp only [h, polyQ, map_sum, map_zsmul]

theorem norm_aeval_le_ml1 {σ : Type*} [Fintype σ] {x : σ → ℂ} {Xb : ℝ} (hX1 : 1 ≤ Xb)
    (hx : ∀ i, ‖x i‖ ≤ Xb) (P : MvPolynomial σ ℤ) {d : ℕ} (hd : P.totalDegree ≤ d) :
    ‖aeval x P‖ ≤ ml1 P * Xb ^ d := by
  rw [aeval_def, eval₂_eq', ml1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  have h1 : ‖algebraMap ℤ ℂ (P.coeff s)‖ = |((P.coeff s : ℤ) : ℝ)| := by
    rw [eq_intCast, Complex.norm_intCast]
  have hdeg : ∑ i, s i ≤ d := by
    have := (mdeg_le_totalDegree hs).trans hd
    unfold mdeg at this
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have h2 : ∏ i, ‖x i ^ s i‖ ≤ Xb ^ d := by
    calc ∏ i, ‖x i ^ s i‖ ≤ ∏ i, Xb ^ s i :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
      _ = Xb ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ Xb ^ d := pow_le_pow_right₀ hX1 hdeg
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

namespace CMData

variable (D : CMData)

theorem hg' : D.L.g₂ = 2 * D.c * D.e ^ 2 := D.hg

theorem iteratedDeriv_PhiC_wpt (Lc J : ℕ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) (n : ℕ) (m n' : ℤ) :
    iteratedDeriv n (PhiC D.L Lc (coefC D.ϖ J a)) (D.wpt m n')
      = aeval (D.ptH m n') ((dD D.c)^[n] (polyQ Lc J a)) := by
  have hfun : PhiC D.L Lc (coefC D.ϖ J a)
      = fun z => aeval (pt D.L D.e D.ϖ z) (polyQ Lc J a) :=
    funext fun z => (aeval_polyQ D.L D.e D.ϖ z Lc J a).symm
  rw [hfun, iteratedDeriv_aeval D.hg' _ n (D.wpt_notMem m n'), pt_wpt]

theorem rep_value (Lc J : ℕ) {a : ℕ × ℕ × ℕ × ℕ → ℤ} {Am : ℝ} (ha : ∀ x, |(a x : ℝ)| ≤ Am)
    (n : ℕ) (m n' : ℤ) :
    Rep D.ϖ D.e D.τ (3 * Lc + J + n)
      (3 * ((8 * (3 * Lc + J + n : ℕ)) ^ n * (Lc ^ 3 * J * Am)
        * (3 * (1 + 2 * |(m : ℝ)| + 2 * |(n' : ℝ)|)) ^ (3 * Lc + J + n)))
      (aeval (D.ptH m n') ((dD D.c)^[n] (polyQ Lc J a))) := by
  have hdeg := (totalDegree_dD_iterate_le D.c (polyQ Lc J a) n).trans
    (Nat.add_le_add_right (totalDegree_polyQ_le Lc J a) n)
  have hB : (1 : ℝ) ≤ 3 * (1 + 2 * |(m : ℝ)| + 2 * |(n' : ℝ)|) := by
    have := abs_nonneg (m : ℝ)
    have := abs_nonneg (n' : ℝ)
    linarith
  have h := Rep_aeval D.hsq D.hp D.hq hB (D.rep_ptH m n') _ hdeg
  refine h.mono le_rfl ?_
  have h1 := ml1_dD_iterate_le D.hc (polyQ Lc J a) n
  have h2 : (8 * (((polyQ Lc J a).totalDegree + n : ℕ) : ℝ)) ^ n
      ≤ (8 * ((3 * Lc + J + n : ℕ) : ℝ)) ^ n :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.add_le_add_right (totalDegree_polyQ_le Lc J a) n)) (by norm_num)) n
  have hml : ml1 ((dD D.c)^[n] (polyQ Lc J a))
      ≤ (8 * ((3 * Lc + J + n : ℕ) : ℝ)) ^ n * (Lc ^ 3 * J * Am) :=
    h1.trans (mul_le_mul h2 (ml1_polyQ_le Lc J ha) (ml1_nonneg _) (by positivity))
  have hpos : (0 : ℝ) ≤ (3 * (1 + 2 * |(m : ℝ)| + 2 * |(n' : ℝ)|)) ^ (3 * Lc + J + n) := by
    positivity
  have := mul_le_mul_of_nonneg_right hml hpos
  linarith

theorem exists_start (Lc J N₀ H₀ ζ ν γ : ℕ)
    (hcount : ν * (N₀ * (H₀ * H₀) * 2) < ζ * (Lc ^ 3 * J)) (hH : 1 ≤ H₀)
    (hϖ : ‖D.ϖ‖ ≤ 2 ^ γ) (he : ‖D.e‖ ≤ 2 ^ γ) :
    ∃ a : ℕ × ℕ × ℕ × ℕ → ℤ, (∃ x ∈ idx Lc J, a x ≠ 0) ∧ (∀ x, |(a x : ℝ)| ≤ 2 ^ ζ) ∧
      ∀ n < N₀, ∀ m < H₀, ∀ n' < H₀,
        ‖aeval (D.ptH (m : ℤ) (n' : ℤ)) ((dD D.c)^[n] (polyQ Lc J a))‖ * 2 ^ ν
          ≤ 4 * (Lc ^ 3 * J * 2 ^ ζ * ((8 * (3 * Lc + J + N₀ : ℕ)) ^ N₀
            * (7 * H₀ * 2 ^ γ) ^ (3 * Lc + J + N₀))) := by
  classical
  set d := 3 * Lc + J + N₀ with hd
  set Acoef : ℝ := (8 * (d : ℝ)) ^ N₀ * (7 * H₀ * 2 ^ γ) ^ d with hAcoef
  set F : Finset ((ℕ × ℕ × ℕ) × Bool) :=
    (Finset.range N₀ ×ˢ Finset.range H₀ ×ˢ Finset.range H₀) ×ˢ Finset.univ with hF
  set val : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → ℂ := fun i x =>
    aeval (D.ptH (i.2.1 : ℤ) (i.2.2 : ℤ)) ((dD D.c)^[i.1] (monoQ x)) with hval
  set am : (ℕ × ℕ × ℕ) × Bool → (ℕ × ℕ × ℕ × ℕ) → ℝ := fun i x =>
    if i.2 then (val i.1 x).re else (val i.1 x).im with ham
  have hH' : (1 : ℝ) ≤ H₀ := by exact_mod_cast hH
  have h2γ : (1 : ℝ) ≤ 2 ^ γ := one_le_pow₀ one_le_two
  have hXb : (1 : ℝ) ≤ 7 * H₀ * 2 ^ γ := by nlinarith
  
  have hvalb : ∀ i ∈ Finset.range N₀ ×ˢ Finset.range H₀ ×ˢ Finset.range H₀, ∀ x ∈ idx Lc J,
      ‖val i x‖ ≤ Acoef := by
    intro i hi x hx
    simp only [Finset.mem_product, Finset.mem_range] at hi
    have hx' := mem_idx.mp hx
    have hdegm := totalDegree_monoQ_le x
    have hdeg : ((dD D.c)^[i.1] (monoQ x)).totalDegree ≤ d :=
      (totalDegree_dD_iterate_le D.c (monoQ x) i.1).trans (by omega)
    have hd1 : (1 : ℝ) ≤ 8 * (d : ℝ) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    have hpt : ∀ j, ‖D.ptH (i.2.1 : ℤ) (i.2.2 : ℤ) j‖ ≤ 7 * H₀ * 2 ^ γ := fun j =>
      D.norm_ptH_le hH' h2γ
        (by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast hi.2.1.le)
        (by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast hi.2.2.le) hϖ he j
    refine (norm_aeval_le_ml1 hXb hpt _ hdeg).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (ml1_dD_iterate_le D.hc (monoQ x) i.1).trans ?_
    have hb : (8 * (((monoQ x).totalDegree + i.1 : ℕ) : ℝ)) ^ i.1 ≤ (8 * (d : ℝ)) ^ N₀ :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (by omega)) (by norm_num)) i.1).trans (pow_le_pow_right₀ hd1 hi.1.le)
    calc (8 * (((monoQ x).totalDegree + i.1 : ℕ) : ℝ)) ^ i.1 * ml1 (monoQ x)
        ≤ (8 * (d : ℝ)) ^ N₀ * 1 :=
          mul_le_mul hb (ml1_monoQ_le x) (ml1_nonneg _) (by positivity)
      _ = (8 * (d : ℝ)) ^ N₀ := mul_one _
  have hamb : ∀ i ∈ F, ∀ x ∈ idx Lc J, |am i x| ≤ Acoef := by
    intro i hi x hx
    have hi' := (Finset.mem_product.mp hi).1
    have := hvalb i.1 hi' x hx
    simp only [ham]
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans this
    · exact (Complex.abs_im_le_norm _).trans this
  have hAc0 : 0 ≤ Acoef := by positivity
  have hz1 : 2 ^ ζ - 1 + 1 = 2 ^ ζ := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨x, hx0, hxz, hx⟩ :=
    Azurite.Feldman.dirichlet_box_finset F (idx Lc J) am (2 ^ ζ - 1) (2 ^ ν)
    (Lc ^ 3 * J * 2 ^ ζ * Acoef) (by positivity)
    (by
      rw [hz1, ← pow_mul, ← pow_mul]
      refine Nat.pow_lt_pow_right (by norm_num) ?_
      have hcF : F.card = N₀ * (H₀ * H₀) * 2 := by
        simp [hF, Finset.card_product]
      rw [hcF, card_idx]
      exact hcount)
    (by
      intro y hy i hi
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ idx Lc J, |am i j * (y j : ℝ)| ≤ ∑ _j ∈ idx Lc J, Acoef * 2 ^ ζ :=
            Finset.sum_le_sum fun j hj => by
              rw [abs_mul, Nat.abs_cast]
              refine mul_le_mul (hamb i hi j hj) ?_ (by positivity) hAc0
              have := hy j
              exact_mod_cast (by omega : y j ≤ 2 ^ ζ)
        _ = Lc ^ 3 * J * 2 ^ ζ * Acoef := by
            rw [Finset.sum_const, card_idx, nsmul_eq_mul]
            push_cast
            ring)
  refine ⟨x, hx0, fun j => ?_, fun n hn m hm n' hn' => ?_⟩
  · have := hxz j
    have h2 : |x j| ≤ ((2 ^ ζ : ℕ) : ℤ) := this.trans (by exact_mod_cast Nat.sub_le _ _)
    have h3 : (|x j| : ℝ) ≤ ((2 ^ ζ : ℕ) : ℝ) := by exact_mod_cast h2
    simpa using h3
  · 
    have hV : aeval (D.ptH (m : ℤ) (n' : ℤ)) ((dD D.c)^[n] (polyQ Lc J x))
        = ∑ j ∈ idx Lc J, (x j : ℂ) * val (n, m, n') j := by
      rw [iterate_polyQ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, zsmul_eq_mul]
    have hmem : ∀ b : Bool, ((n, m, n'), b) ∈ F := fun b => by
      simp [hF, hn, hm, hn']
    have hre := hx _ (hmem true)
    have him := hx _ (hmem false)
    have ere : (∑ j ∈ idx Lc J, (x j : ℂ) * val (n, m, n') j).re
        = ∑ j ∈ idx Lc J, am ((n, m, n'), true) j * (x j : ℝ) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [ham, mul_comm]
    have eim : (∑ j ∈ idx Lc J, (x j : ℂ) * val (n, m, n') j).im
        = ∑ j ∈ idx Lc J, am ((n, m, n'), false) j * (x j : ℝ) := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [ham, mul_comm]
    rw [← ere] at hre
    rw [← eim] at him
    rw [hV]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (∑ j ∈ idx Lc J, (x j : ℂ) * val (n, m, n') j)
    have h2ν : (0 : ℝ) < ((2 ^ ν : ℕ) : ℝ) := by positivity
    have hsum : ‖∑ j ∈ idx Lc J, (x j : ℂ) * val (n, m, n') j‖
        ≤ 4 * (Lc ^ 3 * J * 2 ^ ζ * Acoef) / ((2 ^ ν : ℕ) : ℝ) := by
      have e4 : 4 * (Lc ^ 3 * J * 2 ^ ζ * Acoef) / ((2 ^ ν : ℕ) : ℝ)
          = 2 * (Lc ^ 3 * J * 2 ^ ζ * Acoef) / ((2 ^ ν : ℕ) : ℝ)
            + 2 * (Lc ^ 3 * J * 2 ^ ζ * Acoef) / ((2 ^ ν : ℕ) : ℝ) := by ring
      rw [e4]
      linarith
    rw [le_div_iff₀ h2ν] at hsum
    simpa using hsum

end CMData

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Independence
section

namespace Azurite.Chudnovsky

open Polynomial Filter Topology

theorem coeff_eq_zero_of_forall_eval {a : ℕ → ℂ} {n : ℕ}
    (h : ∀ U : ℂ, ∑ i ∈ Finset.range n, a i * U ^ i = 0) : ∀ i < n, a i = 0 := by
  set P : ℂ[X] := ∑ i ∈ Finset.range n, C (a i) * X ^ i with hP
  have hev : ∀ U : ℂ, P.eval U = 0 := fun U => by
    rw [hP, eval_finsetSum]
    simpa using h U
  have hP0 : P = 0 := eq_zero_of_infinite_isRoot P
    (Set.infinite_univ.mono fun x _ => hev x)
  intro i hi
  have hc : P.coeff i = a i := by
    rw [hP, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range n) i]
    simp [hi]
  rw [← hc, hP0, coeff_zero]

theorem affine_vanish (b : ℕ → ℕ → ℂ) (n : ℕ) (p₀ p₁ q₀ q₁ : ℂ)
    (h : ∀ m : ℤ, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
      b i k * (p₀ + p₁ * m) ^ i * (q₀ + q₁ * m) ^ k = 0) (t : ℂ) :
    ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
      b i k * (p₀ + p₁ * t) ^ i * (q₀ + q₁ * t) ^ k = 0 := by
  set P : ℂ[X] := ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
    C (b i k) * (C p₀ + C p₁ * X) ^ i * (C q₀ + C q₁ * X) ^ k with hP
  have hev : ∀ s : ℂ, P.eval s = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
      b i k * (p₀ + p₁ * s) ^ i * (q₀ + q₁ * s) ^ k := fun s => by
    rw [hP, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hP0 : P = 0 := eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective (f := fun m : ℤ => (m : ℂ)) Int.cast_injective).mono
      (by
        rintro _ ⟨m, rfl⟩
        show P.eval (m : ℂ) = 0
        rw [hev]
        exact h m))
  rw [← hev, hP0, eval_zero]

variable (L : PeriodPair)

theorem infinite_image_weierstrassP :
    (L.weierstrassP '' (L.lattice : Set ℂ)ᶜ).Infinite := by
  have hU : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  rcases L.analyticOnNhd_weierstrassP.is_constant_or_isOpen (isPreconnected_compl_lattice L)
    with ⟨w, hw⟩ | hopen
  · exfalso
    refine derivWeierstrassP_not_eqOn_zero L fun z hz => ?_
    have hev : L.weierstrassP =ᶠ[𝓝 z] fun _ => w := by
      filter_upwards [hU.mem_nhds hz] with x hx
      exact hw x hx
    have := hev.deriv_eq
    rw [L.deriv_weierstrassP, deriv_const] at this
    exact this
  · have ho := hopen _ subset_rfl hU
    have hne : (L.weierstrassP '' (L.lattice : Set ℂ)ᶜ).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ L.ω₁_div_two_notMem_lattice⟩
    intro hfin
    have hclopen : IsClopen (L.weierstrassP '' (L.lattice : Set ℂ)ᶜ) := ⟨hfin.isClosed, ho⟩
    have huniv := hclopen.eq_univ hne
    rw [huniv] at hfin
    exact Set.infinite_univ hfin

theorem weierstrassP_poly_eq_zero {a : ℕ → ℂ} {n : ℕ}
    (h : ∀ z, z ∉ L.lattice → ∑ j ∈ Finset.range n, a j * L.weierstrassP z ^ j = 0) :
    ∀ j < n, a j = 0 := by
  set P : ℂ[X] := ∑ i ∈ Finset.range n, C (a i) * X ^ i with hP
  have hev : ∀ U : ℂ, P.eval U = ∑ i ∈ Finset.range n, a i * U ^ i := fun U => by
    rw [hP, eval_finsetSum]
    simp
  have hP0 : P = 0 := eq_zero_of_infinite_isRoot P
    ((infinite_image_weierstrassP L).mono (by
      rintro _ ⟨z, hz, rfl⟩
      show P.eval _ = 0
      rw [hev]
      exact h z hz))
  exact coeff_eq_zero_of_forall_eval fun U => by rw [← hev, hP0, eval_zero]

namespace CMData

variable (D : CMData)

theorem quasiPeriod_lat (m n : ℤ) :
    quasiPeriod D.L ((m : ℂ) + n * D.τ) = m * D.ϖ + n * ((D.u + D.v * D.τ) * D.ϖ) := by
  have h := quasiPeriod_int_combo D.L m n
  simp only [L, pairOf_ω₁, pairOf_ω₂, mul_one] at h
  simp only [L]
  rw [h, D.hη]
  rfl

theorem coef_eq_zero (hϖ : D.ϖ ≠ 0) {Lc : ℕ} {c : ℕ → ℕ → ℕ → ℂ}
    (h : ∀ z, z ∉ D.L.lattice → PhiC D.L Lc c z = 0) :
    ∀ i < Lc, ∀ j < Lc, ∀ k < Lc, c i j k = 0 := by
  set α : ℂ := D.u + D.v * D.τ with hα
  have hατ : α - D.τ ≠ 0 := sub_ne_zero.mpr D.hα
  
  have key : ∀ z₀, z₀ ∉ D.L.lattice → ∀ U V : ℂ,
      ∑ i ∈ Finset.range Lc, ∑ k ∈ Finset.range Lc,
        (∑ j ∈ Finset.range Lc, c i j k * D.L.weierstrassP z₀ ^ j) * U ^ i * V ^ k = 0 := by
    intro z₀ hz₀ U V
    set b : ℕ → ℕ → ℂ := fun i k => ∑ j ∈ Finset.range Lc, c i j k * D.L.weierstrassP z₀ ^ j
      with hb
    set ζ₀ := weierstrassZeta D.L z₀ with hζ₀
    
    have hint : ∀ m n : ℤ, ∑ i ∈ Finset.range Lc, ∑ k ∈ Finset.range Lc,
        b i k * (2 * z₀ + 2 * m + 2 * D.τ * n) ^ i
          * (2 * ζ₀ + 2 * D.ϖ * m + 2 * D.ϖ * α * n) ^ k = 0 := by
      intro m n
      have hl := D.lat_mem m n
      have h1 := h _ (add_coe_notMem D.L hz₀ ⟨_, hl⟩)
      have hP := D.L.weierstrassP_add_coe z₀ ⟨_, hl⟩
      have hZ := weierstrassZeta_add_coe D.L ⟨_, hl⟩ hz₀
      simp only at h1 hP hZ
      rw [D.quasiPeriod_lat] at hZ
      unfold PhiC at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hb, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP, hZ]
      ring
    
    have h1 : ∀ (m : ℤ) (y : ℂ), ∑ i ∈ Finset.range Lc, ∑ k ∈ Finset.range Lc,
        b i k * (2 * z₀ + 2 * m + 2 * D.τ * y) ^ i
          * (2 * ζ₀ + 2 * D.ϖ * m + 2 * D.ϖ * α * y) ^ k = 0 := fun m y =>
      affine_vanish b Lc (2 * z₀ + 2 * m) (2 * D.τ) (2 * ζ₀ + 2 * D.ϖ * m) (2 * D.ϖ * α)
        (fun n => hint m n) y
    have h2 : ∀ x y : ℂ, ∑ i ∈ Finset.range Lc, ∑ k ∈ Finset.range Lc,
        b i k * (2 * z₀ + 2 * D.τ * y + 2 * x) ^ i
          * (2 * ζ₀ + 2 * D.ϖ * α * y + 2 * D.ϖ * x) ^ k = 0 := fun x y =>
      affine_vanish b Lc (2 * z₀ + 2 * D.τ * y) 2 (2 * ζ₀ + 2 * D.ϖ * α * y) (2 * D.ϖ)
        (fun m => by
          rw [← h1 m y]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          ring) x
    
    set y : ℂ := ((V - 2 * ζ₀) / (2 * D.ϖ) - (U - 2 * z₀) / 2) / (α - D.τ) with hy
    set x : ℂ := (U - 2 * z₀) / 2 - y * D.τ with hx
    have hU : 2 * z₀ + 2 * D.τ * y + 2 * x = U := by
      rw [hx]
      ring
    have hV : 2 * ζ₀ + 2 * D.ϖ * α * y + 2 * D.ϖ * x = V := by
      have hyα : y * (α - D.τ) = (V - 2 * ζ₀) / (2 * D.ϖ) - (U - 2 * z₀) / 2 := by
        rw [hy, div_mul_cancel₀ _ hατ]
      have e1 : 2 * ζ₀ + 2 * D.ϖ * α * y + 2 * D.ϖ * x
          = 2 * ζ₀ + 2 * D.ϖ * (y * (α - D.τ) + (U - 2 * z₀) / 2) := by
        rw [hx]
        ring
      rw [e1, hyα]
      field_simp
      ring
    have := h2 x y
    rw [hU, hV] at this
    exact this
  intro i hi j hj k hk
  
  have hb0 : ∀ z₀, z₀ ∉ D.L.lattice →
      ∑ j ∈ Finset.range Lc, c i j k * D.L.weierstrassP z₀ ^ j = 0 := by
    intro z₀ hz₀
    have hV : ∀ V : ℂ, ∑ k ∈ Finset.range Lc,
        (∑ j ∈ Finset.range Lc, c i j k * D.L.weierstrassP z₀ ^ j) * V ^ k = 0 := by
      intro V
      have hUall : ∀ U : ℂ, ∑ i ∈ Finset.range Lc, (∑ k ∈ Finset.range Lc,
          (∑ j ∈ Finset.range Lc, c i j k * D.L.weierstrassP z₀ ^ j) * V ^ k) * U ^ i = 0 := by
        intro U
        rw [← key z₀ hz₀ U V]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      exact coeff_eq_zero_of_forall_eval hUall i hi
    exact coeff_eq_zero_of_forall_eval hV k hk
  exact weierstrassP_poly_eq_zero D.L hb0 j hj

end CMData

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Core
section

namespace Azurite.Chudnovsky

open MvPolynomial UpperHalfPlane Filter Topology

def Nst (s : ℕ) : ℕ := 2 ^ (16 * s)

def Hst (s : ℕ) : ℕ := 2 ^ (10 * s)

def Kst (s : ℕ) : ℕ := 2 ^ s * (16 * Hst (s + 1))

def Ghat (γ Lc J ζ s : ℕ) : ℕ :=
  (16 * Kst s + 4) ^ ((2 * Kst s + 1) ^ 2 * (3 * Lc))
    * (Lc ^ 3 * (J * (2 ^ ζ * (2 ^ γ) ^ J)
      * ((4 * Kst s + 2) * 2 ^ γ * (2 ^ γ * (Kst s + 1))) ^ Lc))

structure Params (cst γ : ℕ) where
  
  s₀ : ℕ
  
  Lc : ℕ
  
  J : ℕ
  
  ζ : ℕ
  
  ν : ℕ
  
  T : ℕ → ℕ
  hcount : ν * (Nst s₀ * (Hst s₀ * Hst s₀) * 2) < ζ * (Lc ^ 3 * J)
  hstart : 4 * (Lc ^ 3 * J * 2 ^ ζ * ((8 * (3 * Lc + J + Nst s₀)) ^ Nst s₀
      * (7 * Hst s₀ * 2 ^ γ) ^ (3 * Lc + J + Nst s₀)))
        * 2 ^ (cst * T s₀ ^ 2 * Nat.size (T s₀) ^ 3) < 2 ^ ν
  hTd : ∀ s, s₀ ≤ s → 3 * Lc + J + Nst s ≤ T s
  hTB : ∀ s, s₀ ≤ s → (8 * (3 * Lc + J + Nst s)) ^ Nst s * (Lc ^ 3 * J * 2 ^ ζ)
      * (3 * (1 + 4 * Hst s)) ^ (3 * Lc + J + Nst s) ≤ 2 ^ T s
  hstep : ∀ s, s₀ ≤ s → Nst (s + 1) ^ Nst (s + 1) * 8 ^ Nst (s + 1) * Ghat γ Lc J ζ s
      * 2 ^ (cst * T (s + 1) ^ 2 * Nat.size (T (s + 1)) ^ 3) < 2 ^ (s * (Nst s * Hst s ^ 2))

theorem one_le_Nst (s : ℕ) : 1 ≤ Nst s := Nat.one_le_two_pow

theorem one_le_Hst (s : ℕ) : 1 ≤ Hst s := Nat.one_le_two_pow

theorem Hst_le_succ (s : ℕ) : Hst s ≤ Hst (s + 1) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

theorem lt_Nst (n : ℕ) : n < Nst n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem Nst_mono {s t : ℕ} (h : s ≤ t) : Nst s ≤ Nst t :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

theorem Nst_def (s : ℕ) : Nst s = 2 ^ (16 * s) := rfl

theorem Hst_def (s : ℕ) : Hst s = 2 ^ (10 * s) := rfl

theorem Kst_def (s : ℕ) : Kst s = 2 ^ s * (16 * Hst (s + 1)) := rfl

theorem Ghat_def (γ Lc J ζ s : ℕ) : Ghat γ Lc J ζ s
    = (16 * Kst s + 4) ^ ((2 * Kst s + 1) ^ 2 * (3 * Lc))
      * (Lc ^ 3 * (J * (2 ^ ζ * (2 ^ γ) ^ J)
        * ((4 * Kst s + 2) * 2 ^ γ * (2 ^ γ * (Kst s + 1))) ^ Lc)) := rfl

namespace CMData

variable (D : CMData)

theorem coB_wpt (m n : ℤ) : coB D.τ (D.wpt m n) = n := by
  have h := coB_add_mul D.τ (1 / 2 + m : ℝ) (n : ℝ)
  have e1 : D.wpt m n = ((1 / 2 + m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * D.τ := by
    rw [wpt]
    push_cast
    ring
  rw [e1, h]

theorem coA_wpt (m n : ℤ) : coA D.τ (D.wpt m n) = 1 / 2 + m := by
  have h := coA_add_mul D.τ (1 / 2 + m : ℝ) (n : ℝ)
  have e1 : D.wpt m n = ((1 / 2 + m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * D.τ := by
    rw [wpt]
    push_cast
    ring
  rw [e1, h]

theorem wpt_injective :
    Function.Injective fun x : ℕ × ℕ => D.wpt (x.1 : ℤ) (x.2 : ℤ) := by
  intro x y hxy
  simp only at hxy
  have hB := congrArg (coB D.τ) hxy
  have hA := congrArg (coA D.τ) hxy
  rw [coB_wpt, coB_wpt] at hB
  rw [coA_wpt, coA_wpt] at hA
  have h1 : (x.1 : ℝ) = y.1 := by
    push_cast at hA
    linarith
  have h2 : (x.2 : ℝ) = y.2 := by exact_mod_cast hB
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

noncomputable def Zst (s : ℕ) : Finset ℂ :=
  (Finset.range (Hst s) ×ˢ Finset.range (Hst s)).image fun x => D.wpt (x.1 : ℤ) (x.2 : ℤ)

theorem card_Zst (s : ℕ) : (D.Zst s).card = Hst s ^ 2 := by
  rw [Zst, Finset.card_image_of_injective _ D.wpt_injective, Finset.card_product,
    Finset.card_range]
  ring

theorem norm_wpt_nat_le {m n H : ℕ} (hm : m < H) (hn : n < H) :
    ‖D.wpt (m : ℤ) (n : ℤ)‖ ≤ 2 * H - 3 / 2 := by
  have h1 : |(((m : ℤ) : ℝ))| ≤ (H : ℝ) - 1 := by
    rw [Int.cast_natCast, Nat.abs_cast]
    have : (m : ℝ) + 1 ≤ H := by exact_mod_cast hm
    linarith
  have h2 : |(((n : ℤ) : ℝ))| ≤ (H : ℝ) - 1 := by
    rw [Int.cast_natCast, Nat.abs_cast]
    have : (n : ℝ) + 1 ≤ H := by exact_mod_cast hn
    linarith
  have := D.norm_wpt_le h1 h2
  linarith

noncomputable def PhiA {cst γ : ℕ} (P : Params cst γ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) : ℂ → ℂ :=
  PhiC (pairOf D.τ) P.Lc (coefC D.ϖ P.J a)

theorem PhiA_deriv {cst γ : ℕ} (P : Params cst γ) (a : ℕ × ℕ × ℕ × ℕ → ℤ) (n m n' : ℕ) :
    iteratedDeriv n (D.PhiA P a) (D.wpt (m : ℤ) (n' : ℤ))
      = aeval (D.ptH (m : ℤ) (n' : ℤ)) ((dD D.c)^[n] (polyQ P.Lc P.J a)) :=
  D.iteratedDeriv_PhiC_wpt P.Lc P.J a n m n'

theorem dich {cst γ : ℕ} (hmeas : PairMeasure D.ϖ D.e D.τ cst) (P : Params cst γ)
    {a : ℕ × ℕ × ℕ × ℕ → ℤ} (habs : ∀ x, |(a x : ℝ)| ≤ 2 ^ P.ζ) (s : ℕ) (hs : P.s₀ ≤ s)
    (n : ℕ) (hn : n < Nst s) (m : ℕ) (hm : m < Hst s) (n' : ℕ) (hn' : n' < Hst s) :
    iteratedDeriv n (D.PhiA P a) (D.wpt (m : ℤ) (n' : ℤ)) = 0 ∨
      1 ≤ ‖iteratedDeriv n (D.PhiA P a) (D.wpt (m : ℤ) (n' : ℤ))‖
        * (2 : ℝ) ^ (cst * P.T s ^ 2 * Nat.size (P.T s) ^ 3) := by
  rw [PhiA_deriv]
  have hrep := D.rep_value P.Lc P.J habs n (m : ℤ) (n' : ℤ)
  have hTd := P.hTd s hs
  have hN1 := one_le_Nst s
  refine hrep.dichotomy hmeas (by omega) (by omega) ?_
  rw [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have hTB : ((8 * (3 * P.Lc + P.J + Nst s : ℕ) : ℝ)) ^ Nst s * (P.Lc ^ 3 * P.J * 2 ^ P.ζ)
      * (3 * (1 + 4 * (Hst s : ℝ))) ^ (3 * P.Lc + P.J + Nst s) ≤ 2 ^ P.T s := by
    exact_mod_cast P.hTB s hs
  refine le_trans ?_ hTB
  have hd1 : (1 : ℝ) ≤ 8 * ((3 * P.Lc + P.J + Nst s : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((3 * P.Lc + P.J + Nst s : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have f1 : (8 * ((3 * P.Lc + P.J + n : ℕ) : ℝ)) ^ n
      ≤ (8 * ((3 * P.Lc + P.J + Nst s : ℕ) : ℝ)) ^ Nst s :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) (by norm_num)) n).trans (pow_le_pow_right₀ hd1 hn.le)
  have hm' : |(((m : ℤ) : ℝ))| ≤ Hst s := by
    rw [Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast hm.le
  have hn'' : |(((n' : ℤ) : ℝ))| ≤ Hst s := by
    rw [Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast hn'.le
  have hb1 : (1 : ℝ) ≤ 3 * (1 + 4 * (Hst s : ℝ)) := by
    have : (0 : ℝ) ≤ Hst s := by positivity
    linarith
  have f3 : (3 * (1 + 2 * |(((m : ℤ) : ℝ))| + 2 * |(((n' : ℤ) : ℝ))|)) ^ (3 * P.Lc + P.J + n)
      ≤ (3 * (1 + 4 * (Hst s : ℝ))) ^ (3 * P.Lc + P.J + Nst s) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ hb1 (by omega))
  exact mul_le_mul (mul_le_mul_of_nonneg_right f1 (by positivity)) f3 (by positivity)
    (by positivity)

set_option maxHeartbeats 800000 in
theorem step_false {cst γ : ℕ} {C₁ C₂ : ℝ}
    (hC₁ : ∀ z, Far D.τ z → ‖(pairOf D.τ).weierstrassP z‖ ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ z, Far D.τ z → ‖weierstrassZeta (pairOf D.τ) z‖ ≤ C₂ * (1 + ‖z‖))
    (hγϖ : ‖D.ϖ‖ ≤ 2 ^ γ) (hγ1 : max 1 C₁ ≤ 2 ^ γ) (hγ2 : max 1 (4 * C₂) ≤ 2 ^ γ)
    (P : Params cst γ) {a : ℕ × ℕ × ℕ × ℕ → ℤ} (habs : ∀ x, |(a x : ℝ)| ≤ 2 ^ P.ζ) (s : ℕ)
    (hs : P.s₀ ≤ s)
    (ih : ∀ n < Nst s, ∀ m < Hst s, ∀ n' < Hst s,
      iteratedDeriv n (D.PhiA P a) (D.wpt (m : ℤ) (n' : ℤ)) = 0)
    (n : ℕ) (hn : n < Nst (s + 1)) (m : ℕ) (hm : m < Hst (s + 1)) (n' : ℕ)
    (hn' : n' < Hst (s + 1))
    (h1 : 1 ≤ ‖iteratedDeriv n (D.PhiA P a) (D.wpt (m : ℤ) (n' : ℤ))‖
      * (2 : ℝ) ^ (cst * P.T (s + 1) ^ 2 * Nat.size (P.T (s + 1)) ^ 3)) : False := by
  have h2γ : (1 : ℝ) ≤ 2 ^ γ := one_le_pow₀ one_le_two
  set V := iteratedDeriv n (D.PhiA P a) (D.wpt (m : ℤ) (n' : ℤ)) with hVdef
  have hH1 : (1 : ℝ) ≤ Hst s := by exact_mod_cast one_le_Hst s
  have hH1' : (1 : ℝ) ≤ Hst (s + 1) := by exact_mod_cast one_le_Hst (s + 1)
  have hHH : (Hst s : ℝ) ≤ Hst (s + 1) := by exact_mod_cast Hst_le_succ s
  have h2s : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ one_le_two
  have hK : (Kst s : ℝ) = 2 ^ s * (16 * (Hst (s + 1) : ℝ)) := by
    rw [Kst_def]
    push_cast
    ring
  have hK16 : 16 * (Hst (s + 1) : ℝ) ≤ Kst s := by
    rw [hK]
    exact le_mul_of_one_le_left (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h2s
  have hA : ∀ i j k, ‖coefC D.ϖ P.J a i j k‖ ≤ P.J * (2 ^ P.ζ * (2 ^ γ) ^ P.J) :=
    fun i j k => norm_coefC_le h2γ hγϖ P.J habs i j k
  have hZ : ∀ b ∈ D.Zst s, b ∉ (pairOf D.τ).lattice ∧ ‖b‖ ≤ 2 * (Hst s : ℝ) ∧
      ∀ ν < Nst s, iteratedDeriv ν (PhiC (pairOf D.τ) P.Lc (coefC D.ϖ P.J a)) b = 0 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_product, Finset.mem_range] at hx
    refine ⟨D.wpt_notMem _ _, ?_, fun ν hν => ih ν hν x.1 hx.1 x.2 hx.2⟩
    have := D.norm_wpt_nat_le hx.1 hx.2
    linarith
  have hc := cauchy_PhiC D.hn D.hr hC₁ hC₂0 hC₂ P.Lc (coefC D.ϖ P.J a) hA (D.Zst s)
    (Nst s) (r₀ := 2 * (Hst s : ℝ)) (r₁ := 2 * (Hst (s + 1) : ℝ)) (by positivity) hZ
    (Kst s) (by linarith) (by linarith) (D.wpt_far (m : ℤ) (n' : ℤ))
    (by
      have := D.norm_wpt_nat_le hm hn'
      linarith) n
  rw [card_Zst] at hc
  change ‖V‖ * _ ≤ _ at hc
  set M := Nst s * Hst s ^ 2 with hM
  set r : ℝ := 2 * (Hst s : ℝ) + 2 * (Hst (s + 1) : ℝ) with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  
  have hgain : (2 : ℝ) ^ s * r ≤ (Kst s : ℝ) / 4 := by
    rw [hK, hr]
    have h4 : 2 * (Hst s : ℝ) + 2 * (Hst (s + 1) : ℝ) ≤ 4 * (Hst (s + 1) : ℝ) := by linarith
    calc (2 : ℝ) ^ s * (2 * (Hst s : ℝ) + 2 * (Hst (s + 1) : ℝ))
        ≤ 2 ^ s * (4 * (Hst (s + 1) : ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ s * (16 * (Hst (s + 1) : ℝ)) / 4 := by ring
  have hgainM : ((2 : ℝ) ^ s) ^ M * r ^ M ≤ ((Kst s : ℝ) / 4) ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_pos (pow_pos two_pos _) hr0).le hgain M
  
  set e := (2 * Kst s + 1) ^ 2 * (3 * P.Lc) with he
  have hK0 : (0 : ℝ) ≤ Kst s := Nat.cast_nonneg _
  have hK4 : (0 : ℝ) ≤ 4 * (Kst s : ℝ) + 2 := by linarith
  have hC1' : (0 : ℝ) ≤ max 1 C₁ := zero_le_one.trans (le_max_left _ _)
  have hC2' : (0 : ℝ) ≤ max 1 (4 * C₂ * ((Kst s : ℝ) + 1)) :=
    zero_le_one.trans (le_max_left _ _)
  have hb0 := mul_nonneg (mul_nonneg hK4 hC1') hC2'
  have hB : (4 * (Kst s : ℝ) + 2) * max 1 C₁ * max 1 (4 * C₂ * ((Kst s : ℝ) + 1))
      ≤ (4 * (Kst s : ℝ) + 2) * 2 ^ γ * (2 ^ γ * ((Kst s : ℝ) + 1)) := by
    have h2 : max 1 (4 * C₂ * ((Kst s : ℝ) + 1)) ≤ 2 ^ γ * ((Kst s : ℝ) + 1) := by
      refine max_le (one_le_mul_of_one_le_of_one_le h2γ (by linarith)) ?_
      have := (le_max_right 1 (4 * C₂)).trans hγ2
      exact mul_le_mul_of_nonneg_right this (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hγ1 hK4) h2 hC2'
      (mul_nonneg hK4 (zero_le_one.trans h2γ))
  have hp2 (k : ℕ) : 0 ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) _
  have hJK : (0 : ℝ) ≤ P.J * (2 ^ P.ζ * (2 ^ γ) ^ P.J) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp2 _) (pow_nonneg (hp2 _) _))
  have hLc : (0 : ℝ) ≤ (P.Lc : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) _
  have hKe : (0 : ℝ) ≤ (16 * (Kst s : ℝ) + 4) ^ e := pow_nonneg (by linarith) _
  have hbG := mul_nonneg hKe (mul_nonneg hLc (mul_nonneg hJK (pow_nonneg hb0 P.Lc)))
  have hG : (16 * (Kst s : ℝ) + 4) ^ e * (P.Lc ^ 3 * (P.J * (2 ^ P.ζ * (2 ^ γ) ^ P.J)
      * ((4 * (Kst s : ℝ) + 2) * max 1 C₁ * max 1 (4 * C₂ * ((Kst s : ℝ) + 1))) ^ P.Lc))
      ≤ (Ghat γ P.Lc P.J P.ζ s : ℝ) := by
    rw [Ghat_def]
    push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hB _) hJK) hLc) hKe
  have hfac : (n.factorial : ℝ) * 8 ^ n
      ≤ ((Nst (s + 1) : ℕ) : ℝ) ^ Nst (s + 1) * 8 ^ Nst (s + 1) := by
    have h1 : (n.factorial : ℝ) ≤ ((Nst (s + 1) : ℕ) : ℝ) ^ Nst (s + 1) := by
      have hN1 : 1 ≤ Nst (s + 1) := one_le_Nst _
      have : n.factorial ≤ Nst (s + 1) ^ Nst (s + 1) :=
        (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left hn.le n).trans
          (Nat.pow_le_pow_right hN1 hn.le))
      exact_mod_cast this
    have h2 : (8 : ℝ) ^ n ≤ 8 ^ Nst (s + 1) := pow_le_pow_right₀ (by norm_num) hn.le
    exact mul_le_mul h1 h2 (pow_nonneg (by norm_num) _)
      (pow_nonneg (Nat.cast_nonneg _) _)
  
  have hV1 : ‖V‖ * ((2 : ℝ) ^ s) ^ M
      ≤ ((Nst (s + 1) : ℕ) : ℝ) ^ Nst (s + 1) * 8 ^ Nst (s + 1)
        * (Ghat γ P.Lc P.J P.ζ s : ℝ) := by
    have hrM : (0 : ℝ) < r ^ M := pow_pos hr0 _
    have h1 : ‖V‖ * ((2 : ℝ) ^ s) ^ M * r ^ M
        ≤ ((Nst (s + 1) : ℕ) : ℝ) ^ Nst (s + 1) * 8 ^ Nst (s + 1)
          * (Ghat γ P.Lc P.J P.ζ s : ℝ) * r ^ M := by
      calc ‖V‖ * ((2 : ℝ) ^ s) ^ M * r ^ M = ‖V‖ * (((2 : ℝ) ^ s) ^ M * r ^ M) := by ring
        _ ≤ ‖V‖ * ((Kst s : ℝ) / 4) ^ M :=
            mul_le_mul_of_nonneg_left hgainM (norm_nonneg _)
        _ ≤ _ := hc
        _ ≤ ((Nst (s + 1) : ℕ) : ℝ) ^ Nst (s + 1) * 8 ^ Nst (s + 1)
              * (r ^ M * (Ghat γ P.Lc P.J P.ζ s : ℝ)) := by
            exact mul_le_mul hfac (mul_le_mul_of_nonneg_left hG hrM.le)
              (mul_nonneg hrM.le hbG)
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by norm_num) _))
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 hrM
  have hstep : (((Nst (s + 1) : ℕ) : ℝ) ^ Nst (s + 1) * 8 ^ Nst (s + 1)
      * (Ghat γ P.Lc P.J P.ζ s : ℝ)
      * 2 ^ (cst * P.T (s + 1) ^ 2 * Nat.size (P.T (s + 1)) ^ 3) : ℝ)
      < 2 ^ (s * M) := by
    exact_mod_cast P.hstep s hs
  rw [← pow_mul] at hV1
  have hpos : (0 : ℝ) < 2 ^ (cst * P.T (s + 1) ^ 2 * Nat.size (P.T (s + 1)) ^ 3) :=
    pow_pos two_pos _
  have h2M : (0 : ℝ) < 2 ^ (s * M) := pow_pos two_pos _
  apply (not_lt_of_ge ?_) hstep
  exact (by
    have hh := mul_le_mul_of_nonneg_right h1 h2M.le
    rw [one_mul, mul_right_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hV1 hpos.le))

theorem core_false {cst γ : ℕ} (hmeas : PairMeasure D.ϖ D.e D.τ cst) {C₁ C₂ : ℝ}
    (hC₁ : ∀ z, Far D.τ z → ‖(pairOf D.τ).weierstrassP z‖ ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ z, Far D.τ z → ‖weierstrassZeta (pairOf D.τ) z‖ ≤ C₂ * (1 + ‖z‖))
    (hγϖ : ‖D.ϖ‖ ≤ 2 ^ γ) (hγe : ‖D.e‖ ≤ 2 ^ γ) (hγ1 : max 1 C₁ ≤ 2 ^ γ)
    (hγ2 : max 1 (4 * C₂) ≤ 2 ^ γ)
    (htr : ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval D.ϖ P ≠ 0) (P : Params cst γ) :
    False := by
  obtain ⟨a, ⟨x₀, hx₀, hax₀⟩, habs, hsmall⟩ := D.exists_start P.Lc P.J (Nst P.s₀) (Hst P.s₀)
    P.ζ P.ν γ P.hcount (one_le_Hst _) hγϖ hγe
  set Φ := D.PhiA P a with hΦ
  
  have hstage : ∀ s, P.s₀ ≤ s → ∀ n < Nst s, ∀ m < Hst s, ∀ n' < Hst s,
      iteratedDeriv n Φ (D.wpt (m : ℤ) (n' : ℤ)) = 0 := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro n hn m hm n' hn'
      rcases D.dich hmeas P habs P.s₀ le_rfl n hn m hm n' hn' with h0 | h1
      · exact h0
      · exfalso
        have hsm := hsmall n hn m hm n' hn'
        rw [← D.PhiA_deriv P a] at hsm
        have hst : (4 * (P.Lc ^ 3 * P.J * 2 ^ P.ζ * ((8 * ((3 * P.Lc + P.J + Nst P.s₀ : ℕ) : ℝ))
            ^ Nst P.s₀ * (7 * (Hst P.s₀ : ℝ) * 2 ^ γ) ^ (3 * P.Lc + P.J + Nst P.s₀)))
              * 2 ^ (cst * P.T P.s₀ ^ 2 * Nat.size (P.T P.s₀) ^ 3) : ℝ) < 2 ^ P.ν := by
          exact_mod_cast P.hstart
        have hpos : (0 : ℝ) < 2 ^ (cst * P.T P.s₀ ^ 2 * Nat.size (P.T P.s₀) ^ 3) := by positivity
        have hν : (0 : ℝ) < 2 ^ P.ν := by positivity
        have := mul_le_mul_of_nonneg_right hsm hpos.le
        nlinarith [mul_le_mul_of_nonneg_right h1 hν.le]
    | succ s hs ih =>
      intro n hn m hm n' hn'
      rcases D.dich hmeas P habs (s + 1) (by omega) n hn m hm n' hn' with h0 | h1
      · exact h0
      · exact (D.step_false hC₁ hC₂0 hC₂ hγϖ hγ1 hγ2 P habs s hs ih n hn m hm n' hn' h1).elim
  
  have hall : ∀ n, iteratedDeriv n Φ (D.wpt 0 0) = 0 := by
    intro n
    have hn : n < Nst (max P.s₀ n) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_Nst _)
    have := hstage (max P.s₀ n) (le_max_left _ _) n hn 0 (one_le_Hst _) 0 (one_le_Hst _)
    simpa using this
  have hw : D.wpt 0 0 ∈ ((pairOf D.τ).lattice : Set ℂ)ᶜ := D.wpt_notMem 0 0
  have hU : IsOpen ((pairOf D.τ).lattice : Set ℂ)ᶜ := (pairOf D.τ).isClosed_lattice.isOpen_compl
  have hΦa : AnalyticOnNhd ℂ Φ ((pairOf D.τ).lattice : Set ℂ)ᶜ :=
    (differentiableOn_PhiC (pairOf D.τ) P.Lc (coefC D.ϖ P.J a)).analyticOnNhd hU
  have htop : analyticOrderAt Φ (D.wpt 0 0) = ⊤ := by
    by_contra hne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt Φ (D.wpt 0 0) :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hΦa _ hw)).mpr fun i _ => hall i
    rw [← hk] at h1
    exact absurd (Nat.cast_le.mp h1) (by omega)
  have hzero : ∀ z, z ∉ D.L.lattice → Φ z = 0 := fun z hz =>
    hΦa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_compl_lattice _) hw
      (analyticOrderAt_eq_top.mp htop) hz
  
  have hx₀' := mem_idx.mp hx₀
  have hc0 := D.coef_eq_zero (fun h0 => htr 1 one_ne_zero (by
    have : D.ϖ ≠ 0 := fun h => htr Polynomial.X Polynomial.X_ne_zero (by simpa using h)
    exact absurd h0 this)) hzero x₀.1 hx₀'.1 x₀.2.1 hx₀'.2.1 x₀.2.2.1 hx₀'.2.2.1
  set Pz : Polynomial ℤ := ∑ l ∈ Finset.range P.J,
    Polynomial.C (a (x₀.1, x₀.2.1, x₀.2.2.1, l)) * Polynomial.X ^ l with hPz
  have hPz0 : Pz ≠ 0 := by
    intro h0
    have hcf : Pz.coeff x₀.2.2.2 = a x₀ := by
      rw [hPz, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range P.J) x₀.2.2.2]
      simp [hx₀'.2.2.2]
    rw [h0, Polynomial.coeff_zero] at hcf
    exact hax₀ hcf.symm
  refine htr Pz hPz0 ?_
  rw [hPz, map_sum, ← hc0]
  unfold coefC
  refine Finset.sum_congr rfl fun l _ => ?_
  simp

end CMData

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Parameters
section

namespace Azurite.Chudnovsky

def pT (s : ℕ) : ℕ := 2 ^ (16 * s + 9) * s

def pMu (cst s : ℕ) : ℕ := cst * pT s ^ 2 * Nat.size (pT s) ^ 3

theorem pow_four_le_two_pow {s : ℕ} (hs : 16 ≤ s) : s ^ 4 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h1 : 16 * s ^ 3 ≤ s ^ 4 := by
      have := Nat.mul_le_mul_right (s ^ 3) hs
      calc 16 * s ^ 3 ≤ s * s ^ 3 := this
        _ = s ^ 4 := by ring
    have hs1 : 1 ≤ s := by omega
    have h2 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by norm_num)
    have h3 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    have h4 : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ hs1
    calc (s + 1) ^ 4 = s ^ 4 + 4 * s ^ 3 + 6 * s ^ 2 + 4 * s + 1 := by ring
      _ ≤ 2 * s ^ 4 := by linarith
      _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (s + 1) := by ring

theorem mul_two_pow_hundred_le {c s : ℕ} (h : 100 + c ≤ s) : c * 2 ^ 100 ≤ 2 ^ s := by
  calc c * 2 ^ 100 ≤ 2 ^ c * 2 ^ 100 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (c + 100) := by rw [pow_add]
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem size_pT_le {s : ℕ} (hs : 1 ≤ s) : Nat.size (pT s) ≤ 27 * s := by
  have h1 := size_mul_le (2 ^ (16 * s + 9)) s
  have h2 : Nat.size (2 ^ (16 * s + 9)) = 16 * s + 9 + 1 := Nat.size_pow
  have h3 : Nat.size s ≤ s := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold pT
  omega

theorem pMu_le {cst s : ℕ} (hs : 100 + cst ≤ s) : pMu cst s ≤ s * 2 ^ (35 * s) := by
  have hs1 : 1 ≤ s := by omega
  have h1 := mul_two_pow_hundred_le hs
  have h2 : s ^ 4 ≤ 2 ^ s := pow_four_le_two_pow (by omega)
  have hcoef : cst * 19683 * 2 ^ 18 * s ^ 4 ≤ 2 ^ (3 * s) := by
    calc cst * 19683 * 2 ^ 18 * s ^ 4 = cst * (19683 * 2 ^ 18) * s ^ 4 := by ring
      _ ≤ cst * 2 ^ 100 * s ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num))
      _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * s) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold pMu
  calc cst * pT s ^ 2 * Nat.size (pT s) ^ 3 ≤ cst * pT s ^ 2 * (27 * s) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size_pT_le hs1) 3)
    _ = cst * 19683 * 2 ^ 18 * s ^ 4 * (s * 2 ^ (32 * s)) := by
        unfold pT
        ring
    _ ≤ 2 ^ (3 * s) * (s * 2 ^ (32 * s)) := Nat.mul_le_mul_right _ hcoef
    _ = s * 2 ^ (35 * s) := by ring

def pZeta (s₀ : ℕ) : ℕ := 2 ^ (16 * s₀ + 8) * s₀

def pNu (cst γ s₀ : ℕ) : ℕ :=
  3 + 55 * s₀ + pZeta s₀ + (16 * s₀ + 5) * 2 ^ (16 * s₀) + (10 * s₀ + 3 + γ) * 2 ^ (16 * s₀ + 2)
    + pMu cst s₀

theorem deg_le {s₀ s : ℕ} (h1 : 1 ≤ s₀) (hs : s₀ ≤ s) :
    3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s ≤ 2 ^ (16 * s + 2) := by
  rw [Nst_def]
  have a1 : 2 ^ (13 * s₀ + 2) ≤ 2 ^ (16 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 2 ^ (16 * s₀) ≤ 2 ^ (16 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : 2 ^ (13 * s₀ + 2) = 4 * 2 ^ (13 * s₀) := by ring
  have e2 : 2 ^ (16 * s + 2) = 4 * 2 ^ (16 * s) := by ring
  rw [e1] at a1
  rw [e2]
  generalize 2 ^ (13 * s₀) = a at *
  generalize 2 ^ (16 * s₀) = b at *
  generalize 2 ^ (16 * s) = c at *
  omega

theorem hTd_ok {s₀ s : ℕ} (h1 : 1 ≤ s₀) (hs : s₀ ≤ s) :
    3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s ≤ pT s := by
  refine (deg_le h1 hs).trans ?_
  unfold pT
  have e : 2 ^ (16 * s + 9) = 128 * 2 ^ (16 * s + 2) := by ring
  have hs1 : 1 ≤ s := by omega
  calc 2 ^ (16 * s + 2) ≤ 2 ^ (16 * s + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 2 ^ (16 * s + 9) * s := Nat.le_mul_of_pos_right _ hs1

theorem lc_pow_eq (s₀ ζ : ℕ) :
    (2 ^ (13 * s₀)) ^ 3 * 2 ^ (16 * s₀) * 2 ^ ζ = 2 ^ (55 * s₀ + ζ) := by
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

theorem eight_deg_pow_le {s₀ s : ℕ} (h1 : 1 ≤ s₀) (hs : s₀ ≤ s) :
    (8 * (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s)) ^ Nst s
      ≤ 2 ^ ((16 * s + 5) * 2 ^ (16 * s)) := by
  have hd := deg_le h1 hs
  have hb : 8 * (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s) ≤ 2 ^ (16 * s + 5) := by
    have e : 2 ^ (16 * s + 5) = 8 * 2 ^ (16 * s + 2) := by ring
    rw [e]
    exact Nat.mul_le_mul_left 8 hd
  calc _ ≤ (2 ^ (16 * s + 5)) ^ Nst s := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((16 * s + 5) * 2 ^ (16 * s)) := by rw [Nst_def, ← pow_mul]

theorem hTB_ok {s₀ s : ℕ} (h1 : 1 ≤ s₀) (hs : s₀ ≤ s) :
    (8 * (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s)) ^ Nst s
      * ((2 ^ (13 * s₀)) ^ 3 * 2 ^ (16 * s₀) * 2 ^ pZeta s₀)
      * (3 * (1 + 4 * Hst s)) ^ (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s) ≤ 2 ^ pT s := by
  have hd := deg_le h1 hs
  have hA := eight_deg_pow_le h1 hs
  have hC : (3 * (1 + 4 * Hst s)) ^ (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s)
      ≤ 2 ^ ((10 * s + 4) * 2 ^ (16 * s + 2)) := by
    have hb : 3 * (1 + 4 * Hst s) ≤ 2 ^ (10 * s + 4) := by
      rw [Hst_def]
      have : 1 ≤ 2 ^ (10 * s) := Nat.one_le_two_pow
      have e : 2 ^ (10 * s + 4) = 16 * 2 ^ (10 * s) := by ring
      omega
    calc _ ≤ (2 ^ (10 * s + 4)) ^ (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s) :=
          Nat.pow_le_pow_left hb _
      _ ≤ (2 ^ (10 * s + 4)) ^ 2 ^ (16 * s + 2) := Nat.pow_le_pow_right (by positivity) hd
      _ = _ := by rw [← pow_mul]
  rw [lc_pow_eq]
  calc _ ≤ 2 ^ ((16 * s + 5) * 2 ^ (16 * s)) * 2 ^ (55 * s₀ + pZeta s₀)
        * 2 ^ ((10 * s + 4) * 2 ^ (16 * s + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hA) hC
    _ = 2 ^ ((16 * s + 5) * 2 ^ (16 * s) + (55 * s₀ + pZeta s₀)
        + (10 * s + 4) * 2 ^ (16 * s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ pT s := Nat.pow_le_pow_right (by norm_num) ?_
  
  unfold pZeta pT
  set X := 2 ^ (16 * s) with hX
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have e2 : 2 ^ (16 * s + 2) = 4 * X := by rw [hX]; ring
  have e9 : 2 ^ (16 * s + 9) = 512 * X := by rw [hX]; ring
  have e8 : 2 ^ (16 * s₀ + 8) = 256 * 2 ^ (16 * s₀) := by ring
  have hmono : 2 ^ (16 * s₀) * s₀ ≤ X * s :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hs
  have hsX : s ≤ X * s := Nat.le_mul_of_pos_left _ hX1
  have hXs : X ≤ X * s := Nat.le_mul_of_pos_right _ (by omega)
  rw [e2, e9, e8]
  have e3 : 256 * 2 ^ (16 * s₀) * s₀ = 256 * (2 ^ (16 * s₀) * s₀) := by ring
  rw [e3]
  generalize 2 ^ (16 * s₀) * s₀ = z at *
  have h5 : (16 * s + 5) * X = 16 * (X * s) + 5 * X := by ring
  have h6 : (10 * s + 4) * (4 * X) = 40 * (X * s) + 16 * X := by ring
  have h7 : 512 * X * s = 512 * (X * s) := by ring
  rw [h5, h6, h7]
  generalize X * s = y at *
  omega

theorem hstart_ok {cst γ s₀ : ℕ} (h1 : 1 ≤ s₀) :
    4 * ((2 ^ (13 * s₀)) ^ 3 * 2 ^ (16 * s₀) * 2 ^ pZeta s₀
      * ((8 * (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s₀)) ^ Nst s₀
        * (7 * Hst s₀ * 2 ^ γ) ^ (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s₀)))
      * 2 ^ (cst * pT s₀ ^ 2 * Nat.size (pT s₀) ^ 3) < 2 ^ pNu cst γ s₀ := by
  have hd := deg_le h1 (le_refl s₀)
  have hA := eight_deg_pow_le h1 (le_refl s₀)
  have hC : (7 * Hst s₀ * 2 ^ γ) ^ (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s₀)
      ≤ 2 ^ ((10 * s₀ + 3 + γ) * 2 ^ (16 * s₀ + 2)) := by
    have hb : 7 * Hst s₀ * 2 ^ γ ≤ 2 ^ (10 * s₀ + 3 + γ) := by
      rw [Hst_def]
      have e : 2 ^ (10 * s₀ + 3 + γ) = 8 * 2 ^ (10 * s₀) * 2 ^ γ := by ring
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    calc _ ≤ (2 ^ (10 * s₀ + 3 + γ)) ^ (3 * 2 ^ (13 * s₀) + 2 ^ (16 * s₀) + Nst s₀) :=
          Nat.pow_le_pow_left hb _
      _ ≤ (2 ^ (10 * s₀ + 3 + γ)) ^ 2 ^ (16 * s₀ + 2) :=
          Nat.pow_le_pow_right (by positivity) hd
      _ = _ := by rw [← pow_mul]
  rw [lc_pow_eq]
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  calc _ ≤ 2 ^ 2 * (2 ^ (55 * s₀ + pZeta s₀) * (2 ^ ((16 * s₀ + 5) * 2 ^ (16 * s₀))
        * 2 ^ ((10 * s₀ + 3 + γ) * 2 ^ (16 * s₀ + 2))))
        * 2 ^ (cst * pT s₀ ^ 2 * Nat.size (pT s₀) ^ 3) := by
        rw [h4]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul hA hC)))
    _ = 2 ^ (2 + (55 * s₀ + pZeta s₀ + ((16 * s₀ + 5) * 2 ^ (16 * s₀)
        + (10 * s₀ + 3 + γ) * 2 ^ (16 * s₀ + 2))) + cst * pT s₀ ^ 2 * Nat.size (pT s₀) ^ 3) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    _ < 2 ^ pNu cst γ s₀ := Nat.pow_lt_pow_right (by norm_num) (by unfold pNu pMu; omega)

theorem hcount_ok {cst γ s₀ : ℕ} (h0 : 100 + cst + γ ≤ s₀) :
    pNu cst γ s₀ * (Nst s₀ * (Hst s₀ * Hst s₀) * 2)
      < pZeta s₀ * ((2 ^ (13 * s₀)) ^ 3 * 2 ^ (16 * s₀)) := by
  have e1 : Nst s₀ * (Hst s₀ * Hst s₀) * 2 = 2 ^ (36 * s₀ + 1) := by
    rw [Nst_def, Hst_def]
    ring
  have e2 : pZeta s₀ * ((2 ^ (13 * s₀)) ^ 3 * 2 ^ (16 * s₀))
      = 2 ^ (35 * s₀ + 7) * s₀ * 2 ^ (36 * s₀ + 1) := by
    unfold pZeta
    ring
  rw [e1, e2]
  refine Nat.mul_lt_mul_of_pos_right ?_ (by positivity)
  have hμ : pMu cst s₀ ≤ s₀ * 2 ^ (35 * s₀) := pMu_le (by omega)
  unfold pNu pZeta
  set X := 2 ^ (16 * s₀) with hX
  set W := 2 ^ (35 * s₀) with hW
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hXW : 1024 * X ≤ W := by
    have e : 1024 * X = 2 ^ (16 * s₀ + 10) := by rw [hX]; ring
    rw [e]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2' : 2 ^ (16 * s₀ + 2) = 4 * X := by rw [hX]; ring
  have e8 : 2 ^ (16 * s₀ + 8) = 256 * X := by rw [hX]; ring
  have e7 : 2 ^ (35 * s₀ + 7) = 128 * W := by rw [hW]; ring
  rw [e2', e8, e7]
  have hγX : γ * X ≤ s₀ * X := Nat.mul_le_mul_right _ (by omega)
  have hsX : s₀ ≤ s₀ * X := Nat.le_mul_of_pos_right _ hX1
  have hXs : 100 * X ≤ s₀ * X := Nat.mul_le_mul_right _ (by omega)
  have hsXW : 1024 * (s₀ * X) ≤ s₀ * W := by
    calc 1024 * (s₀ * X) = s₀ * (1024 * X) := by ring
      _ ≤ s₀ * W := Nat.mul_le_mul_left _ hXW
  have a1 : 256 * X * s₀ = 256 * (s₀ * X) := by ring
  have a2 : (16 * s₀ + 5) * X = 16 * (s₀ * X) + 5 * X := by ring
  have a3 : (10 * s₀ + 3 + γ) * (4 * X) = 40 * (s₀ * X) + 12 * X + 4 * (γ * X) := by ring
  have a4 : 128 * W * s₀ = 128 * (s₀ * W) := by ring
  rw [a1, a2, a3, a4]
  generalize s₀ * X = p at *
  generalize s₀ * W = r at *
  generalize γ * X = g at *
  generalize pMu cst s₀ = μ at *
  omega

theorem Ghat_le (γ s₀ s : ℕ) :
    Ghat γ (2 ^ (13 * s₀)) (2 ^ (16 * s₀)) (pZeta s₀) s
      ≤ 2 ^ ((11 * s + 19) * (2 ^ (22 * s + 34) * 2 ^ (13 * s₀))
        + (55 * s₀ + pZeta s₀ + γ * 2 ^ (16 * s₀)) + (22 * s + 32 + 2 * γ) * 2 ^ (13 * s₀)) := by
  rw [Ghat_def]
  have hK : Kst s = 2 ^ (11 * s + 14) := by
    rw [Kst_def, Hst_def]
    ring
  rw [hK]
  set K := 2 ^ (11 * s + 14) with hKdef
  set Lc := 2 ^ (13 * s₀) with hLc
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hL1 : 1 ≤ Lc := Nat.one_le_two_pow
  have f1 : 16 * K + 4 ≤ 2 ^ (11 * s + 19) := by
    have e : 2 ^ (11 * s + 19) = 32 * K := by rw [hKdef]; ring
    omega
  have f2 : (2 * K + 1) ^ 2 * (3 * Lc) ≤ 2 ^ (22 * s + 34) * Lc := by
    calc (2 * K + 1) ^ 2 * (3 * Lc) ≤ (4 * K) ^ 2 * (4 * Lc) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
      _ = 2 ^ (22 * s + 34) * Lc := by rw [hKdef]; ring
  have hfirst : (16 * K + 4) ^ ((2 * K + 1) ^ 2 * (3 * Lc))
      ≤ 2 ^ ((11 * s + 19) * (2 ^ (22 * s + 34) * Lc)) := by
    calc _ ≤ (2 ^ (11 * s + 19)) ^ ((2 * K + 1) ^ 2 * (3 * Lc)) := Nat.pow_le_pow_left f1 _
      _ ≤ (2 ^ (11 * s + 19)) ^ (2 ^ (22 * s + 34) * Lc) :=
          Nat.pow_le_pow_right (by positivity) f2
      _ = _ := by rw [← pow_mul]
  have f3 : Lc ^ 3 * (2 ^ (16 * s₀) * (2 ^ pZeta s₀ * (2 ^ γ) ^ 2 ^ (16 * s₀)))
      = 2 ^ (55 * s₀ + pZeta s₀ + γ * 2 ^ (16 * s₀)) := by
    have hJ : (2 ^ γ) ^ 2 ^ (16 * s₀) = 2 ^ (γ * 2 ^ (16 * s₀)) := (pow_mul 2 γ _).symm
    rw [hJ, hLc, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  have f4 : ((4 * K + 2) * 2 ^ γ * (2 ^ γ * (K + 1))) ^ Lc
      ≤ 2 ^ ((22 * s + 32 + 2 * γ) * Lc) := by
    have hb : (4 * K + 2) * 2 ^ γ * (2 ^ γ * (K + 1)) ≤ 2 ^ (22 * s + 32 + 2 * γ) := by
      calc (4 * K + 2) * 2 ^ γ * (2 ^ γ * (K + 1)) ≤ (8 * K) * 2 ^ γ * (2 ^ γ * (2 * K)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
              (Nat.mul_le_mul_left _ (by omega))
        _ = 2 ^ (22 * s + 32 + 2 * γ) := by rw [hKdef]; ring
    calc _ ≤ (2 ^ (22 * s + 32 + 2 * γ)) ^ Lc := Nat.pow_le_pow_left hb _
      _ = _ := by rw [← pow_mul]
  calc (16 * K + 4) ^ ((2 * K + 1) ^ 2 * (3 * Lc))
        * (Lc ^ 3 * (2 ^ (16 * s₀) * (2 ^ pZeta s₀ * (2 ^ γ) ^ 2 ^ (16 * s₀))
          * ((4 * K + 2) * 2 ^ γ * (2 ^ γ * (K + 1))) ^ Lc))
      = (16 * K + 4) ^ ((2 * K + 1) ^ 2 * (3 * Lc))
        * (Lc ^ 3 * (2 ^ (16 * s₀) * (2 ^ pZeta s₀ * (2 ^ γ) ^ 2 ^ (16 * s₀))))
          * ((4 * K + 2) * 2 ^ γ * (2 ^ γ * (K + 1))) ^ Lc := by ring
    _ ≤ 2 ^ ((11 * s + 19) * (2 ^ (22 * s + 34) * Lc))
        * 2 ^ (55 * s₀ + pZeta s₀ + γ * 2 ^ (16 * s₀)) * 2 ^ ((22 * s + 32 + 2 * γ) * Lc) :=
        Nat.mul_le_mul (Nat.mul_le_mul hfirst (le_of_eq f3)) f4
    _ = _ := by rw [← pow_add, ← pow_add]

theorem two_pow_pow_mul_eight_pow (a n : ℕ) : (2 ^ a) ^ n * 8 ^ n = 2 ^ ((a + 3) * n) := by
  have h8 : (8 : ℕ) ^ n = 2 ^ (3 * n) := by
    rw [pow_mul]
    norm_num
  rw [h8, ← pow_mul, ← pow_add]
  congr 1
  ring

theorem hstep_ok {cst γ s₀ s : ℕ} (h0 : 100 + cst + γ ≤ s₀) (hs : s₀ ≤ s) :
    Nst (s + 1) ^ Nst (s + 1) * 8 ^ Nst (s + 1)
      * Ghat γ (2 ^ (13 * s₀)) (2 ^ (16 * s₀)) (pZeta s₀) s
      * 2 ^ (cst * pT (s + 1) ^ 2 * Nat.size (pT (s + 1)) ^ 3)
      < 2 ^ (s * (Nst s * Hst s ^ 2)) := by
  have hN : Nst (s + 1) ^ Nst (s + 1) * 8 ^ Nst (s + 1)
      = 2 ^ ((16 * (s + 1) + 3) * 2 ^ (16 * (s + 1))) := by
    rw [Nst_def]
    exact two_pow_pow_mul_eight_pow _ _
  rw [hN]
  have hG := Ghat_le γ s₀ s
  have hT : Nst s * Hst s ^ 2 = 2 ^ s * 2 ^ (35 * s) := by
    rw [Nst_def, Hst_def]
    ring
  rw [hT]
  calc _ ≤ 2 ^ ((16 * (s + 1) + 3) * 2 ^ (16 * (s + 1)))
        * 2 ^ ((11 * s + 19) * (2 ^ (22 * s + 34) * 2 ^ (13 * s₀))
          + (55 * s₀ + pZeta s₀ + γ * 2 ^ (16 * s₀)) + (22 * s + 32 + 2 * γ) * 2 ^ (13 * s₀))
        * 2 ^ (cst * pT (s + 1) ^ 2 * Nat.size (pT (s + 1)) ^ 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG)
    _ = 2 ^ ((16 * (s + 1) + 3) * 2 ^ (16 * (s + 1))
        + ((11 * s + 19) * (2 ^ (22 * s + 34) * 2 ^ (13 * s₀))
          + (55 * s₀ + pZeta s₀ + γ * 2 ^ (16 * s₀)) + (22 * s + 32 + 2 * γ) * 2 ^ (13 * s₀))
        + cst * pT (s + 1) ^ 2 * Nat.size (pT (s + 1)) ^ 3) := by rw [← pow_add, ← pow_add]
    _ < 2 ^ (s * (2 ^ s * 2 ^ (35 * s))) := Nat.pow_lt_pow_right (by norm_num) ?_
  
  set W := 2 ^ (35 * s) with hW
  set E := 2 ^ s with hE
  have hW1 : 1 ≤ W := Nat.one_le_two_pow
  have hn' : 2 ^ (16 * (s + 1)) ≤ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLW : 2 ^ (22 * s + 34) * 2 ^ (13 * s₀) ≤ 17179869184 * W := by
    have e : (17179869184 : ℕ) * W = 2 ^ (34 + 35 * s) := by rw [hW, pow_add]; norm_num
    rw [e, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ : 2 ^ (16 * s₀) ≤ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ (13 * s₀) ≤ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hζ : pZeta s₀ ≤ s * W := by
    unfold pZeta
    rw [mul_comm]
    exact Nat.mul_le_mul hs (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hμ : cst * pT (s + 1) ^ 2 * Nat.size (pT (s + 1)) ^ 3 ≤ 68719476736 * (s * W) := by
    have h := pMu_le (cst := cst) (s := s + 1) (by omega)
    unfold pMu at h
    refine h.trans ?_
    have e : 2 ^ (35 * (s + 1)) = 34359738368 * W := by rw [hW]; ring
    rw [e]
    have hs1 : s + 1 ≤ 2 * s := by omega
    calc (s + 1) * (34359738368 * W) ≤ 2 * s * (34359738368 * W) := Nat.mul_le_mul_right _ hs1
      _ = 68719476736 * (s * W) := by ring
  have hE40 : 1099511627776 ≤ E := by
    have : (1099511627776 : ℕ) = 2 ^ 40 := by norm_num
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have t1 : (16 * (s + 1) + 3) * 2 ^ (16 * (s + 1)) ≤ 16 * (s * W) + 19 * W := by
    calc _ ≤ (16 * (s + 1) + 3) * W := Nat.mul_le_mul_left _ hn'
      _ = 16 * (s * W) + 19 * W := by ring
  have t2 : (11 * s + 19) * (2 ^ (22 * s + 34) * 2 ^ (13 * s₀))
      ≤ 188978561024 * (s * W) + 326417514496 * W := by
    calc _ ≤ (11 * s + 19) * (17179869184 * W) := Nat.mul_le_mul_left _ hLW
      _ = 188978561024 * (s * W) + 326417514496 * W := by ring
  have hγW : γ * W ≤ s * W := Nat.mul_le_mul_right _ (by omega)
  have t5 : γ * 2 ^ (16 * s₀) ≤ s * W := Nat.mul_le_mul (by omega) hJ
  have t6 : (22 * s + 32 + 2 * γ) * 2 ^ (13 * s₀) ≤ 24 * (s * W) + 32 * W := by
    calc _ ≤ (22 * s + 32 + 2 * γ) * W := Nat.mul_le_mul_left _ hL
      _ = 22 * (s * W) + 32 * W + 2 * (γ * W) := by ring
      _ ≤ 24 * (s * W) + 32 * W := by omega
  have hWs : W ≤ s * W := Nat.le_mul_of_pos_left _ (by omega)
  have hsW : s ≤ s * W := Nat.le_mul_of_pos_right _ hW1
  have hfin : 1099511627776 * (s * W) ≤ s * (E * W) := by
    calc 1099511627776 * (s * W) ≤ E * (s * W) := Nat.mul_le_mul_right _ hE40
      _ = s * (E * W) := by ring
  generalize s * W = p at *
  generalize s * (E * W) = tgt at *
  generalize 2 ^ (16 * (s + 1)) = n' at *
  generalize 2 ^ (22 * s + 34) * 2 ^ (13 * s₀) = q at *
  generalize 2 ^ (16 * s₀) = j at *
  generalize 2 ^ (13 * s₀) = l at *
  generalize cst * pT (s + 1) ^ 2 * Nat.size (pT (s + 1)) ^ 3 = μ at *
  generalize pZeta s₀ = z at *
  generalize (16 * (s + 1) + 3) * n' = a1 at *
  generalize (11 * s + 19) * q = a2 at *
  generalize (22 * s + 32 + 2 * γ) * l = a6 at *
  generalize γ * j = a5 at *
  omega

theorem exists_params (cst γ : ℕ) : Nonempty (Params cst γ) := by
  set s₀ := 100 + cst + γ with hs₀
  have h1 : 1 ≤ s₀ := by omega
  exact ⟨{
    s₀ := s₀
    Lc := 2 ^ (13 * s₀)
    J := 2 ^ (16 * s₀)
    ζ := pZeta s₀
    ν := pNu cst γ s₀
    T := pT
    hcount := hcount_ok le_rfl
    hstart := hstart_ok h1
    hTd := fun s hs => hTd_ok h1 hs
    hTB := fun s hs => hTB_ok h1 hs
    hstep := fun s hs => hstep_ok le_rfl hs }⟩

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.Theorem
section

namespace Azurite.Chudnovsky

open Polynomial UpperHalfPlane

namespace CMData

variable (D : CMData)

theorem half_le_im : 1 / 2 ≤ (D.τ : ℂ).im := by
  have h1 : (D.τ : ℂ).re ^ 2 + (D.τ : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (D.τ : ℂ)
    rw [D.hn, Complex.normSq_apply] at this
    linarith
  have hr2 : (D.τ : ℂ).re ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp D.hr
    nlinarith
  have hpos : 0 < (D.τ : ℂ).im := D.τ.im_pos
  nlinarith

theorem ev2_ne_zero {c₀ : ℕ} (hϖ : HasMeasure D.ϖ c₀) {R : ℤ[X][X]} (hR : R ≠ 0) :
    ev2 D.ϖ D.e R ≠ 0 := by
  intro h0
  have hτ : 1 ≤ ‖(D.τ : ℂ) - (D.p - D.τ)‖ := by
    have h1 := Complex.abs_im_le_norm ((D.τ : ℂ) - (D.p - D.τ))
    have h2 : ((D.τ : ℂ) - (D.p - D.τ)).im = 2 * (D.τ : ℂ).im := by
      simp
      ring
    rw [h2, abs_of_pos (by have := D.half_le_im; linarith)] at h1
    have := D.half_le_im
    linarith
  have hτ' : ‖((D.p : ℂ) - D.τ)‖ ≤ 1 := by
    have h1 : (D.τ : ℂ) * (D.p - D.τ) = D.q := by linear_combination -D.hsq
    have h2 := congrArg norm h1
    rw [norm_mul, D.hn, one_mul, Complex.norm_intCast] at h2
    rw [h2]
    exact_mod_cast D.hq
  obtain ⟨cst, hm⟩ := exists_pairMeasure (τ := D.τ) (τ' := D.p - D.τ) (p := D.p) (q := D.q)
    (by ring) (by linear_combination -D.hsq) D.hp D.hq hτ hτ' hϖ hR h0
  obtain ⟨C₁, hC₁⟩ := exists_weierstrassP_bound D.hn
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_weierstrassZeta_bound D.hn D.hr
  obtain ⟨γ, -, hall⟩ := exists_nat_bounds [‖D.ϖ‖, ‖D.e‖, max 1 C₁, max 1 (4 * C₂)]
  obtain ⟨P⟩ := exists_params cst γ
  exact D.core_false hm hC₁ hC₂0 hC₂ (hall _ (by simp)).2 (hall _ (by simp)).2
    (hall _ (by simp)).2 (hall _ (by simp)).2 (fun Q hQ => hϖ.aeval_ne_zero hQ) P

end CMData

end Azurite.Chudnovsky

end

-- Adapted from Azurite.Theory.Chudnovsky.AlgOver
section

namespace Azurite.Chudnovsky

open Polynomial

noncomputable abbrev polyAlgebra (ϖ : ℂ) : Algebra ℤ[X] ℂ := (evX ϖ).toAlgebra

def AlgOver (ϖ x : ℂ) : Prop := @IsAlgebraic ℤ[X] ℂ _ _ (polyAlgebra ϖ) x

variable {ϖ x y : ℂ}

theorem algOver_iff : AlgOver ϖ x ↔ ∃ R : ℤ[X][X], R ≠ 0 ∧ ev2 ϖ x R = 0 := Iff.rfl

theorem AlgOver.mul (hx : AlgOver ϖ x) (hy : AlgOver ϖ y) : AlgOver ϖ (x * y) := by
  let _ := polyAlgebra ϖ
  exact IsAlgebraic.mul hx hy

theorem AlgOver.pow (hx : AlgOver ϖ x) (n : ℕ) : AlgOver ϖ (x ^ n) := by
  let _ := polyAlgebra ϖ
  exact IsAlgebraic.pow hx n

theorem AlgOver.of_pow {n : ℕ} (hn : 0 < n) (hx : AlgOver ϖ (x ^ n)) : AlgOver ϖ x := by
  let _ := polyAlgebra ϖ
  exact IsAlgebraic.of_pow hn hx

theorem algOver_poly (ϖ : ℂ) (q : ℤ[X]) : AlgOver ϖ (evX ϖ q) := by
  let _ := polyAlgebra ϖ
  exact isAlgebraic_algebraMap q

theorem AlgOver.of_mul (hy0 : y ≠ 0) (hy : AlgOver ϖ y) (h : AlgOver ϖ (y * x)) :
    AlgOver ϖ x := by
  let _ := polyAlgebra ϖ
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hy0) hy h

theorem algOver_self (ϖ : ℂ) : AlgOver ϖ ϖ := by
  have h := algOver_poly ϖ X
  rwa [evX_apply, aeval_X] at h

theorem algOver_of_isAlgebraic (ϖ : ℂ) (h : IsAlgebraic ℤ x) : AlgOver ϖ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine algOver_iff.mpr ⟨p.map C, ?_, by rw [ev2_map_C]; exact hx⟩
  exact (Polynomial.map_ne_zero_iff C_injective).mpr hp

theorem algOver_ratCast (ϖ : ℂ) (r : ℚ) : AlgOver ϖ (r : ℂ) :=
  algOver_of_isAlgebraic ϖ
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r))

theorem algOver_natCast (ϖ : ℂ) (n : ℕ) : AlgOver ϖ (n : ℂ) := by
  have := algOver_ratCast ϖ (n : ℚ)
  simpa using this

theorem CMData.not_algOver (D : CMData) {c₀ : ℕ} (hϖ : HasMeasure D.ϖ c₀) :
    ¬ AlgOver D.ϖ D.e := by
  rintro ⟨R, hR, h⟩
  exact D.ev2_ne_zero hϖ hR h

end Azurite.Chudnovsky

end

namespace GammaQuarter

open Complex

theorem squarePeriods_scale_wp {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    (r : ℂ) ^ 2 * (squarePeriods r hr).weierstrassP (r * z) =
      (squarePeriods 1 one_ne_zero).weierstrassP z := by
  unfold PeriodPair.weierstrassP
  rw [← (squareReindex r hr).tsum_eq, ← tsum_mul_left,
    ← (squareReindex 1 one_ne_zero).tsum_eq]
  have hc (x : ℂ) : (r : ℂ) ^ 2 * ((r * x) ^ 2)⁻¹ = (x ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ (ofReal_ne_zero.mpr hr)), mul_one]
  refine tsum_congr fun v => ?_
  simp only [squareReindex_coe, ofReal_one, one_mul, one_div, ← mul_sub]
  rw [mul_sub, hc, hc]

theorem squarePeriods_unit_halfValue :
    (squarePeriods 1 one_ne_zero).weierstrassP (1 / 2) =
      ((2 * lemniscaticIntegral : ℝ) : ℂ) ^ 2 := by
  let r : ℝ := 2 * lemniscaticIntegral
  have hr : 0 < r := mul_pos two_pos lemniscaticIntegral_pos
  have hg : (squarePeriods r hr.ne').g₂ = 4 := squarePeriods_lemniscatic_g2
  have h := (squarePeriods_real_branch hr hg).1
  have hm := squarePeriods_weierstrassP_real r (r / 2) hr.ne'
  change (↑(realW (squarePeriods r hr.ne') (r / 2)) : ℂ) = _ at hm
  rw [h, ofReal_one] at hm
  have hw := squarePeriods_scale_wp hr.ne' (1 / 2)
  have hz : (r : ℂ) * (1 / 2) = ((r / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hz, ← hm, mul_one] at hw
  exact hw.symm

end GammaQuarter
namespace Azurite.Chudnovsky

open Polynomial UpperHalfPlane

private theorem latI_eq_square :
    latI = GammaQuarter.squarePeriods 1 one_ne_zero := by
  have h (L M : PeriodPair) (ha : L.ω₁ = M.ω₁) (hb : L.ω₂ = M.ω₂) : L = M := by
    cases L
    cases M
    cases ha
    cases hb
    rfl
  apply h <;> simp [GammaQuarter.squarePeriods]

private theorem halfValue_latI_eq :
    halfValue latI = ((2 * GammaQuarter.lemniscaticIntegral : ℝ) : ℂ) ^ 2 := by
  rw [halfValue, latI_eq_square]
  exact GammaQuarter.squarePeriods_unit_halfValue

private theorem g₂_latI_eq : latI.g₂ = 4 * halfValue latI ^ 2 := by
  let r : ℝ := 2 * GammaQuarter.lemniscaticIntegral
  have hr : r ≠ 0 := (mul_pos two_pos GammaQuarter.lemniscaticIntegral_pos).ne'
  have hg : (GammaQuarter.squarePeriods r hr).g₂ = 4 := GammaQuarter.squarePeriods_lemniscatic_g2
  have h := GammaQuarter.squarePeriods_g2 r hr
  rw [hg] at h
  have h1 := GammaQuarter.squarePeriods_g2 1 one_ne_zero
  rw [← h, Complex.ofReal_one, one_pow, mul_one, ← latI_eq_square] at h1
  rw [halfValue_latI_eq]
  change 3 * latI.g₂ = 3 * (r : ℂ) ^ 4 * 4 at h1
  change latI.g₂ = 4 * ((r : ℂ) ^ 2) ^ 2
  linear_combination h1 / 3

private noncomputable def squareCM : CMData where
  τ := UpperHalfPlane.I
  p := 0
  q := 1
  u := 0
  v := -1
  c := 2
  hn := by simp
  hr := by simp
  hsq := by simp
  hp := by norm_num
  hq := by norm_num
  hη := by
    rw [UpperHalfPlane.coe_I, quasiPeriod_latI_I, quasiPeriod_latI_one]
    push_cast
    ring
  hu := by norm_num
  hv := by norm_num
  hg := by
    have h := g₂_latI_eq
    push_cast
    linear_combination h
  hc := by norm_num
  hα := by
    rw [UpperHalfPlane.coe_I]
    intro h
    have hh := congrArg Complex.im h
    norm_num at hh

private theorem gamma_pow_eq :
    8 * (Real.pi : ℂ) * halfValue latI = (Real.Gamma (1 / 4) : ℂ) ^ 4 := by
  rw [halfValue_latI_eq]
  have h := GammaQuarter.pi_mul_lemniscaticIntegral_sq
  have he : 8 * Real.pi * (2 * GammaQuarter.lemniscaticIntegral) ^ 2 =
      Real.Gamma (1 / 4) ^ 4 := by linear_combination 32 * h
  exact_mod_cast he

theorem gamma_transcendental : Transcendental ℚ (Real.Gamma (1 / 4)) := by
  intro h
  have hπ : squareCM.ϖ = (Real.pi : ℂ) := quasiPeriod_latI_one
  have he : squareCM.e = halfValue latI := rfl
  have hnot := squareCM.not_algOver (hπ.symm ▸ hasMeasure_pi)
  rw [hπ, he] at hnot
  have ha : IsAlgebraic ℚ ((Real.Gamma (1 / 4) : ℝ) : ℂ) :=
    h.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have hG := algOver_of_isAlgebraic (Real.pi : ℂ)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr ha)
  have hpow := hG.pow 4
  rw [← gamma_pow_eq] at hpow
  exact hnot (AlgOver.of_mul (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    ((algOver_natCast _ 8).mul (algOver_self _)) hpow)

end Azurite.Chudnovsky

theorem OMA.rootSolution_Transcendental_transcendental_gamma_one_div_four : type_of% @Transcendental.transcendental_gamma_one_div_four := by
  exact Azurite.Chudnovsky.gamma_transcendental

namespace Azurite.Chudnovsky

open Polynomial UpperHalfPlane

/-- Step tail (proverF2q): an integer polynomial relation between `π` and `L` would make `L`
algebraic over `ℤ[π]` in the sense of `AlgOver`. -/
theorem algInd_int_of_not_algOver (L : ℝ) (hnot : ¬ AlgOver (Real.pi : ℂ) (L : ℂ)) :
    AlgebraicIndependent ℤ (fun b : Bool => if b then Real.pi else L) := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  apply hnot
  let φ : MvPolynomial Bool ℤ →+* ℤ[X][X] :=
    MvPolynomial.eval₂Hom (Int.castRingHom _)
      (fun b => if b then Polynomial.C Polynomial.X else Polynomial.X)
  let ψ : ℤ[X][X] →+* MvPolynomial Bool ℤ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X true))
      (MvPolynomial.X false)
  have hψφ : ψ.comp φ = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ, ψ]
    · intro b; cases b <;> simp [φ, ψ]
  have hev : (ev2 (Real.pi : ℂ) (L : ℂ)).comp φ =
      (algebraMap ℝ ℂ).comp
        (MvPolynomial.aeval (fun b : Bool => if b then Real.pi else L)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro b; cases b <;> simp [φ, ev2, evX]
  refine algOver_iff.mpr ⟨φ p, ?_, ?_⟩
  · intro h0
    apply hp0
    have := RingHom.congr_fun hψφ p
    simp only [RingHom.comp_apply, RingHom.id_apply] at this
    rw [← this, h0, map_zero]
  · have := RingHom.congr_fun hev p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at this
    rw [this, hp, map_zero]

/-- Chudnovsky for the lemniscate, from the root proof's `CMData.not_algOver` at the square
lattice: `π` and `∫₀¹ dx/√(1-x⁴)` are algebraically independent over `ℚ`. -/
theorem lemniscate_algebraicIndependent :
    AlgebraicIndependent ℚ
      (fun b : Bool => if b then Real.pi else GammaQuarter.lemniscaticIntegral) := by
  have hπ : squareCM.ϖ = (Real.pi : ℂ) := quasiPeriod_latI_one
  have he : squareCM.e = halfValue latI := rfl
  have hnot := squareCM.not_algOver (hπ.symm ▸ hasMeasure_pi)
  rw [hπ, he, halfValue_latI_eq] at hnot
  have hnotL : ¬ AlgOver (Real.pi : ℂ) (GammaQuarter.lemniscaticIntegral : ℂ) := by
    intro h
    apply hnot
    have h2 := ((algOver_natCast (Real.pi : ℂ) 2).mul h).pow 2
    have e : (((2 * GammaQuarter.lemniscaticIntegral : ℝ) : ℂ) ^ 2) =
        (((2 : ℕ) : ℂ) * (GammaQuarter.lemniscaticIntegral : ℂ)) ^ 2 := by push_cast; ring
    rw [e]; exact h2
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact (algInd_int_of_not_algOver _ hnotL).extendScalars ℚ

end Azurite.Chudnovsky

open Real in
theorem OMA.solution : OMA.R_Transcendental_transcendental_gamma_one_div_four_R1.H1 := by
  have hI : (∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 4)) = GammaQuarter.lemniscaticIntegral := by
    unfold GammaQuarter.lemniscaticIntegral; simp only [one_div]
  unfold OMA.R_Transcendental_transcendental_gamma_one_div_four_R1.H1
  rw [hI]
  exact Azurite.Chudnovsky.lemniscate_algebraicIndependent
