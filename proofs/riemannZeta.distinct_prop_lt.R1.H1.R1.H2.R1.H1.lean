import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace WindowTail

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

theorem hasSum_fourier_cross {L : ℝ} [Fact (0 < L)]
    (f g : Lp ℂ 2 (@AddCircle.haarAddCircle L _)) :
    HasSum (fun k : ℤ => conj (fourierCoeff f k) * fourierCoeff g k)
      (∫ t : AddCircle L, conj (f t) * g t ∂AddCircle.haarAddCircle) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (fourierBasis.repr f) (fourierBasis.repr g)
  simpa only [fourierBasis_repr, LinearIsometryEquiv.inner_map_map,
    MeasureTheory.L2.inner_def, RCLike.inner_apply', mul_comm] using h

theorem hasSum_fourier_cross_on {a b : ℝ} {f g : ℝ → ℂ}
    (hab : a < b) (hf : MemLp f 2 (volume.restrict (Ioc a b)))
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    HasSum (fun k : ℤ => conj (fourierCoeffOn hab f k) * fourierCoeffOn hab g k)
      ((b-a)⁻¹ • ∫ t in a..b, conj (f t) * g t) := by
  have := Fact.mk (by linarith : 0 < b - a)
  rw [← add_sub_cancel a b] at hf hg
  have F := hf.memLp_liftIoc.haarAddCircle
  have G := hg.memLp_liftIoc.haarAddCircle
  have h := hasSum_fourier_cross F.toLp G.toLp
  convert h using 1
  · funext k
    have hf' := fourierCoeff_congr_ae F.coeFn_toLp
    have hg' := fourierCoeff_congr_ae G.coeFn_toLp
    rw [hf', hg', fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
    simp only [add_sub_cancel a b]
  · nth_rw 2 [← add_sub_cancel a b]
    rw [← AddCircle.integral_liftIoc_eq_intervalIntegral, ← AddCircle.integral_haarAddCircle]
    apply integral_congr_ae
    filter_upwards [F.coeFn_toLp, G.coeFn_toLp] with x hx hy
    rw [hx, hy]
    rfl


open MeasureTheory
open scoped ComplexConjugate

theorem zeta_window_even (l L : ℝ) :
    Function.Even (fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)) := by
  intro t
  have h : Real.sqrt 2 * l * (-t / L) = -(Real.sqrt 2 * l * (t / L)) := by ring
  simp [h, Real.cos_neg]

theorem reflection_of_even_window (φ : ℝ → ℝ) (heven : Function.Even φ)
    (r ω : ℝ) (z : ℂ) :
    let u := fun (w : ℂ) => (∫ t : ℝ, (φ t : ℂ) *
      Complex.exp ((w - 1/2 - Complex.I * (ω : ℂ)) * (t : ℂ))) / (r : ℂ)
    u (1 - conj z) = conj (u z) := by
  dsimp only
  rw [map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  let g := fun t : ℝ => conj ((φ t : ℂ) *
    Complex.exp ((z - 1/2 - Complex.I * (ω : ℂ)) * (t : ℂ)))
  calc
    _ = ∫ t : ℝ, g (-t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [g]
      rw [heven t, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
      ring
    _ = ∫ t : ℝ, g t := integral_neg_eq_self g volume


open Filter
open scoped Topology

theorem gram_tail_of_hasSum {ι : Type*} (a b : ι → ℝ)
    (s : Finset ι) {v : ℝ}
    (ha : HasSum (fun i => (a i)^2) 1)
    (hb : HasSum (fun i => (b i)^2) 1)
    (hv : HasSum (fun i => a i * b i) v) :
    (v - ∑ i ∈ s, a i * b i)^2 ≤
      (1 - ∑ i ∈ s, (a i)^2) * (1 - ∑ i ∈ s, (b i)^2) := by
  classical
  have hfin : ∀ᶠ t : Finset ι in atTop,
      ((∑ i ∈ t, a i * b i) - ∑ i ∈ s, a i * b i)^2 ≤
        ((∑ i ∈ t, (a i)^2) - ∑ i ∈ s, (a i)^2) *
        ((∑ i ∈ t, (b i)^2) - ∑ i ∈ s, (b i)^2) := by
    filter_upwards [eventually_ge_atTop s] with t hst
    simp_rw [← Finset.sum_sdiff hst]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (t \ s) a b
    simpa only [add_sub_cancel_right] using h
  change Tendsto (fun t : Finset ι => ∑ i ∈ t, a i ^ 2) atTop (𝓝 1) at ha
  change Tendsto (fun t : Finset ι => ∑ i ∈ t, b i ^ 2) atTop (𝓝 1) at hb
  change Tendsto (fun t : Finset ι => ∑ i ∈ t, a i * b i) atTop (𝓝 v) at hv
  exact le_of_tendsto_of_tendsto
    ((hv.sub tendsto_const_nhds).pow 2)
    ((ha.sub tendsto_const_nhds).mul (hb.sub tendsto_const_nhds)) hfin



open scoped ComplexConjugate

noncomputable def fourierNumerator (L : ℝ) (φ : ℝ → ℝ) (ω : ℝ) (k : ℤ) : ℂ :=
  ∫ t : ℝ, (φ t : ℂ) * Complex.exp (Complex.I * (Complex.ofReal (ω - (k : ℝ) * (2 * Real.pi / L))) * t)

theorem window_fourier_cross {L : ℝ} (hL : 0 < L) (φ : ℝ → ℝ)
    (hc : Continuous φ) (heven : Function.Even φ)
    (hs : Function.support φ ⊆ Set.Ioc (-L/2) (L/2))
    (henergy : 0 < ∫ t : ℝ, φ t ^ 2) (ω₁ ω₂ : ℝ) :
    let r := Real.sqrt (L * ∫ t : ℝ, φ t^2)
    HasSum
      (fun k : ℤ => (fourierNumerator L φ ω₁ k / (r : ℂ)).re *
        (fourierNumerator L φ ω₂ k / (r : ℂ)).re)
      ((∫ t : ℝ, φ t^2 * Real.cos ((ω₂ - ω₁) * t)) / ∫ t : ℝ, φ t^2) := by
  intro r
  let a : ℝ := -L/2
  let b : ℝ := L/2
  have hab : a < b := by dsimp [a,b]; linarith
  have hlen : b - a = L := by dsimp [a,b]; ring
  let f (ω : ℝ) : ℝ → ℂ := fun t => (φ t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * t)
  have hfc (ω : ℝ) : Continuous (f ω) := by fun_prop
  have hfs (ω : ℝ) : Function.support (f ω) ⊆ Set.Ioc a b := by
    intro t ht
    apply hs
    contrapose! ht
    simp [f, Function.notMem_support.mp ht]
  have hfs' (ω : ℝ) : HasCompactSupport (f ω) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((hfs ω).trans Set.Ioc_subset_Icc_self)
  have hf (ω : ℝ) :=
    (hfc ω).memLp_of_hasCompactSupport (μ := volume.restrict (Set.Ioc a b)) (p := 2) (hfs' ω)
  have hcoef (ω : ℝ) (k : ℤ) :
      fourierCoeffOn hab (f ω) k = (L⁻¹ : ℝ) • ∫ t : ℝ, (φ t : ℂ) *
        Complex.exp (Complex.I * (Complex.ofReal (ω - (k : ℝ) * (2 * Real.pi / L))) * t) := by
    rw [fourierCoeffOn_eq_integral, hlen, one_div]
    congr 1
    rw [← intervalIntegral.integral_eq_integral_of_support_subset]
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [fourier_coe_apply, smul_eq_mul]
      dsimp only [f]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · intro t ht
      apply hs
      contrapose! ht
      simp [Function.notMem_support.mp ht]
  have hreal (ω : ℝ) (k : ℤ) :
      conj (fourierNumerator L φ ω k) = fourierNumerator L φ ω k := by
    rw [fourierNumerator, ← integral_conj, ← integral_neg_eq_self _ volume]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, heven]
    congr 2
    simp only [map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
    ring
  have hc' (ω : ℝ) (k : ℤ) :
      fourierCoeffOn hab (f ω) k = (L⁻¹ : ℝ) • fourierNumerator L φ ω k :=
    hcoef ω k
  let g := fun t : ℝ => conj (f ω₁ t) * f ω₂ t
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgs : Function.support g ⊆ Set.Ioc a b := by
    intro t ht
    apply hs
    contrapose! ht
    simp [g, f, Function.notMem_support.mp ht]
  have hgi : Integrable g :=
    hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hgs.trans Set.Ioc_subset_Icc_self))
  have hgre : (fun t => (g t).re) = fun t => φ t^2 * Real.cos ((ω₂ - ω₁) * t) := by
    funext t
    dsimp [g, f]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_assoc, mul_left_comm _ (φ t : ℂ),
      ← mul_assoc, ← Complex.exp_add]
    have he : conj (Complex.I * (ω₁ : ℂ) * t) + Complex.I * (ω₂ : ℂ) * t =
        (↑((ω₂ - ω₁) * t) : ℂ) * Complex.I := by
      simp [Complex.conj_I]
      ring
    rw [he, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp [Complex.mul_re, Complex.mul_im, sq]
  have h := hasSum_fourier_cross_on hab (hf ω₁) (hf ω₂)
  simp only [hc', hlen] at h
  change HasSum _ (L⁻¹ • ∫ t in a..b, g t) at h
  rw [intervalIntegral.integral_eq_integral_of_support_subset hgs] at h
  have hh := h.mapL Complex.reCLM
  have hj : r^2 = L * ∫ t : ℝ, φ t ^ 2 := Real.sq_sqrt (mul_nonneg hL.le henergy.le)
  have hj' : r ≠ 0 := (Real.sqrt_pos.2 (mul_pos hL henergy)).ne'
  have hh' := hh.mul_left (L / ∫ t : ℝ, φ t ^ 2)
  convert hh' using 1 <;> try rfl
  · funext k
    have hi (ω : ℝ) := Complex.conj_eq_iff_im.1 (hreal ω k)
    simp only [Complex.div_ofReal_re, Complex.real_smul, map_mul, Complex.conj_ofReal,
      hreal, Complex.reCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hi, zero_mul, mul_zero, sub_zero, add_zero]
    rw [div_mul_div_comm, ← sq, hj]
    field_simp [hL.ne', henergy.ne']
  · simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hir : (∫ t : ℝ, g t).re = ∫ t : ℝ, (g t).re := (integral_re hgi).symm
    rw [hir, hgre]
    field_simp [hL.ne', henergy.ne']


open scoped Topology

theorem montgomery_taylor_tail {L : ℝ} (hL : 0 < L) (l T γ₁ γ₂ : ℝ) (d : ℕ) :
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 -
        Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
          (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    (((∫ t : ℝ, φ t^2 * Real.cos ((γ₁ - γ₂)*t)) / ∫ t : ℝ, φ t^2) -
      ∑ k : Fin d, (u (1 / 2 + Complex.I * γ₁) k).re *
        (u (1 / 2 + Complex.I * γ₂) k).re)^2 ≤
        (1 - ∑ k : Fin d, (u (1 / 2 + Complex.I * γ₁) k).re^2) *
        (1 - ∑ k : Fin d, (u (1 / 2 + Complex.I * γ₂) k).re^2) := by
  intro φ u
  have hc : Continuous φ := by dsimp [φ]; fun_prop
  have hs : Function.support φ ⊆ Set.Ioc (-L/2) (L/2) := by
    intro t ht
    have h : |t| < L/2 := by
      by_contra! hn
      exact ht (by simp [φ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn)])
    exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
  have hs' : Function.support (fun t => φ t^2) ⊆ Set.Icc (-L/2) (L/2) := by
    refine (fun t ht => ?_)
    apply Set.Ioc_subset_Icc_self (hs ?_)
    intro hz
    exact ht (by simp [hz])
  have hcont : Continuous fun t => φ t^2 := hc.pow 2
  have hi : Integrable (fun t => φ t^2) volume := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs')
  have henergy : 0 < ∫ t : ℝ, φ t ^ 2 := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := 0) hcont hi (fun t => sq_nonneg _)
    simp [φ, (Real.smoothTransition.pos_of_pos (show 0 < L / 2 by positivity)).ne']
  let r := Real.sqrt (L * ∫ t : ℝ, φ t ^ 2)
  let w (γ : ℝ) (k : ℤ) : ℝ :=
    (fourierNumerator L φ (γ - T) k / (r : ℂ)).re
  have hpair (α β : ℝ) : HasSum (fun k => w α k * w β k)
      ((∫ t : ℝ, φ t^2 * Real.cos ((β - α) * t)) / ∫ t : ℝ, φ t^2) := by
    have h := window_fourier_cross hL φ hc (zeta_window_even l L) hs henergy (α - T) (β - T)
    simpa [w, r, sub_sub_sub_cancel_right] using h
  have hself (γ : ℝ) : HasSum (fun k => (w γ k)^2) 1 := by
    simpa only [← sq, sub_self, zero_mul, Real.cos_zero, mul_one, div_self henergy.ne'] using hpair γ γ
  have hcross : HasSum (fun k => w γ₁ k * w γ₂ k)
      ((∫ t : ℝ, φ t^2 * Real.cos ((γ₁ - γ₂) * t)) / ∫ t : ℝ, φ t^2) := by
    convert hpair γ₁ γ₂ using 1
    simp_rw [show γ₂ - γ₁ = -(γ₁ - γ₂) by ring, neg_mul, Real.cos_neg]
  let e : Fin d ↪ ℤ := ⟨fun k => k.val, fun i j hij => Fin.ext (Int.ofNat_inj.mp hij)⟩
  have h := gram_tail_of_hasSum (w γ₁) (w γ₂) (Finset.univ.map e)
    (hself γ₁) (hself γ₂) hcross
  simp_rw [Finset.sum_map] at h
  have he (γ : ℝ) (k : Fin d) : w γ (e k) = (u (1 / 2 + Complex.I * γ) k).re := by
    have hek : ((e k : ℤ) : ℝ) = (k : ℝ) := Int.cast_natCast k.val
    simp only [w, u, fourierNumerator, r, hek]
    congr 3
    funext t
    congr 2
    push_cast
    ring
  simpa only [he] using h

end WindowTail

namespace WindowLimit

open MeasureTheory

theorem integral_cos_half (z : ℝ) :
    (∫ t in -(1/2 : ℝ)..(1/2 : ℝ), Real.cos (z * t)) = Real.sinc (z / 2) := by
  by_cases hz : z = 0
  · norm_num [hz]
  have hz' : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  calc
    _ = Real.sin (z * (1/2)) / z - Real.sin (z * (-(1/2))) / z := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.sin (z * t) / z)
      swap
      · apply Continuous.intervalIntegrable
        fun_prop
      intro t _
      have h := ((Real.hasDerivAt_sin (z * t)).comp t
        ((hasDerivAt_id t).const_mul z)).div_const z
      simpa [hz, mul_assoc] using h
    _ = _ := by
      rw [Real.sinc_of_ne_zero hz']
      rw [mul_neg, Real.sin_neg]
      rw [show z * (1 / 2) = z / 2 by ring]
      ring

theorem montgomery_taylor_sinc_numerator (x : ℝ) :
    (∫ t in -(1/2 : ℝ)..(1/2 : ℝ),
      Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) =
      (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) +
        Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) / 2 := by
  have hs : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hs' : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h (t : ℝ) :
      Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t) =
        (1/2 : ℝ) *
          (Real.cos ((2 * Real.pi * x - Real.sqrt 2) * t) +
           Real.cos ((2 * Real.pi * x + Real.sqrt 2) * t)) := by
    have h := Real.cos_add_cos ((2 * Real.pi * x - Real.sqrt 2) * t)
      ((2 * Real.pi * x + Real.sqrt 2) * t)
    rw [show (((2 * Real.pi * x - Real.sqrt 2) * t) +
        ((2 * Real.pi * x + Real.sqrt 2) * t)) / 2 = 2 * Real.pi * x * t by ring,
      show (((2 * Real.pi * x - Real.sqrt 2) * t) -
        ((2 * Real.pi * x + Real.sqrt 2) * t)) / 2 = -(Real.sqrt 2 * t) by ring,
      Real.cos_neg] at h
    linarith only [h]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
  · rw [integral_cos_half, integral_cos_half]
    rw [show (2 * Real.pi * x - Real.sqrt 2) / 2 = Real.pi * x - 1 / Real.sqrt 2 by linarith [hs],
      show (2 * Real.pi * x + Real.sqrt 2) / 2 = Real.pi * x + 1 / Real.sqrt 2 by linarith [hs]]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop


open MeasureTheory

theorem rescale_window_overlap {L : ℝ} (hL : 0 < L) (l ω : ℝ) :
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L/2 - |t|)
    let p := fun t : ℝ => (Real.sqrt (Real.cos (Real.sqrt 2 * l * t)) *
      Real.smoothTransition (L*(1/2 - |t|)))^2
    (∫ t : ℝ, φ t^2 * Real.cos (ω*t)) =
      L * ∫ t in -(1/2 : ℝ)..(1/2 : ℝ), p t * Real.cos ((ω*L)*t) := by
  intro φ p
  let F := fun t : ℝ => φ t^2 * Real.cos (ω*t)
  have hs : Function.support F ⊆ Set.Ioc (-L/2) (L/2) := by
    intro t ht
    have h : |t| < L/2 := by
      by_contra! hn
      exact ht (by simp [F, φ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn)])
    exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
  change (∫ t : ℝ, F t) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    show -L/2 = L * (-(1/2 : ℝ)) by ring, show L/2 = L * (1/2 : ℝ) by ring,
    ← intervalIntegral.smul_integral_comp_mul_left F L]
  change L * (∫ t in -(1/2 : ℝ)..(1/2 : ℝ), F (L*t)) = _
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [F, φ, p]
  rw [show L*t/L = t by field_simp, abs_mul, abs_of_pos hL,
    show L/2-L*|t| = L*(1/2-|t|) by ring, ← mul_assoc ω L t]


open MeasureTheory

theorem cutoff_boundary_mass {L : ℝ} (hL : 2 ≤ L) :
    (∫ t in -(1/2 : ℝ)..(1/2 : ℝ),
      1 - Real.smoothTransition (L * (1/2 - |t|))^2) ≤ 2 / L := by
  let f : ℝ → ℝ := fun t => 1 - Real.smoothTransition (L * (1/2 - |t|))^2
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  let c : ℝ := a + 1/L
  let d : ℝ := b - 1/L
  have hLp : 0 < L := by linarith
  have hw : 1 / L ≤ 1/2 := (div_le_iff₀ hLp).2 (by linarith)
  have hw0 : 0 ≤ 1 / L := by positivity
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcd : c ≤ d := by dsimp [c,d,a,b]; linarith
  have hdb : d ≤ b := by dsimp [d]; linarith
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hbound (u v : ℝ) (huv : u ≤ v) : (∫ t in u..v, f t) ≤ v - u := by
    have h := intervalIntegral.integral_mono_on (μ := volume) huv
      (hc.intervalIntegrable u v) (continuous_const.intervalIntegrable u v)
      (fun t (_ : t ∈ Set.Icc u v) => show f t ≤ (1 : ℝ) by
        dsimp [f]; exact sub_le_self _ (sq_nonneg _))
    simpa using h
  have hm : (∫ t in c..d, f t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := c) (b := d) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hcd] at ht
    have htd : |t| ≤ 1/2 - 1/L := abs_le.2 ⟨by
      have ht' := ht.1
      dsimp [c,a] at ht'
      linarith, ht.2⟩
    have htn : 1/L ≤ 1/2 - |t| := by linarith
    have hmul := mul_le_mul_of_nonneg_left htn hLp.le
    have h1 : 1 ≤ L * (1/2 - |t|) := by rwa [mul_one_div_cancel hLp.ne'] at hmul
    dsimp only [f]
    rw [Real.smoothTransition.one_of_one_le h1]
    norm_num
  change (∫ t in a..b, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a c)
    (hc.intervalIntegrable c b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable c d)
      (hc.intervalIntegrable d b), hm, zero_add]
  have h := add_le_add (hbound a c hac) (hbound d b hdb)
  exact h.trans_eq (by dsimp [c,d]; ring)


theorem rescaled_window_weight_error {l L : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hL : 2 ≤ L) :
    let p := fun t : ℝ => (Real.sqrt (Real.cos (Real.sqrt 2 * l * t)) *
      Real.smoothTransition (L * (1/2 - |t|)))^2
    let q := fun t : ℝ => Real.cos (Real.sqrt 2 * t)
    (∫ t in -(1/2 : ℝ)..(1/2 : ℝ), |p t - q t|) ≤ 2/L + 1-l := by
  intro p q
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  let cutoff (t : ℝ) : ℝ := Real.smoothTransition (L * (1/2 - |t|))
  have hab : a ≤ b := by norm_num [a,b]
  have hroot : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hc : Continuous cutoff := by dsimp [cutoff]; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := b)
    (g := fun t => (1 - cutoff t ^ 2) + (1-l)) hab
    ((hp.sub hq).abs.intervalIntegrable a b) (((continuous_const.sub (hc.pow 2)).add
      (continuous_const (y := (1-l)))).intervalIntegrable a b)
    (fun t (ht : t ∈ Set.Icc a b) => by
      have ht' : |t| ≤ (1/2 : ℝ) := abs_le.2 ht
      have hmul := mul_le_mul (mul_le_mul hroot hl.2 hl.1 (by norm_num)) ht'
        (abs_nonneg _) (by norm_num)
      have hx : |Real.sqrt 2 * l * t| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hl.1]
        linarith
      have hpos := Real.cos_nonneg_of_mem_Icc (abs_le.1
        (hx.trans (by linarith [Real.pi_gt_three])))
      change |(Real.sqrt (Real.cos (Real.sqrt 2 * l * t)) * cutoff t)^2 -
        Real.cos (Real.sqrt 2 * t)| ≤ (1 - cutoff t^2) + (1-l)
      rw [mul_pow, Real.sq_sqrt hpos]
      let c := Real.cos (Real.sqrt 2 * l * t)
      change |c * cutoff t ^ 2 - Real.cos (Real.sqrt 2 * t)| ≤ (1 - cutoff t ^ 2) + (1-l)
      have hs0 : 0 ≤ 1 - cutoff t^2 := by
        exact sub_nonneg.2 (pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
      have hlip := Real.abs_cos_sub_cos_le (Real.sqrt 2 * l * t) (Real.sqrt 2 * t)
      rw [show Real.sqrt 2 * l * t - Real.sqrt 2 * t = -(Real.sqrt 2 * |(1-l)| * t) by
        rw [abs_of_nonneg (sub_nonneg.2 hl.2)]; ring,
        abs_neg, abs_mul, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hlip
      have ht2 : Real.sqrt 2 * |t| ≤ 1 := by
        have := mul_le_mul hroot ht' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
        linarith
      have hlip' : |c - Real.cos (Real.sqrt 2 * t)| ≤ 1-l := by
        rw [abs_of_nonneg (sub_nonneg.2 hl.2)] at hlip
        exact hlip.trans (by nlinarith [mul_nonneg (sub_nonneg.2 hl.2) (sub_nonneg.2 ht2)])
      have hdiff : |c * cutoff t ^ 2 - c| ≤ 1 - cutoff t^2 := by
        rw [show c * cutoff t ^ 2 - c = -(c * (1-cutoff t^2)) by ring,
          abs_neg, abs_mul, abs_of_nonneg hs0]
        exact mul_le_of_le_one_left hs0 (Real.abs_cos_le_one _)
      exact (abs_sub_le _ c _).trans (add_le_add hdiff hlip'))
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const] at h
  · have hcut := cutoff_boundary_mass hL
    change (∫ t in a..b, |p t - q t|) ≤ _
    dsimp [a,b] at h
    norm_num at h
    exact h.trans (by dsimp [cutoff] at *; linarith)
  · exact (continuous_const.sub (hc.pow 2)).intervalIntegrable a b
  · exact continuous_const.intervalIntegrable a b


open MeasureTheory

theorem cosine_window_numerator_error
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (hq1 : ∀ t, |q t| ≤ 1) (u v : ℝ) :
    |(∫ t in -(1/2 : ℝ)..(1/2 : ℝ), p t * Real.cos (u*t)) -
      (∫ t in -(1/2 : ℝ)..(1/2 : ℝ), q t * Real.cos (v*t))| ≤
    (∫ t in -(1/2 : ℝ)..(1/2 : ℝ), |p t - q t|) + |u-v| / 2 := by
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  have hab : a ≤ b := by norm_num [a,b]
  have hp' : Continuous fun t : ℝ => p t * Real.cos (u*t) := by fun_prop
  have hq' : Continuous fun t : ℝ => q t * Real.cos (v*t) := by fun_prop
  rw [← intervalIntegral.integral_sub (hp'.intervalIntegrable a b) (hq'.intervalIntegrable a b)]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hf : Continuous fun t : ℝ => |p t * Real.cos (u*t) - q t * Real.cos (v*t)| := by fun_prop
  have hg : Continuous fun t : ℝ => |p t - q t| + |u-v|/2 := by fun_prop
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hab
    (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)
    (fun t (ht : t ∈ Set.Icc a b) => by
      have ht' : |t| ≤ (1/2 : ℝ) := abs_le.2 ht
      rw [show p t * Real.cos (u*t) - q t * Real.cos (v*t) =
        (p t - q t) * Real.cos (u*t) + q t * (Real.cos (u*t) - Real.cos (v*t)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h₁ := mul_le_of_le_one_right (abs_nonneg (p t - q t)) (Real.abs_cos_le_one (u*t))
      have h₂ := mul_le_of_le_one_left (abs_nonneg (Real.cos (u*t) - Real.cos (v*t))) (hq1 t)
      have h₃ := Real.abs_cos_sub_cos_le (u*t) (v*t)
      rw [← sub_mul, abs_mul] at h₃
      have h₄ := mul_le_mul_of_nonneg_left ht' (abs_nonneg (u-v))
      linarith)
  refine hbound.trans_eq ?_
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const]
  · norm_num [a,b]
  · apply Continuous.intervalIntegrable; fun_prop
  · exact continuous_const.intervalIntegrable a b


theorem normalized_overlap_error {v w a b δ : ℝ}
    (hv : 0 < v) (hw : 0 < w)
    (ha : |a| ≤ v)
    (hab : |a - b| ≤ δ) (hvw : |v - w| ≤ δ) :
    |a / v - b / w| ≤ (2 * δ) / w := by
  have ha' : |a / v| ≤ 1 := by
    rw [abs_div, abs_of_pos hv]
    exact (div_le_one hv).2 ha
  have hd : |v - w| * |a / v| ≤ δ :=
    (mul_le_of_le_one_right (abs_nonneg _) ha').trans hvw
  have he : a/v - b/w = ((a-b) - (v-w)*(a/v))/w := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hw]
  exact (div_le_div_iff_of_pos_right hw).2 (by
    have h := abs_sub_le (a - b) 0 ((v-w)*(a/v))
    simp only [sub_zero, zero_sub, abs_neg, abs_mul] at h
    linarith)


theorem montgomery_taylor_phase_error {l T ω : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hT : 2*Real.pi < T) (hgap : |ω| * (Real.log T / (2*Real.pi)) ≤ 100) :
    |ω*(l * Real.log (T / (2*Real.pi))) - 2*Real.pi*(ω*(Real.log T / (2*Real.pi)))| ≤
      200*Real.pi*((1-l) + Real.log (2*Real.pi) / Real.log T) := by
  have hπ : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hπ1 : 1 < 2*Real.pi := by linarith [Real.pi_gt_three]
  have hlog : 0 < Real.log T := Real.log_pos (hπ1.trans hT)
  have hlogπ : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg hπ1.le
  have hc : |ω| * Real.log T ≤ 100*(2*Real.pi) := by
    apply (div_le_iff₀ hπ).1
    simpa [mul_div_assoc] using hgap
  let R := (1-l) + (l * Real.log (2*Real.pi)) / Real.log T
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (sub_nonneg.2 hl.2) (div_nonneg (mul_nonneg hl.1 hlogπ) hlog.le)
  have he : ω*(l*Real.log (T / (2*Real.pi))) -
      2*Real.pi*(ω*(Real.log T / (2*Real.pi))) = -(ω*Real.log T*R) := by
    dsimp [R]
    rw [Real.log_div (ne_of_gt (hπ.trans hT)) hπ.ne']
    field_simp
    ring
  rw [he, abs_neg, abs_mul, abs_mul, abs_of_pos hlog, abs_of_nonneg hR]
  apply (mul_le_mul_of_nonneg_right hc hR).trans
  have hR' : R ≤ (1-l) + Real.log (2*Real.pi) / Real.log T := by
    dsimp [R]
    exact add_le_add (le_refl _) ((div_le_div_iff_of_pos_right hlog).2
      (mul_le_of_le_one_left hlogπ hl.2))
  have he' := mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ 100 * (2*Real.pi))
  exact he'.trans_eq (by ring)


open MeasureTheory

private theorem normalized_cosine_le_one {a b θ : ℝ} (hab : a ≤ b) (p : ℝ → ℝ)
    (hp : Continuous p) (hn : ∀ t ∈ Set.Icc a b, 0 ≤ p t)
    (hd : 0 < ∫ t in a..b, p t) :
    |(∫ t in a..b, p t * Real.cos (θ*t)) / ∫ t in a..b, p t| ≤ 1 := by
  rw [abs_div, abs_of_pos hd]
  apply (div_le_one hd).2
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have h : Continuous fun t : ℝ => |p t * Real.cos (θ*t)| := by fun_prop
  apply intervalIntegral.integral_mono_on (μ := volume) hab (h.intervalIntegrable a b)
    (hp.intervalIntegrable a b)
  intro t ht
  rw [abs_mul, abs_of_nonneg (hn t ht)]
  exact mul_le_of_le_one_right (hn t ht) (Real.abs_cos_le_one _)

private theorem sinc_at_root_positive : 0 < Real.sinc (Real.sqrt 2 / 2) := by
  have hroot : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  have hpositive : 0 < Real.sqrt 2 / 2 := by positivity
  rw [Real.sinc_of_ne_zero hpositive.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpositive (by linarith [Real.pi_gt_three])) hpositive

theorem montgomery_taylor_quantitative_comparison {l L ω x ε : ℝ}
    (hl : l ∈ Set.Icc (0:ℝ) 1) (hL : 2 ≤ L)
    (herr : 2/L + 1-l + |ω*L - 2*Real.pi*x|/2 ≤
      min (Real.sinc (Real.sqrt 2/2)/2) (Real.sinc (Real.sqrt 2/2)*ε)) :
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t/L))) *
      Real.smoothTransition (L/2 - |t|)
    let K := (Real.sinc (Real.pi*x - 1/Real.sqrt 2) +
      Real.sinc (Real.pi*x + 1/Real.sqrt 2)) / (2*Real.sinc (1/Real.sqrt 2))
    K^2/4 ≤ ((∫ t : ℝ, φ t^2 * Real.cos (ω*t)) / ∫ t : ℝ, φ t^2)^2/4 + ε := by
  intro φ K
  let p := fun t : ℝ => (Real.sqrt (Real.cos (Real.sqrt 2 * l * t)) *
    Real.smoothTransition (L*(1/2 - |t|)))^2
  let q := fun t : ℝ => Real.cos (Real.sqrt 2 * t)
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  have hab : a ≤ b := by norm_num [a,b]
  let w := ∫ t in a..b, q t
  let v := ∫ t in a..b, p t
  let pnum := ∫ t in a..b, p t * Real.cos ((ω*L)*t)
  let qnum := ∫ t in a..b, q t * Real.cos ((2*Real.pi*x)*t)
  let δ := 2/L + 1-l + |ω*L - 2*Real.pi*x|/2
  have hLp : 0 < L := by linarith
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hqabs (t : ℝ) : |q t| ≤ 1 := Real.abs_cos_le_one _
  have hqnonneg (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 ≤ q t := by
    have ht' : |t| ≤ (1/2 : ℝ) := abs_le.mpr ht
    have hroot : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
    apply Real.cos_nonneg_of_mem_Icc
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := mul_le_mul hroot ht' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith [Real.pi_gt_three]
  have hw : w = Real.sinc (Real.sqrt 2 / 2) := integral_cos_half _
  have hwpos : 0 < w := hw ▸ sinc_at_root_positive
  have hδ : δ ≤ min (w/2) (w*ε) := hw ▸ herr
  have hweight := rescaled_window_weight_error hl hL
  have hden : |v-w| ≤ δ := by
    have h := cosine_window_numerator_error p q hp hq hqabs 0 0
    simp only [zero_mul, Real.cos_zero, mul_one, sub_self, abs_zero, zero_div,
      add_zero] at h
    exact h.trans (hweight.trans (le_add_of_nonneg_right (by positivity)))
  have hv : 0 < v := by
    have h := (abs_le.mp hden).1
    have h₂ := hδ.trans (min_le_left _ _)
    linarith
  have hnum : |pnum-qnum| ≤ δ :=
    (cosine_window_numerator_error p q hp hq hqabs (ω*L) (2*Real.pi*x)).trans
      (add_le_add hweight (le_refl _))
  have hpbound : |pnum/v| ≤ 1 :=
    normalized_cosine_le_one (θ := ω*L) hab p hp (fun t _ => sq_nonneg _) hv
  have hqbound : |qnum/w| ≤ 1 :=
    normalized_cosine_le_one (θ := 2*Real.pi*x) hab q hq hqnonneg hwpos
  have hpnum : |pnum| ≤ v := by
    have h := hpbound
    rwa [abs_div, abs_of_pos hv, div_le_one hv] at h
  have hdist := normalized_overlap_error hv hwpos hpnum hnum hden
  have hdist' : |qnum/w - pnum/v| ≤ 2*ε := by
    rw [abs_sub_comm]
    refine hdist.trans ((div_le_iff₀ hwpos).2 ?_)
    have h := hδ.trans (min_le_right _ _)
    nlinarith
  have hsum : |qnum/w + pnum/v| ≤ 2 := by
    exact (abs_add_le _ _).trans (by linarith [hpbound,hqbound])
  have hsq : (qnum/w)^2-(pnum/v)^2 ≤ 4*ε := by
    calc
      _ ≤ |(qnum/w)^2-(pnum/v)^2| := le_abs_self _
      _ = |qnum/w - pnum/v| * |qnum/w + pnum/v| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := by nlinarith [mul_le_mul hdist' hsum (abs_nonneg _) (by linarith [abs_nonneg (qnum/w-pnum/v)])]
  have hK : K = qnum/w := by
    have hroot : Real.sqrt 2/2 = 1/Real.sqrt 2 := by
      have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have hn : qnum = (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) +
        Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) / 2 :=
      montgomery_taylor_sinc_numerator x
    rw [hn, hw, hroot]
    dsimp [K]
    ring
  have hO : (∫ t : ℝ, φ t^2 * Real.cos (ω*t)) / ∫ t : ℝ, φ t^2 = pnum/v := by
    have hh := rescale_window_overlap hLp l (0 : ℝ)
    simp only [zero_mul, Real.cos_zero, mul_one] at hh
    rw [rescale_window_overlap hLp l ω, hh]
    change (L*pnum)/(L*v) = pnum/v
    field_simp
  rw [hK,hO]
  linarith


open Filter
open scoped Topology

theorem montgomery_taylor_kernel_uniform_limit :
    ∀ ε > 0, ∃ l0 ∈ Set.Ioo (0:ℝ) 1, ∀ l ∈ Set.Ioo l0 1, ∀ᶠ T : ℝ in atTop,
      let L := l*Real.log (T/(2*Real.pi))
      let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2*l*(t/L))) *
        Real.smoothTransition (L/2 - |t|)
      let K := fun x : ℝ => (Real.sinc (Real.pi*x - 1/Real.sqrt 2) +
        Real.sinc (Real.pi*x + 1/Real.sqrt 2)) / (2*Real.sinc (1/Real.sqrt 2))
      ∀ ω : ℝ, |ω| *(Real.log T/(2*Real.pi)) ≤ 100 →
        K (ω*(Real.log T/(2*Real.pi)))^2/4 ≤
          ((∫ t : ℝ, φ t^2 * Real.cos (ω*t)) / ∫ t : ℝ, φ t^2)^2/4 + ε := by
  intro ε hε
  let w := Real.sinc (Real.sqrt 2/2)
  have hw : 0 < w := sinc_at_root_positive
  let e := min (w/2) (w*ε)
  have he : 0 < e := lt_min (by positivity) (mul_pos hw hε)
  let η := e/(2+200*Real.pi)
  have hπ := Real.pi_pos
  have hη : 0 < η := by dsimp [η]; positivity
  let l0 : ℝ := max (1/2) (1-η)
  have hl0 : l0 ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ) < 1/2).trans_le (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
  refine ⟨l0, hl0, fun l hl => ?_⟩
  have hlpos : 0 < l := hl0.1.trans hl.1
  have hlsmall : 1-l ≤ η := by
    have h := (le_max_right (1/2 : ℝ) (1-η)).trans hl.1.le
    linarith
  have hl' : l ∈ Set.Icc (0:ℝ) 1 := ⟨hlpos.le, hl.2.le⟩
  let C := max 2 (2/η)
  let D := Real.log (2*Real.pi)
  filter_upwards [eventually_gt_atTop (2*Real.pi),
    Real.tendsto_log_atTop.eventually_ge_atTop (C/l+D),
    Real.tendsto_log_atTop.eventually_ge_atTop (D/η)] with T hT hTL hTlog
  have hTpos : 0 < T := (mul_pos (by norm_num) hπ).trans hT
  have hπ1 : 1 < 2*Real.pi := by linarith [Real.pi_gt_three]
  have hlogpos : 0 < Real.log T := Real.log_pos (hπ1.trans hT)
  let L := l * Real.log (T/(2*Real.pi))
  have hL : C ≤ L := by
    have hlog : C/l ≤ Real.log T - D := by linarith
    have h := (div_le_iff₀ hlpos).1 hlog
    dsimp [L,D] at *
    rw [Real.log_div hTpos.ne' (by positivity)]
    linarith
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLη : 2/L ≤ η := by
    have h := (div_le_iff₀ hη).1 ((le_max_right (2:ℝ) (2/η)).trans hL)
    apply (div_le_iff₀ (by linarith : 0 < L)).2
    simpa [mul_comm] using h
  have hlogη : D/Real.log T ≤ η := by
    have h := (div_le_iff₀ hη).1 hTlog
    apply (div_le_iff₀ hlogpos).2
    simpa [mul_comm] using h
  dsimp only
  intro ω hω
  have hphase := montgomery_taylor_phase_error hl' hT hω
  have heq : η*(2+200*Real.pi) = e := by dsimp [η]; field_simp
  have hr : 2 / L + 1 - l +
      |ω*L - 2*Real.pi*(ω*(Real.log T/(2*Real.pi)))|/2 ≤ e := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hlsmall hlogη)
      (by positivity : 0 ≤ 200*Real.pi)
    change |ω*L - 2*Real.pi*(ω*(Real.log T/(2*Real.pi)))| ≤
      200*Real.pi*((1-l)+D/Real.log T) at hphase
    nlinarith [hphase.trans h, heq, hLη, hlsmall]
  exact montgomery_taylor_quantitative_comparison hl' hL2 hr

end WindowLimit

namespace OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1

open MeasureTheory
open scoped ComplexConjugate

private theorem zeta_window_even (l L : ℝ) :
    Function.Even (fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)) := by
  intro t
  have h : Real.sqrt 2 * l * (-t / L) = -(Real.sqrt 2 * l * (t / L)) := by ring
  simp [h, Real.cos_neg]

private theorem reflection_of_even_window (φ : ℝ → ℝ) (heven : Function.Even φ)
    (r ω : ℝ) (z : ℂ) :
    let u := fun (w : ℂ) => (∫ t : ℝ, (φ t : ℂ) *
      Complex.exp ((w - 1/2 - Complex.I * (ω : ℂ)) * (t : ℂ))) / (r : ℂ)
    u (1 - conj z) = conj (u z) := by
  dsimp only
  rw [map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  let g := fun t : ℝ => conj ((φ t : ℂ) *
    Complex.exp ((z - 1/2 - Complex.I * (ω : ℂ)) * (t : ℂ)))
  calc
    _ = ∫ t : ℝ, g (-t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [g]
      rw [heven t, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
      ring
    _ = ∫ t : ℝ, g t := integral_neg_eq_self g volume


open MeasureTheory

private theorem finite_fourier_bessel {a b : ℝ} (hab : a < b)
    (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Set.Ioc a b)))
    (s : Finset ℤ) :
    (∑ k ∈ s, ‖fourierCoeffOn hab f k‖ ^ 2) ≤
      (b - a)⁻¹ • ∫ x in a..b, ‖f x‖ ^ 2 := by
  have h := hasSum_sq_fourierCoeffOn hab hf
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum s (fun k _ => sq_nonneg _)

private theorem gram_defect_bound {kernel trunc d₁ d₂ : ℝ}
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (h₂' : d₂ ≤ 1)
    (herr : (kernel - trunc)^2 ≤ d₁ * d₂) :
    kernel^2 / 4 ≤ trunc^2 + (d₁ + d₂) / 2 := by
  have hmul := mul_le_mul_of_nonneg_left h₂' h₁
  nlinarith [sq_nonneg (kernel - 2 * trunc), sq_nonneg trunc]


private theorem normalized_bessel {a b : ℝ} (hab : a < b)
    (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Set.Ioc a b)))
    (s : Finset ℤ) :
    ∑ k ∈ s, ((fourierCoeffOn hab f k).re /
        Real.sqrt ((b - a)⁻¹ • ∫ x in a..b, ‖f x‖ ^ 2)) ^ 2 ≤ 1 := by
  let energy : ℝ := (b - a)⁻¹ • ∫ x in a..b, ‖f x‖ ^ 2
  have hbessel := finite_fourier_bessel hab f hf s
  change _ ≤ energy at hbessel
  change (∑ k ∈ s, ((fourierCoeffOn hab f k).re / Real.sqrt energy)^2) ≤ 1
  have henergy := le_trans (Finset.sum_nonneg fun k (_ : k ∈ s) =>
    sq_nonneg ‖fourierCoeffOn hab f k‖) hbessel
  rcases henergy.eq_or_lt with hz | hp
  · simp [← hz]
  · have hsum : (∑ k ∈ s, (fourierCoeffOn hab f k).re ^ 2) ≤ energy :=
      le_trans (Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2 |>.trans_eq' (sq_abs _)) hbessel
    simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt hp.le]
    exact (div_le_one hp).2 hsum


private theorem window_bessel {L : ℝ} (hL : 0 < L) (φ : ℝ → ℝ)
    (hc : Continuous φ) (hs : Function.support φ ⊆ Set.Ioc (-L/2) (L/2))
    (ω : ℝ) (s : Finset ℤ) :
    (∑ k ∈ s, (((∫ t : ℝ, (φ t : ℂ) *
      Complex.exp (Complex.I * (↑(ω - k * (2 * Real.pi / L)) : ℂ) * t)) /
        (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)).re) ^ 2) ≤ 1 := by
  let a : ℝ := -L/2
  let b : ℝ := L/2
  have hab : a < b := by dsimp [a,b]; linarith
  have hlen : b - a = L := by dsimp [a,b]; ring
  let f : ℝ → ℂ := fun t => (φ t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * t)
  have hfc : Continuous f := by fun_prop
  have hfs : Function.support f ⊆ Set.Ioc a b := by
    intro t ht
    apply hs
    contrapose! ht
    simp [f, Function.notMem_support.mp ht]
  have hfs' : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hfs.trans Set.Ioc_subset_Icc_self)
  have hf := hfc.memLp_of_hasCompactSupport (μ := volume.restrict (Set.Ioc a b)) (p := 2) hfs'
  have heq : (fun t => ‖f t‖ ^ 2) = (fun t => φ t ^ 2) := by
    funext t
    simp only [f, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp [sq_abs]
  have he : (∫ x in a..b, ‖f x‖ ^ 2) = ∫ t : ℝ, φ t ^ 2 := by
    rw [heq, intervalIntegral.integral_eq_integral_of_support_subset]
    intro t ht
    apply hs
    contrapose! ht
    simp [Function.notMem_support.mp ht]
  have hcoef (k : ℤ) :
      fourierCoeffOn hab f k = (L⁻¹ : ℝ) • ∫ t : ℝ, (φ t : ℂ) *
        Complex.exp (Complex.I * (↑(ω - k * (2 * Real.pi / L)) : ℂ) * t) := by
    rw [fourierCoeffOn_eq_integral, hlen, one_div]
    congr 1
    rw [← intervalIntegral.integral_eq_integral_of_support_subset]
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [fourier_coe_apply, smul_eq_mul]
      dsimp only [f]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · intro t ht
      apply hs
      contrapose! ht
      simp [Function.notMem_support.mp ht]
  have h := normalized_bessel hab f hf s
  simp only [hcoef, hlen, he, smul_eq_mul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [Complex.div_ofReal_re]
  rw [Real.sqrt_mul hL.le, Real.sqrt_mul (inv_nonneg.mpr hL.le), Real.sqrt_inv]
  have hl : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  have hsq : (Real.sqrt L)^2 = L := Real.sq_sqrt hL.le
  rw [← hsq]
  field_simp
  rw [Real.sqrt_sq (Real.sqrt_nonneg L)]
  ring


private theorem montgomery_taylor_window_norm {L : ℝ} (hL : 0 < L) (l T γ : ℝ) (d : ℕ) :
    let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
      Real.smoothTransition (L / 2 - |t|)
    let u := fun (z : ℂ) (k : Fin d) =>
      (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 -
        Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
          (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
    ∑ k : Fin d, (u (1 / 2 + Complex.I * γ) k).re ^ 2 ≤ 1 := by
  intro φ u
  have hc : Continuous φ := by dsimp [φ]; fun_prop
  have hs : Function.support φ ⊆ Set.Ioc (-L/2) (L/2) := by
    intro t ht
    have h : |t| < L/2 := by
      by_contra! hn
      exact ht (by simp [φ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn)])
    exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
  let e : Fin d ↪ ℤ :=
    ⟨fun k => k.val, fun i j hij => Fin.ext (Int.ofNat_inj.mp hij)⟩
  have hb := window_bessel hL φ hc hs (γ - T) (Finset.univ.map e)
  rw [Finset.sum_map] at hb
  convert hb using 1
  apply Finset.sum_congr rfl
  intro k _
  have he : ((e k : ℤ) : ℝ) = (k : ℝ) := by
    change ((k.val : ℤ) : ℝ) = (k.val : ℝ)
    exact Int.cast_natCast _
  simp only [u, he]
  congr 5
  funext t
  congr 2
  push_cast
  ring


open Filter
open scoped Topology

private noncomputable def window (l L t : ℝ) : ℝ :=
  Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
    Real.smoothTransition (L / 2 - |t|)

private noncomputable def K (x : ℝ) : ℝ :=
  (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
    (2 * Real.sinc (1 / Real.sqrt 2))

private noncomputable def overlap (l L ω : ℝ) : ℝ :=
  (∫ t : ℝ, window l L t ^ 2 * Real.cos (ω * t)) / ∫ t : ℝ, window l L t ^ 2

private noncomputable def column (l L T γ : ℝ) {d : ℕ} (k : Fin d) : ℝ :=
  ((∫ t : ℝ, (window l L t : ℂ) *
    Complex.exp (((1 / 2 + Complex.I * γ) - 1 / 2 -
        Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
     (Real.sqrt (L * ∫ t : ℝ, window l L t ^ 2) : ℂ)).re

/-- Squared error of the truncated Fourier Gram sum, bounded by the product of the two
unobserved column masses. The comparison kernel is the exact finite-window overlap. -/
private def H1 : Prop :=
  ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ T > 2 * Real.pi,
    let L := l * Real.log (T / (2 * Real.pi))
    let d := ⌊L * T / (2 * Real.pi)⌋₊
    ∀ γ₁ γ₂ : ℝ,
      (overlap l L (γ₁ - γ₂) -
        ∑ k : Fin d, column l L T γ₁ k * column l L T γ₂ k)^2 ≤
        (1 - ∑ k : Fin d, (column l L T γ₁ k)^2) *
        (1 - ∑ k : Fin d, (column l L T γ₂ k)^2)

/-- Uniform convergence of the squared, normalized finite-window overlap on the
prescribed interval of scaled gaps. -/
private def H2 : Prop :=
  ∀ ε > 0, ∃ l0 ∈ Set.Ioo (0 : ℝ) 1, ∀ l ∈ Set.Ioo l0 1, ∀ᶠ T : ℝ in atTop,
    let L := l * Real.log (T / (2 * Real.pi))
    ∀ ω : ℝ, |ω| * (Real.log T / (2 * Real.pi)) ≤ 100 →
      K (ω * (Real.log T / (2 * Real.pi)))^2 / 4 ≤ (overlap l L ω)^2 / 4 + ε

set_option maxHeartbeats 1500000 in
private theorem assemble : H1 → H2 →
    OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1.H1 := by
  intro hTail hLimit ε hε
  obtain ⟨l0, hl0, hlim⟩ := hLimit ε hε
  refine ⟨l0, hl0, fun l hl => ?_⟩
  have hl' : l ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl0.1.trans hl.1, hl.2⟩
  filter_upwards [hlim l hl, eventually_gt_atTop (2 * Real.pi)] with T hlimT hT
  have hL : 0 < l * Real.log (T / (2 * Real.pi)) :=
    mul_pos hl'.1 (Real.log_pos ((one_lt_div (mul_pos (by norm_num) Real.pi_pos)).2 hT))
  let L := l * Real.log (T / (2 * Real.pi))
  let d := ⌊L * T / (2 * Real.pi)⌋₊
  change _ ∧ _ ∧ _
  refine ⟨?_, fun γ => montgomery_taylor_window_norm hL l T γ d, ?_⟩
  · intro z k
    have hr := reflection_of_even_window (window l L) (zeta_window_even l L)
      (Real.sqrt (L * ∫ t : ℝ, window l L t ^ 2))
      (T + (k : ℝ) * (2 * Real.pi / L)) z
    dsimp only at hr
    push_cast at hr
    exact hr
  · intro γ₁ γ₂ hgap
    have hn (γ : ℝ) : (∑ k : Fin d, (column l L T γ k)^2) ≤ 1 :=
      montgomery_taylor_window_norm hL l T γ d
    have hd₁ : 0 ≤ 1 - ∑ k : Fin d, (column l L T γ₁ k)^2 := sub_nonneg.mpr (hn γ₁)
    have hd₂ : 0 ≤ 1 - ∑ k : Fin d, (column l L T γ₂ k)^2 := sub_nonneg.mpr (hn γ₂)
    have hd₂' : 1 - ∑ k : Fin d, (column l L T γ₂ k)^2 ≤ 1 :=
      sub_le_self _ (Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hp := gram_defect_bound hd₁ hd₂ hd₂' (hTail l hl' T hT γ₁ γ₂)
    have hq := add_le_add hp (le_refl ε)
    exact (hlimT (γ₁ - γ₂) hgap).trans hq

end OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1
namespace OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1

private theorem tail_proof : H1 := by
  intro l hl T hT
  let L := l * Real.log (T / (2 * Real.pi))
  have hL : 0 < L := mul_pos hl.1
    (Real.log_pos ((one_lt_div (mul_pos (by norm_num) Real.pi_pos)).2 hT))
  dsimp only
  intro γ₁ γ₂
  exact WindowTail.montgomery_taylor_tail hL l T γ₁ γ₂ ⌊L*T/(2*Real.pi)⌋₊

private theorem limit_proof : H2 :=
  WindowLimit.montgomery_taylor_kernel_uniform_limit

end OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1.H1 :=
  OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1.assemble OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1.tail_proof
    OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1.limit_proof
