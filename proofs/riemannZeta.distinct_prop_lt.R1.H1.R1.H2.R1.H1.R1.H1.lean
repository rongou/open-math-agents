import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59f7d499cd7264b30c006045482df8e6be9e69e/proofs/riemannZeta.distinct_prop_lt.R1.H1.R1.H2.R1.H1.lean (author @BigBastid)
-- The parent proof's `WindowTail` and `WindowLimit` sections are copied below (its inlined copy of this
-- reduction is left out, since it is imported); lemmas the step does not use are left out.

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

open MeasureTheory

open MeasureTheory

open MeasureTheory

open MeasureTheory

open Filter
open scoped Topology

end WindowLimit

/-- The step: the parent's `tail_proof`, i.e. `WindowTail.montgomery_taylor_tail` at `d = ⌊L T / 2π⌋`. -/
theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro l hl T hT
  let L := l * Real.log (T / (2 * Real.pi))
  have hL : 0 < L := mul_pos hl.1
    (Real.log_pos ((one_lt_div (mul_pos (by norm_num) Real.pi_pos)).2 hT))
  dsimp only
  intro γ₁ γ₂
  exact WindowTail.montgomery_taylor_tail hL l T γ₁ γ₂ ⌊L*T/(2*Real.pi)⌋₊

