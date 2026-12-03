import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H2_R1
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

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
def H1 : Prop :=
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
def H2 : Prop :=
  ∀ ε > 0, ∃ l0 ∈ Set.Ioo (0 : ℝ) 1, ∀ l ∈ Set.Ioo l0 1, ∀ᶠ T : ℝ in atTop,
    let L := l * Real.log (T / (2 * Real.pi))
    ∀ ω : ℝ, |ω| * (Real.log T / (2 * Real.pi)) ≤ 100 →
      K (ω * (Real.log T / (2 * Real.pi)))^2 / 4 ≤ (overlap l L ω)^2 / 4 + ε

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 →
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
