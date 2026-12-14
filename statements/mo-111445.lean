import Mathlib

/-!
# Optimal approximation by Fourier transforms supported in a fixed input interval

Source: https://mathoverflow.net/questions/111445

For ordinary Lebesgue L², truncate the inverse Fourier transform to [-R,R].
The error is precisely the L² norm of the discarded tail. For compactly
supported C¹ targets it is at most the derivative L² norm divided by
2πR. The same optimum holds if complex measures on the band are allowed.
An admissible measure whose transform has finite error must have an L²
transform. The proof tests it against smooth functions to show that its
inverse L² transform is supported on the band.

For exp(-t) dt on t > 0, the infimum is zero at every R > 0 for every
weighted L² target. For a continuous compactly supported target, this
infimum is attained exactly when the target vanishes on the measured
half-line. Allowing finite measures gives the same conclusion. The
measure formulation permits an integrable complex density relative to a
positive reference measure, including point masses.

For a general finite measure, the orthogonal complement of the closure
of the attainable Fourier transforms consists of the densities whose
Fourier transform against that measure vanishes almost everywhere on the
band. Orthogonal projection gives both the infimal error and the precise
attainment criterion. The transform convention is exp(-2πist).
-/

noncomputable section
open Set Filter MeasureTheory Complex FourierTransform ContinuousLinearMap
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace OMA.S_mo_111445

abbrev Signal : Type := Lp ℂ 2 (volume : Measure ℝ)

def timeCut (R : ℝ) (v : Signal) : Signal :=
  ((Lp.memLp v).indicator (s:=Icc (-R) R) measurableSet_Icc).toLp _

def laplace {μ : Measure ℝ} (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t, Complex.exp (z * (t:ℂ)) * g t ∂μ

def exponentialWeight : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)))

def freq (s : ℝ) : ℂ := ((2*Real.pi*s:ℝ):ℂ)*Complex.I

abbrev Input : Type := Lp ℂ 1 (volume : Measure ℝ)

abbrev Weighted : Type := Lp ℂ 2 exponentialWeight

def band (R : ℝ) : Submodule ℂ Input where
  carrier := {f | ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc (-R) R → f t = 0}
  zero_mem' := by filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)] with t ht _ using ht
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg,Lp.coeFn_add f g] with t h1 h2 he ht
    rw [he]; simp [h1 ht,h2 ht]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf,Lp.coeFn_smul c f] with t h he ht
    rw [he]; simp [h ht]

def signalOf (f : ℝ → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) : Signal :=
  (hc.memLp_of_hasCompactSupport (p:=2) hs (μ:=volume)).toLp f

def finiteFourier (μ : Measure ℝ) [IsFiniteMeasure μ] : Input →L[ℂ] Lp ℂ 2 μ :=
  (BoundedContinuousFunction.toLp 2 μ ℂ).comp (Real.Lp.fourierTransformCLM ℝ ℂ)

theorem main :
    (∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ),
    let S := (band R).map (finiteFourier μ).toLinearMap
    let U := S.topologicalClosure
    (∀ g : Lp ℂ 2 μ, g ∈ Uᗮ ↔
      (fun s => laplace (μ:=μ) (⇑g) (freq s)) =ᵐ[volume.restrict (Icc (-R) R)] (fun _ => 0)) ∧
    (∀ y : Lp ℂ 2 μ, Metric.infDist y (S : Set (Lp ℂ 2 μ)) = ‖y-U.starProjection y‖ ∧
      ∀ v ∈ S, ‖y-v‖ = Metric.infDist y (S : Set (Lp ℂ 2 μ)) ↔ v = U.starProjection y)) ∧
    (∀ (R : ℝ) (f : Signal),
    let h : Signal := 𝓕⁻ f
    let w : ℝ → ℂ := (Icc (-R) R).indicator (⇑h)
    let g := timeCut R h
    Integrable w ∧ Function.support w ⊆ Icc (-R) R ∧
      (⇑(𝓕 g : Signal) =ᵐ[volume] 𝓕 w) ∧ ‖f-𝓕 g‖ = ‖h-g‖ ∧
      ∀ (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ), Integrable a μ →
        (∀ᵐ s ∂μ, s ∉ Icc (-R) R → a s = 0) →
        ∀ v : Signal, (⇑v =ᵐ[volume] fun t => laplace (μ:=μ) a (-freq t)) →
          ‖f-𝓕 g‖ ≤ ‖f-v‖) ∧
    (∀ (f : ℝ → ℂ) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (R : ℝ) (hr : 0 < R),
    let h : Signal := 𝓕⁻ (signalOf f hc.continuous hs)
    ‖h - timeCut R h‖ ≤ (1/(2*Real.pi*R)) *
      ‖signalOf (deriv f) (hc.continuous_deriv le_rfl) hs.deriv‖) ∧
    (∀ (R : ℝ) (hr : 0 < R) (y : Weighted) (ε : ℝ) (he : 0 < ε),
    ∃ (w : ℝ → ℂ) (v : Weighted), Integrable w ∧ Function.support w ⊆ Icc (-R) R ∧
      (⇑v =ᵐ[exponentialWeight] 𝓕 w) ∧ ‖y-v‖ < ε) ∧
    (∀ (f : ℝ → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (R : ℝ) (hR : 0 < R),
    (∃ w : ℝ → ℂ, Integrable w ∧ Function.support w ⊆ Icc (-R) R ∧
      f =ᵐ[exponentialWeight] 𝓕 w) ↔ ∀ t : ℝ, 0 < t → f t = 0) ∧
    (∀ (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    {μ : Measure ℝ} (g : ℝ → ℂ) (hg : Integrable g μ) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ t ∂μ, |t| > R → g t = 0)
    (eq : f =ᵐ[exponentialWeight] fun t => laplace (μ:=μ) g (-freq t)),
    ∀ t : ℝ, 0 < t → f t = 0) := by
  sorry

end OMA.S_mo_111445
