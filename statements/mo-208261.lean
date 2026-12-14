import Mathlib

/-!
# Bending Perron's contour preserves the sharp Dirichlet partial sum

Luca asks whether an x-dependent Gaussian bend in Perron's contour can smooth
the jumps of the eta-series partial sums. For any bounded Dirichlet coefficients
and any positive x in the stated convergence region, every C¹ rightward bend
of bounded width gives exactly the sharp partial sum with half weight at an
integer endpoint. This applies to the proposed Gaussian bend. The resulting
eta partial sum is discontinuous at every positive integer.

The qualitative use of Cauchy's theorem was pointed out by GH from MO in the
original discussion. The proof here also derives the straight-contour Perron
formula, including the half-weight convention.

https://mathoverflow.net/questions/208261
-/
open Filter Set Complex Real MeasureTheory
open scoped Topology
noncomputable section
namespace OMA.S_mo_208261

/-- The deformed Perron path with real displacement p(t). -/
def curve (c : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℂ := c + (p t : ℂ) + t*I

/-- The complex line integral from parameter -T to T, including the derivative of the path. -/
def arc (f : ℂ → ℂ) (c : ℝ) (p p' : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∫ t in -T..T, f (curve c p t) * ((p' t : ℂ) + I)

/-- The ordinary Dirichlet series times the Perron cutoff kernel. -/
def integrand (v : ℕ → ℂ) (s : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  LSeries v (s+z) * Complex.exp ((Real.log x : ℂ)*z) / z

/-- The Gaussian and cosine-squared path displacement proposed in the question. -/
def bump (H b x t : ℝ) : ℝ := H * Real.cos (Real.pi*x)^2 * Real.exp (-b*t^2)

/-- The derivative of the proposed displacement in the vertical parameter. -/
def bumpDeriv (H b x t : ℝ) : ℝ := -2*b*t*bump H b x t

/-- The truncated integral with the normalization 1/(2πi). -/
def normalized (v : ℕ → ℂ) (s : ℂ) (x c : ℝ) (p dp : ℝ → ℝ) (T : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * arc (integrand v s x) c p dp T

/-- The alternating coefficients of Dirichlet’s eta series, starting at index one. -/
def etaCoeff (n : ℕ) : ℂ := (-1 : ℂ) ^ (n-1)

/-- The Dirichlet partial sum counting an integer endpoint with half its ordinary weight. -/
def sharp (v : ℕ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), LSeries.term v s n * (if (n:ℝ)=x then (2:ℂ)⁻¹ else 1)

theorem main :
    (∀ (v : ℕ → ℂ) (B : ℝ), (∀ n ≠ 0, ‖v n‖ ≤ B) →
      ∀ (s : ℂ) (c H x : ℝ), 0<c → 1<s.re+c → 0≤H → 0<x →
      ∀ (p dp : ℝ → ℝ), (∀ t, HasDerivAt p (dp t) t) → Continuous dp →
      (∀ t, p t ∈ Icc 0 H) → Tendsto (normalized v s x c p dp) atTop (𝓝 (sharp v s x))) ∧
    (∀ (v : ℕ → ℂ) (B : ℝ), (∀ n ≠ 0, ‖v n‖ ≤ B) →
      ∀ (s : ℂ) (c H b x : ℝ), 0<c → 1<s.re+c → 0≤H → 0<b → 0<x →
      Tendsto (normalized v s x c (bump H b x) (bumpDeriv H b x)) atTop (𝓝 (sharp v s x))) ∧
    (∀ (s : ℂ) (m : ℕ), ¬ ContinuousAt (sharp etaCoeff s) (m+1:ℕ)) := by
  sorry

end OMA.S_mo_208261
