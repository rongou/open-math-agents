import Mathlib

/-!
# Recovering support and distance from real Fourier data

In ordinary Schwartz distributional Fourier theory, let f represent the
Fourier transform of T on compactly supported smooth tests. For a window b
centered at x, test real frequencies by convolution with the inverse Fourier
transform of b. The point x lies outside the support precisely when some
window passes. The exact extended distance is the supremum of all passing
inner radii, with value infinity for an empty support.

The expanding-cutoff test uses only ordinary bounded-region integrals of f.
It applies to every continuous representative, including the real-analytic,
non-entire case posed in the question. If f has polynomial growth, a single
ordinary integral for each point of any dense frequency set suffices.
Here the beta quotient in the question is illustrative. The criterion
applies whenever the supplied data represent a tempered Fourier transform.

Original question by Appliqué
https://mathoverflow.net/questions/155074/fourier-transform-and-support-of-a-distribution
-/
noncomputable section
open scoped SchwartzMap FourierTransform ENNReal Topology
open Set Metric Function Distribution FourierTransform MeasureTheory Filter

namespace OMA.S_mo_155074

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The known frequency kernel for a compact plateau window. -/
def windowKernel {n : ℕ} {x : Space n} (b : ContDiffBump x) : 𝓢(Space n, ℂ) :=
  𝓕⁻ ((b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff))

/-- Convolve a frequency test with the window kernel, entirely on the real frequency space. -/
def filtered {n : ℕ} {x : Space n} (b : ContDiffBump x) (v : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (windowKernel b) v

/-- A successful window test on the supplied frequency data. -/
def passes {n : ℕ} (F : 𝓢'(Space n, ℂ)) {x : Space n} (b : ContDiffBump x) : Prop :=
  ∀ v : 𝓢(Space n, ℂ), F (filtered b v) = 0

def weight {n : ℕ} (k : ℕ) (z : Space n) : ℝ := (1+‖z‖)^k

/-- Scalar response at one real frequency. -/
def response {n : ℕ} (f : Space n → ℂ) {x : Space n} (b : ContDiffBump x) (η : Space n) : ℂ :=
  ∫ z, f (z + η) * windowKernel b z

def baseWindow (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1,2,by norm_num,by norm_num⟩

def scale (n : ℕ) (j : ℕ) : Space n →L[ℝ] Space n :=
  ((j:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ (Space n)

def frequencyCutoff {n : ℕ} (j : ℕ) (z : Space n) : ℝ :=
  baseWindow n (scale n j z)

/-- Integrals on expanding bounded frequency regions characterize a successful window.
Only real-frequency values of the given function enter this test. -/
def limitTest {n : ℕ} (f : Space n → ℂ) {x : Space n} (b : ContDiffBump x) : Prop :=
  ∀ v : 𝓢(Space n, ℂ), Tendsto
    (fun j : ℕ ↦ ∫ ξ, f ξ * (frequencyCutoff j ξ • filtered b v ξ)) atTop (𝓝 0)

theorem main :
    ∀ (n : ℕ) (T : 𝓢'(Space n, ℂ)) (x : Space n),
      (x ∉ dsupport T ↔ ∃ b : ContDiffBump x, passes (𝓕 T) b) ∧
      (infEDist x (dsupport T) =
        ⨆ (b : ContDiffBump x) (_ : passes (𝓕 T) b), ENNReal.ofReal b.rIn) ∧
      ∀ f : Space n → ℂ, Continuous f →
        (∀ v : 𝓢(Space n, ℂ), HasCompactSupport v → (𝓕 T) v = ∫ ξ, f ξ * v ξ) →
        (x ∉ dsupport T ↔ ∃ b : ContDiffBump x, limitTest f b) ∧
        (infEDist x (dsupport T) =
          ⨆ (b : ContDiffBump x) (_ : limitTest f b), ENNReal.ofReal b.rIn) ∧
        ((∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * weight k z) →
          ∀ D : Set (Space n), Dense D →
            (x ∉ dsupport T ↔ ∃ b : ContDiffBump x, ∀ η ∈ D, response f b η = 0) ∧
            (infEDist x (dsupport T) =
              ⨆ (b : ContDiffBump x) (_ : ∀ η ∈ D, response f b η = 0), ENNReal.ofReal b.rIn)) := by
  sorry

end OMA.S_mo_155074
