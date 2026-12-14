import Mathlib

/-!
# When the distributional Fourier transform of a function is a function

Given a locally integrable function f defining a tempered distribution on
Euclidean space, its transform can be singular. On each ball, apply a smooth
frequency window and evaluate the resulting observations by ordinary integrals
of f over expanding bounded regions. The transform is locally integrable
exactly when each window admits a square-integrable weight b for which the
absolute value of every observation is bounded by a constant times ‖b v‖₂
for the corresponding Schwartz probe v.

The second criterion constructs a single candidate from f by shrinking
normalized smooth averages. It specifies the weight on each ball as the
square root of the magnitude of that candidate times the window. The
candidate recovers the Fourier density at almost every point whenever the
transform is a function. No global absolute growth bound on f is required.

Source question by user141240 (MathOverflow)
https://mathoverflow.net/questions/413890/is-there-a-characterization-of-tempered-functions-whose-fourier-transforms-are-a
-/
noncomputable section
open scoped SchwartzMap FourierTransform ENNReal Topology InnerProductSpace ComplexConjugate
open Set Metric Function Distribution FourierTransform MeasureTheory Filter

namespace OMA.S_mo_413890

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def baseWindow (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1,2,by norm_num,by norm_num⟩

def scale (n : ℕ) (j : ℕ) : Space n →L[ℝ] Space n :=
  ((j:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ (Space n)

def frequencyCutoff {n : ℕ} (j : ℕ) (z : Space n) : ℝ :=
  baseWindow n (scale n j z)

def cutTest {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (frequencyCutoff j) v

/-- A normalized smooth averaging kernel whose radius goes to zero. -/
def narrow (n j : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨(1 / ((j:ℝ)+1)) / 2, 1 / ((j:ℝ)+1), by positivity, by
    have : 0 < 1 / ((j:ℝ)+1) := by positivity
    linarith⟩

def windowValue {n : ℕ} (j : ℕ) (y ξ : Space n) : ℂ :=
  ((narrow n j).normed volume (y - ξ) : ℝ)

def window {n : ℕ} (j : ℕ) (y : Space n) : 𝓢(Space n, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := windowValue j y) (by
    have h := ((narrow n j).hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft y)
    exact h.comp_left (g := Complex.ofReal) (by simp)) (by
    exact Complex.ofRealCLM.contDiff.comp ((narrow n j).contDiff_normed.comp (contDiff_const.sub contDiff_id)))

/-- Ordinary real-space integrals over bounded regions. -/
def reading {n : ℕ} (f : Space n → ℂ) (v : 𝓢(Space n, ℂ)) (m : ℕ) : ℂ :=
  ∫ x, f x * (frequencyCutoff m x • (𝓕 v : 𝓢(Space n, ℂ)) x)

/-- Smoothed values and then the distinguished pointwise candidate for the spectral density. -/
def sample {n : ℕ} (f : Space n → ℂ) (j : ℕ) (y : Space n) : ℂ :=
  atTop.limUnder (reading f (window j y))

def recovered {n : ℕ} (f : Space n → ℂ) (y : Space n) : ℂ :=
  atTop.limUnder (fun j ↦ sample f j y)

def represents {n : ℕ} (T : 𝓢'(Space n, ℂ)) (f : Space n → ℂ) : Prop :=
  ∀ v : 𝓢(Space n, ℂ), HasCompactSupport v → T v = ∫ x, f x * v x

def rootWeight {n : ℕ} (q : Space n → ℂ) (x : Space n) : ℂ :=
  (Real.sqrt ‖q x‖ : ℝ)

def band {n : ℕ} (R : ℕ) (g : Space n → ℂ) (x : Space n) : ℂ :=
  frequencyCutoff R x • g x

def energy {n : ℕ} (b : Space n → ℂ) (v : 𝓢(Space n, ℂ)) : ℝ :=
  (eLpNorm (fun x ↦ b x * v x) 2 volume).toReal

def observation {n : ℕ} (f : Space n → ℂ) (R : ℕ) (v : 𝓢(Space n, ℂ)) : ℂ :=
  atTop.limUnder (reading f (cutTest R v))

def passesBound {n : ℕ} (f : Space n → ℂ) (R : ℕ) (b : Space n → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v : 𝓢(Space n, ℂ), ‖observation f R v‖ ≤ C * energy b v

theorem main :
    ∀ (n : ℕ) (T : 𝓢'(Space n, ℂ)) (f : Space n → ℂ), LocallyIntegrable f volume →
      represents T f →
      let regular := ∃ g : Space n → ℂ, LocallyIntegrable g volume ∧ represents (𝓕 T) g
      (regular ↔ ∀ R : ℕ, ∃ b : Space n → ℂ, MemLp b 2 volume ∧ passesBound f R b) ∧
      (regular ↔ LocallyIntegrable (recovered f) volume ∧
        ∀ R : ℕ, passesBound f R (rootWeight (band R (recovered f)))) ∧
      (∀ g : Space n → ℂ, LocallyIntegrable g volume → represents (𝓕 T) g →
        ∀ᵐ y ∂volume, Tendsto (fun j ↦ sample f j y) atTop (𝓝 (g y)) ∧ recovered f y = g y) := by
  sorry

end OMA.S_mo_413890
