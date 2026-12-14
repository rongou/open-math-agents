import Mathlib

/-!
# A recognition and inversion criterion for unilateral Laplace transforms

Kim Kanghun asks for conditions allowing a holomorphic function on a right
half-plane to be the transform of an ordinary function without an L²
assumption. We use locally Lebesgue-integrable complex functions on (0,∞)
and allow conditionally convergent improper integrals at either endpoint.
For c = a + 1, Gaussian summation of F(c + 1 + 2πiξ)/(1 + 2πiξ) recovers
the normalized primitive H of exp(-ct)f(t). Its local absolute continuity
and its endpoint limits after changes of exponent characterize the range.
The formula exp(ct)H′(t) recovers the original function almost everywhere.
The criterion also applies when holomorphy of the input is initially unknown.

https://mathoverflow.net/questions/275942
-/
open Filter Set Complex Real MeasureTheory
open scoped Topology FourierTransform RealInnerProductSpace Complex
noncomputable section
namespace OMA.S_mo_275942

/-- Gaussian Fourier inversion kernel, with damping parameter c and evaluation point t. -/
def packet (c t ξ : ℝ) : ℂ :=
  Complex.exp (-(c⁻¹ : ℝ) * ‖ξ‖ ^ 2 + 2 * Real.pi * Complex.I * ⟪t, ξ⟫)

/-- An ordinary Gaussian-damped inverse Fourier integral. -/
def abel (G : ℝ → ℂ) (c t : ℝ) : ℂ := ∫ ξ : ℝ, packet c t ξ * G ξ

/-- Absolute continuity of both real coordinates on the given compact interval. -/
def ac (H : ℝ → ℂ) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval (fun t => (H t).re) a b ∧
  AbsolutelyContinuousOnInterval (fun t => (H t).im) a b

/-- The complex density recovered from the two ordinary real derivatives. -/
def slope (H : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.ofReal (deriv (fun x => (H x).re) t) + Complex.ofReal (deriv (fun x => (H x).im) t) * I

/-- The exponential factor of the unilateral Laplace transform. -/
def K (z : ℂ) (t : ℝ) : ℂ := Complex.exp (-z * t)

/-- The vertical frequency offset 1 + 2πiξ. -/
def shift (ξ : ℝ) : ℂ := 1 + 2 * Real.pi * ξ * I

/-- Exponentially damp a continuous primitive. -/
def damp (H : ℝ → ℂ) (t : ℝ) : ℂ := K 1 t * H t

/-- Transport a normalized primitive to another complex exponent without differentiating it. -/
def boundary (w : ℂ) (H : ℝ → ℂ) (t : ℝ) : ℂ :=
  K w t * H t + w * ∫ x in 0..t, K w x * H x

/-- Local Lebesgue integrability on the open positive half-line. -/
def localPos (f : ℝ → ℂ) : Prop := ∀ u v : ℝ, 0 < u → 0 < v → IntervalIntegrable f volume u v

/-- An integral truncated at the interior reference point 1. -/
def cut (z : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ := ∫ x in 1..t, K z x * f x

/-- Both improper endpoint limits exist separately and their difference equals the prescribed transform. -/
def represents (a : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  localPos f ∧ ∀ z : ℂ, a < z.re → ∃ l : ℂ,
    Tendsto (cut z f) (𝓝[>] 0) (𝓝 l) ∧ Tendsto (cut z f) atTop (𝓝 (F z + l))

/-- Undo the exponential tilt after differentiating the recovered primitive. -/
def inverseCandidate (s : ℂ) (H : ℝ → ℂ) (x : ℝ) : ℂ := K (-s) x * slope H x

/-- A real anchor strictly inside the given half-plane. -/
def anchor (a : ℝ) : ℂ := (a : ℂ) + 1

/-- A damped inverse Fourier integral using a single vertical line of F. -/
def sample (a : ℝ) (F : ℂ → ℂ) (c t : ℝ) : ℂ :=
  abel (fun ξ => F (anchor a + shift ξ) / shift ξ) c t

/-- The primitive reconstructed from the input transform by Gaussian summation. -/
def recovered (a : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  K (-1) t * limUnder atTop (fun c : ℝ => sample a F c t)

/-- A criterion stated entirely in terms of F. The endpoint tests involve its continuous primitive. -/
def test (a : ℝ) (F : ℂ → ℂ) : Prop :=
  let H := recovered a F
  (∀ t : ℝ, Tendsto (fun c => sample a F c t) atTop (𝓝 (damp H t))) ∧
  Continuous H ∧ (∀ t ≤ 0, H t = 0) ∧ (∀ u v : ℝ, 0 < u → 0 < v → ac H u v) ∧
  (∀ z : ℂ, a < z.re → Tendsto (boundary (z-anchor a) H) atTop (𝓝 (F z))) ∧
  ∀ c : ℝ, 0 < c → ∀ t : ℝ, Integrable (fun ξ => packet c t ξ * (F (anchor a+shift ξ)/shift ξ))

theorem main : ∀ (a : ℝ) (F : ℂ → ℂ),
    ((∃ f : ℝ → ℂ, represents a f F) ↔ test a F) ∧
    (test a F → represents a (inverseCandidate (anchor a) (recovered a F)) F) ∧
    (∀ f : ℝ → ℂ, represents a f F → ∀ t : ℝ, 0 < t → ∀ᵐ x,
      x ∈ uIcc 1 t → inverseCandidate (anchor a) (recovered a F) x = f x) := by
  sorry

end OMA.S_mo_275942
