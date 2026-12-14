import Mathlib

/-!
# Imaginary orders of the fractional Fourier transform

The question asks what a purely imaginary fractional Fourier order does
and how to interpret the rapidly growing transform of a unit box pulse.
The angular parameter here is s = π times the magnitude of the imaginary
order divided by two. The Fourier convention has kernel exp(−2πixy).

At positive imaginary angle is, substitution in the original complex
trigonometric kernel yields a positive real exponential times a purely
imaginary prefactor. The interval integral exists for each x. Its norm
is bounded below by 2 sqrt(coth s−1) times
exp(π(coth s−csch s)x²). In particular the result is outside L².

At angle −is the real Gaussian kernel heat is the oscillator heat
evolution. Completing the square in its integral sends the Hermite
generating packet with parameter z to the packet with parameter exp(−s)z.
Differentiating that identity at zero gives the factors exp(−ns) for
each Taylor mode. In coefficient coordinates successive evolutions add
their parameters. Positive imaginary order reverses the damping, with
domain exactly the sequences that are still square summable after
weighting by exp(ns). These weights are unbounded for every s>0.

Independently of the coefficient description, the actual Gaussian heat
kernel maps every L² input to a continuous representative. The box is not
almost everywhere equal to a continuous function, so it is outside the
range of this heat operator. The growing pointwise integral in the
question therefore cannot provide its L² inverse evolution.

Question: https://mathoverflow.net/questions/139498
Fractional Fourier/Hermite convention: V. Namias, The Fractional Order
Fourier Transform and its Application to Quantum Mechanics (1980),
https://doi.org/10.1093/imamat/25.3.241.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace OMA.S_mo_139498

def diag (s : ℝ) := Real.pi * (Real.cosh s / Real.sinh s)

def cross (s : ℝ) := Real.pi / Real.sinh s

def quad (s x y : ℝ) := diag s * (x^2 + y^2) - 2 * cross s * x * y

def amp (s : ℝ) := Real.sqrt (Real.cosh s / Real.sinh s - 1)

def boxOutput (s x : ℝ) : ℂ := Complex.I * (amp s * ∫ y in (-1 : ℝ)..1, Real.exp (quad s x y) : ℝ)

def heat (s : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Real.sqrt (1 + Real.cosh s / Real.sinh s) • ∫ y, Real.exp (-quad s x y) • f y

def box (x : ℝ) : ℂ := (Icc (-1:ℝ) 1).indicator (fun _ => 1) x

def decay (s : ℝ) := Real.exp (-s)

def shape (z x : ℝ) := -Real.pi*x^2 + 2*Real.pi*z*x - Real.pi*z^2/2

def packet (z x : ℝ) : ℂ := Real.exp (shape z x)

def exponentAt (θ : ℂ) (x y : ℝ) : ℂ :=
  Complex.I * Real.pi * ((Complex.cos θ / Complex.sin θ) *((x:ℂ)^2+(y:ℂ)^2) -
    2*((x:ℂ)*(y:ℂ))/Complex.sin θ)

def amplitudeSq (θ : ℂ) := 1 - Complex.I*(Complex.cos θ / Complex.sin θ)

def coeff (s : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ := (decay s)^n • c n

def squareSum (c : ℕ → ℂ) := Summable (fun n => ‖c n‖^2)

theorem main :
    (∀ (s : ℝ), 0<s → ∀ x y, exponentAt ((-(s:ℂ))*Complex.I) x y = (-quad s x y : ℝ) ∧
       amplitudeSq ((-(s:ℂ))*Complex.I) = ((1 + Real.cosh s / Real.sinh s : ℝ) : ℂ)) ∧
    (∀ (s : ℝ), 0<s → (Complex.I*(amp s:ℂ))^2 = amplitudeSq ((s:ℂ)*Complex.I) ∧ 0 < (Complex.I*(amp s:ℂ)).im) ∧
    (∀ (s : ℝ), 0<s → ∀ x, Complex.I*(amp s:ℂ)*(∫ y in (-1:ℝ)..1, Complex.exp (exponentAt ((s:ℂ)*Complex.I) x y)) = boxOutput s x) ∧
    (∀ (s : ℝ), 0<s → ∀ z x, heat s (packet z) x = packet (decay s*z) x) ∧
    (∀ (s : ℝ), 0<s → ∀ n x, iteratedDeriv n (fun z => heat s (packet z) x) 0 =
       decay s^n • iteratedDeriv n (fun z => packet z x) 0) ∧
    (∀ s t c, coeff s (coeff t c) = coeff (s+t) c) ∧
    (∀ (s : ℝ), 0<s → ∀ c, squareSum c → squareSum (coeff s c)) ∧
    (∀ s c, (∃ d, squareSum d ∧ coeff s d = c) ↔ squareSum (coeff (-s) c)) ∧
    (∀ (s : ℝ), 0<s → ∀ C, ∃ n : ℕ, C < decay (-s)^n) ∧
    (∀ (s : ℝ), 0<s → ∀ x, 2*amp s*Real.exp ((diag s-cross s)*x^2) ≤ ‖boxOutput s x‖) ∧
    (∀ (s : ℝ), 0<s → ¬ MemLp (boxOutput s) 2) ∧
    (∀ (s : ℝ), 0<s → ∀ f : ℝ → ℂ, MemLp f 2 → Continuous (heat s f)) ∧
    (∀ (s : ℝ), 0<s → ¬ ∃ f : ℝ → ℂ, MemLp f 2 ∧ heat s f =ᵐ[volume] box) := by
  sorry

end OMA.S_mo_139498
