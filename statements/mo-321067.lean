import Mathlib

/-!
# Chern character of the lowest Landau projection

Source: https://mathoverflow.net/questions/321067

Use the supplied lowest-Landau-level kernel, equation (50) of Bellissard,
van Elst and Schulz-Baldes (https://arxiv.org/abs/cond-mat/9411052).
The parameter `a = qB / (2ℏ)` is positive, so the diagonal of the kernel
is `a / π = qB / h`. Equation (49) uses the trace of the projected
commutator. In the homogeneous case the hull is a point. Section 3.6
identifies its trace pairing on square-integrable observables with the
GNS inner product of their one-variable magnetic coefficients.

We derive the projected commutator kernel by composing integral
operators on bounded measurable test functions, which include continuous
compactly supported functions. We then identify the trace of this product
from the GNS pairing, prove the finite-window trace formula using
Hilbert–Schmidt factors, and evaluate the resulting integral.
-/

namespace OMA.S_mo_321067

open Complex MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

/-- The oriented area of the two coordinate vectors. -/
def wedge (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

/-- The supplied orthogonal-projection kernel, with the paper's phase. -/
def kernel (a : ℝ) (x y : ℂ) : ℂ :=
  (a / Real.pi : ℝ) *
    exp (-(a / 2 : ℝ) * (‖x - y‖ ^ 2 : ℝ) - I * (a : ℂ) * (wedge x y : ℂ))

def coord (j : Fin 2) (x : ℂ) : ℝ := if j = 0 then x.re else x.im

/-- Kernel of the position commutator, multiplied by minus the imaginary unit. -/
def derivative (a : ℝ) (j : Fin 2) (x y : ℂ) : ℂ :=
  -I * (coord j x - coord j y : ℝ) * kernel a x y

def applyKernel (k : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ y : ℂ, k x y * f y

/-- Composition of two integral kernels before restricting to the diagonal. -/
def kernelProduct (k l : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  ∫ z : ℂ, k x z * l z y

/-- The two orders in the commutator of the coordinate derivatives. -/
def derivativeCommutator (a : ℝ) (x y : ℂ) : ℂ :=
  kernelProduct (derivative a 0) (derivative a 1) x y -
    kernelProduct (derivative a 1) (derivative a 0) x y

/-- The kernel for the product of the projection and the derivative commutator. -/
def projected (a : ℝ) := kernelProduct (kernel a) (derivativeCommutator a)

/-- The product of the three kernels with distinct input and output points. -/
def kernelPath (a : ℝ) (o w x y : ℂ) : ℂ :=
  kernel a o x *
    (derivative a 0 x y * derivative a 1 y w -
      derivative a 1 x y * derivative a 0 y w)

/-- The three-kernel integrand restricted to the operator diagonal. -/
def diagonal (a : ℝ) (o x y : ℂ) : ℂ := kernelPath a o o x y

/-- Representation (31) for a one-point hull, whose observable is a displacement profile. -/
def magneticKernel (a : ℝ) (f : ℂ → ℂ) (x y : ℂ) : ℂ :=
  exp (-I * (a : ℂ) * (wedge x y : ℂ)) * f (y - x)

/-- The adjoint of a displacement profile in the homogeneous algebra. -/
def profileAdjoint (f : ℂ → ℂ) (z : ℂ) : ℂ := star (f (-z))

/-- Magnetic convolution, equation (30) specialized to the one-point hull. -/
def profileProduct (a : ℝ) (f g : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ z : ℂ, f z * g (w-z) * exp (I * (a : ℂ) * (wedge w z : ℂ))

/-- The left coefficient of the trace pairing is the adjoint coefficient.
For square-integrable profiles this is the GNS inner product in Section 3.6:
the trace of the adjoint of the first observable times the second. -/
def tracePair (f g : ℂ → ℂ) : ℂ :=
  ∫ z : ℂ, star (f z) * g z

/-- The cyclic Hilbert-space trace for a finite observation window.
For the left factor `A` and the right factor `B`, the summands pair
the images of each basis vector under the cutoffs of `B†` and `A`.
The norm-square sums below show that these two localized factors are
Hilbert–Schmidt, so this computes the ordinary trace of the compression
of `A B` to the window. -/
def windowTrace (a : ℝ) {ι : Type} (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ)))
    (s : Set ℂ) : ℂ :=
  ∑' i, ∫ x in s, applyKernel (kernel a) (b i) x *
    applyKernel (fun x y => derivativeCommutator a y x) (fun y => star (b i y)) x

/-- Equation (49), with the trace taken on the product of the two observables. -/
def chern (a : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I) * tracePair (kernel a 0) (derivativeCommutator a 0)

theorem main : ∀ a : ℝ, 0 < a →
    (∀ (j : Fin 2) (x y : ℂ), HasDerivAt
      (fun t : ℝ => exp (-I * (t : ℂ) * (coord j x : ℂ)) * kernel a x y *
        exp (I * (t : ℂ) * (coord j y : ℂ))) (derivative a j x y) 0) ∧
    (∀ j : Fin 2, ∀ (f : ℂ → ℂ) (x : ℂ),
      Integrable (fun y : ℂ => kernel a x y * f y) →
      Integrable (fun y : ℂ => kernel a x y * ((coord j y : ℂ) * f y)) →
      applyKernel (derivative a j) f x =
        -I * ((coord j x : ℂ) * applyKernel (kernel a) f x -
          applyKernel (kernel a) (fun y => (coord j y : ℂ) * f y) x)) ∧
    (∀ o : ℂ, kernel a o o = (a / Real.pi : ℝ)) ∧
    (∀ o x y : ℂ, diagonal a o (o + x) (o + y) =
      -((a / Real.pi : ℝ) : ℂ)^3 * (wedge x y : ℂ) *
        exp (-(a : ℂ) * ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) - x * (starRingEnd ℂ) y))) ∧
    (∀ (f : ℂ → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      ∀ o : ℂ, applyKernel (projected a) f o =
        applyKernel (kernel a) (fun x =>
          applyKernel (derivative a 0) (applyKernel (derivative a 1) f) x -
            applyKernel (derivative a 1) (applyKernel (derivative a 0) f) x) o) ∧
    (∀ o w : ℂ, Integrable (fun p : ℂ × ℂ => kernelPath a o w p.1 p.2) ∧
      projected a o w = ∫ p : ℂ × ℂ, kernelPath a o w p.1 p.2) ∧
    (kernel a = magneticKernel a (kernel a 0) ∧
      (∀ j, derivative a j = magneticKernel a (derivative a j 0)) ∧
      derivativeCommutator a = magneticKernel a (derivativeCommutator a 0) ∧
      Integrable (kernel a 0) ∧ (∀ j, Integrable (derivative a j 0)) ∧
      Integrable (derivativeCommutator a 0) ∧
      MemLp (kernel a 0) 2 ∧ MemLp (derivativeCommutator a 0) 2 ∧
      (∀ x y, kernel a y x = star (kernel a x y))) ∧
    (∀ (f g : ℂ → ℂ) (hf : MemLp f 2) (hg : MemLp g 2),
      tracePair f g = ⟪hf.toLp f, hg.toLp g⟫_ℂ ∧
        tracePair f g = profileProduct a (profileAdjoint f) g 0) ∧
    (∀ w : ℂ, projected a 0 w = profileProduct a (kernel a 0) (derivativeCommutator a 0) w) ∧
    (∀ o : ℂ, projected a o o = tracePair (kernel a 0) (derivativeCommutator a 0)) ∧
    (∀ s : Set ℂ, 0 < volume.real s →
      (∫ o in s, projected a o o) / (volume.real s : ℂ) =
        tracePair (kernel a 0) (derivativeCommutator a 0)) ∧
    (∀ (ι : Type) (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ)))
        (s : Set ℂ), MeasurableSet s → volume s ≠ ∞ →
      (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖applyKernel (kernel a) (b i) x‖ ^ 2)) ≠ ∞ ∧
      (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖applyKernel
        (fun x y => derivativeCommutator a y x) (fun y => star (b i y)) x‖ ^ 2)) ≠ ∞ ∧
      windowTrace a b s = (∫ o in s, projected a o o) ∧
      (0 < volume.real s → windowTrace a b s / (volume.real s : ℂ) =
        tracePair (kernel a 0) (derivativeCommutator a 0))) ∧
    (chern a = (Real.pi : ℂ) * ((a / Real.pi : ℝ) : ℂ)^3 *
      ∫ p : ℂ × ℂ,
        exp (-(a : ℂ) * ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) -
          p.1 * (starRingEnd ℂ) p.2)) *
          (p.1 * (starRingEnd ℂ) p.2 - p.2 * (starRingEnd ℂ) p.1)) ∧
    chern a = -1 := by
  sorry

end
end OMA.S_mo_321067
