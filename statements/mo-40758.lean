import Mathlib

/-!
# Shifted moments of a Gaussian tail

John D. Cook asks for a three-parameter generalization of repeated
integrals of the complementary error function. In probability these
are incomplete moments of a shifted normal variable with one-sided
truncation. For Z of law N(0,1/2), the natural-order integral is
sqrt(π) times E[(Z-x)^n 1{Z>y}]. Dividing by the Gaussian tail mass
after this normalization gives the corresponding conditional moment.

For every real center and cutoff, the integer moments are finite
binomial combinations of the classical repeated integrals of erfc
at the cutoff. Their exponential generating function at z equals
exp(z²/4-zx) sqrt(π) erfc(y-z/2)/2. The normalizations below use
the defining integral in NIST DLMF 7.18.2.

For real order s greater than -1 and y at least x, expand exp(-2xu)
after translating t=x+u. Quadratic Gaussian decay dominates the
absolute exponential series. Each term integrates to an upper
incomplete gamma function with lower limit (y-x)². This gives a
convergent series in standard special functions. For positive
noninteger orders with y<x we use the principal complex power.
Reflecting the interval below x gives the phase exp(iπs) times
a difference of two positive-base tails. Thus the same gamma series
evaluates both parts.

Original question by John D. Cook
https://mathoverflow.net/questions/40758/
Repeated integrals of the complementary error function
https://dlmf.nist.gov/7.18.E2
Upper incomplete gamma function
https://dlmf.nist.gov/8.2
G. M. Tallis, The Moment Generating Function of the Truncated Multi-Normal Distribution (1961)
https://doi.org/10.1111/j.2517-6161.1961.tb00408.x
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal
noncomputable section
namespace OMA.S_mo_40758

section
def moment (x y : ℝ) (n : ℕ) := ∫ t in Ioi y, (t-x)^n * exp (-t^2)

def realMoment (x y s : ℝ) := ∫ t in Ioi y, (t-x)^s * exp (-t^2)

def gammaTail (a z : ℝ) := ∫ v in Ioi z, v^(a-1)*exp (-v)

def repeatedErfc (j : ℕ) (y : ℝ) :=
  2 / (sqrt π * j.factorial) * ∫ t in Ioi y, (t-y)^j*exp (-t^2)
end

section
def principalKernel (x s t : ℝ) : ℂ := ((t-x:ℝ):ℂ)^(s:ℂ) * (exp (-t^2):ℝ)
end

section
theorem main :
    (∀ (x y : ℝ) (n : ℕ), moment x y n =
      sqrt π * ∫ t in Ioi y, (t-x)^n ∂(gaussianReal 0 (1/2))) ∧
    (∀ (x y : ℝ) (n : ℕ), moment x y n = ∑ j ∈ Finset.range (n+1),
      (y-x)^(n-j) * n.choose j * (sqrt π * j.factorial / 2) * repeatedErfc j y) ∧
    (∀ x y z : ℝ, HasSum (fun j : ℕ => z^j / j.factorial * moment x y j)
      (exp (z^2/4-z*x) * (sqrt π/2) * repeatedErfc 0 (y-z/2))) ∧
    (∀ x y s : ℝ, x≤y → -1<s →
      HasSum (fun k : ℕ => exp (-x^2) * ((-2*x)^k/k.factorial *
        (gammaTail ((s+k+1)/2) ((y-x)^2)/2))) (realMoment x y s)) ∧
    (∀ x y s : ℝ, x≤y →
      (∫ t in Ioi y, principalKernel x s t) = (realMoment x y s:ℂ)) ∧
    (∀ x y s : ℝ, y≤x → 0<s → (∫ t in Ioi y, principalKernel x s t) =
      (realMoment x x s:ℂ) + Complex.exp (π*Complex.I*s) *
        ((realMoment (-x) (-x) s - realMoment (-x) (-y) s:ℝ):ℂ)) := by
  sorry
end

end OMA.S_mo_40758
