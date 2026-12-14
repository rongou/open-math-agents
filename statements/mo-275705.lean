import Mathlib

/-!
# A correction to Dowker’s twisted cycle Green function

Delio Mugnolo asks about the accuracy of J. S. Dowker, *Heat-kernels on the
discrete circle and interval* (arXiv:1207.2096v2). Equation (44) on printed
page 15 equates a finite spectral sum, a hyperbolic expression, and a
Chebyshev-polynomial expression for the real part of the twisted resolvent.

The sine term in the middle expression needs a factor of one half.
With p=3, displacement j=4, twist α=1/4, and γ=log(2)/2, the spectral
sum is −8/65 and the printed middle expression is −16/65.

The following gives the corrected identity for all p≥1, 0≤r<p, j=Jp+r,
real α and γ>0. The last Chebyshev expression in (44) equals the spectral
sum as printed. The final equivalence specifies exactly when the original
middle expression happens to be correct. Here φ=2πα and t=2γ.

https://mathoverflow.net/questions/275705
https://arxiv.org/pdf/1207.2096#page=16
-/
noncomputable section
open Real Finset Polynomial.Chebyshev
open scoped Real
namespace OMA.S_mo_275705

/-- Left side of Dowker (44), with the sine and hyperbolic sine denominator. -/
def displayedSpectrum (p : ℕ) (j : ℤ) (α γ : ℝ) : ℝ :=
  (∑ n ∈ range p, Real.cos (2*π*(n+α)*j/p) /
    ((Real.sin (π*(n+α)/p))^2 + (Real.sinh γ)^2)) / (4*p)

/-- The middle expression of (44), with d equal to its printed sine-term multiplier. -/
def hyperbolic (p r : ℕ) (J : ℤ) (φ t d : ℝ) : ℝ :=
  let D := Real.cosh (p*t) - Real.cos φ
  Real.cos (φ*J)/(2*Real.sinh t) *
      (Real.cosh (r*t)*Real.sinh (p*t)/D - Real.sinh (r*t)) -
    d * Real.sin (φ*J) * Real.sin φ * Real.sinh (r*t) / (Real.sinh t*D)

/-- The final Chebyshev-polynomial expression printed in (44).
Integer degrees give U_{-1} = 0 when the displacement has zero residue. -/
def chebForm (p r : ℕ) (J : ℤ) (φ t : ℝ) : ℝ :=
  (Real.cos (φ*J)*(U ℝ ((p:ℤ)-1-r)).eval (Real.cosh t) +
    Real.cos (φ*((J:ℝ)+1))*(U ℝ ((r:ℤ)-1)).eval (Real.cosh t)) /
  (2*((T ℝ (p:ℤ)).eval (Real.cosh t)-Real.cos φ))

theorem main :
    (displayedSpectrum 3 4 (1/4) (Real.log 2/2) = -(8/65) ∧
      hyperbolic 3 1 1 (2*π*(1/4)) (2*(Real.log 2/2)) 1 = -(16/65)) ∧
    ∀ (p r : ℕ), r < p → ∀ (J : ℤ) (α γ : ℝ), 0 < γ →
      (displayedSpectrum p (J*(p:ℤ)+r) α γ =
        hyperbolic p r J (2*π*α) (2*γ) (1/2)) ∧
      (displayedSpectrum p (J*(p:ℤ)+r) α γ = chebForm p r J (2*π*α) (2*γ)) ∧
      (displayedSpectrum p (J*(p:ℤ)+r) α γ = hyperbolic p r J (2*π*α) (2*γ) 1 ↔
        r = 0 ∨ Real.sin (2*π*α*J) = 0 ∨ Real.sin (2*π*α) = 0) := by
  sorry

end OMA.S_mo_275705
