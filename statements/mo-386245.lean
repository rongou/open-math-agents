import Mathlib

/-!
# A regularized residue for a double Möbius sum

MathOverflow 386245 asks for the residue at 1/2 after adding a logarithm to a
primitive of a double sum of logarithmic derivatives of the Riemann zeta function.
We specify the residue by its contour integral on every sufficiently small circle.
The normalization of the primitive is arbitrary. The explicit value is real and
exceeds 1/16. The sums over the natural numbers use zero terms on the two axes.
https://mathoverflow.net/questions/386245
-/

open Complex Filter Set
open scoped ArithmeticFunction.Moebius Topology
noncomputable section
namespace OMA.S_mo_386245

def term (s:ℂ) (p:ℕ×ℕ) : ℂ :=
  (μ p.1:ℤ) * (Real.exp (-(p.2:ℝ)/2):ℂ) / p.2 *
    logDeriv riemannZeta ((p.1:ℂ)*p.2*s)

def F (s:ℂ) : ℂ := ∑' m:ℕ, ∑' n:ℕ, term s (m,n)

def kappa : ℂ := 1/(4*(Real.exp 1:ℂ)) - 1/(2*(Real.sqrt (Real.exp 1):ℂ))

def a (d:ℕ) : ℝ :=
  ∑ n ∈ d.divisors, ((μ (d/n):ℤ):ℝ) * Real.exp (-(n:ℝ)/2) / n

def value : ℂ :=
  (a 1:ℂ) * (Complex.log (2*(Real.pi:ℂ)) + 2*Complex.log 2 +
      Real.eulerMascheroniConstant + Real.pi/2)/2 +
  (a 2:ℂ)*Real.eulerMascheroniConstant +
  ∑' j:ℕ, (a (j+3):ℂ) * logDeriv riemannZeta (((j:ℂ)+3)/2)

theorem main :
    (∀ s:ℂ, 1/3<s.re → Summable (term s)) ∧
    value.im=0 ∧ 1/16<value.re ∧
    ∃ H:ℂ→ℂ, AnalyticAt ℂ H (1/2) ∧ H (1/2)=value ∧
      (∀ᶠ z in 𝓝[≠] (1/2:ℂ), H z = F z + kappa/(z-1/2)) ∧
      (∃ P:ℂ→ℂ, ∀ᶠ z in 𝓝 (1/2:ℂ), HasDerivAt P (H z) z) ∧
      ∀ P:ℂ→ℂ, (∀ᶠ z in 𝓝 (1/2:ℂ), HasDerivAt P (H z) z) →
        (∀ᶠ z in 𝓝[≠] (1/2:ℂ), z-1/2∈slitPlane →
          HasDerivAt (fun w => P w - kappa*Complex.log (w-1/2)) (F z) z) ∧
        ∀ᶠ r:ℝ in 𝓝[>] 0,
          (∮ z in C((1/2:ℂ),r), P z/(z-1/2)^2) = (2*(Real.pi:ℂ)*I)*value := by
  sorry

end OMA.S_mo_386245
