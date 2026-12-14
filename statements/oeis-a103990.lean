import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs

/-!
# A103990. Trott's hypercube line-picking integrand at zero

Source: https://oeis.org/A103990 and the cubeDistanceIntegrand notebook at
https://mathworld.wolfram.com/HypercubeLinePicking.html. Conjecture by Gerald
McGarvey. Credit: @darad124.

The following exact rational reduction computes the scaled endpoint.
Write E = exp(-x²), H = sqrt(pi) erf(x), u = (E-1)/x² and v = H/x.
Trott starts with (1-(u+v)^n)/x² after scaling by sqrt(pi).
For a monomial E^a H^b / x^k with k >= 2 his rule differentiates the
numerator and divides by (k-1)x^(k-1), splitting explicit powers of x
before repeating. Terms with pole orders 0 and 1 are evaluated directly.

Let C_s act linearly on polynomials in u,v by taking the reduced constant
term after multiplication by x^(-s). On u^a v^b the explicit pole order
is k = 2a+b+s. Negative even levels contribute zero: every term before
stopping has positive order at zero, using E-1 = O(x²), H = O(x).
The derivative rules E'=-2xE and H'=2E give, for s=0,2,
  C_s((D+s-1)P) = C_(s-2)(LP) + boundary_s(P),
where D=(2u+2)∂u+(v-2)∂v and L=2u(∂v-∂u).
At level zero the two terminal monomials 1,v give the correction
-P(0,0)-2∂vP(0,0). At level two there is no correction.

Use y=v/2 and z=u+v-y². Then D=2z∂z+(y-1)∂y,
Ly=u=z+y²-2y and Lz=-2yu. The routines below apply the two reduction
rules to z^i y^j. Finally u+v=z+y² and C₂(1)=0.
-/

namespace OMA.S_oeis_a103990

/-- Terminal correction on the monomial z^i y^j. -/
def boundary : Nat → Nat → ℚ
  | 0, 0 => -1
  | 0, 1 => -1
  | 1, 0 => -2
  | _, _ => 0

/-- C₀(z^i y^j). The exceptional degree-one monomial y tends to 1. -/
def regular (i : Nat) : Nat → ℚ
  | 0 => boundary i 0 / (2*(i : ℚ)-1)
  | j+1 =>
    if i = 0 ∧ j = 0 then 1
    else ((j+1 : Nat) * regular i j + boundary i (j+1)) / (2*(i : ℚ)+j)

/-- C₀(L(z^i y^j)), by the product rule. A term with an absent
derivative carries the corresponding zero prefactor. -/
def lower (i j : Nat) : ℚ :=
  -2*(i : ℚ)*(regular i (j+1) + regular (i-1) (j+3) - 2*regular (i-1) (j+2)) +
  (j : ℚ)*(regular (i+1) (j-1) + regular i (j+1) - 2*regular i j)

/-- C₂(z^i y^j). -/
def pole (i : Nat) : Nat → ℚ
  | 0 => lower i 0 / (2*(i : ℚ)+1)
  | j+1 => ((j+1 : Nat) * pole i j + lower i (j+1)) / (2*(i : ℚ)+j+2)

def endpoint (n : Nat) : ℚ :=
  -∑ i ∈ Finset.range (n+1), (n.choose i : ℚ) * pole i (2*(n-i))

theorem main : ∀ n : Nat, 1 ≤ n →
    endpoint n = 2*((n : ℚ)^3-n^2+2*n+1)/(3*(2*(n : ℚ)+1)) := by
  sorry

end OMA.S_oeis_a103990
