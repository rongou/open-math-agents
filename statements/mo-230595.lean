import Mathlib

/-!
# Direct comparisons for the Â class

Source: https://mathoverflow.net/questions/230595 (Sebastian Goette)
Credit: @Eloitor

The question asks for a direct link, especially from (1) to one of (2)–(4),
and for another construction. We give the comparison of universal characteristic
classes by restriction to a maximal torus, and the Gamma class construction.

Use the covering torus Spin(2)ⁿ of a maximal torus in Spin(2n). Its weight
coordinates tᵢ give oriented plane Euler roots xᵢ = 2tᵢ. Restriction to this
cover detects characteristic classes over ℂ by the splitting principle.
The completed cohomology ring is ℂ⟦t₁,…,tₙ⟧. Thus we compare every degree
at once. Odd rank gives the same stable class by adjoining a trivial line.

In (1) restrict both Thom maps to the zero section. The ordinary Thom class
restricts to the Euler class, and the K-theory Thom class to the graded spinor
difference, with sign chosen to agree with the orientation. This detects the
Thom comparison since the universal Euler monomial is a non-zero-divisor.
Cancellation on the original base space could fail.

The direct route is to take the character of the graded tensor product.
Each plane gives exp(t) - exp(-t) over the Euler root 2t, hence sinh(t)/t.
Euler's product for sinh gives the loop modes. Pairing opposite weights in
the exponential differential gives the square of this ratio. The Gamma
reflection formula at t/(πi) gives its reciprocal. These comparisons
require no index formula.

Lawson–Michelsohn, Spin Geometry, Ch. III and Appendix C (Thom comparison).
Atiyah, Circular symmetry and stationary-phase approximation (loop modes).
Berline–Getzler–Vergne, Heat Kernels and Dirac Operators, Chs. 4–5.
Golyshev–Zagier, Proof of the Gamma Conjecture for Fano 3-folds of Picard
rank 1, §5 (Gamma factorization).
-/

namespace OMA.S_mo_230595

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

abbrev Series (n : ℕ) := MvPowerSeries (Fin n) ℂ
abbrev Rep (n : ℕ) := AddMonoidAlgebra ℤ (Fin n → ℤ)

variable {n : ℕ}

/-- The Chern character on the representation ring of the covering torus. -/
noncomputable def ch (V : Rep n) : Series n :=
  V.coeff.sum fun w m =>
    C (m : ℂ) * PowerSeries.subst (∑ i, C (w i : ℂ) * X i) (PowerSeries.exp ℂ)

/-- The two half-spin characters taken with opposite signs. -/
noncomputable def spinDifference (n : ℕ) : Rep n :=
  ∏ i : Fin n, (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1 -
    AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)

noncomputable def root (i : Fin n) : Series n := 2 * X i

/-- (1) Multiplication by A corrects the Chern character after the K-theory
Thom map, for every virtual twist V. Both sides are read on the zero section. -/
def CorrectsThom (A : Series n) : Prop :=
  ∀ V : Rep n, A * ch (V * spinDifference n) = ch V * ∏ i : Fin n, root i

/-- (2) The normalized equivariant Euler factor at positive Fourier mode m = k+1
of the normal bundle to the constant loops, with period one. The two weights
±xᵢ contribute (1 + xᵢ/(2πim))(1 - xᵢ/(2πim)). -/
noncomputable def modeEuler (n k : ℕ) : Series n :=
  ∏ i : Fin n, (1 + (C (1 / ((Real.pi : ℂ) * (k + 1 : ℂ))) * X i) ^ 2)

/-- (3) Mehler's determinant factor, one t/sinh(t) per oriented plane.
Invert the regular series with constant term one, before substitution. -/
noncomputable def aHat (n : ℕ) : Series n :=
  ∏ i : Fin n, PowerSeries.subst (X i)
    ((PowerSeries.mk fun k => if Even k then 1 / (Nat.factorial (k + 1) : ℂ) else 0)⁻¹)

/-- (4) The left-translated exponential differential has series (1-exp(-z))/z.
Use the weights of the representation in question, e.g. the adjoint
representation for the group exponential. Zero weights contribute one. -/
noncomputable def expJacobian (n : ℕ) : Series n :=
  let j : PowerSeries ℂ := PowerSeries.mk fun k =>
    (-1 : ℂ) ^ k / (Nat.factorial (k + 1) : ℂ)
  ∏ i : Fin n, (PowerSeries.subst (root i) j * PowerSeries.subst (-root i) j)

/-- An additional construction from the Taylor series of Γ(1+z) on the
complexified bundle, with roots rescaled by 1/(2πi). -/
noncomputable def gammaClass (n : ℕ) : Series n :=
  let g : PowerSeries ℂ := PowerSeries.mk fun k =>
    iteratedDeriv k Complex.Gamma 1 / (Nat.factorial k : ℂ)
  let c : ℂ := 1 / (2 * Real.pi * Complex.I)
  ∏ i : Fin n, (PowerSeries.subst (C c * root i) g *
    PowerSeries.subst (C (-c) * root i) g)

/-- Each construction characterizes the same class. The loop product
converges coefficientwise, and the constant term selects the Jacobian branch. -/
theorem main : ∀ (n : ℕ) (A : Series n),
    (CorrectsThom A ↔ A = aHat n) ∧
    ((∃ E : Series n, HasProd (modeEuler n) E ∧ A * E = 1) ↔ A = aHat n) ∧
    ((constantCoeff A = 1 ∧ A ^ 2 * expJacobian n = 1) ↔ A = aHat n) ∧
    gammaClass n = aHat n := by
  sorry

end OMA.S_mo_230595
