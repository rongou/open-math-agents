import Mathlib

/-!
# Elliptic curves with potential good reduction over a prescribed extension

Source: https://mathoverflow.net/questions/223510
Asked by Jackson Morrow.
Credit: @evnsnclr

Given a quadratic number field K, a rational prime p at least 3, and a prime of K
above p, consider an elliptic curve over ℚ whose j-invariant is integral at that
prime. Assume that the curve has no rational point of prime order over ℚ and
gains a point of order 3, 5, or 7 over K. Does some finite normal extension of K
of degree coprime to p give the curve good reduction at every prime above the
chosen prime?

The Notation paragraph gives the degree of K, the range of p, and the choice of
one prime above p. Height-one primes of the rings of integers represent the
nonzero primes, and lying over is contraction along the corresponding ring map.
The paragraph beginning ‘Let E/ℚ’ specifies a curve over ℚ and gives
nonnegative additive valuation of j as an equivalent form of integrality in the
completion. We use the corresponding multiplicative inequality, at most one,
on K. The same paragraph specifies good reduction at all primes above the one
chosen. At each such prime this means that an admissible Weierstrass variable
change gives a model with coefficients in the localization and unit discriminant.
The Question sentence specifies normality and coprimality of the global extension
degree. We represent the extension inside an algebraic closure of K.
The Assumptions paragraph specifies exact orders of rational points. Its class
number one assumption is optional, so K ranges over all quadratic number fields.

For the control at p = 3, take E given by y² = x³ − 144 over K = ℚ(i),
which has class number one. Enumeration over the good residue fields at 5 and 7
gave 6 and 13 points, including infinity.
Prime-to-residue-characteristic torsion injects under good reduction, so these
counts exclude rational points of every prime order over ℚ. Over K the point
(0, 12i) has order 3 by the horizontal tangent formula. Here j = 0 and the
discriminant is −8957952 with 3-adic exponent 7. The polynomial x² + 1 has
no root modulo 3, so 3 is inert in K. At an upstairs prime of ramification index
e, the starting discriminant exponent is 7e. A variable change alters it by a
multiple of 12, so a unit discriminant requires 3 ∣ e. In a finite normal
extension of number fields, e divides the extension degree. This checks the
obstruction discussed at https://mathoverflow.net/questions/223510#comment551657_223510.
-/

namespace OMA.S_mo_223510

open NumberField IsDedekindDomain

/-- An integral Weierstrass model with unit discriminant over the local ring at q. -/
def GoodAt {L : Type*} [Field L] [NumberField L]
    (q : HeightOneSpectrum (𝓞 L)) (W : WeierstrassCurve L) : Prop :=
  ∃ (C : WeierstrassCurve.VariableChange L)
    (W₀ : WeierstrassCurve (q.valuationSubringAtPrime L)),
    W₀.IsElliptic ∧ C • W = W₀.baseChange L

theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (p : ℕ) (hp : p.Prime) (hp₃ : 3 ≤ p)
    (𝔭 : HeightOneSpectrum (𝓞 K))
    (h𝔭 : 𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : 𝔭.valuation K (algebraMap ℚ K E.j) ≤ 1)
    (hℚ : ∀ P : E.toAffine.Point, ¬ (addOrderOf P).Prime)
    (hKtors :
      letI : DecidableEq K := Classical.decEq K
      ∃ P : (E.baseChange K).toAffine.Point,
        addOrderOf P = 3 ∨ addOrderOf P = 5 ∨ addOrderOf P = 7),
    ∃ L : IntermediateField K (AlgebraicClosure K),
      ∃ hL : FiniteDimensional K L,
        letI : NumberField L := NumberField.of_module_finite K L
        Normal K L ∧ Nat.Coprime p (Module.finrank K L) ∧
          ∀ 𝔮 : HeightOneSpectrum (𝓞 L),
            𝔮.asIdeal.LiesOver 𝔭.asIdeal → GoodAt 𝔮 (E.baseChange L) := by
  sorry

end OMA.S_mo_223510
