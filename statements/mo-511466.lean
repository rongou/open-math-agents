import Mathlib

/-!
# Fields of formal-rational functions on formal thickenings of the projective line

Source: https://mathoverflow.net/questions/511466
Credit: @romechenko

Use the source's explicit description of the function field in terms of the
two affine charts. A fraction belongs to that field if its pullback has a
representative over the other chart, with equality checked by cross
multiplication on the overlap. Both explicit series are defined coefficient
by coefficient. In the third question, the transition is required to glue
the same reduced projective line and have the same normal bundle. The source
uses "wild" informally, so the mathematical condition imposed on this example
is that its field of formal-rational functions consists of constants.
-/

namespace OMA.S_mo_511466

variable (k : Type) [Field k]

abbrev Chart := PowerSeries (Polynomial k)
abbrev Overlap := PowerSeries (LaurentPolynomial k)

noncomputable def toOverlap : Chart k →+* Overlap k :=
  PowerSeries.map (algebraMap (Polynomial k) (LaurentPolynomial k))

noncomputable def polynomialInChart : Polynomial (Polynomial k) →+* Chart k :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

noncomputable def coordinateX : Overlap k :=
  PowerSeries.C (LaurentPolynomial.T 1)

noncomputable def inverseX : Overlap k :=
  PowerSeries.C (LaurentPolynomial.T (-1))

/-- The sum of the monomials t^(j^d) x^(-j) over positive j. -/
noncomputable def sparseSeries (d : ℕ) : Overlap k :=
  PowerSeries.mk fun n =>
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 0 < j ∧ j ^ d = n),
      LaurentPolynomial.T (-(j : ℤ))

def Compatible (φ : Overlap k ≃ₐ[k] Overlap k) (f g : Chart k) : Prop :=
  ∃ f' g' : Chart k, g' ≠ 0 ∧
    φ (toOverlap k f) * toOverlap k g' = toOverlap k f' * φ (toOverlap k g)

def IsRational (f g : Chart k) : Prop :=
  ∃ p q : Polynomial (Polynomial k), q ≠ 0 ∧
    f * polynomialInChart k q = polynomialInChart k p * g

def IsConstant (f g : Chart k) : Prop :=
  ∃ c : k, f = algebraMap k (Chart k) c * g

def GluesLine (φ : Overlap k ≃ₐ[k] Overlap k) : Prop :=
  PowerSeries.constantCoeff (φ (coordinateX k)) = LaurentPolynomial.T (-1) ∧
  PowerSeries.constantCoeff (φ PowerSeries.X) = 0 ∧
  PowerSeries.coeff 1 (φ PowerSeries.X) = LaurentPolynomial.T (-1)

theorem main :
    ∀ (k : Type) [Field k],
      (∃ φ : Overlap k ≃ₐ[k] Overlap k,
        φ (coordinateX k) = inverseX k ∧
        φ PowerSeries.X = PowerSeries.X * inverseX k ∧
        ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsRational k f g)) ∧
      (∃ φ : Overlap k ≃ₐ[k] Overlap k,
        φ (coordinateX k) = inverseX k + sparseSeries k 2 ∧
        φ PowerSeries.X = sparseSeries k 3 ∧
        ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g)) ∧
      (∃ φ : Overlap k ≃ₐ[k] Overlap k, GluesLine k φ ∧
        ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g)) := by
  sorry

end OMA.S_mo_511466
