import Mathlib

/-!
# Descent of a tame quadratic cover with two prescribed branch sections

Source: https://mathoverflow.net/questions/50747

Take the base affine line over a field of characteristic different from two and
complete at its origin. Consider covers of the projective line whose equations
in its two standard charts are `x = u y²` and `x' = u⁻¹ y'²`, for a base unit
`u`. The overlap is the localization at the coordinate, with `x' = 1/x`
and `y' = 1/y`. The chart algebra is finite free with basis `1, y`. Its
discriminant defines the branch divisor, given by the zero and infinity sections.
The deck group consists of the identity and simultaneous negation in the two
reciprocal coordinates.

The criterion for a proposed constant twist to give a descent is a square test
in the residue field. In particular the constant term of the formal unit always
gives a descent in this family.
-/

namespace OMA.S_mo_50747

open Polynomial
open scoped LaurentPolynomial PowerSeries

noncomputable section

variable {R : Type*} [CommRing R]

/-- Pullback on an affine chart, sending its coordinate to `u X^n`. -/
def chart (u : Rˣ) (n : ℕ) : R[X] →ₐ[R] R[X] :=
  aeval (C (u : R) * X ^ n)

/-- The two inclusions into the overlap use reciprocal coordinates. -/
def atInfinity : R[X] →ₐ[R] R[T;T⁻¹] :=
  LaurentPolynomial.invert.toAlgHom.comp toLaurentAlg

/-- The chart maps agree on the common localization of the two charts. -/
def Glues (f₀ fInf : R[X] →ₐ[R] R[X]) : Prop :=
  ∃ g : R[T;T⁻¹] →+* R[T;T⁻¹],
    g.comp toLaurent = toLaurent.comp f₀.toRingHom ∧
    g.comp (atInfinity (R := R)).toRingHom =
      (atInfinity (R := R)).toRingHom.comp fInf.toRingHom

/-- Isomorphism over the target projective line, expressed on both affine charts. -/
def CoverIso (u v : Rˣ) : Prop :=
  ∃ e₀ eInf : R[X] ≃ₐ[R] R[X],
    Glues e₀.toAlgHom eInf.toAlgHom ∧
    e₀.toAlgHom.comp (chart v 2) = chart u 2 ∧
    eInf.toAlgHom.comp (chart v⁻¹ 2) = chart u⁻¹ 2

/-- Automorphisms of the cover expressed on both standard affine charts. -/
def Deck (u : Rˣ) (e₀ eInf : R[X] ≃ₐ[R] R[X]) : Prop :=
  Glues e₀.toAlgHom eInf.toAlgHom ∧
    e₀.toAlgHom.comp (chart u 2) = chart u 2 ∧
    eInf.toAlgHom.comp (chart u⁻¹ 2) = chart u⁻¹ 2

/-- The rank-two algebra defined by the affine equation `y² = u⁻¹ x`. -/
abbrev QuadraticChart (u : Rˣ) := QuadraticAlgebra R[X] (C (↑u⁻¹ : R) * X) 0

/-- Identifies the quadratic algebra and its target inclusion with the affine chart. -/
def PresentsChart (u : Rˣ) : Prop :=
  ∃ e : QuadraticChart u ≃+* R[X],
    e.toRingHom.comp (algebraMap R[X] (QuadraticChart u)) = (chart u 2).toRingHom ∧
    e QuadraticAlgebra.omega = X

/-- The ordered basis consisting of one and the source coordinate. -/
def chartBasis (u : Rˣ) : Module.Basis (Fin 2) R[X] (QuadraticChart u) :=
  QuadraticAlgebra.basis (C (↑u⁻¹ : R) * X) 0

/-- The discriminant of the finite free quadratic chart. -/
def chartDiscriminant (u : Rˣ) : R[X] :=
  Algebra.discr R[X] (chartBasis u)

/-- The parameter of the base affine line maps to the formal parameter. -/
def completionMap (k : Type*) [Field k] : Polynomial k →+* PowerSeries k :=
  (aeval PowerSeries.X).toRingHom

/-- The completed image of a constant unit on the base affine line. -/
def constUnit {k : Type*} [Field k] (v : kˣ) : (PowerSeries k)ˣ :=
  Units.map (PowerSeries.C (R := k)).toMonoidHom v

theorem main :
    ∀ (k : Type) [Field k] (_ : (2 : k) ≠ 0) (u : (PowerSeries k)ˣ),
      (∀ (R : Type) [CommRing R] (w : Rˣ),
        Glues (chart w 2) (chart w⁻¹ 2) ∧ PresentsChart w ∧
        (∀ p : Ideal R[X], p.IsPrime → (chart w 2 X ∈ p ↔ X ∈ p)) ∧
        (IsUnit (2 : R) →
          Ideal.span {chartDiscriminant w} = Ideal.span {(X : R[X])})) ∧
      (∀ v : kˣ, ∀ n : ℕ,
        (mapRingHom (completionMap k)).comp
            (chart (Units.map (C (R := k)).toMonoidHom v) n).toRingHom =
          (chart (constUnit v) n).toRingHom.comp (mapRingHom (completionMap k))) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] (w z : Rˣ),
        CoverIso w z ↔ ∃ s : Rˣ, z * s ^ 2 = w) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] (_ : (2 : R) ≠ 0) (w : Rˣ)
          (e₀ eInf : R[X] ≃ₐ[R] R[X]),
        Deck w e₀ eInf ↔
          (e₀ X = X ∧ eInf X = X) ∨ (e₀ X = -X ∧ eInf X = -X)) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] (_ : (2 : R) ≠ 0) (w : Rˣ),
        ∃ e₀ eInf : R[X] ≃ₐ[R] R[X], Deck w e₀ eInf ∧ e₀ X = -X ∧ eInf X = -X) ∧
      (∀ v : kˣ, CoverIso u (constUnit v) ↔
        ∃ b : kˣ, v * b ^ 2 = Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom u) ∧
      CoverIso u (constUnit (Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom u)) := by
  sorry

end

end OMA.S_mo_50747
