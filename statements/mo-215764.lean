import Mathlib

namespace OMA.S_mo_215764

abbrev Pluricanonical (K F : Type) [Field K] [Field F] [Algebra K F] (n m : ℕ) :=
  PiTensorProduct F (fun _ : Fin m => ⋀[F]^n (KaehlerDifferential K F))

/-- The submodule of pluricanonical forms regular over the discrete valuation ring R. -/
noncomputable def regularForms (K F : Type) [Field K] [Field F] [Algebra K F] (n m : ℕ)
    (R : Subalgebra K F) : Submodule R (Pluricanonical K F n m) :=
  Submodule.span R (Set.range fun a : Fin m → Fin n → R =>
    PiTensorProduct.tprod F fun i =>
      exteriorPower.ιMulti F n fun j => KaehlerDifferential.D K F (a i j : F))

/-- The function field criterion for general type, using ratios of regular
pluricanonical forms. Regularity means regularity at every discrete valuation
ring of the function field containing the base field. -/
def generalType (K F : Type) [Field K] [Field F] [Algebra K F] : Prop :=
  ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
    ∃ (u : Fin n → F) (s : Pluricanonical K F n m), IsTranscendenceBasis K u ∧ s ≠ 0 ∧
      ∀ (R : Subalgebra K F) [IsDiscreteValuationRing R] [IsFractionRing R F],
        s ∈ regularForms K F n m R ∧ ∀ i, u i • s ∈ regularForms K F n m R

/-- Weak Bombieri–Lang in affine coordinates. A nonzero function in the
coordinate ring cuts out a proper closed subset containing the rational points. -/
def bombieriLang : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (A : Type) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A],
    generalType K (FractionRing A) → ∃ a : A, a ≠ 0 ∧ ∀ p : A →ₐ[K] K, p a = 0

/--
Q1 of joro, https://mathoverflow.net/questions/215764.

Assuming Bombieri–Lang, for each squarefree integer polynomial f of degree at
least six, pairs of rational points on a common quadratic twist have
x-coordinates satisfying a fixed finite collection of algebraic relations,
in the sense that every pair satisfies at least one relation in the collection.

The question specifies integer coefficients and says the surface in (1) is
of general type for n ≥ 6. Squarefree here means no repeated roots, checked
over ℚ. The premise uses the weak non-density form of Bombieri–Lang, as in
the opening sentence about containment in curves and finitely many points.
The affine formulation uses the general-type condition on the function field,
equivalently on a smooth projective model. The dimension of the pluricanonical
image is full when ratios of sections of one power of the canonical bundle
contain a transcendence basis. For a smooth proper model, its global
pluricanonical forms are precisely the rational forms regular at every
discrete valuation ring of the function field over the base field.

Caporaso, Harris, and Mazur treat the surface in (1) for even degree in
Uniformity of rational points, §2.2 (https://doi.org/10.1090/S0894-0347-97-00195-1).
Their canonical form dx ∧ dz / y and its multiples by x and z give the ratios
in the general-type criterion. For odd degree the branch divisor also
includes infinity in each ruling.

The phrase finite set of relations between x₁ and x₂ refers to the algebraic
curves arising from (1). A single nonzero polynomial encodes their union by
multiplication, with any isolated points included by adding lines through
them. Equation (2) is used in affine coordinates. The term twist requires
d ≠ 0. The quantifiers include the diagonal, mentioned explicitly by the
asker, and pairs with a zero y-coordinate.

Controls. For f = X⁶ − 1, checked both twist equations and the surface
equation with y = d y₁ y₂. The pairs used d = 7 with (2, 3) and (−2, 3),
d = 182 with (3, 2) and (−3, 2), and d = 7 with (1, 0) and (2, 3).

Not stated here: Q2 asks heuristically about simple relations recurring
infinitely often. The reference to Granville describes separate results.
-/
theorem main : bombieriLang → ∀ (f : Polynomial ℤ),
    Squarefree (f.map (Int.castRingHom ℚ)) → 6 ≤ f.natDegree →
    ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧
      ∀ (d x₁ y₁ x₂ y₂ : ℚ), d ≠ 0 →
        d * y₁ ^ 2 = f.eval₂ (Int.castRingHom ℚ) x₁ →
        d * y₂ ^ 2 = f.eval₂ (Int.castRingHom ℚ) x₂ →
        MvPolynomial.eval ![x₁, x₂] P = 0 := by
  sorry

end OMA.S_mo_215764
