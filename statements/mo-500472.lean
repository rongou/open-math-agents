import Mathlib

/-!
# MathOverflow 500472

Source: https://mathoverflow.net/questions/500472

Is the solvable closure of `𝔽ₚ(t)` pseudo-algebraically closed (PAC)?

A field `K` is PAC if every absolutely irreducible `K`-variety has a
`K`-point. In scheme language this is stated as: every geometrically
integral scheme locally of finite type over `K` admits a section of its
structure morphism.

A solvable closure of `K` is a separable algebraic extension which is a
union of finite Galois extensions with solvable Galois group, and which
is maximal for this property (every finite solvable Galois extension of
`K` embeds into it). This is unique up to unique `K`-isomorphism.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_500472

/-- A field is pseudo-algebraically closed if every geometrically integral
scheme locally of finite type over it has a rational point. -/
def IsPAC (K : Type) [Field K] : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of K)),
    LocallyOfFiniteType f →
    GeometricallyIntegral f →
    ∃ s : Spec (.of K) ⟶ X, s ≫ f = 𝟙 _

/-- `L` is a solvable closure of `K` if it is a separable algebraic
extension, every element of `L` lies in a finite Galois subextension
with solvable Galois group, and every finite Galois extension of `K`
with solvable Galois group embeds into `L`. -/
def IsSolvableClosure (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  Algebra.IsAlgebraic K L ∧
    Algebra.IsSeparable K L ∧
      (∀ x : L, ∃ F : IntermediateField K L,
        x ∈ F ∧ FiniteDimensional K F ∧
          IsGalois K F ∧ Group.IsSolvable (F ≃ₐ[K] F)) ∧
        ∀ (M : Type) [Field M] [Algebra K M]
          [Algebra.IsAlgebraic K M] [FiniteDimensional K M]
          [IsGalois K M] [Group.IsSolvable (M ≃ₐ[K] M)],
          Nonempty (M →ₐ[K] L)

/-- The rational function field `𝔽ₚ(t)` is `RatFunc (ZMod p)`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (L : Type)
      [Field L] [Algebra (RatFunc (ZMod p)) L],
      IsSolvableClosure (RatFunc (ZMod p)) L →
        IsPAC L := by
  sorry

end OMA.S_mo_500472
