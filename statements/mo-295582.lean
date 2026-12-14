import Mathlib

/-!
# The enumeration and rational points in Field Arithmetic, Proposition 13.4.6

Source: https://mathoverflow.net/questions/295582

Use separated finite-type geometrically integral schemes over the given field.
The first part uses the ordinal of a well-order on the positive-dimensional
varieties in a fixed universe, and permits any prescribed variety to come first.
The extension in the second part is the compositum in the question. The only
property needed here is its compatible inclusions of the listed function
fields. A point is a morphism from the spectrum of the extension over the
original field. The conclusion includes varieties of dimension zero.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace OMA.S_mo_295582

noncomputable section

/-- A geometrically integral variety over the base field. -/
structure Variety (K : Type u) [Field K] where
  X : Scheme.{u}
  π : X ⟶ Spec (CommRingCat.of K)
  geometricallyIntegral : GeometricallyIntegral π
  locallyOfFiniteType : LocallyOfFiniteType π
  quasiCompact : QuasiCompact π
  separated : IsSeparated π

variable {K : Type u} [Field K]

instance (V : Variety K) : GeometricallyIntegral V.π :=
  V.geometricallyIntegral

instance (V : Variety K) : LocallyOfFiniteType V.π :=
  V.locallyOfFiniteType

instance (V : Variety K) : QuasiCompact V.π :=
  V.quasiCompact

instance (V : Variety K) : IsSeparated V.π :=
  V.separated

instance (V : Variety K) : IsIntegral V.X :=
  GeometricallyIntegral.isIntegral_of_subsingleton V.π

/-- Only positive-dimensional varieties occur in the well-ordering. -/
abbrev PositiveVariety (K : Type u) [Field K] :=
  {V : Variety K // 0 < topologicalKrullDim V.X}

/-- The canonical point of a variety over its function field. -/
def genericMorphism (V : Variety K) : Spec V.X.functionField ⟶ V.X :=
  V.X.fromSpecStalk (genericPoint V.X)

/-- The inclusion of the ground field in the function field, obtained by
applying the inverse of the fully faithful spectrum functor. -/
def functionConstants (V : Variety K) : CommRingCat.of K ⟶ V.X.functionField :=
  (Spec.map_surjective (genericMorphism V ≫ V.π)).choose

/-- An extension-valued point over the original ground field. -/
def RationalPoint (V : Variety K) (F : Type u) [Field F] [Algebra K F] :=
  {p : Spec (CommRingCat.of F) ⟶ V.X //
    p ≫ V.π = Spec.map (CommRingCat.ofHom (algebraMap K F))}

theorem main :
    (∀ (K : Type u) [Field K] (W : PositiveVariety K),
      ∃ (m : Ordinal.{u + 1}) (h : 0 < m) (e : Set.Iio m ≃ PositiveVariety K),
        e ⟨0, h⟩ = W ∧
        ∀ V : Variety K, (∃ i, (e i).1 = V) ↔ 0 < topologicalKrullDim V.X) ∧
    (∀ (K F : Type u) [Field K] [Field F] [Algebra K F] (V : Variety K)
      (p : Spec (CommRingCat.of F) ⟶ V.X),
      (p ≫ V.π = Spec.map (CommRingCat.ofHom (algebraMap K F)) ∧
          p (IsLocalRing.closedPoint (CommRingCat.of F)) = genericPoint V.X) ↔
        ∃ e : V.X.functionField ⟶ CommRingCat.of F,
          functionConstants V ≫ e = CommRingCat.ofHom (algebraMap K F) ∧
          p = Spec.map e ≫ genericMorphism V) ∧
    (∀ (K F : Type u) [Field K] [Field F] [Algebra K F]
      (m : Ordinal.{u + 1}) (listed : Set.Iio m ≃ PositiveVariety K),
      (∀ i, ∃ e : (listed i).1.X.functionField ⟶ CommRingCat.of F,
        functionConstants (listed i).1 ≫ e = CommRingCat.ofHom (algebraMap K F)) →
      ∀ V : Variety K, Nonempty (RationalPoint V F)) := by sorry

end

end OMA.S_mo_295582
