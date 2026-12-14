import Mathlib

namespace OMA.S_mo_478030

/-- A partial combinatory algebra (PCA) with partial application and an identity combinator. -/
structure PCA where
  carrier : Type
  app : carrier → carrier → Option carrier
  id_code : carrier
  id_spec : ∀ a : carrier, app id_code a = some a

/-- A partitioned assembly over a PCA `A` is a set equipped with a realizer map to `A`. -/
structure PartitionedAssembly (A : PCA) where
  carrier : Type
  realizer : carrier → A.carrier

/-- A function between partitioned assemblies is tracked if it is realized by some element of `A`. -/
def IsTracked {A : PCA} (X Y : PartitionedAssembly A) (f : X.carrier → Y.carrier) : Prop :=
  ∃ a : A.carrier, ∀ x : X.carrier, A.app a (X.realizer x) = some (Y.realizer (f x))

/-- A partitioned assembly is `A`-small if its cardinality is at most that of `A`. -/
def IsSmall {A : PCA} (Z : PartitionedAssembly A) : Prop :=
  Cardinal.mk Z.carrier ≤ Cardinal.mk A.carrier

/-- Every partitioned assembly `X` is the colimit of the diagram of tracked maps from
`A`-small partitioned assemblies into `X` (so `A`-small partitioned assemblies form a
dense subcategory of `PA(A)`). -/
theorem main :
    ∀ (A : PCA) (X Y : PartitionedAssembly A)
      (c : ∀ (Z : PartitionedAssembly A), IsSmall Z →
        ∀ (u : Z.carrier → X.carrier), IsTracked Z X u → (Z.carrier → Y.carrier)),
      (∀ (Z : PartitionedAssembly A) (hZ : IsSmall Z)
        (u : Z.carrier → X.carrier) (hu : IsTracked Z X u),
        IsTracked Z Y (c Z hZ u hu)) →
      (∀ (Z Z' : PartitionedAssembly A) (hZ : IsSmall Z) (hZ' : IsSmall Z')
        (u : Z.carrier → X.carrier) (hu : IsTracked Z X u)
        (u' : Z'.carrier → X.carrier) (hu' : IsTracked Z' X u')
        (h : Z.carrier → Z'.carrier),
        IsTracked Z Z' h → (∀ z, u' (h z) = u z) →
        ∀ z, c Z' hZ' u' hu' (h z) = c Z hZ u hu z) →
      ∃! f : X.carrier → Y.carrier,
        IsTracked X Y f ∧
        ∀ (Z : PartitionedAssembly A) (hZ : IsSmall Z)
          (u : Z.carrier → X.carrier) (hu : IsTracked Z X u) (z : Z.carrier),
          f (u z) = c Z hZ u hu z := by
  sorry

end OMA.S_mo_478030
