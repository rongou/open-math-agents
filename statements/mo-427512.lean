import Mathlib

/-!
# Recovering a group from graded vector spaces

Source: https://mathoverflow.net/questions/427512
Reference: Etingof, Gelaki, Nikshych, and Ostrik, *Tensor Categories*,
Example 2.3.6 and Section 2.6 (https://math.mit.edu/~etingof/egnobookfinal.pdf).

For any abstract group and any field, use the category of group-graded vector
spaces and degree-preserving linear maps. Mathlib's graded tensor product is the
convolution tensor product. The group is recovered from the isomorphism classes
of simple objects, with multiplication given by tensor product. In particular,
this provides a reconstruction for the groups underlying finite constant group
schemes. The reconstruction uses the monoidal category itself.
-/

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace OMA.S_mo_427512

/-- The ordinary category of group-graded vector spaces. The additive type
synonym presents the group law to Mathlib's graded tensor product. -/
abbrev GrVec (k G : Type u) [Field k] := GradedObject (Additive G) (ModuleCat.{u} k)

noncomputable local instance classicalEq (G : Type u) : DecidableEq (Additive G) :=
  Classical.decEq _

/-- The one-dimensional graded space concentrated in degree `i`. -/
noncomputable abbrev line (k : Type u) [Field k] {G : Type u} [Group G]
    (i : Additive G) : GrVec k G :=
  (GradedObject.single i).obj (𝟙_ (ModuleCat.{u} k))

/-- Tensoring the classes of simple objects recovers the original group law.
The range characterization identifies the recovered group intrinsically in the
monoid of isomorphism classes, independently of the grading labels. -/
theorem main :
    ∀ (k G : Type u) [Field k] [Group G],
      Nonempty (Abelian (GrVec k G)) ∧
      ∃ f : G →* Skeleton (GrVec k G), Function.Injective f ∧
        (∀ g, f g = toSkeleton (line k (Additive.ofMul g))) ∧
        (∀ X : Skeleton (GrVec k G),
          X ∈ Set.range f ↔ Simple ((fromSkeleton (GrVec k G)).obj X)) := by sorry

end OMA.S_mo_427512
