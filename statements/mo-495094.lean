import Mathlib

namespace OMA.S_mo_495094

open CategoryTheory TopologicalSpace

universe u

/-- Every finite open cover has a finite open refinement of multiplicity at most `n + 1`. -/
def CoveringDimensionLE (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ U : Set (Opens X), U.Finite → (∀ x : X, ∃ A ∈ U, x ∈ A) →
    ∃ V : Set (Opens X), V.Finite ∧
      (∀ x : X, ∃ B ∈ V, x ∈ B) ∧
      (∀ B ∈ V, ∃ A ∈ U, B ≤ A) ∧
      (∀ x : X, {B ∈ V | x ∈ B}.ncard ≤ n + 1)

/-- A nonempty space has covering dimension `n` if `n` is the least cover bound. -/
def HasCoveringDimension (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  Nonempty X ∧ CoveringDimensionLE X n ∧ ∀ m < n, ¬ CoveringDimensionLE X m

/--
MathOverflow question by asv, https://mathoverflow.net/questions/495094.

On every space of dimension `n`, do the Ext groups between any two sheaves of vector
spaces over any field vanish in each degree strictly greater than `n`?

The opening sentence calls X an n-dimensional topological space and gives a smooth
manifold with boundary as a concrete example. We use Lebesgue covering dimension
via finite open covers, as suggested by the final remark about Čech cohomology.
The empty space has dimension minus one under this convention. The space ranges
over all topologies, including the concrete manifold case.
The question specifies Ext in sheaves of k-vector spaces, so the coefficient
category is modules over the field k. Ext vanishes when its underlying type
is a subsingleton. The question's bound is strictly greater than n, so
the tested degrees are the natural numbers i with n < i. The space, scalar
field and section modules are taken in a common arbitrary Lean universe.

Numerical controls used the upper-set topologies of two finite posets. The
three-point poset with a least point and two incomparable maximal points has
covering dimension zero. The Boolean lattice on three generators with two
extra minimal points lying below the top alone has covering dimension two.
For each space, the enumeration compared the multiplicity of the cover by least
neighborhoods of minimal points with the minimum forced by that cover.
Over the two-element field, ranks in the Boolean-lattice projective complex at
all ten stalks gave the expected simple sheaf at the Boolean bottom. Applying
Hom into the simple sheaf at the top gave dimensions 0, 0, 0, 1 in degrees
zero through three, consistent with nonzero Ext in degree three.

The reviewer's smooth two-disk example is also within the quantifiers.
In that example the classes on disjoint disks accumulating at the point
give a class on the punctured disk that stays nonzero on arbitrarily small
punctured neighborhoods. Global degree-two classes vanish on some neighborhood
of the point. The connecting map for the skyscraper at the point therefore
sends the punctured-disk class to a nonzero element of Ext in degree three.

Not stated here: The request for a reference and the known constant-sheaf case,
since the question asks about arbitrary pairs of sheaves.
-/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (n : ℕ), HasCoveringDimension X n →
    ∀ (k : Type u) [Field k] (F G : (TopCat.of X).Sheaf (ModuleCat.{u} k))
      (i : ℕ), n < i → Subsingleton (Abelian.Ext F G i) := by
  sorry

end OMA.S_mo_495094
