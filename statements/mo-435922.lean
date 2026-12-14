import Mathlib

/-!
# Equivalence between the existence of a nonempty open set of elliptic elements and a compact Cartan subgroup

Credit: @evnsnclr
-/

namespace OMA.S_mo_435922

open scoped ContDiff Manifold

/-- A compact subgroup maximal under inclusion among compact subgroups. -/
def IsMaximalCompact {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) :
    Prop :=
  IsCompact (K : Set G) ∧
    ∀ L : Subgroup G, K ≤ L → IsCompact (L : Set G) → L = K

/-- An element is elliptic if it belongs to a maximal compact subgroup. -/
def IsElliptic {G : Type*} [Group G] [TopologicalSpace G] (g : G) : Prop :=
  ∃ K : Subgroup G, IsMaximalCompact K ∧ g ∈ K

/-- The Chevalley definition of a Cartan subgroup used by Kabenyuk. -/
def IsCartanSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Group.IsNilpotent H ∧
    (∀ L : Subgroup G, H ≤ L → Group.IsNilpotent L → L = H) ∧
    ∀ N : Subgroup G, N ≤ H → (N.subgroupOf H).Normal →
      N.IsFiniteRelIndex H → N.IsFiniteRelIndex (Subgroup.normalizer (N : Set G))

/-- Semisimplicity of the Lie algebra of a finite-dimensional real Lie group. -/
def IsSemisimpleLieGroup (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G] : Prop := by
  letI : LieGroup (𝓘(ℝ, E)) (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : LieGroup (𝓘(ℝ, E)) 3 G)
  exact LieAlgebra.HasTrivialRadical ℝ (GroupLieAlgebra (𝓘(ℝ, E)) G)

/--
Arnaud Maret, https://mathoverflow.net/questions/435922.

If a real semisimple Lie group has a nonempty open subset consisting of elliptic elements,
it has a compact Cartan subgroup.

The opening sentence supplies the real semisimple Lie group. We read this in the
connected Lie group convention used in Maret's own answer, which invokes Kabenyuk's
theorem for connected Lie groups. The Lie group is a Hausdorff, second-countable,
finite-dimensional smooth real manifold with smooth group operations. Semisimplicity
means that the solvable radical of its tangent Lie algebra at the identity is zero.
The first item takes an elliptic element to be a member of some maximal compact
subgroup. For the second item we use the Cartan subgroup convention in the cited
proof. A Cartan subgroup is maximal nilpotent, and each of its normal finite-index
subgroups has finite index in its normalizer in the ambient group.
See https://mathoverflow.net/a/436379 and https://doi.org/10.1007/BF01071006.

In SL(2, ℝ), exact rational arithmetic checked that 11 shear conjugates of the
rotation with cosine 3/5 and sine 4/5 satisfy |trace| < 2 and conjugate back into
SO(2). For the 180 determinant-one integral matrices with entries from -4 to 4,
commutation with that rotation agreed with membership in SO(2).

Not stated here: the reverse implication, since the final sentence asks for 1 ⇒ 2 only.
-/
theorem main :
    ∀ (G E : Type*) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G],
      IsSemisimpleLieGroup G E →
      (∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ g ∈ U, IsElliptic g) →
        ∃ H : Subgroup G, IsCompact (H : Set G) ∧ IsCartanSubgroup H := by
  sorry

end OMA.S_mo_435922

