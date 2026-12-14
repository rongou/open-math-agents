import FormalConjectures.ErdosProblems.«94»

-- Reduction Erdos94.erdos_94.variants.regular_ngon.R3 of Erdős Problem 94 (regular n-gon variant)
-- Credit: @bigdegenenergy
--
-- Geometric cocircularity reduction of the Erdős-Fishburn regular n-gon conjecture:
--   H1  Cyclic special case (holds for every n : ℕ, with no small-n exceptions):
--       every convex-independent finite point set P ⊂ ℝ² that is cocircular
--       (Cospherical (P : Set ℝ²)) has sum of squared distance multiplicities at most
--       that of the regular n-gon. On a circle each point has at most 2 points at any
--       given chord length, bounding every multiplicity by n, and discrete convexity
--       over ∑ f(u) = n.choose 2 matches the exact chord-multiplicity spectrum of
--       Erdos94.regularNGon n.
--   H2  Complementary open non-cyclic case (asymptotic in n, accounting for small
--       non-cyclic counterexamples such as the 60-degree rhombus at n = 4 with
--       5^2 + 1^2 = 26 > 20): for sufficiently large n, every non-cocircular
--       convex-independent n-point set P ⊂ ℝ² also satisfies the regular n-gon bound.

open Filter EuclideanGeometry

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3

/-- Cyclic convex n-gons: for every n : ℕ, any cocircular convex-independent set of n points
in ℝ² has sum of squared distance multiplicities at most that of the regular n-gon. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ P : Finset ℝ²,
    P.card = n → ConvexIndep (P : Set ℝ²) → Cospherical (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      ∑ u ∈ distanceSet (Erdos94.regularNGon n),
        (distanceMultiplicity (Erdos94.regularNGon n) u : ℝ) ^ 2

/-- Non-cyclic convex n-gons (the open Erdős-Fishburn remainder): for sufficiently large n,
any non-cocircular convex-independent set of n points in ℝ² has sum of squared distance
multiplicities at most that of the regular n-gon. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ²,
    P.card = n → ConvexIndep (P : Set ℝ²) → ¬ Cospherical (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      ∑ u ∈ distanceSet (Erdos94.regularNGon n),
        (distanceMultiplicity (Erdos94.regularNGon n) u : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @Erdos94.erdos_94.variants.regular_ngon := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  refine h2.mono fun n hn P hcard hconv => ?_
  by_cases hcosp : Cospherical (P : Set ℝ²)
  · exact h1 n P hcard hconv hcosp
  · exact hn P hcard hconv hcosp

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3
