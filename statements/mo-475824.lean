import Mathlib

/-!
# Isogeny of compact Lie group with central circle

MathOverflow question by onefishtwofish, https://mathoverflow.net/questions/475824.
Joshua Mundinger gives a construction at https://mathoverflow.net/a/475890.

Given a connected compact Lie group and a specified central circle subgroup, does
the group admit a quotient presentation by a product of the circle and a compact
Lie group, with finite kernel projecting injectively to the circle and with the
circle factor mapping onto the specified subgroup?

The first sentence calls the given subgroup a central circle in a Lie group.
We use the complex unit circle `Circle` and specify its subgroup by a smooth
injective homomorphism with central range. Compactness and the Hausdorff property
make this a topological embedding. In both sentences, Lie groups are Hausdorff smooth real
manifolds modeled on finite-dimensional Euclidean spaces. Compactness gives
second countability for these manifolds.

The quotient and the three conditions in the second sentence are expressed by a
smooth surjective homomorphism. Compactness of the product and the Hausdorff
property of the target give the quotient topology, and `q.ker` is the finite
normal subgroup in the presentation. The range of the restriction to the circle
factor is the specified central range. Faithfulness means that the first
coordinate is injective on `q.ker`. The second factor has no connectedness
requirement.

Controls. On the 144-point grid of twelfth roots of unity in the two-torus, checked
that the multiplication map for the circle of slope (2, 3) and the complement
of slope (1, 1) hits every grid point, has singleton kernel and has the specified
circle image. For the standard presentation of U(2), checked on 6912 pairs that
multiplying the sampled SU(2) matrices by a sampled phase gives unitary matrices
and that taking a square root of the determinant recovers the SU(2) factor up
to sign. On the same grid the kernel has both sign pairs, with distinct first
coordinates, and the circle factor maps to scalar matrices.
-/

namespace OMA.S_mo_475824

open scoped Manifold ContDiff

universe u

theorem main :
    ∀ (n : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [T2Space G]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
      [CompactSpace G] [ConnectedSpace G] (i : Circle →* G),
    ContMDiff (𝓡 1) (𝓡 n) ∞ i → Function.Injective i → i.range ≤ Subgroup.center G →
    ∃ (m : ℕ) (H : Type u) (groupH : Group H) (topologyH : TopologicalSpace H),
      letI := groupH
      letI := topologyH
      ∃ chartH : ChartedSpace (EuclideanSpace ℝ (Fin m)) H,
        letI := chartH
        T2Space H ∧ LieGroup (𝓡 m) ∞ H ∧ CompactSpace H ∧
          ∃ q : Circle × H →* G,
            ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 n) ∞ q ∧
            Function.Surjective q ∧
            Finite q.ker ∧
            Function.Injective (fun z : q.ker => (z : Circle × H).1) ∧
            (q.comp (MonoidHom.inl Circle H)).range = i.range := by
  sorry

end OMA.S_mo_475824
