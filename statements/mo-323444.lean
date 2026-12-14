import Mathlib

/-!
# Integral geometry for general closed smooth manifolds

Source: https://mathoverflow.net/questions/323444
Credit: @bufoproover

Let `n` be a positive integer and `M` a closed smooth manifold of dimension `2n`.
Write `Diff(M)` for the group of all smooth self-diffeomorphisms of `M`. For a
closed embedded smooth `n`-dimensional submanifold `L` of `M`, let `T(L)` consist
of those `f` in `Diff(M)` for which `f(L)` is transverse to `L`. Define `I(L)`
on `T(L)` by assigning to `f` the number of points in `L ∩ f(L)`.

What can be recovered about `L` from `I(L)`? In particular, does there exist a
compact closed subgroup `G` of `Diff(M)` such that the `G`-orbit of every such
`L` can be recovered from `I(L)`? The statement below gives the affirmative
answer to this existence question. Recovery means that any two submanifolds
with the same partial function, including its domain and all its values, lie
in the same `G`-orbit. The subgroup may depend on `M` but not on `L`.

The manifolds are real, Hausdorff, second countable, and without boundary.
Closed means compact for `M` and closed as a subset of `M` for `L`.
A submanifold is represented by a subset with a smooth manifold structure on
its subtype, with the subspace topology and with the inclusion a smooth
embedding. Transversality means that the two tangent images span the ambient
tangent space at every common point; it holds vacuously if there is no common
point. The count is a natural number and counts points without signs or
multiplicities. Compactness and closedness of `G` refer to the compact-open
smooth topology on `Diff(M)`, expressed using derivatives of every
nonnegative order on compact subsets in source and target charts.

The source also suggests that diffeomorphisms near the identity may give an
upper bound on the sum of the Betti numbers via Morse theory, and mentions
the Funk transform on even-dimensional spheres as motivation.
-/

namespace OMA.S_mo_323444

open Manifold
open scoped ContDiff Manifold

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def model (d : ℕ) := 𝓘(ℝ, E d)

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E (2 * n)) M]

abbrev Diff := Diffeomorph (model (2 * n)) (model (2 * n)) M M ∞

abbrev diffTopology : TopologicalSpace (Diff n M) :=
  TopologicalSpace.generateFrom
    {V : Set (Diff n M) |
      ∃ (x y : M) (C : Set (E (2 * n))) (r : ℕ)
        (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin r => E (2 * n)) (E (2 * n)))),
        let e := chartAt (E (2 * n)) x
        let e' := chartAt (E (2 * n)) y
        IsCompact C ∧ C ⊆ e.target ∧ IsOpen U ∧
          V = {f : Diff n M |
            Set.MapsTo (fun z => f (e.symm z)) C e'.source ∧
              Set.MapsTo
                (iteratedFDeriv ℝ r (fun z => e' (f (e.symm z)))) C U}}

def IsDiffSubgroup (G : Set (Diff n M)) : Prop :=
  Diffeomorph.refl (model (2 * n)) M ∞ ∈ G ∧
    (∀ f ∈ G, f.symm ∈ G) ∧
    (∀ f ∈ G, ∀ g ∈ G, f.trans g ∈ G)

def transverseImage (L : Set M) [ChartedSpace (E n) L] (f : Diff n M) : Prop :=
  ∀ x y : L, (x : M) = f (y : M) →
    (mfderiv (model n) (model (2 * n)) (Subtype.val : L → M) x).toLinearMap.range ⊔
      (mfderiv (model n) (model (2 * n)) (fun z : L => f (z : M)) y).toLinearMap.range =
      ⊤

noncomputable def intersectionData (L : Set M) [ChartedSpace (E n) L] :
    PFun (Diff n M) ℕ :=
  fun f => ⟨transverseImage n M L f, fun _ => (L ∩ ((f : M → M) '' L)).ncard⟩

theorem main :
    ∀ (_hn : 0 < n) [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [IsManifold (model (2 * n)) ∞ M],
    ∃ G : Set (Diff n M),
      IsDiffSubgroup n M G ∧
      @IsCompact (Diff n M) (diffTopology n M) G ∧
      @IsClosed (Diff n M) (diffTopology n M) G ∧
      ∀ (L K : Set M) [ChartedSpace (E n) L] [ChartedSpace (E n) K]
        [IsManifold (model n) ∞ L] [IsManifold (model n) ∞ K],
        IsClosed L → IsClosed K →
        IsSmoothEmbedding (model n) (model (2 * n)) ∞ (Subtype.val : L → M) →
        IsSmoothEmbedding (model n) (model (2 * n)) ∞ (Subtype.val : K → M) →
        intersectionData n M L = intersectionData n M K →
        ∃ g ∈ G, (g : M → M) '' L = K := by
  sorry

end OMA.S_mo_323444
