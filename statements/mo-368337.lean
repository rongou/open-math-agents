import Mathlib

/-!
# Every immersion can be deformed to have only transverse self-intersections

Source: https://mathoverflow.net/questions/368337
Asked by Eduardo Longa.
Credit: @evnsnclr
-/

namespace OMA.S_mo_368337

open scoped Manifold ContDiff Topology

universe u v

variable {n k : ℕ} {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) N]

/-- Two distinct preimages of the same value give transverse branches when the ranges
of their differentials span the tangent space at that value. -/
def HasTransverseSelfIntersections (g : M → N) : Prop :=
  ∀ ⦃x y : M⦄, x ≠ y → ∀ h : g x = g y,
    (mfderiv (𝓡 n) (𝓡 (n + k)) g x).range ⊔
        (h.symm ▸ (mfderiv (𝓡 n) (𝓡 (n + k)) g y).range) = ⊤

/--
Eduardo Longa asks whether every immersion from a smooth n-manifold to a smooth
(n + k)-manifold can be joined by a smooth family of immersions to an immersion
whose self-intersections are transverse. https://mathoverflow.net/questions/368337

The opening sentence uses smooth manifolds in the usual finite-dimensional real,
Hausdorff, second-countable, boundaryless sense. The displayed dimensions are
n and n + k, with n and k natural numbers. Here immersion uses Mathlib's smooth
immersion predicate. The requested smooth map on M × [0,1] uses the product
manifold structure with boundary and includes smoothness at both endpoints.
The third bullet uses transverse self-intersections in the pairwise sense:
each pair of distinct preimages of a common value has tangent images spanning
the ambient tangent space at that value.

For a numerical control, take two copies of the real line with slices
x ↦ (x, 0) and x ↦ (x, t x). Exact rational rank checks at t = 0, 1/2 and 1
gave rank one on each branch and span ranks one, two and two, respectively.
For the xy- and xz-planes in real three-space, the two rank-two branch images
had span rank three, as required for a transverse intersection along a line.

Not stated here: the conditional hypersurface and Euclidean-target questions,
which are special cases of the central claim.

Petrunin gives a Sard's lemma argument at https://mathoverflow.net/a/437481.
-/
theorem main :
    ∀ (n k : ℕ) (M : Type u) (N : Type v)
      [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M]
      [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) N]
      [T2Space N] [SecondCountableTopology N] [IsManifold (𝓡 (n + k)) ∞ N]
      (f : M → N),
    Manifold.IsImmersion (𝓡 n) (𝓡 (n + k)) ∞ f →
    ∃ F : M × Set.Icc (0 : ℝ) 1 → N,
      ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + k)) ∞ F ∧
      (fun p : M ↦ F (p, ⊥)) = f ∧
      (∀ t, Manifold.IsImmersion (𝓡 n) (𝓡 (n + k)) ∞ (fun p : M ↦ F (p, t))) ∧
      HasTransverseSelfIntersections (n := n) (k := k) (fun p : M ↦ F (p, ⊤)) := by
  sorry

end OMA.S_mo_368337
