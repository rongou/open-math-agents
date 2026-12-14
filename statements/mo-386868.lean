import Mathlib

namespace OMA.S_mo_386868

open TopologicalSpace

universe u v

/-- A degree-one Čech cocycle on an open cover with constant coefficients in A. -/
structure CechOneCocycle {M : Type u} [TopologicalSpace M] {ι : Type v}
    (U : ι → Opens M) (A : Type) [AddGroup A] where
  value (i j : ι) : LocallyConstant ↥(U i ⊓ U j) A
  cocycle (i j k : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value i j ⟨x, ⟨hi, hj⟩⟩ + value j k ⟨x, ⟨hj, hk⟩⟩ = value i k ⟨x, ⟨hi, hk⟩⟩

/--
GabrieleBenedetti, https://mathoverflow.net/questions/386868

Does the reduction map from integral to mod-two Čech cohomology in degree one
have zero image on every closed manifold? In cocycle terms, every integral
one-cocycle on an open cover must reduce to a coboundary on some open refinement.

The question starts with complex line bundles over a closed manifold M.
Here a closed manifold is a compact Hausdorff,
second-countable space charted over real Euclidean space of arbitrary finite
dimension. The displayed coefficient sequence specifies reduction modulo two,
represented by the integer cast to ZMod 2. The displayed Čech sequence is
represented in degree one by locally constant functions on open intersections
and equality of classes after refinement. A covering family can be refined
using at most one chosen neighborhood per point, so the refinement index type
can be in the universe of the manifold.

On the single-open cover of a point, the cocycle equation forces zero. As
finite controls, I enumerated the mod-two solutions of that equation and
compared the reduction (0, 1) on the two overlap components of a circle
covered by two connected arcs with the coboundaries (0, 0) and (1, 1).
A primitive on a refinement would glue to one on the original cover by the
cocycle identity. Pullback along a torus projection preserves the circle
counterexample since the projection has a section.

Not stated here: The alternative explanation involving square roots with a
chosen square isomorphism and the comparison with metalinear and metaplectic
structures are separate from the explicit zero-image question.
-/
theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      (ι : Type v) (U : ι → Opens M), IsOpenCover U → ∀ c : CechOneCocycle U ℤ,
      ∃ (κ : Type u) (V : κ → Opens M), IsOpenCover V ∧
        ∃ (r : κ → ι) (hr : ∀ a, V a ≤ U (r a))
          (b : ∀ a, LocallyConstant ↥(V a) (ZMod 2)),
          ∀ (a d : κ) (x : M) (ha : x ∈ V a) (hd : x ∈ V d),
            (c.value (r a) (r d) ⟨x, ⟨hr a ha, hr d hd⟩⟩ : ZMod 2) =
              b d ⟨x, hd⟩ - b a ⟨x, ha⟩ := by
  sorry

end OMA.S_mo_386868
