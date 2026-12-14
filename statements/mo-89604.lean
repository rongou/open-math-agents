import Mathlib

/-!
# Boundaries of noncompact contractible manifolds

Source: https://mathoverflow.net/questions/89604 (Igor Belegradek, CC BY-SA 3.0).

A closed connected topological `m`-manifold `B` is homeomorphic to the boundary of a compact
contractible topological `(m + 1)`-manifold if and only if `B` is an integer homology `m`-sphere
(Freedman for `m = 3`, Kervaire and Freedman–Quinn for `m > 3`). Moreover, if `W` is a compact
contractible topological `(m + 1)`-manifold with boundary `Σ = ∂W` and `U ⊊ Σ` is any proper open
subset, then `U ∪ Int(W)` is a noncompact contractible topological `(m + 1)`-manifold with boundary
`U`.

MathOverflow 89604 asks for a characterization of the boundaries of *noncompact* contractible
topological manifolds, and the discussion examines whether a connected noncompact boundaryless
topological `m`-manifold (`m ≥ 1`) bounds a noncompact contractible topological `(m + 1)`-manifold
if and only if it embeds as an open subset of a closed connected topological integer homology
`m`-sphere. (For `m = 1` and `m = 2`, every such boundary indeed embeds as an open subset of `S^m`;
the dimension condition `m ≥ 1` excludes `m = 0`, where the noncompact contractible `1`-manifold
`[0, ∞)` has compact boundary `{0}`.)

## Formalization

* A boundaryless topological `m`-manifold is a Hausdorff, second-countable space equipped with
  `ChartedSpace (EuclideanSpace ℝ (Fin m)) B`.
* A topological `(m + 1)`-manifold with boundary is a Hausdorff, second-countable space equipped
  with `ChartedSpace (EuclideanHalfSpace (m + 1)) W`, whose boundary is `(𝓡∂ (m + 1)).boundary W`.
* `IsHomologySphere m M` states that for every `k : ℕ`, the `k`-th singular homology group of `M`
  with `ℤ` coefficients is isomorphic in `AddCommGrpCat` to that of the unit `m`-sphere
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`.
* `BoundsNoncompactContractible m B` asserts the existence of a noncompact contractible topological
  `(m + 1)`-manifold with boundary `W` whose boundary `(𝓡∂ (m + 1)).boundary W` is homeomorphic to
  `B`.
* `EmbedsOpenInHomologySphere m B` asserts the existence of a compact connected boundaryless
  topological integer homology `m`-sphere `S` and an open subset `U ⊆ S` homeomorphic to `B`.
* `theorem main` states the proposed equivalence `BoundsNoncompactContractible m B ↔
  EmbedsOpenInHomologySphere m B` for every `m ≥ 1` and every connected noncompact boundaryless
  topological `m`-manifold `B`.
-/

namespace OMA.S_mo_89604

open CategoryTheory AlgebraicTopology
open scoped Manifold

/-- A topological space `M` is an integer homology `m`-sphere if for every `k : ℕ`, its `k`-th
singular homology group with `ℤ`-coefficients is isomorphic to that of the standard `m`-sphere
`S^m ⊆ ℝ^{m+1}`. -/
def IsHomologySphere (m : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  ∀ k : ℕ,
    Nonempty
      (((singularHomologyFunctor AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of M) ≅
       ((singularHomologyFunctor AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)).obj
         (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))

/-- A topological space `B` bounds a noncompact contractible topological `(m + 1)`-manifold if
there exists a Hausdorff, second-countable, noncompact, contractible topological `(m + 1)`-manifold
with boundary `W` whose boundary `(𝓡∂ (m + 1)).boundary W` is homeomorphic to `B`. -/
def BoundsNoncompactContractible (m : ℕ) (B : Type) [TopologicalSpace B] : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
    (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) W),
    ¬ CompactSpace W ∧
    ContractibleSpace W ∧
    Nonempty (B ≃ₜ (𝓡∂ (m + 1)).boundary W)

/-- A topological space `B` embeds as an open subset of a closed topological integer homology
`m`-sphere if there exist a compact, connected, Hausdorff, second-countable boundaryless
topological `m`-manifold `S` satisfying `IsHomologySphere m S` and an open subset `U ⊆ S`
homeomorphic to `B`. -/
def EmbedsOpenInHomologySphere (m : ℕ) (B : Type) [TopologicalSpace B] : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : SecondCountableTopology S)
    (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) S),
    IsHomologySphere m S ∧
    ∃ U : Set S, IsOpen U ∧ Nonempty (B ≃ₜ U)

/-- Characterization question for MathOverflow 89604: for every `m ≥ 1`, does a connected
noncompact boundaryless topological `m`-manifold `B` bound a noncompact contractible topological
`(m + 1)`-manifold if and only if `B` embeds as an open subset of a closed connected topological
integer homology `m`-sphere? -/
theorem main :
    ∀ (m : ℕ) (_ : 1 ≤ m) (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
      [ConnectedSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin m)) B],
      ¬ CompactSpace B →
      (BoundsNoncompactContractible m B ↔ EmbedsOpenInHomologySphere m B) := by
  sorry

end OMA.S_mo_89604
