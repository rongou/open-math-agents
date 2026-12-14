import Mathlib

/-!
# Locally flat immersions in codimension one

Source: https://mathoverflow.net/questions/424953
Credit: @sturdy4days

The question asks whether a compact topological manifold that immerses in
codimension one admits a locally flat immersion in the same dimension. The
manifold is Hausdorff, second countable and locally Euclidean without boundary.
Flatness is tested on the image of each local sheet, allowing distinct sheets
of the immersion to intersect.
-/

namespace OMA.S_mo_424953

universe u

/-- A topological immersion restricts to an embedding on a neighborhood of each point. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/statements/mo-500675.lean#L21-L23 (via LTS Wiki)
def IsTopologicalImmersion {M : Type u} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]
    (f : M → N) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    Topology.IsEmbedding (fun y : U => f y)

/-- In suitable ambient coordinates the embedded sheet is a coordinate subspace. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/statements/mo-260870.lean#L38-L44 (via LTS Wiki)
def IsLocallyFlatEmbedding (n N : ℕ) {M : Type u} [TopologicalSpace M]
    (f : M → EuclideanSpace ℝ (Fin N)) : Prop :=
  Topology.IsEmbedding f ∧
    ∀ x : M, ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)))
      (h : U ≃ₜ EuclideanSpace ℝ (Fin N)), f x ∈ U ∧
        ∀ y : U, (y : EuclideanSpace ℝ (Fin N)) ∈ Set.range f ↔
          ∀ i : Fin N, n ≤ i.val → h y i = 0

/-- Each point has an open source neighborhood on which the map is a locally flat embedding. -/
def IsLocallyFlatImmersion (n : ℕ) {M : Type u} [TopologicalSpace M]
    (f : M → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    IsLocallyFlatEmbedding n (n + 1) (fun y : U => f y)

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    (∃ f : M → EuclideanSpace ℝ (Fin (n + 1)), IsTopologicalImmersion f) →
      ∃ g : M → EuclideanSpace ℝ (Fin (n + 1)), IsLocallyFlatImmersion n g := by
  sorry

end OMA.S_mo_424953
