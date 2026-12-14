import Mathlib
/-! # Classical spaces with quantum symmetry but no classical symmetry
https://mathoverflow.net/questions/466406

Transfer the graph examples given in the question to finite metric spaces (quantum isometries in the finite distance-matrix sense). A magic unitary over a unital C*-algebra witnessing noncommuting coefficients detects a nonclassical universal quantum permutation group. Preservation of a label means products vanish for mismatched labels.
-/
namespace OMA.S_mo_466406
open scoped BigOperators
structure Magic {X A : Type} [Fintype X] [CStarAlgebra A] (u : X → X → A) : Prop where
  proj : ∀ i j, u i j * u i j = u i j
  selfAdj : ∀ i j, star (u i j) = u i j
  row : ∀ i, ∑ j, u i j = 1
  col : ∀ j, ∑ i, u i j = 1
  rowOrth : ∀ i j k, j ≠ k → u i j * u i k = 0
  colOrth : ∀ i j k, i ≠ j → u i k * u j k = 0

def Preserves {X A L : Type} [Mul A] [Zero A] (u : X → X → A) (label : X → X → L) : Prop :=
  ∀ i j k l, label i k ≠ label j l → u i j * u k l = 0

theorem main : ∀ {X A : Type} [Fintype X] [CStarAlgebra A] (G : SimpleGraph X)
  (rigid : ∀ f : G ≃g G, ∀ x, f x = x) (u : X → X → A), Magic u →
  (∃ i j k l, u i j * u k l ≠ u k l * u i j) → Preserves u G.Adj →
  ∃ m : MetricSpace X, (letI := m; ∀ f : X ≃ᵢ X, ∀ x, f x = x) ∧
    ∃ v : X → X → A, Magic v ∧ (∃ i j k l, v i j * v k l ≠ v k l * v i j) ∧ Preserves v m.dist := by sorry
end OMA.S_mo_466406
