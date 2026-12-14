import Mathlib

/-! Triangulation of manifolds with corners
https://mathoverflow.net/questions/281345 -/
namespace OMA.S_mo_281345
open Set
open scoped ContDiff

abbrev Ambient (n : ℕ) := Fin n → ℝ

structure Cell (n : ℕ) where
  dim : ℕ
  vertex : Fin (dim + 1) → Ambient n
  independent : AffineIndependent ℝ vertex

def Cell.region {n} (c : Cell n) : Set (Ambient n) :=
  {x | ∃ w : Fin (c.dim + 1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • c.vertex i = x}

def carrier {n k} (c : Fin k → Cell n) := ⋃ i, (c i).region

def compatible {n k} (c : Fin k → Cell n) : Prop := ∀ i j,
  Disjoint (closure (c i).region) (closure (c j).region) ∨
  ∃ l, closure (c i).region ∩ closure (c j).region = closure (c l).region

theorem main : ∀ (d : ℕ), 0 < d → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [Nonempty M] [ChartedSpace (EuclideanQuadrant d) M]
    [IsManifold (modelWithCornersEuclideanQuadrant d) ∞ M],
    ∃ (n k : ℕ) (c : Fin k → Cell n), compatible c ∧ Nonempty (M ≃ₜ carrier c) := by sorry
end OMA.S_mo_281345
