import Mathlib

/-!
# MathOverflow 46930: In search for isotropic graphs: Straight lines and parallels

Question URL: https://mathoverflow.net/questions/46930
Asker: Hans-Peter Stricker

The asker proposes defining a "straight line" in an infinite planar tiling graph as a maximal
(infinite) set of vertices that are pairwise "straightly connected" (meaning there is a unique
shortest path of finite length between any two of them), and asks (Question 1) whether this
definition passes the litmus test that every planar tiling graph can be drawn in the plane so
that straight graph lines map to straight geometric lines.

We formalize this litmus test for the regular hexagonal tiling graph (the brick-wall graph on
`ℤ × ℤ`): does there exist an injective non-collinear drawing `f : ℤ × ℤ → ℝ × ℝ` mapping every
infinite straight graph line into a geometric straight line in `ℝ²`?
-/

namespace OMA.S_mo_46930

/-- The regular hexagonal tiling (brick-wall) graph on `ℤ × ℤ`. -/
def hexGraph : SimpleGraph (ℤ × ℤ) where
  Adj u v :=
    (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
    (u.1 = v.1 ∧ ((Even (u.1 + u.2) ∧ v.2 = u.2 + 1) ∨ (Odd (u.1 + u.2) ∧ u.2 = v.2 + 1)))
  symm := ⟨by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ (⟨hy, hx⟩ | ⟨hx, h⟩)
    · left; exact ⟨hy.symm, hx.symm⟩
    · right
      refine ⟨hx.symm, ?_⟩
      rcases h with ⟨he, hy⟩ | ⟨ho, hy⟩
      · right
        refine ⟨?_, hy⟩
        rcases he with ⟨k, hk⟩
        exact ⟨k, by dsimp only at *; omega⟩
      · left
        refine ⟨?_, hy⟩
        rcases ho with ⟨k, hk⟩
        exact ⟨k, by dsimp only at *; omega⟩⟩
  loopless := ⟨by
    rintro ⟨x, y⟩ (⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩) <;> omega⟩

/-- Two vertices in a graph are straightly connected iff there is a unique shortest path
(of finite length) between them. -/
def StraightlyConnected {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ q : G.Walk x y, q.length ≤ p.length → q = p

/-- An infinite straight line in `G` is an infinite maximal set of pairwise straightly connected
vertices. -/
def IsInfiniteStraightLine {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Infinite ∧ Maximal (fun T : Set V => ∀ x ∈ T, ∀ y ∈ T, StraightlyConnected G x y) S

/-- A subset of `ℝ²` lies on a single geometric straight line. -/
def OnGeometricLine (A : Set (ℝ × ℝ)) : Prop :=
  ∃ p v : ℝ × ℝ, v ≠ (0, 0) ∧ ∀ q ∈ A, ∃ t : ℝ, q = (p.1 + t * v.1, p.2 + t * v.2)

/-- Question 1 of MO 46930: Does the regular hexagonal tiling graph admit an injective
non-collinear drawing in `ℝ²` that maps every infinite straight graph line into a geometric
straight line? -/
theorem main :
    ∃ f : ℤ × ℤ → ℝ × ℝ,
      Function.Injective f ∧
      ¬ OnGeometricLine (Set.range f) ∧
      ∀ S : Set (ℤ × ℤ), IsInfiniteStraightLine hexGraph S → OnGeometricLine (f '' S) := by
  sorry

end OMA.S_mo_46930
