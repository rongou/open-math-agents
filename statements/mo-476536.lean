import Mathlib

namespace OMA.S_mo_476536

/-- A matrix `Q` on a finite state space `S` is a conservative Markov generator (Q-matrix)
if its off-diagonal entries are non-negative and every row sums to zero. -/
def IsMarkovGenerator {S : Type*} [Fintype S] (Q : Matrix S S ℝ) : Prop :=
  (∀ s s', s ≠ s' → 0 ≤ Q s s') ∧ (∀ s, ∑ s', Q s s' = 0)

/-- The random evolution operator matrix on the product state space `X × Y` associated to
a family of generators `(A y)` on `X` and a generator `B` on `Y`. -/
def randomEvolutionMatrix {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Y → Matrix X X ℝ) (B : Matrix Y Y ℝ) : Matrix (X × Y) (X × Y) ℝ :=
  fun p q =>
    (if p.2 = q.2 then A p.2 p.1 q.1 else 0) +
    (if p.1 = q.1 then B p.2 q.2 else 0)

/-- For finite state spaces `X` and `Y`, if each `A y` is a Markov generator on `X` and `B` is
a Markov generator on `Y`, then the random evolution operator
`L f (x, y) = A_y f(·, y)(x) + B f(x, ·)(y)` is a Markov generator on `X × Y`, satisfies the
positive maximum principle, and annihilates constant functions. -/
theorem main :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (A : Y → Matrix X X ℝ) (B : Matrix Y Y ℝ),
      (∀ y, IsMarkovGenerator (A y)) →
      IsMarkovGenerator B →
      IsMarkovGenerator (randomEvolutionMatrix A B) ∧
      (∀ (f : X × Y → ℝ) (x : X) (y : Y),
        (randomEvolutionMatrix A B).mulVec f (x, y) =
          (A y).mulVec (fun x' => f (x', y)) x + B.mulVec (fun y' => f (x, y')) y) ∧
      (∀ (f : X × Y → ℝ) (p : X × Y),
        (∀ q, f q ≤ f p) → (randomEvolutionMatrix A B).mulVec f p ≤ 0) := by
  sorry

end OMA.S_mo_476536
