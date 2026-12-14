import Mathlib

/-! # Do braid normal forms conceal information better than random braid relations?
Source: https://mathoverflow.net/questions/243065

For the ordinary non-lazy walk, a general parity obstruction prevents mixing.
Words below use the positive Artin presentation on `n` generators. -/
namespace OMA.S_mo_243065
abbrev Word (n : ℕ) := List (Fin n)
def Comm {n : ℕ} (x y : Word n) : Prop :=
  ∃ (l r : Word n) (i j : Fin n),
    (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
    x = l ++ [i,j] ++ r ∧ y = l ++ [j,i] ++ r
def Triple {n : ℕ} (x y : Word n) : Prop :=
  ∃ (l r : Word n) (i j : Fin n), j.val = i.val + 1 ∧
    x = l ++ [i,j,i] ++ r ∧ y = l ++ [j,i,j] ++ r
abbrev H {n : ℕ} (b : Word n) :=
  {w : Word n // Relation.EqvGen (fun x y => Comm x y ∨ Triple x y) b w}
def commSetoid {n : ℕ} (b : Word n) : Setoid (H b) where
  r x y := Relation.EqvGen Comm x.val y.val
  iseqv := ⟨fun x => .refl x.val, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩
abbrev V {n : ℕ} (b : Word n) := Quotient (commSetoid b)
def Edge {n : ℕ} {b : Word n} (u v : V b) : Prop :=
  ∃ x y : H b, Quotient.mk (commSetoid b) x = u ∧ Quotient.mk (commSetoid b) y = v ∧
    (Triple x.val y.val ∨ Triple y.val x.val)
open scoped BigOperators
/-- Any non-lazy stochastic walk on the graph stays at total variation distance
at least one half from every stationary probability distribution, at every time.
Thus the usual mixing time with threshold `1/4` is infinite. The coloring is
parity of the sum of generator indices (not parity of word length). -/
theorem main : ∀ (n : ℕ) (b : Word n) [Fintype (V b)] [DecidableEq (V b)]
    (P : V b → V b → ℝ) (π : V b → ℝ),
    (∀ u v, 0 ≤ P u v) → (∀ u, ∑ v, P u v = 1) →
    (∀ u v, ¬ Edge u v → P u v = 0) →
    (∀ v, 0 ≤ π v) → (∑ v, π v = 1) →
    (∀ v, ∑ u, π u * P u v = π v) →
    ∀ (a : V b) (t : ℕ),
    let evolve := fun (μ : V b → ℝ) v => ∑ u, μ u * P u v
    let start := fun v : V b => if v = a then (1 : ℝ) else 0
    1 / 2 ≤ (∑ v, |(evolve^[t]) start v - π v|) / 2 := by sorry
end OMA.S_mo_243065
