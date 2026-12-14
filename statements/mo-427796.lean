import Mathlib

/-!
# A line-removal game on the projective planes over `ℤ/7` and `ℤ/11`

Source: https://mathoverflow.net/questions/427796

Two players play on a finite projective plane `P`. A position is a set `S` of points, starting
with `S₀ = P`. A move from `S` consists of choosing a line `L` that contains at least three points
of `S` and replacing `S` by `S \ L`. The players alternate, and in the positive flavor of the game
the player who makes the last legal move wins. The source notes that starting from `P`, from
`P` minus a line, or from `P` minus two lines are equivalent versions of the game.

**Question.** As a minimum, decide which player has a winning strategy for the projective planes
over `ℤ/7` and over `ℤ/11`, starting from `S₀ = P`.

`main` states that the second player has a winning strategy (the first player loses) for both
planes, in the positive flavor. A direct computer search shows that this is the case for the
planes over `ℤ/3` and `ℤ/5`, while the first player wins over `ℤ/2`, where the game lasts one
move; `main` asserts that the pattern for odd primes persists for `7` and `11`.

Formalization. The points and the lines of the plane over `ZMod p` are both given by
`Projectivization (ZMod p) (Fin 3 → ZMod p)`, a point `x` lies on a line `L` when the dot product of
representatives vanishes, and positions are finite sets of points. `Wins p S` says that the
player to move from `S` has a winning strategy: some legal move leads to a position from which
the opponent has no winning strategy. It is defined by well-founded recursion on the number of
points, which decreases by at least three in every move.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_427796

open Classical

abbrev Pt (p : ℕ) [Fact p.Prime] : Type := Projectivization (ZMod p) (Fin 3 → ZMod p)

def Inc (p : ℕ) [Fact p.Prime] (x L : Pt p) : Prop :=
  dotProduct x.rep L.rep = 0

noncomputable def Wins (p : ℕ) [Fact p.Prime] (S : Finset (Pt p)) : Prop :=
  ∃ L : Pt p, ∃ _ : 3 ≤ (S.filter fun x => Inc p x L).card,
    ¬ Wins p (S.filter fun x => ¬ Inc p x L)
termination_by S.card
decreasing_by
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => Inc p x L)
  omega

noncomputable def allPoints (p : ℕ) [Fact p.Prime] [NeZero p] : Finset (Pt p) :=
  (Set.toFinite (Set.univ : Set (Pt p))).toFinset

theorem main :
    (haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩; ¬ Wins 7 (allPoints 7)) ∧
    (haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩; ¬ Wins 11 (allPoints 11)) := by
  sorry

end OMA.S_mo_427796
