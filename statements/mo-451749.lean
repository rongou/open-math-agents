import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Basic

/-!
# Line Graph with a Pendant Edge Is Not Pseudotransitive in the Local Topology

Source: https://mathoverflow.net/questions/451749 (question body and comments 1-3).
The question defines the Benjamini-Schramm local topology on connected, locally finite
rooted graphs via `r`-ball neighborhoods `N_r(G, o)`. Asked for an explicit example of a
connected, locally finite rooted graph that is not pseudotransitive, the author replies:
"gluing a single pendant edge to the infinite line graph."

Conventions: `lineGraph` is the two-way infinite path on `ℤ` (`a ~ b ↔ a + 1 = b ∨ b + 1 = a`),
and `pendantLine` is `lineGraph` on `Option ℤ` with a single pendant vertex `none` adjacent
to `some 0`. The `r`-ball `ball G v r` is `{w | ∃ p : G.Walk v w, p.length ≤ r}`, and
`RootedBallIso G u H v r` is a bijection between `ball G u r` and `ball H v r` sending `u` to
`v` and preserving adjacency. We state that `pendantLine` is connected and locally finite,
that `(lineGraph, 0)` lies in the local closure of re-rootings of `pendantLine` (for every
`r : ℕ`, there exists a vertex `w` of `pendantLine` whose `r`-ball is rooted-isomorphic to
the `r`-ball of `(lineGraph, 0)`), yet `(pendantLine, some 0)` does not lie in the local
closure of re-rootings of `lineGraph` (no vertex of `lineGraph` has 1-ball rooted-isomorphic
to the 1-ball of `(pendantLine, some 0)`).

Credit: @yhay81

Not stated here: whether the notion of pseudotransitivity has an established name in the
literature.
-/

namespace OMA.S_mo_451749

/-- The infinite line graph on `ℤ`. -/
def lineGraph : SimpleGraph ℤ where
  Adj a b := a + 1 = b ∨ b + 1 = a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

/-- The infinite line graph `ℤ` with a single pendant vertex `none` glued at `some 0`. -/
def pendantLine : SimpleGraph (Option ℤ) where
  Adj u v :=
    (∃ a b : ℤ, u = some a ∧ v = some b ∧ (a + 1 = b ∨ b + 1 = a)) ∨
    (u = none ∧ v = some 0) ∨
    (u = some 0 ∧ v = none)
  symm := ⟨by
    intro u v h
    rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨b, a, rfl, rfl, hab.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨a, b, ha, hb, hab⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : a = b := Option.some.inj (ha.symm.trans hb)
      rcases hab with hab | hab <;> omega
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2⟩

/-- The closed `r`-ball around `v` in a simple graph `G`. -/
def ball {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {w : V | ∃ p : G.Walk v w, p.length ≤ r}

/-- A rooted isomorphism between the `r`-balls `(ball G u r, u)` and `(ball H v r, v)`. -/
def RootedBallIso {V W : Type*} (G : SimpleGraph V) (u : V) (H : SimpleGraph W) (v : W)
    (r : ℕ) : Prop :=
  ∃ e : ball G u r ≃ ball H v r,
    (e ⟨u, ⟨.nil, Nat.zero_le r⟩⟩).1 = v ∧
    ∀ x y : ball G u r, G.Adj x.1 y.1 ↔ H.Adj (e x).1 (e y).1

/-- `pendantLine` is connected and locally finite; `(lineGraph, 0)` lies in the local
closure of re-rootings of `pendantLine`, but `(pendantLine, some 0)` does not lie in the
local closure of re-rootings of `lineGraph`. -/
theorem main :
    pendantLine.Connected ∧
    (∀ v : Option ℤ, (pendantLine.neighborSet v).Finite) ∧
    (∀ r : ℕ, ∃ w : Option ℤ, RootedBallIso pendantLine w lineGraph 0 r) ∧
    (∀ v : ℤ, ¬ RootedBallIso pendantLine (some 0) lineGraph v 1) := by
  sorry

end OMA.S_mo_451749
