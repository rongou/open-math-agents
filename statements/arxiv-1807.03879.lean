import Mathlib

/-!
# Random Cayley graphs of alternating groups as expanders

Source: E. Breuillard and A. Lubotzky, *Expansion in simple groups*,
https://arxiv.org/abs/1807.03879 (survey; it lists several open problems).

This file states **Problem 3.2 (a)** of the survey. For a finite group `G`, an integer `k ≥ 2`
and `ε > 0`, let `Expd(G, k, ε)` be the set of `k`-tuples `(x₁, …, x_k) ∈ G^k` for which the
Cayley graph `Cay(G; S)`, `S = {x₁^{±1}, …, x_k^{±1}}`, is `ε`-expanding, where (Section 2) a
graph with vertex set `V` is `ε`-expanding when every set `Y ⊆ V` with `|Y| ≤ |V|/2` has at
least `ε |Y|` edges going out of `Y` to its complement. Display (3) of the survey asks that

  `Prob (Expd(G, k, ε)) → 1` as `|G| → ∞`,

i.e. that a uniformly random `k`-tuple gives an `ε`-expanding Cayley graph with probability
tending to `1`. Breuillard, Green, Guralnick and Tao proved this for finite simple groups of
bounded rank. The survey states: "The corresponding problem for the family of alternating
groups `Alt(n)` with `n` growing to infinity is still wide open. Is there `ε > 0` and `k ≥ 2`
such that (3) holds when `G = Alt(n)`?" `main` states that the answer is yes.

Formalization. `Alt(n)` is `alternatingGroup (Fin n)`. The Cayley graph has an edge from `g`
to `s * g` for every `g` and every `s ∈ S` (the survey lets `s` act by left translation), so
the edges leaving `Y` are the pairs `(y, s)` with `y ∈ Y`, `s ∈ S` and `s * y ∉ Y`. The
probability of `Expd(Alt(n), k, ε)` is its cardinality divided by `|Alt(n)|^k`. Tuples that do
not generate `Alt(n)` give disconnected Cayley graphs, which are not `ε`-expanding, so no
separate generation hypothesis is needed.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_arxiv_1807_03879

open Filter Topology

def symmGens {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (x : Fin k → G) : Finset G :=
  Finset.univ.image x ∪ Finset.univ.image fun i => (x i)⁻¹

def edgesOut {G : Type*} [Group G] [DecidableEq G] (S Y : Finset G) : ℕ :=
  ((Y ×ˢ S).filter fun p => p.2 * p.1 ∉ Y).card

def IsExpanding {G : Type*} [Group G] [Fintype G] [DecidableEq G] (ε : ℝ) (S : Finset G) :
    Prop :=
  ∀ Y : Finset G, 2 * Y.card ≤ Fintype.card G → ε * Y.card ≤ edgesOut S Y

noncomputable def expandingProbability (n k : ℕ) (ε : ℝ) : ℝ :=
  (Nat.card {x : Fin k → alternatingGroup (Fin n) // IsExpanding ε (symmGens x)} : ℝ) /
    (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k

theorem main : ∃ k : ℕ, 2 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
    Tendsto (fun n : ℕ => expandingProbability n k ε) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_1807_03879
