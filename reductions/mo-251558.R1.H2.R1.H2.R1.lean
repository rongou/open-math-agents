import OMAReductions.R_mo_251558_R1_H2_R1
import Mathlib

-- Reduction mo-251558.R1.H2.R1.H2.R1 of step mo-251558.R1.H2.R1.H2.
-- Credit: @oceancheol
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Short reroutes through one or two outside vertices, and what is left

This file does not prove the step. It splits off the instances in which a longer path is found
by a local change of `P` that uses one or two vertices outside `P`.

Write `P` as `P.getVert 0, ..., P.getVert P.length`.

* `H1` is the case of a short reroute. Either some vertex `o` outside `P` is adjacent to two
  consecutive vertices `P.getVert i` and `P.getVert (i + 1)` (then `o` can be inserted between
  them), or there are positions `a < y < x < z` and two different vertices `o1`, `o2` outside `P`
  with `o1` adjacent to `P.getVert a` and `P.getVert x`, `o2` adjacent to `P.getVert y` and
  `P.getVert z`, such that at most one vertex of `P` lies strictly between `a` and `y` or
  strictly between `x` and `z`, in total. In the second case the walk that follows `P` up to
  position `a`, goes through `o1` to position `x`, follows `P` backwards down to position `y`,
  goes through `o2` to position `z` and follows `P` to the end is a path; it gains two vertices
  and loses at most one. The condition allows three patterns: `(y, z) = (a + 1, x + 1)`,
  `(a + 1, x + 2)` and `(a + 2, x + 1)`. A Lean proof of `H1` exists and is sent as the proof of
  step `mo-251558.R1.H2.R1.H2.R1.H1`.
* `H2` is the rest, and it is open: the hypotheses of the step (an odd component, no closed
  set) and no short reroute. This case is not empty: for the path `0, 1, ..., 15` with eight
  outside vertices whose neighbourhoods are `{0, 2, 15}` (two of them), `{1, 6, 8}`, `{1, 7, 12}`,
  `{3, 5, 14}`, `{4, 9, 11}`, `{4, 10, 14}`, `{7, 11, 13}`, a brute-force check finds an odd
  component, no closed set and no short reroute (that graph has a longer path all the same,
  through three outside vertices; these are computer observations, not part of this file).

`main` is the case distinction.
-/

namespace OMA.R_mo_251558_R1_H2_R1_H2_R1

/-- The short reroute case: an outside vertex adjacent to two consecutive vertices of `P`, or
two outside vertices `o1`, `o2` joining positions `a`, `x` and `y`, `z` with `a < y < x < z`
and at most one vertex of `P` skipped. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    ((∃ i o, i < P.length ∧ o ∉ P.support ∧ G.Adj (P.getVert i) o ∧
        G.Adj o (P.getVert (i + 1))) ∨
      (∃ a y x z o1 o2, a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧
        (y - a - 1) + (z - x - 1) ≤ 1 ∧ o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z))) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- The remaining case: the hypotheses of the step (some component of `G` minus the edges of
`P` avoids `s` and `t` and contains an odd number of vertices of `P`; no closed set exists) and
no short reroute. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s ∧
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t ∧
      Odd {y | y ∈ P.support ∧ (G.deleteEdges {e | e ∈ P.edges}).Reachable x y}.ncard) →
    (¬ ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) →
    (¬ ((∃ i o, i < P.length ∧ o ∉ P.support ∧ G.Adj (P.getVert i) o ∧
        G.Adj o (P.getVert (i + 1))) ∨
      (∃ a y x z o1 o2, a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧
        (y - a - 1) + (z - x - 1) ≤ 1 ∧ o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z)))) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

theorem main : H1 → H2 → OMA.R_mo_251558_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ s t P hconn hdeg hP hbip hodd hS
  by_cases hR : (∃ i o, i < P.length ∧ o ∉ P.support ∧ G.Adj (P.getVert i) o ∧
        G.Adj o (P.getVert (i + 1))) ∨
      (∃ a y x z o1 o2, a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧
        (y - a - 1) + (z - x - 1) ≤ 1 ∧ o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z))
  · exact h1 V G s t P hconn hdeg hP hbip hR
  · exact h2 V G s t P hconn hdeg hP hbip hodd hS hR

end OMA.R_mo_251558_R1_H2_R1_H2_R1
