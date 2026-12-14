import OMAStatements.S_arxiv_2606_24685
import Mathlib

/-! Core lemmas of Lean 4.35 that the pinned Lean 4.33 lacks (copied statements, Lean core, Apache 2.0). -/
universe uShim

theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort uShim} {t e : α} :
    (ite c t e) = t := by simp [hc]

theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort uShim} {t e : α} :
    (ite c t e) = e := by simp [hnc]

theorem dite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort uShim} {t : c → α}
    {e : ¬ c → α} : (dite c t e) = t hc := by simp [hc]

theorem dite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort uShim} {t : c → α}
    {e : ¬ c → α} : (dite c t e) = e hnc := by simp [hnc]


-- ==== EulerFlow.Prelude

-- ==== EulerFlow.Defs.Graph
/-
EulerFlow/Defs/Graph.lean — multigraphs, ends, flows, directed cycles, steps (Section 2).
In the comments of this folder, 'tex l.' is a line of the LaTeX source of the expanded version of the paper (reference [3]
of the paper), version 0.30 of 2026-10-23. The place of a statement in the paper itself is the first line of its docstring in
Paper/Statements.lean.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

/-- A finite multigraph (tex l.122: 'All graphs are finite multigraphs; loops and parallel edges are allowed').
Every edge `e` has a fixed reference direction (tex l.129), from `src e` to `tgt e`. Finiteness of `V` and `E`
is supplied by `Fintype` instances in every statement. -/
structure MGraph (V E : Type) where
  src : E → V
  tgt : E → V

namespace MGraph

variable {V E : Type} (G : MGraph V E)

/-- `e` is a loop: both of its ends are at one vertex. -/
def IsLoop (e : E) : Prop := G.src e = G.tgt e

/-- `G` has no loop. -/
def Loopless : Prop := ∀ e, ¬ G.IsLoop e

/-! ### Ends and darts (tex l.153-155)

An END is a pair `(e, b)`: `(e, false)` is the end of `e` at `src e`, and `(e, true)` is the end of `e` at
`tgt e` ('Every edge has two ends; both ends of a loop at v are ends at v').

The same pair `(e, b)` is also read as a DART: the traversal of `e` that LEAVES its tail vertex through the
end `(e, b)` and ENTERS its head vertex through the end `(e, !b)`. So the dart `(e, false)` passes `e` in its
reference direction and the dart `(e, true)` passes `e` in the other direction. -/

/-- The vertex of the end `i`. -/
def endVertex (i : E × Bool) : V := if i.2 then G.tgt i.1 else G.src i.1

/-- The vertex that the dart `d` leaves (through the end `d`). -/
def dartTail (d : E × Bool) : V := G.endVertex d

/-- The vertex that the dart `d` enters (through the end `(d.1, !d.2)`). -/
def dartHead (d : E × Bool) : V := G.endVertex (d.1, !d.2)

/-- The value of a map `x : E → M` on the edge `d.1` in the direction of the dart `d` (tex l.131: 'The value of
f on an edge e is f(e) in the reference direction of e and -f(e) in the other direction'). For an END `i` at `v`,
`dirVal x i` is the OUTWARD value `y_i` of tex l.155: the value in the direction that leaves `v` through `i`. -/
def dirVal {M : Type} [Neg M] (x : E → M) (d : E × Bool) : M := if d.2 then -x d.1 else x d.1

section Finite

variable [Fintype E] [DecidableEq V]

/-- The degree of `v` is the number of ends at `v` (tex l.154); a loop counts twice (tex l.123). -/
def degree (v : V) : ℕ := (univ.filter fun i : E × Bool => G.endVertex i = v).card

/-- `G` is EVEN: every vertex has even degree (tex l.123). -/
def IsEven : Prop := ∀ v, Even (G.degree v)

/-- The flow condition (tex l.129-131) for a map `x : E → M` into an abelian group: at every vertex, the sum of
`x` over the edges that leave the vertex (in their reference direction) equals the sum over the edges that
enter it. A loop at `v` is in both sums. With `M = ℤ` this is an integer flow (tex l.568). -/
def IsFlow {M : Type} [AddCommGroup M] (x : E → M) : Prop :=
  ∀ v, ∑ e ∈ univ.filter (fun e => G.src e = v), x e = ∑ e ∈ univ.filter (fun e => G.tgt e = v), x e

/-- A flow all of whose values lie in the set `I`. Used with `I = {x | x ≠ 0}` (nowhere-zero `A`-flows, §2),
with `I = Ik k` (integer `k`-flows, §8) and with `I = Ipq p q` (modular `(p,q)`-flows, §9). -/
def IsIFlow {M : Type} [AddCommGroup M] (I : Set M) (x : E → M) : Prop :=
  G.IsFlow x ∧ ∀ e, x e ∈ I

/-- In the paper 'a flow is a nowhere-zero A-flow: f(e) ≠ 0 for every edge e' (tex l.132). -/
def IsNZFlow {A : Type} [AddCommGroup A] (f : E → A) : Prop := G.IsIFlow {x | x ≠ 0} f

/-- The boundary `(∂x)(v)` (tex l.569-571): the sum of `x` over the edges that enter `v` minus the sum over the
edges that leave `v` (a loop at `v` is in both sums). -/
def boundary {M : Type} [AddCommGroup M] (x : E → M) (v : V) : M :=
  ∑ e ∈ univ.filter (fun e => G.tgt e = v), x e - ∑ e ∈ univ.filter (fun e => G.src e = v), x e

end Finite

/-- A balanced pair of `f` at `v` (Definition 2.1, tex l.166-169): two different ends `i, j` at `v` with
`y_i(f) + y_j(f) = 0`. (The paper defines it for graphs with no loop; every statement that uses it assumes
`G.Loopless`. WARNING: at a loop the two ends of the loop always form a balanced pair.) -/
def HasBalancedPairAt {A : Type} [AddCommGroup A] (f : E → A) (v : V) : Prop :=
  ∃ i j : E × Bool, i ≠ j ∧ G.endVertex i = v ∧ G.endVertex j = v ∧ dirVal f i + dirVal f j = 0

/-- `f` has a balanced pair at some vertex. -/
def HasBalancedPair {A : Type} [AddCommGroup A] (f : E → A) : Prop := ∃ v, G.HasBalancedPairAt f v

/-! ### Directed cycles (tex l.124-126, l.134-136) -/

/-- A DIRECTED CYCLE: a cycle ('a connected subgraph in which every vertex has degree 2', tex l.124) with one of
its two directions of traversal, written as the cyclic list of its darts. Consecutive darts meet (the head of
each dart is the tail of the next, and the last dart returns to the first), no edge is used twice, and no vertex
is left twice. A loop is the one-dart cycle; two parallel edges give a two-dart cycle (tex l.125). -/
structure DirCycle where
  darts : List (E × Bool)
  ne_nil : darts ≠ []
  chain : darts.IsChain (fun d d' => G.dartHead d = G.dartTail d')
  closes : G.dartHead (darts.getLast ne_nil) = G.dartTail (darts.head ne_nil)
  edges_nodup : (darts.map Prod.fst).Nodup
  tails_nodup : (darts.map G.dartTail).Nodup

/-- Two directed cycles with no common edge. -/
def EdgeDisjoint (Q Q' : G.DirCycle) : Prop := ∀ d ∈ Q.darts, ∀ d' ∈ Q'.darts, d.1 ≠ d'.1

section Steps

variable [DecidableEq E]

/-- `χ_Q` (tex l.134-135): `1` if `Q` passes `e` in its reference direction, `-1` if `Q` passes `e` in the
other direction, and `0` if `e` is not on `Q`. -/
def DirCycle.chi {G : MGraph V E} (Q : G.DirCycle) (e : E) : ℤ :=
  if (e, false) ∈ Q.darts then 1 else if (e, true) ∈ Q.darts then -1 else 0

variable [Fintype E] [DecidableEq V]

/-- The step graph on `I`-flows with step values in `T` (tex l.135-139, l.144-146): its vertices are the
`I`-flows, and two of them are adjacent if they differ by a step `f' = f + t χ_Q` with a directed cycle `Q` and a
value `t ∈ T`, `t ≠ 0`. (`SimpleGraph.fromRel` makes the relation symmetric and drops `f = f'`.) -/
def stepGraph {A : Type} [AddCommGroup A] (I T : Set A) : SimpleGraph {f : E → A // G.IsIFlow I f} :=
  SimpleGraph.fromRel fun f f' =>
    ∃ Q : G.DirCycle, ∃ t ∈ T, t ≠ 0 ∧ f'.1 = f.1 + fun e => Q.chi e • t

/-- The graph `𝓕(G, A)` (tex l.137): nowhere-zero `A`-flows, adjacent when they differ by a step. -/
def flowGraph (A : Type) [AddCommGroup A] : SimpleGraph {f : E → A // G.IsNZFlow f} :=
  G.stepGraph {x | x ≠ 0} {x | x ≠ 0}

/-- `G` is `A`-flow-connected (tex l.139-140): `𝓕(G, A)` is connected, where a graph with at most one vertex
counts as connected — hence `Preconnected` (Mathlib's `Connected` would also demand a vertex). -/
def FlowConnected (A : Type) [AddCommGroup A] : Prop := (G.flowGraph A).Preconnected

/-- The graph of nowhere-zero `A`-flows with `T`-steps (tex l.144-146): two flows are `T`-JOINED iff they are
`Reachable` in this graph (a chain with no step is allowed). -/
def tStepGraph {A : Type} [AddCommGroup A] (T : Set A) : SimpleGraph {f : E → A // G.IsNZFlow f} :=
  G.stepGraph {x | x ≠ 0} T

/-- A multi-step with the value `t ≠ 0` (tex l.148-151): `f' = f + t(χ_{Q_1} + ⋯ + χ_{Q_r})` with `r ≥ 1`
directed cycles no two of which have a common edge. -/
def IsMultiStep {A : Type} [AddCommGroup A] (t : A) (f f' : E → A) : Prop :=
  t ≠ 0 ∧ ∃ Qs : List G.DirCycle, Qs ≠ [] ∧ Qs.Pairwise G.EdgeDisjoint ∧
    f' = f + fun e => (Qs.map fun Q => Q.chi e).sum • t

/-- `f` is joined to `f + (t₁ + ⋯ + t_n) χ_Q` by the steps `t₁, …, t_n` along the directed cycle `Q`, all with
values in `T`, every intermediate map `f + (t₁ + ⋯ + t_j) χ_Q` an `I`-flow (the chains 'by steps along Q' of
Lemmas 6.1, 6.2, 9.4, 9.5). -/
def StepsAlong {A : Type} [AddCommGroup A] (I T : Set A) (Q : G.DirCycle) (f : E → A) (ts : List A) : Prop :=
  (∀ t ∈ ts, t ∈ T ∧ t ≠ 0) ∧ ∀ j ≤ ts.length, G.IsIFlow I (f + fun e => Q.chi e • (ts.take j).sum)

end Steps

/-! ### Eulerian orientations (tex l.272-274) -/

section Orient

variable [Fintype E] [DecidableEq V]

/-- An orientation `D : E → Bool` puts each edge `e` on the arc = dart `(e, D e)` (`D e = false`: the reference
direction). It is EULERIAN if at every vertex the in-degree equals the out-degree (tex l.272); a loop is one arc
that leaves and enters its vertex. -/
def IsEulerOrient (D : E → Bool) : Prop :=
  ∀ v, (univ.filter fun e => G.dartTail (e, D e) = v).card =
    (univ.filter fun e => G.dartHead (e, D e) = v).card

end Orient

/-- `a 𝟙_D` (tex l.273): the value `a` along every arc of the orientation `D`, written in reference directions. -/
def constFlow {A : Type} [AddCommGroup A] (a : A) (D : E → Bool) : E → A :=
  fun e => if D e then -a else a

/-! ### Conditions (T1), (T2) on a step set (tex l.213-218) -/

/-- (T1): any two non-zero elements of `A` are the ends of a chain of non-zero elements of `A` in which the
difference of any two neighbours is in `T`. -/
def CondT1 {A : Type} [AddCommGroup A] (T : Set A) : Prop :=
  ∀ a b : A, a ≠ 0 → b ≠ 0 → Relation.ReflTransGen (fun x y : A => y ≠ 0 ∧ y - x ∈ T) a b

/-- (T2): there is a non-zero `a ∈ A` with `2a = 0` or `2a ∈ T`. -/
def CondT2 {A : Type} [AddCommGroup A] (T : Set A) : Prop :=
  ∃ a : A, a ≠ 0 ∧ (2 • a = 0 ∨ 2 • a ∈ T)

end MGraph

/-! ### Integer flows (tex l.568-580) and modular (p,q)-flows (tex l.701-706) -/

/-- The values allowed for an integer `k`-flow (tex l.574): `1 ≤ |F(e)| ≤ k - 1`. -/
def Ik (k : ℤ) : Set ℤ := {x | 1 ≤ |x| ∧ |x| ≤ k - 1}

/-- `I(p, q)` (tex l.701-702): the residues modulo `p` of the integers `q, q+1, …, p-q`. -/
def Ipq (p q : ℕ) : Set (ZMod p) := {x | ∃ n : ℕ, q ≤ n ∧ n ≤ p - q ∧ (n : ZMod p) = x}

namespace MGraph

variable {V E : Type} (G : MGraph V E) [Fintype E] [DecidableEq E] [DecidableEq V]

/-- `𝓕(G, k)` (tex l.574-577): the integer `k`-flows, adjacent when they differ by `λ χ_Q` with a directed cycle
`Q` and an integer `λ ≠ 0`. -/
def kFlowGraph (k : ℤ) : SimpleGraph {F : E → ℤ // G.IsIFlow (Ik k) F} :=
  G.stepGraph (Ik k) {x | x ≠ 0}

/-- `G` is `k`-flow-connected (tex l.576-577). -/
def KFlowConnected (k : ℤ) : Prop := (G.kFlowGraph k).Preconnected

/-- An integer lift of a `ℤ_k`-flow `f` (tex l.578-579): a `k`-flow `F` with `F(e) ≡ f(e) (mod k)` on every edge. -/
def IsIntLift (k : ℕ) (f : E → ZMod k) (F : E → ℤ) : Prop :=
  G.IsIFlow (Ik k) F ∧ ∀ e, ((F e : ℤ) : ZMod k) = f e

/-- `𝓕(G; p, q)` (tex l.707-709): the `(p,q)`-flows, adjacent when they differ by a step `t χ_Q`, `t ≠ 0`. -/
def pqFlowGraph (p q : ℕ) : SimpleGraph {f : E → ZMod p // G.IsIFlow (Ipq p q) f} :=
  G.stepGraph (Ipq p q) {x | x ≠ 0}

/-- `G` is `(p,q)`-flow-connected (tex l.709). -/
def PQFlowConnected (p q : ℕ) : Prop := (G.pqFlowGraph p q).Preconnected

end MGraph

end EulerFlow

-- ==== EulerFlow.Defs.Constructions
/-
EulerFlow/Defs/Constructions.lean — the graph operations and concrete graphs of the paper (Sections 3-9),
and the cyclic decomposition of a finite abelian group (Section 4).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} (G : MGraph V E)

/-! ### Deleting a loop (Lemma 3.1) -/

/-- `G - l`: the graph without the edge `l` (tex l.223). -/
def deleteEdge (l : E) : MGraph V {x : E // x ≠ l} where
  src x := G.src x.1
  tgt x := G.tgt x.1

/-! ### Splitting off (Lemma 3.2, tex l.234-243) -/

section Split

variable [DecidableEq V]

/-- `e` is an edge at `v`. -/
def IsAt (e : E) (v : V) : Prop := G.src e = v ∨ G.tgt e = v

/-- For an edge `e` at `v` (with no loop): the vertex of its other end (`u` for `e = vu`). -/
def otherEnd (e : E) (v : V) : V := if G.src e = v then G.tgt e else G.src e

/-- For an edge `e` at `v` (with no loop): its end at `v`. -/
def endAt (e : E) (v : V) : E × Bool := if G.src e = v then (e, false) else (e, true)

/-- The split graph `G' = G - e - e' + g` (tex l.235-239) for two edges `e = vu`, `e' = vw` at `v`. Its edges are
the edges of `G` other than `e, e'` (as `some x`) and the new edge `g = none`, directed from `u` to `w`
(a loop if `u = w`). -/
def splitOff (v : V) (e e' : E) : MGraph V (Option {x : E // x ≠ e ∧ x ≠ e'}) where
  src := fun x => match x with
    | none => G.otherEnd e v
    | some x => G.src x.1
  tgt := fun x => match x with
    | none => G.otherEnd e' v
    | some x => G.tgt x.1

/-- The map `L` of Lemma 3.2 (tex l.240-242): `L f'` agrees with `f'` on the common edges, and has on `e` in the
direction from `u` to `v`, and on `e'` in the direction from `v` to `w`, the value `x = f'(g)` of `f'` on `g` in
the direction from `u` to `w`. (Written in reference directions: `e` runs from `u` to `v` iff `tgt e = v`, and
`e'` runs from `v` to `w` iff `src e' = v`.) -/
def splitLift [DecidableEq E] {A : Type} [AddCommGroup A] (v : V) (e e' : E)
    (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → A) : E → A := fun x =>
  if h : x ≠ e ∧ x ≠ e' then f' (some ⟨x, h⟩)
  else if x = e then (if G.tgt e = v then f' none else -f' none)
  else (if G.src e' = v then f' none else -f' none)

/-- `B(v; e, e')` (tex l.242-243): the flows of `G` in which the ends of `e` and of `e'` at `v` are a balanced
pair. -/
def InB [Fintype E] {A : Type} [AddCommGroup A] (v : V) (e e' : E) (f : E → A) : Prop :=
  G.IsNZFlow f ∧ dirVal f (G.endAt e v) + dirVal f (G.endAt e' v) = 0

end Split

/-! ### Contracting a triangle (Lemma 5.1, tex l.415-419) -/

section Contract

variable [DecidableEq V] [DecidableEq E]

/-- `G⁺/Δ` (tex l.418): delete the edges in `D` and identify the vertices in `X` to one new vertex `none`. Used
with `X = {x₁, x₂, x₃}` and `D` = the three edges of the triangle `Δ`. -/
def contract (X : Finset V) (D : Finset E) : MGraph (Option {y : V // y ∉ X}) {e : E // e ∉ D} where
  src e := if h : G.src e.1 ∈ X then none else some ⟨G.src e.1, h⟩
  tgt e := if h : G.tgt e.1 ∈ X then none else some ⟨G.tgt e.1, h⟩

/-- The edge `d` joins `x` and `y` (in one of the two directions). -/
def Joins (d : E) (x y : V) : Prop :=
  (G.src d = x ∧ G.tgt d = y) ∨ (G.src d = y ∧ G.tgt d = x)

/-- The hypothesis of Lemma 5.1 (tex l.416-417): `Δ` is a triangle with the vertices `x₁, x₂, x₃` and the edges
`d₁₂, d₂₃, d₃₁`, and these three edges are the only edges with both ends in `{x₁, x₂, x₃}`. -/
structure IsIsolatedTriangle (x₁ x₂ x₃ : V) (d₁₂ d₂₃ d₃₁ : E) : Prop where
  x_ne₁₂ : x₁ ≠ x₂
  x_ne₂₃ : x₂ ≠ x₃
  x_ne₃₁ : x₃ ≠ x₁
  joins₁₂ : G.Joins d₁₂ x₁ x₂
  joins₂₃ : G.Joins d₂₃ x₂ x₃
  joins₃₁ : G.Joins d₃₁ x₃ x₁
  only : ∀ e, G.src e ∈ ({x₁, x₂, x₃} : Finset V) → G.tgt e ∈ ({x₁, x₂, x₃} : Finset V) →
    e = d₁₂ ∨ e = d₂₃ ∨ e = d₃₁

/-- The restriction `p f` of a map on `E(G⁺)` to `E(G⁺/Δ) = E(G⁺) ∖ E(Δ)` (tex l.419). -/
def restrictTo {A : Type} (D : Finset E) (f : E → A) : {e : E // e ∉ D} → A := fun e => f e.1

end Contract

/-! ### Paths (for the remark after Theorem 2.5, tex l.195-196) -/

/-- A path from `u` to `w`, as the list of its darts: consecutive darts meet, it starts at `u`, ends at `w`, and
no vertex is visited twice. -/
structure Path (u w : V) where
  darts : List (E × Bool)
  ne_nil : darts ≠ []
  chain : darts.IsChain (fun d d' => G.dartHead d = G.dartTail d')
  starts : G.dartTail (darts.head ne_nil) = u
  ends : G.dartHead (darts.getLast ne_nil) = w
  verts_nodup : (darts.map G.dartTail ++ [w]).Nodup

/-- Two paths with no common edge. -/
def Path.EdgeDisjoint {G : MGraph V E} {u w : V} (P P' : G.Path u w) : Prop :=
  ∀ d ∈ P.darts, ∀ d' ∈ P'.darts, d.1 ≠ d'.1

/-! ### Multi-steps as a graph (Section 7) and a change of the reference directions (tex l.129) -/

section More

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The graph of nowhere-zero `A`-flows in which two flows are adjacent when one comes from the other by a multi-step
(tex l.148-151); a walk of length `N` is 'a chain of at most `N` multi-steps' (Section 7, tex l.535-546). -/
def multiStepGraph (A : Type) [AddCommGroup A] : SimpleGraph {f : E → A // G.IsNZFlow f} :=
  SimpleGraph.fromRel fun f f' => ∃ t : A, G.IsMultiStep t f.1 f'.1

end More

/-- [CLSWX] (arXiv:2606.24685v1, Section 5), quoted for Remark 2.6 (tex l.205-207): 'a graph is triangularly
connected if for any two of its edges, there is a sequence of triangles T1, T2, …, Tk such that the first triangle
contains one edge, the last triangle contains the other, and any two consecutive triangles share at least one edge.'
Here for the subgraph with all vertices of `G` and the edge set `S` (a triangle = a directed cycle with three darts,
all of its edges in `S`). -/
def IsTriConnectedOn (S : Set E) : Prop :=
  ∀ e ∈ S, ∀ e' ∈ S, ∃ Ts : List G.DirCycle, ∃ h : Ts ≠ [],
    (∀ T ∈ Ts, T.darts.length = 3 ∧ ∀ d ∈ T.darts, d.1 ∈ S) ∧
    (∃ d ∈ (Ts.head h).darts, d.1 = e) ∧ (∃ d ∈ (Ts.getLast h).darts, d.1 = e') ∧
    Ts.IsChain (fun T T' => ∃ d ∈ T.darts, ∃ d' ∈ T'.darts, d.1 = d'.1)

/-- The same graph with the reference direction of every edge `e` with `R e = true` reversed (tex l.129: 'Fix a
reference direction of every edge'; the notions of the paper do not depend on this choice). -/
def reorient (R : E → Bool) : MGraph V E where
  src e := if R e then G.tgt e else G.src e
  tgt e := if R e then G.src e else G.tgt e

end MGraph

/-! ### Concrete graphs -/

/-- The graph with two vertices and `n` parallel edges, all directed from `0` to `1` (tex l.79, l.724). -/
def dipole (n : ℕ) : MGraph (Fin 2) (Fin n) where
  src _ := 0
  tgt _ := 1

/-- The complete graph `K₅` (Remark 2.6, tex l.201), each edge directed from the smaller to the larger vertex. -/
def K5 : MGraph (Fin 5) {pr : Fin 5 × Fin 5 // pr.1 < pr.2} where
  src pr := pr.1.1
  tgt pr := pr.1.2

/-- The graph that is one cycle with `n ≥ 1` edges (Remark 9.7, tex l.860): vertices `0, …, n-1`, edge `i` from
`i` to `i + 1 (mod n)`. For `n = 1` it is a loop, for `n = 2` two parallel edges. -/
def cycleGraph (n : ℕ) : MGraph (Fin n) (Fin n) where
  src i := i
  tgt i := finRotate n i

/-! ### A cyclic decomposition of a finite abelian group (Section 4, tex l.323-332) -/

/-- `A = ⟨s₁⟩ ⊕ ⋯ ⊕ ⟨s_r⟩` with `s_k ≠ 0` (tex l.323-328): every element of `A` is in exactly one way a sum of
elements of the groups `⟨s_k⟩` (its PARTS). -/
structure CyclicDecomp (A : Type) [AddCommGroup A] where
  r : ℕ
  s : Fin r → A
  s_ne : ∀ k, s k ≠ 0
  parts_unique : ∀ a : A, ∃! c : Fin r → A,
    (∀ k, c k ∈ AddSubgroup.zmultiples (s k)) ∧ ∑ k, c k = a

namespace CyclicDecomp

variable {A : Type} [AddCommGroup A] (D : CyclicDecomp A)

/-- `S = {s₁, -s₁, …, s_r, -s_r}`, the SMALL elements (tex l.328). -/
def S : Set A := {x | ∃ k, x = D.s k ∨ x = -D.s k}

/-- `ρ(f)`: the number of the edges that are not small for `f` (tex l.331-332). -/
noncomputable def rho {E : Type} (f : E → A) : ℕ := Set.ncard {e | f e ∉ D.S}

end CyclicDecomp

/-! ### Small edges for ℤ_m (Section 6, tex l.461-463) and for (p,q)-flows (Section 9, tex l.772-774) -/

/-- `ρ(f)` for a `ℤ_m`-flow: the number of the edges whose value is not `1` or `-1` (tex l.461-462). -/
noncomputable def rhoCyc {E : Type} {m : ℕ} (f : E → ZMod m) : ℕ := Set.ncard {e | f e ≠ 1 ∧ f e ≠ -1}

/-- `ρ(f)` for a `(p,q)`-flow: the number of the edges whose value is not `q` or `-q` (tex l.772-773). -/
noncomputable def rhoPQ {E : Type} {p : ℕ} (q : ℕ) (f : E → ZMod p) : ℕ :=
  Set.ncard {e | f e ≠ (q : ZMod p) ∧ f e ≠ -(q : ZMod p)}

/-! ### Step sets of Sections 6 and 9 -/

/-- The step values `{1, -1, 2, -2}` in `ℤ_m` (Theorem 2.4, Section 6; tex l.182, l.461). -/
def Tcyc (m : ℕ) : Set (ZMod m) := {1, -1, 2, -2}

/-- The step values `{1, -1, 2q, -2q}` in `ℤ_p` (Theorem 9.1, Section 9; tex l.719, l.774). -/
def Tpq (p q : ℕ) : Set (ZMod p) := {1, -1, ((2 * q : ℕ) : ZMod p), -((2 * q : ℕ) : ZMod p)}

/-- `J` of Lemma 9.5 (tex l.790-791): the residues modulo `p` of the integers `2q, 2q+1, …, p-2q`. -/
def Jpq (p q : ℕ) : Set (ZMod p) := {x | ∃ n : ℕ, 2 * q ≤ n ∧ n ≤ p - 2 * q ∧ (n : ZMod p) = x}

end EulerFlow

-- ==== EulerFlow.Graph.CycleFind
/-
EulerFlow/Graph/CycleFind.lean — foundation: a directed cycle from a non-backtracking successor
function on darts. Every 'contains a cycle' argument of the paper (Lemma 3.3, Prop 4.4, Prop 6.3, Lemma 8.2,
Prop 9.6, and the decomposition of circulations) goes through `exists_dirCycle_of_succ`.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace MGraph

variable {V E : Type} (G : MGraph V E)

/-- The reverse of a dart: the same edge, passed in the other direction. -/
def dartRev (d : E × Bool) : E × Bool := (d.1, !d.2)

@[simp] lemma dartTail_mk_false (e : E) : G.dartTail (e, false) = G.src e := by
  simp [dartTail, endVertex]
@[simp] lemma dartTail_mk_true (e : E) : G.dartTail (e, true) = G.tgt e := by
  simp [dartTail, endVertex]
@[simp] lemma dartHead_mk_false (e : E) : G.dartHead (e, false) = G.tgt e := by
  simp [dartHead, endVertex]
@[simp] lemma dartHead_mk_true (e : E) : G.dartHead (e, true) = G.src e := by
  simp [dartHead, endVertex]

@[simp] lemma dartTail_dartRev (d : E × Bool) : G.dartTail (dartRev d) = G.dartHead d := by
  rcases d with ⟨e, _ | _⟩ <;> simp [dartRev]

@[simp] lemma dartHead_dartRev (d : E × Bool) : G.dartHead (dartRev d) = G.dartTail d := by
  rcases d with ⟨e, _ | _⟩ <;> simp [dartRev]

/-- Two different darts on the same edge are reverses of each other. -/
lemma eq_dartRev_of_fst_eq {d d' : E × Bool} (h1 : d.1 = d'.1) (hne : d ≠ d') : d' = dartRev d := by
  rcases d with ⟨e, b⟩
  rcases d' with ⟨e', b'⟩
  simp only at h1
  subst h1
  cases b <;> cases b' <;> simp_all [dartRev]

/-- A list `[g 0, g 1, ..., g (n-1)]` is a chain for `R` when consecutive values are related. -/
lemma isChain_range_map {α : Type*} (R : α → α → Prop) (g : ℕ → α) (hg : ∀ k, R (g k) (g (k + 1)))
    (n : ℕ) : ((List.range n).map g).IsChain R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine List.IsChain.append ih (by simp) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rcases n with _ | n
    · simp at hx
    · rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append] at hx
      simp at hx
      subst hx
      exact hg n

variable [Finite E]

/-- **Cycle finder.** Iterate a successor function `s` on darts satisfying `P`; if `s d` always leaves the head
of `d` and never goes straight back along the edge of `d`, the iteration closes a directed cycle all of whose
darts satisfy `P`. -/
theorem exists_dirCycle_of_succ (P : E × Bool → Prop) (s : E × Bool → E × Bool)
    (hP : ∀ d, P d → P (s d)) (hhead : ∀ d, P d → G.dartHead d = G.dartTail (s d))
    (hrev : ∀ d, P d → s d ≠ dartRev d) (d0 : E × Bool) (h0 : P d0) :
    ∃ Q : G.DirCycle, ∀ d ∈ Q.darts, P d := by
  classical
  set seq : ℕ → E × Bool := fun n => s^[n] d0 with hseq
  have seq_succ : ∀ n, seq (n + 1) = s (seq n) := fun n => Function.iterate_succ_apply' s n d0
  have seqP : ∀ n, P (seq n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [seq_succ]; exact hP _ ih
  set vt : ℕ → V := fun n => G.dartTail (seq n) with hvt
  have head_seq : ∀ n, G.dartHead (seq n) = vt (n + 1) := by
    intro n; simp only [hvt, seq_succ]; exact hhead _ (seqP n)
  -- a repeated tail vertex exists
  have hex : ∃ j, ∃ i < j, vt i = vt j := by
    obtain ⟨x, y, hxy, hs⟩ := Finite.exists_ne_map_eq_of_infinite seq
    have hv : vt x = vt y := by simp only [hvt, hs]
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨y, x, h, hv⟩
    · exact ⟨x, y, h, hv.symm⟩
  set J := Nat.find hex with hJ
  obtain ⟨i, hiJ, hvi⟩ := Nat.find_spec hex
  have hmin : ∀ j < J, ∀ i' < j, vt i' ≠ vt j := by
    intro j hj i' hi' heq
    exact Nat.find_min hex hj ⟨i', hi', heq⟩
  -- tails are injective below J
  have vt_inj : ∀ a b, a < J → b < J → vt a = vt b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hmin b hb a h)
    · exact h
    · exact absurd hab.symm (hmin a ha b h)
  set L := J - i with hL
  have hLpos : 0 < L := by omega
  set g : ℕ → E × Bool := fun k => seq (i + k) with hg
  set ds : List (E × Bool) := (List.range L).map g with hds
  have hds_ne : ds ≠ [] := by
    simp only [hds, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  refine ⟨⟨ds, hds_ne, ?chain, ?closes, ?edges, ?tails⟩, ?_⟩
  case chain =>
    refine isChain_range_map _ g (fun k => ?_) L
    simp only [hg, head_seq, hvt, ← add_assoc]
  case closes =>
    have hlast : ds.getLast hds_ne = seq (J - 1) := by
      simp only [hds, List.getLast_map, List.getLast_range, hg]
      congr 1; omega
    have hhd : ds.head hds_ne = seq i := by
      simp only [hds, List.head_map, List.head_range, hg, add_zero]
    rw [hlast, hhd, head_seq]
    have : J - 1 + 1 = J := by omega
    rw [this]; exact hvi.symm
  case tails =>
    rw [hds, List.map_map]
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
    simp only [List.mem_range] at ha hb
    have := vt_inj (i + a) (i + b) (by omega) (by omega) hab
    omega
  case edges =>
    rw [hds, List.map_map]
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
    simp only [List.mem_range, Function.comp_apply] at ha hb hab
    by_contra hne
    -- WLOG a < b
    have key : ∀ a b, a < b → b < L → (g a).1 = (g b).1 → False := by
      intro a b hab' hbL hfst
      have hgne : g a ≠ g b := by
        intro heq
        have := vt_inj (i + a) (i + b) (by omega) (by omega) (by simp only [hvt, hg] at heq ⊢; rw [heq])
        omega
      have hrevd : g b = dartRev (g a) := eq_dartRev_of_fst_eq hfst hgne
      have htail : vt (i + b) = vt (i + a + 1) := by
        simp only [hvt]
        rw [show seq (i + b) = g b from rfl, hrevd, dartTail_dartRev]
        exact head_seq (i + a)
      have hb1 : b = a + 1 := by
        have := vt_inj (i + b) (i + a + 1) (by omega) (by omega) htail
        omega
      subst hb1
      have hs : g (a + 1) = s (g a) := by simp only [hg, ← add_assoc, seq_succ]
      exact hrev _ (seqP (i + a)) (hs ▸ hrevd)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h hb hab
    · exact key b a h ha hab.symm
  · intro d hd
    simp only [hds, List.mem_map, List.mem_range] at hd
    obtain ⟨k, _, rfl⟩ := hd
    exact seqP _

end MGraph

end EulerFlow

-- ==== EulerFlow.Graph.Chi
/-
EulerFlow/Graph/Chi.lean — foundation: the dart algebra of a directed cycle `Q`:
the heads of `Q` are a permutation of its tails, `χ_Q` is the sign of the dart on the edges of `Q` and `0`
elsewhere, and `χ_Q` satisfies the flow condition (`DirCycle.chi_isFlow`).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace MGraph

open Finset

variable {V E : Type} (G : MGraph V E)

/-- The sign of a dart: `1` along the reference direction, `-1` against it. -/
def dartSign (b : Bool) : ℤ := if b then -1 else 1

lemma dartSign_ne_zero (b : Bool) : dartSign b ≠ 0 := by cases b <;> simp [dartSign]

/-- Along a chain of darts, the list of heads is the list of tails shifted by one. -/
lemma map_dartHead_of_isChain (d : E × Bool) (rest : List (E × Bool))
    (hc : (d :: rest).IsChain (fun d d' => G.dartHead d = G.dartTail d')) :
    (d :: rest).map G.dartHead = rest.map G.dartTail ++ [G.dartHead ((d :: rest).getLast (by simp))] := by
  induction rest generalizing d with
  | nil => simp
  | cons d1 rest ih =>
    rw [List.isChain_cons_cons] at hc
    rw [List.map_cons, ih d1 hc.2, List.map_cons, hc.1]
    simp

/-- The heads of a directed cycle are a permutation of its tails. -/
lemma DirCycle.heads_perm_tails {G : MGraph V E} (Q : G.DirCycle) :
    (Q.darts.map G.dartHead).Perm (Q.darts.map G.dartTail) := by
  obtain ⟨ds, hne, hc, hcl, _, _⟩ := Q
  simp only
  match ds, hne, hc, hcl with
  | d :: rest, _, hc, hcl =>
    rw [map_dartHead_of_isChain G d rest hc, hcl]
    simp

/-- Two darts of a directed cycle on the same edge are equal. -/
lemma DirCycle.eq_of_fst_eq {G : MGraph V E} (Q : G.DirCycle) {d d' : E × Bool} (hd : d ∈ Q.darts)
    (hd' : d' ∈ Q.darts) (h : d.1 = d'.1) : d = d' :=
  List.inj_on_of_nodup_map Q.edges_nodup hd hd' h

variable [DecidableEq E]

/-- On a dart of `Q`, `χ_Q` is the sign of that dart. -/
lemma DirCycle.chi_of_mem {G : MGraph V E} (Q : G.DirCycle) {d : E × Bool} (hd : d ∈ Q.darts) :
    Q.chi d.1 = dartSign d.2 := by
  rcases d with ⟨e, _ | _⟩
  · simp [DirCycle.chi, hd, dartSign]
  · have hf : (e, false) ∉ Q.darts := fun hf => by
      have := Q.eq_of_fst_eq hf hd rfl
      simp at this
    simp [DirCycle.chi, hd, hf, dartSign]

/-- Off the edges of `Q`, `χ_Q` is `0`. -/
lemma DirCycle.chi_of_not_mem {G : MGraph V E} (Q : G.DirCycle) {e : E}
    (he : e ∉ Q.darts.map Prod.fst) : Q.chi e = 0 := by
  have hf : (e, false) ∉ Q.darts := fun h => he (List.mem_map.2 ⟨_, h, rfl⟩)
  have ht : (e, true) ∉ Q.darts := fun h => he (List.mem_map.2 ⟨_, h, rfl⟩)
  simp [DirCycle.chi, hf, ht]

lemma DirCycle.chi_ne_zero_iff {G : MGraph V E} (Q : G.DirCycle) (e : E) :
    Q.chi e ≠ 0 ↔ e ∈ Q.darts.map Prod.fst := by
  constructor
  · intro h
    by_contra he
    exact h (Q.chi_of_not_mem he)
  · intro he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    rw [Q.chi_of_mem hd]
    exact dartSign_ne_zero _

/-- `χ_Q` takes only the values `-1, 0, 1`. -/
lemma DirCycle.chi_mem {G : MGraph V E} (Q : G.DirCycle) (e : E) :
    Q.chi e = -1 ∨ Q.chi e = 0 ∨ Q.chi e = 1 := by
  by_cases he : e ∈ Q.darts.map Prod.fst
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    rw [Q.chi_of_mem hd]
    cases d.2 <;> simp [dartSign]
  · exact Or.inr (Or.inl (Q.chi_of_not_mem he))

/-- `χ_Q` as a sum over the darts of `Q`. -/
lemma DirCycle.chi_eq_sum {G : MGraph V E} (Q : G.DirCycle) (e : E) :
    Q.chi e = (Q.darts.map (fun d => if d.1 = e then dartSign d.2 else 0)).sum := by
  by_cases he : e ∈ Q.darts.map Prod.fst
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    rw [Q.chi_of_mem hd]
    -- only the dart `d` has the edge `d.1`
    have key : ∀ l : List (E × Bool), (l.map Prod.fst).Nodup → d ∈ l →
        (l.map (fun d' => if d'.1 = d.1 then dartSign d'.2 else 0)).sum = dartSign d.2 := by
      intro l hl hdl
      induction l with
      | nil => simp at hdl
      | cons x l ih =>
        rw [List.map_cons, List.nodup_cons] at hl
        rcases List.mem_cons.1 hdl with rfl | hdl'
        · have : (l.map (fun d' => if d'.1 = d.1 then dartSign d'.2 else 0)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
            have : z.1 ≠ d.1 := fun h => hl.1 (h ▸ List.mem_map_of_mem hz)
            simp [this]
          simp [this]
        · have hx : x.1 ≠ d.1 := fun h => hl.1 (h ▸ List.mem_map_of_mem hdl')
          simp [hx, ih hl.2 hdl']
    exact (key Q.darts Q.edges_nodup hd).symm
  · rw [Q.chi_of_not_mem he]
    symm
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have : z.1 ≠ e := fun h => he (h ▸ List.mem_map_of_mem hz)
    simp [this]

/-- Exchange a finset sum with a list sum. -/
private lemma finset_sum_list_sum {α β : Type} (s : Finset α) (l : List β) (F : α → β → ℤ) :
    ∑ a ∈ s, (l.map (F a)).sum = (l.map (fun b => ∑ a ∈ s, F a b)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [Finset.sum_add_distrib, ih]

/-- A list sum of differences. -/
private lemma list_sum_map_sub {β : Type} (l : List β) (F H : β → ℤ) :
    (l.map (fun b => F b - H b)).sum = (l.map F).sum - (l.map H).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]; ring

variable [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
/-- The sum of `χ_Q` over the edges with a property `p`, as a sum over the darts of `Q`. -/
private lemma sum_chi_filter {G : MGraph V E} (Q : G.DirCycle) (p : E → Prop) [DecidablePred p] :
    ∑ e ∈ univ.filter p, Q.chi e = (Q.darts.map (fun d => if p d.1 then dartSign d.2 else 0)).sum := by
  simp_rw [Q.chi_eq_sum]
  rw [finset_sum_list_sum]
  congr 1
  apply List.map_congr_left
  intro d _
  rw [Finset.sum_ite_eq]
  simp

omit [DecidableEq E] [Fintype E] in
/-- Per dart: the contribution to `[enters v] - [leaves v]`. -/
private lemma dart_contrib (v : V) (d : E × Bool) :
    (if G.tgt d.1 = v then dartSign d.2 else 0) - (if G.src d.1 = v then dartSign d.2 else 0) =
      (if G.dartHead d = v then 1 else 0) - (if G.dartTail d = v then 1 else 0) := by
  rcases d with ⟨e, _ | _⟩
  · simp [dartSign]
  · simp only [dartSign, dartHead_mk_true, dartTail_mk_true, ↓reduceIte]
    split_ifs <;> norm_num

/-- **`χ_Q` is a circulation** (`G.IsFlow Q.chi`): at every vertex the sum over the edges that leave it equals
the sum over the edges that enter it. -/
theorem DirCycle.isFlow_chi {G : MGraph V E} (Q : G.DirCycle) : G.IsFlow Q.chi := by
  intro v
  rw [sum_chi_filter, sum_chi_filter]
  have hperm : (Q.darts.map (fun d => (if G.dartHead d = v then (1 : ℤ) else 0))).sum =
      (Q.darts.map (fun d => (if G.dartTail d = v then (1 : ℤ) else 0))).sum := by
    have := (Q.heads_perm_tails.map (fun x => (if x = v then (1 : ℤ) else 0))).sum_eq
    simpa [List.map_map, Function.comp_def] using this
  have key : (Q.darts.map (fun d => if G.tgt d.1 = v then dartSign d.2 else 0)).sum -
      (Q.darts.map (fun d => if G.src d.1 = v then dartSign d.2 else 0)).sum = 0 := by
    rw [← list_sum_map_sub]
    simp_rw [dart_contrib G v]
    rw [list_sum_map_sub, hperm, sub_self]
  linarith

end MGraph

end EulerFlow

-- ==== EulerFlow.Graph.DirCycleBasic
/-
EulerFlow/Graph/DirCycleBasic.lean — dart-level facts on directed cycles: χ on the darts of Q, the outward values
of a step at the ends of Q (the paper's equation (2.2), tex l.160-164), heads = tails rotated.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow.MGraph

variable {V E : Type} {G : MGraph V E}

/-! ### `dirVal` is additive, and is zero exactly when the edge value is zero -/

theorem dirVal_add {M : Type} [AddCommGroup M] (x y : E → M) (d : E × Bool) :
    dirVal (x + y) d = dirVal x d + dirVal y d := by
  unfold dirVal; split_ifs <;> simp [add_comm]

theorem dirVal_eq_zero_iff {M : Type} [AddCommGroup M] (x : E → M) (d : E × Bool) :
    dirVal x d = 0 ↔ x d.1 = 0 := by
  unfold dirVal; split_ifs <;> simp

theorem dirVal_flip {M : Type} [AddCommGroup M] (x : E → M) (d : E × Bool) :
    dirVal x (d.1, !d.2) = -dirVal x d := by
  obtain ⟨e, b⟩ := d; cases b <;> simp [dirVal]

theorem endVertex_flip (d : E × Bool) : G.endVertex (d.1, !d.2) = G.dartHead d := rfl

namespace DirCycle

variable (Q : G.DirCycle)

/-- Two darts of `Q` that leave the same vertex are equal. -/
theorem eq_of_tail_eq {d d' : E × Bool} (hd : d ∈ Q.darts) (hd' : d' ∈ Q.darts)
    (h : G.dartTail d = G.dartTail d') : d = d' :=
  List.inj_on_of_nodup_map Q.tails_nodup hd hd' h

/-- `Q` does not pass an edge in both directions. -/
theorem flip_not_mem {d : E × Bool} (hd : d ∈ Q.darts) : (d.1, !d.2) ∉ Q.darts := by
  intro h
  have h2 := congrArg Prod.snd (Q.eq_of_fst_eq hd h rfl)
  obtain ⟨e, b⟩ := d
  cases b <;> simp at h2

/-- The heads of the darts of `Q`, in order, are its tails rotated by one. -/
theorem heads_eq_rotate : Q.darts.map G.dartHead = (Q.darts.map G.dartTail).rotate 1 := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  rw [List.getElem_rotate]
  simp only [List.getElem_map, List.length_map]
  have hk : k < Q.darts.length := by simpa using h1
  by_cases hlt : k + 1 < Q.darts.length
  · have hm : (k + 1) % Q.darts.length = k + 1 := Nat.mod_eq_of_lt hlt
    simp only [hm]
    exact Q.chain.getElem k hlt
  · have hm : (k + 1) % Q.darts.length = 0 := by
      rw [show k + 1 = Q.darts.length by omega, Nat.mod_self]
    simp only [hm]
    have hc := Q.closes
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at hc
    have hk' : Q.darts.length - 1 = k := by omega
    simp only [hk'] at hc
    exact hc

theorem heads_nodup : (Q.darts.map G.dartHead).Nodup := by
  rw [Q.heads_eq_rotate]; exact List.nodup_rotate.mpr Q.tails_nodup

/-- Two darts of `Q` that enter the same vertex are equal. -/
theorem eq_of_head_eq {d d' : E × Bool} (hd : d ∈ Q.darts) (hd' : d' ∈ Q.darts)
    (h : G.dartHead d = G.dartHead d') : d = d' :=
  List.inj_on_of_nodup_map Q.heads_nodup hd hd' h

/-- Every vertex that `Q` leaves, `Q` also enters. -/
theorem exists_enter {d : E × Bool} (hd : d ∈ Q.darts) : ∃ d' ∈ Q.darts, G.dartHead d' = G.dartTail d := by
  have h : G.dartTail d ∈ Q.darts.map G.dartHead := by
    rw [Q.heads_eq_rotate, List.mem_rotate]; exact List.mem_map_of_mem hd
  simpa using h

/-- Every vertex that `Q` enters, `Q` also leaves. -/
theorem exists_leave {d : E × Bool} (hd : d ∈ Q.darts) : ∃ d' ∈ Q.darts, G.dartTail d' = G.dartHead d := by
  have h : G.dartHead d ∈ (Q.darts.map G.dartTail).rotate 1 := by
    rw [← Q.heads_eq_rotate]; exact List.mem_map_of_mem hd
  rw [List.mem_rotate] at h
  simpa using h

/-- At a vertex `v` of `Q`, the ends other than the leaving end `d` and the entering end `(d'.1, !d'.2)` are not
on `Q` (in either direction). -/
theorem other_end_not_mem {v : V} {d d' i : E × Bool} (hd : d ∈ Q.darts) (hd' : d' ∈ Q.darts)
    (hdv : G.dartTail d = v) (hd'v : G.dartHead d' = v) (hiv : G.endVertex i = v) (hid : i ≠ d)
    (hid' : i ≠ (d'.1, !d'.2)) : i ∉ Q.darts ∧ (i.1, !i.2) ∉ Q.darts := by
  constructor
  · intro hi
    exact hid (Q.eq_of_tail_eq hi hd (by rw [hdv]; exact hiv))
  · intro hi
    have hh : G.dartHead (i.1, !i.2) = G.dartHead d' := by
      rw [hd'v]; simpa [dartHead] using hiv
    have := Q.eq_of_head_eq hi hd' hh
    apply hid'
    rw [← this]; simp

section Chi

variable [DecidableEq E]

/-- `χ_Q` vanishes off `Q`. -/
theorem chi_eq_zero {e : E} (he : ∀ d ∈ Q.darts, d.1 ≠ e) : Q.chi e = 0 := by
  have h1 : (e, false) ∉ Q.darts := fun h => he _ h rfl
  have h2 : (e, true) ∉ Q.darts := fun h => he _ h rfl
  simp [DirCycle.chi, h1, h2]

/-- The value of `t χ_Q` in the direction of an end/dart `i` (tex l.160-164): `t` if `Q` passes `i`, `-t` if `Q`
passes the opposite dart, and `0` if `Q` does not use the edge. -/
theorem dirVal_chi_smul {A : Type} [AddCommGroup A] (t : A) (i : E × Bool) :
    dirVal (fun e => Q.chi e • t) i =
      if i ∈ Q.darts then t else if (i.1, !i.2) ∈ Q.darts then -t else 0 := by
  by_cases hi : i ∈ Q.darts
  · have := Q.chi_of_mem hi
    obtain ⟨e, b⟩ := i
    cases b <;> simp_all [dirVal, dartSign]
  · by_cases hj : (i.1, !i.2) ∈ Q.darts
    · have := Q.chi_of_mem hj
      obtain ⟨e, b⟩ := i
      cases b <;> simp_all [dirVal, dartSign]
    · have h0 : Q.chi i.1 = 0 := Q.chi_eq_zero (by
        intro d hd hde
        obtain ⟨e, b⟩ := i
        obtain ⟨e', b'⟩ := d
        simp only at hde
        subst hde
        cases b <;> cases b' <;> simp_all)
      simp [dirVal, h0, hi, hj]

/-- Equation (2.2) at the leaving end: `y_j(f + tχ_Q) = y_j(f) + t`. -/
theorem dirVal_step_mem {A : Type} [AddCommGroup A] (f : E → A) (t : A) {d : E × Bool} (hd : d ∈ Q.darts) :
    dirVal (f + fun e => Q.chi e • t) d = dirVal f d + t := by
  rw [dirVal_add, Q.dirVal_chi_smul]
  simp [hd]

/-- Equation (2.2) at the entering end: `y_i(f + tχ_Q) = y_i(f) - t`. -/
theorem dirVal_step_flip {A : Type} [AddCommGroup A] (f : E → A) (t : A) {d : E × Bool}
    (hd : d ∈ Q.darts) : dirVal (f + fun e => Q.chi e • t) (d.1, !d.2) = dirVal f (d.1, !d.2) - t := by
  rw [dirVal_add, Q.dirVal_chi_smul]
  simp [hd, Q.flip_not_mem hd, sub_eq_add_neg]

/-- Equation (2.2), last clause: the other ends keep their outward values. -/
theorem dirVal_step_off {A : Type} [AddCommGroup A] (f : E → A) (t : A) {i : E × Bool}
    (hi : i ∉ Q.darts) (hi' : (i.1, !i.2) ∉ Q.darts) :
    dirVal (f + fun e => Q.chi e • t) i = dirVal f i := by
  rw [dirVal_add, Q.dirVal_chi_smul]
  simp [hi, hi']

/-- `f + tχ_Q` is nowhere zero iff `f` is non-zero on the edges off `Q` and every dart value of `f` along `Q`,
plus `t`, is non-zero. -/
theorem ne_zero_step_iff {A : Type} [AddCommGroup A] (f : E → A) (t : A) :
    (∀ e, (f + fun e => Q.chi e • t) e ≠ 0) ↔
      (∀ e, (∀ d ∈ Q.darts, d.1 ≠ e) → f e ≠ 0) ∧ ∀ d ∈ Q.darts, dirVal f d + t ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun d hd => ?_⟩
    · have := h e
      simpa [Q.chi_eq_zero he] using this
    · rw [← Q.dirVal_step_mem f t hd]
      rw [Ne, dirVal_eq_zero_iff]
      exact h d.1
  · rintro ⟨hoff, hon⟩ e
    by_cases he : ∃ d ∈ Q.darts, d.1 = e
    · obtain ⟨d, hd, rfl⟩ := he
      have := hon d hd
      rw [← Q.dirVal_step_mem f t hd, Ne, dirVal_eq_zero_iff] at this
      exact this
    · push Not at he
      have h0 := Q.chi_eq_zero he
      simpa [h0] using hoff e he

end Chi

end DirCycle

end EulerFlow.MGraph

-- ==== EulerFlow.Concrete.Dipole
/-
EulerFlow/Concrete/Dipole.lean — the dipole (two vertices, parallel edges) and the one-loop graph: Theorem 9.2,
the introduction's example, the remark after Lemma 8.6 and the remark after Theorem 2.4.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open MGraph Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### General facts on the step graph -/

/-- The integer `3`-flow with the values `1, 1, 1, 1, -2, -2` on the dipole with six edges. -/
def liftOne : Fin 6 → ℤ := ![1, 1, 1, 1, -2, -2]

/-- The one-dart directed cycle of the one-loop graph. -/
def loopCycle : (cycleGraph 1).DirCycle where
  darts := [(0, false)]
  ne_nil := by simp
  chain := List.isChain_singleton _
  closes := Subsingleton.elim _ _
  edges_nodup := List.nodup_singleton _
  tails_nodup := List.nodup_singleton _

end EulerFlow

-- ==== EulerFlow.Concrete.Small
/-
EulerFlow/Concrete/Small.lean — small claims of the paper: the sets `I(p,q)`, `T(p,q)` of Section 9 (tex l.701-706,
l.728-729, l.745-747), the one-cycle graph (Remark 9.7, tex l.856-861), edge-disjoint paths at a vertex of degree
at most 4 (tex l.195-196), and the group with one element (tex l.140-142).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open MGraph Finset Fin.NatCast

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ## Section 9: the sets `I(p,q)` and `T(p,q)` -/

/-- A natural number `n` with `0 < n < p` is not `0` in `ℤ_p`. -/
theorem natCast_ne_zero_of_lt {p n : ℕ} (h0 : 0 < n) (hp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have := Nat.le_of_dvd h0 hdvd
  omega

/-- Section 9 (tex l.705-706, l.728-729): for `q = 1` the `(p,q)`-flows are the nowhere-zero `ℤ_p`-flows, and the
step values of Theorem 9.1 are those of Theorem 2.4. -/
theorem sec9_I_one_proved (p : ℕ) (hp : 2 < p) : Ipq p 1 = {x | x ≠ 0} ∧ Tpq p 1 = Tcyc p := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Ipq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn1, hn2, rfl⟩
      exact natCast_ne_zero_of_lt (by omega) (by omega)
    · intro hx
      have hv0 := (ZMod.val_ne_zero x).mpr hx
      have hvp := ZMod.val_lt x
      exact ⟨x.val, by omega, by omega, ZMod.natCast_zmod_val x⟩
  · simp [Tpq, Tcyc]

/-- The `k`-th dart of the one-cycle graph: edge `k` in its reference direction. -/
def cycleDart (m k : ℕ) : Fin (m + 1) × Bool := ((k : Fin (m + 1)), false)

theorem cycleDart_inj (m : ℕ) : ∀ x ∈ List.range (m + 1), ∀ y ∈ List.range (m + 1),
    ((x : Fin (m + 1))) = (y : Fin (m + 1)) → x = y := by
  intro x hx y hy hxy
  rw [List.mem_range] at hx hy
  have := congrArg Fin.val hxy
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- The whole one-cycle graph, as one directed cycle passing every edge in its reference direction. -/
def cycleQ (m : ℕ) : (cycleGraph (m + 1)).DirCycle where
  darts := (List.range (m + 1)).map (cycleDart m)
  ne_nil := by simp
  chain := isChain_range_map _ _ (fun k => by
    simp only [cycleDart, dartHead_mk_false, dartTail_mk_false, cycleGraph, finRotate_apply]
    push_cast; rfl) _
  closes := by
    simp only [List.getLast_map, List.head_map, List.getLast_range, List.head_range, cycleDart,
      dartHead_mk_false, dartTail_mk_false, cycleGraph, finRotate_apply]
    simp
  edges_nodup := by
    rw [List.map_map]
    exact List.Nodup.map_on (cycleDart_inj m) List.nodup_range
  tails_nodup := by
    rw [List.map_map]
    exact List.Nodup.map_on (fun x hx y hy hxy => cycleDart_inj m x hx y hy (by simpa [cycleDart, cycleGraph] using hxy))
      List.nodup_range

end EulerFlow

-- ==== EulerFlow.Graph.Cycles
/-
EulerFlow/Graph/Cycles.lean — foundation: cycles in edge sets and the decomposition of circulations.
* `exists_dirCycle_of_sdeg_ne_one`: a nonempty edge set in which no vertex has exactly one end contains a cycle
  (used for Eulerian orientations, the forest bound, and the rounding Lemma 8.2);
* `exists_conformal_dirCycle`: a nonzero `{-1,0,1}`-valued circulation contains a directed cycle along its arcs;
* `circ_decomp`: such a circulation is the sum of `χ` of pairwise edge-disjoint directed cycles, each following
  the sign of the circulation (used by Lemmas 3.2(b), 3.3(a), 5.1(b), 8.4: 'multi-step').
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace MGraph

open Finset

variable {V E : Type} (G : MGraph V E)

section Degree

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The degree of `v` in the edge set `S`: the number of ends at `v` of edges in `S` (a loop counts twice). -/
def sdeg (S : Finset E) (v : V) : ℕ :=
  (univ.filter fun i : E × Bool => i.1 ∈ S ∧ G.endVertex i = v).card

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
lemma endVertex_eq_dartTail (i : E × Bool) : G.endVertex i = G.dartTail i := rfl

/-- `G.degree` is the degree in the set of all edges. -/
lemma degree_eq_sdeg_univ (v : V) : G.degree v = G.sdeg univ v := by
  simp [degree, sdeg]

end Degree

section CycleInSet

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- **An edge set with no vertex of degree one contains a cycle.** If `S` is nonempty and no vertex meets
exactly one end of an edge of `S`, some directed cycle uses only edges of `S`. -/
theorem exists_dirCycle_of_sdeg_ne_one (S : Finset E) (hS : S.Nonempty) (hdeg : ∀ v, G.sdeg S v ≠ 1) :
    ∃ Q : G.DirCycle, ∀ d ∈ Q.darts, d.1 ∈ S := by
  have hnext : ∀ d : E × Bool, d.1 ∈ S →
      ∃ d' : E × Bool, d'.1 ∈ S ∧ G.dartTail d' = G.dartHead d ∧ d' ≠ dartRev d := by
    intro d hd
    have hmem : dartRev d ∈ univ.filter (fun i : E × Bool => i.1 ∈ S ∧ G.endVertex i = G.dartHead d) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, by rw [endVertex_eq_dartTail, dartTail_dartRev]⟩
    have h2 : 1 < G.sdeg S (G.dartHead d) :=
      lt_of_le_of_ne (Finset.card_pos.2 ⟨_, hmem⟩) (hdeg _).symm
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    replace ha := (Finset.mem_filter.1 ha).2
    replace hb := (Finset.mem_filter.1 hb).2
    rw [endVertex_eq_dartTail] at ha hb
    by_cases had : a = dartRev d
    · exact ⟨b, hb.1, hb.2, fun h => hab (had.trans h.symm)⟩
    · exact ⟨a, ha.1, ha.2, had⟩
  choose! nxt hnxtS hnxtT hnxtR using hnext
  obtain ⟨e, he⟩ := hS
  exact G.exists_dirCycle_of_succ (fun d => d.1 ∈ S) nxt hnxtS (fun d hd => (hnxtT d hd).symm) hnxtR
    (e, false) he

end CycleInSet

section Conformal

variable [Fintype E] [DecidableEq E] [DecidableEq V]

omit [Fintype E] [DecidableEq E] in
/-- A sum of non-negative terms is at least any one of them (integer version, for filtered sums). -/
private lemma le_sum_of_nonneg (s : Finset E) (x : E → ℤ) (hx : ∀ e ∈ s, 0 ≤ x e) {e0 : E} (he0 : e0 ∈ s) :
    x e0 ≤ ∑ e ∈ s, x e :=
  Finset.single_le_sum hx he0

omit [Fintype E] [DecidableEq E] in
private lemma sum_le_of_nonpos (s : Finset E) (x : E → ℤ) (hx : ∀ e ∈ s, x e ≤ 0) {e0 : E} (he0 : e0 ∈ s) :
    ∑ e ∈ s, x e ≤ x e0 := by
  have := Finset.single_le_sum (f := fun e => -x e) (fun e he => neg_nonneg.2 (hx e he)) he0
  simp only [Finset.sum_neg_distrib] at this
  linarith

omit [DecidableEq E] in
/-- In a `{-1,0,1}`-valued circulation, a vertex that some arc enters is left by some arc. (An ARC of `h` is a
dart `d` with `h d.1 = dartSign d.2`.) -/
lemma exists_out_arc (h : E → ℤ) (hval : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) (hflow : G.IsFlow h)
    (d : E × Bool) (hd : h d.1 = dartSign d.2) :
    ∃ d' : E × Bool, h d'.1 = dartSign d'.2 ∧ G.dartTail d' = G.dartHead d := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set v := G.dartHead d with hv
  have hsrc : ∀ e ∈ univ.filter (fun e => G.src e = v), h e ≤ 0 := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    have : h e ≠ 1 := fun h1 => hno (e, false) (by simpa [dartSign] using h1) (by simpa using he)
    rcases hval e with h' | h' | h' <;> omega
  have htgt : ∀ e ∈ univ.filter (fun e => G.tgt e = v), 0 ≤ h e := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    have : h e ≠ -1 := fun h1 => hno (e, true) (by simpa [dartSign] using h1) (by simpa using he)
    rcases hval e with h' | h' | h' <;> omega
  have hfl := hflow v
  rcases d with ⟨e0, _ | _⟩
  · -- the arc `(e0, false)` enters `v = tgt e0`, and `h e0 = 1`
    have hmem : e0 ∈ univ.filter (fun e => G.tgt e = v) := by simp [hv]
    have h1 := le_sum_of_nonneg _ h htgt hmem
    have h2 := Finset.sum_nonpos hsrc
    simp only [dartSign] at hd
    simp at hd
    omega
  · -- the arc `(e0, true)` enters `v = src e0`, and `h e0 = -1`
    have hmem : e0 ∈ univ.filter (fun e => G.src e = v) := by simp [hv]
    have h1 := sum_le_of_nonpos _ h hsrc hmem
    have h2 := Finset.sum_nonneg htgt
    simp only [dartSign] at hd
    simp at hd
    omega

omit [DecidableEq E] in
/-- **A nonzero `{-1,0,1}`-valued circulation contains a directed cycle along its arcs.** -/
theorem exists_conformal_dirCycle (h : E → ℤ) (hval : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1)
    (hflow : G.IsFlow h) (hne : ∃ e, h e ≠ 0) :
    ∃ Q : G.DirCycle, ∀ d ∈ Q.darts, h d.1 = dartSign d.2 := by
  have hnext := G.exists_out_arc h hval hflow
  choose! nxt hnxtP hnxtT using hnext
  have hrev : ∀ d, h d.1 = dartSign d.2 → nxt d ≠ dartRev d := by
    rintro ⟨e, b⟩ hd heq
    have := hnxtP _ hd
    rw [heq] at this
    simp only [dartRev] at this hd
    rw [hd] at this
    cases b <;> simp [dartSign] at this
  obtain ⟨e, he⟩ := hne
  have hd0 : ∃ d0 : E × Bool, h d0.1 = dartSign d0.2 := by
    rcases hval e with h' | h' | h'
    · exact ⟨(e, true), by simp [dartSign, h']⟩
    · exact absurd h' he
    · exact ⟨(e, false), by simp [dartSign, h']⟩
  obtain ⟨d0, hd0⟩ := hd0
  exact G.exists_dirCycle_of_succ (fun d => h d.1 = dartSign d.2) nxt hnxtP (fun d hd => (hnxtT d hd).symm)
    hrev d0 hd0

end Conformal

section Decomp

variable [Fintype E] [DecidableEq E] [DecidableEq V]

omit [DecidableEq E] in
variable {G} in
/-- The flow condition is linear: a difference of circulations is a circulation. -/
lemma IsFlow.sub {h h' : E → ℤ} (hh : G.IsFlow h) (hh' : G.IsFlow h') : G.IsFlow (fun e => h e - h' e) := by
  intro v
  simp only [Finset.sum_sub_distrib, hh v, hh' v]

omit [Fintype E] [DecidableEq V] in
/-- The step of the decomposition: remove one conformal cycle. -/
private lemma decomp_step (h : E → ℤ) (Q : G.DirCycle) (hQ : ∀ d ∈ Q.darts, h d.1 = dartSign d.2) (e : E) :
    (e ∈ Q.darts.map Prod.fst → h e - Q.chi e = 0) ∧ (e ∉ Q.darts.map Prod.fst → h e - Q.chi e = h e) := by
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    rw [Q.chi_of_mem hd, hQ d hd, sub_self]
  · intro he
    rw [Q.chi_of_not_mem he, sub_zero]

/-- **Decomposition of a `{-1,0,1}`-valued circulation** into pairwise edge-disjoint directed cycles, each
following the sign of `h` (paper: 'they are the union of directed cycles ... no two of which have a common arc',
tex l.283, l.629). The number of cycles is at most the number of edges where `h ≠ 0`. -/
theorem circ_decomp_darts (h : E → ℤ) (hval : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) (hflow : G.IsFlow h) :
    ∃ Qs : List G.DirCycle, Qs.Pairwise G.EdgeDisjoint ∧
      (∀ Q ∈ Qs, ∀ d ∈ Q.darts, h d.1 = dartSign d.2) ∧
      (∀ e, (Qs.map fun Q => Q.chi e).sum = h e) ∧
      Qs.length ≤ (univ.filter fun e => h e ≠ 0).card := by
  suffices key : ∀ n : ℕ, ∀ h : E → ℤ, (univ.filter fun e => h e ≠ 0).card ≤ n →
      (∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) → G.IsFlow h →
      ∃ Qs : List G.DirCycle, Qs.Pairwise G.EdgeDisjoint ∧
        (∀ Q ∈ Qs, ∀ d ∈ Q.darts, h d.1 = dartSign d.2) ∧
        (∀ e, (Qs.map fun Q => Q.chi e).sum = h e) ∧
        Qs.length ≤ (univ.filter fun e => h e ≠ 0).card from key _ h le_rfl hval hflow
  intro n
  induction n with
  | zero =>
    intro h hcard _ _
    have h0 : ∀ e, h e = 0 := by
      intro e
      by_contra he
      have : e ∈ univ.filter fun e => h e ≠ 0 := by simp [he]
      have := Finset.card_pos.2 ⟨e, this⟩
      omega
    exact ⟨[], by simp, by simp, by simp [h0], by simp⟩
  | succ n ih =>
    intro h hcard hval hflow
    by_cases hz : ∀ e, h e = 0
    · exact ⟨[], by simp, by simp, by simp [hz], by simp⟩
    simp only [not_forall] at hz
    obtain ⟨Q, hQ⟩ := G.exists_conformal_dirCycle h hval hflow hz
    set h' : E → ℤ := fun e => h e - Q.chi e with hh'
    have hval' : ∀ e, h' e = -1 ∨ h' e = 0 ∨ h' e = 1 := by
      intro e
      by_cases he : e ∈ Q.darts.map Prod.fst
      · exact Or.inr (Or.inl ((decomp_step G h Q hQ e).1 he))
      · simp only [hh']; rw [(decomp_step G h Q hQ e).2 he]; exact hval e
    have hflow' : G.IsFlow h' := IsFlow.sub hflow Q.isFlow_chi
    -- the support shrinks strictly
    have hsub : (univ.filter fun e => h' e ≠ 0) ⊂ (univ.filter fun e => h e ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · obtain ⟨d0, hd0⟩ : ∃ d0, d0 ∈ Q.darts := List.exists_mem_of_ne_nil _ Q.ne_nil
        refine ⟨d0.1, ?_, ?_⟩
        · simp [hQ d0 hd0, dartSign_ne_zero]
        · simp only [mem_filter, mem_univ, true_and, not_not]
          exact (decomp_step G h Q hQ d0.1).1 (List.mem_map_of_mem hd0)
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he ⊢
        intro hz'
        by_cases hq : e ∈ Q.darts.map Prod.fst
        · exact he ((decomp_step G h Q hQ e).1 hq)
        · simp only [hh'] at he; rw [(decomp_step G h Q hQ e).2 hq] at he; exact he hz'
    have hlt := Finset.card_lt_card hsub
    obtain ⟨Qs, hdisj, hconf, hsum, hlen⟩ := ih h' (by omega) hval' hflow'
    -- a dart of a later cycle is not on `Q`
    have hoff : ∀ Q' ∈ Qs, ∀ d' ∈ Q'.darts, d'.1 ∉ Q.darts.map Prod.fst := by
      intro Q' hQ' d' hd' hmem
      have h1 := hconf Q' hQ' d' hd'
      simp only [hh'] at h1
      rw [(decomp_step G h Q hQ d'.1).1 hmem] at h1
      exact dartSign_ne_zero _ h1.symm
    refine ⟨Q :: Qs, ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.2 ⟨fun Q' hQ' d hd d' hd' heq => ?_, hdisj⟩
      exact hoff Q' hQ' d' hd' (heq ▸ List.mem_map_of_mem hd)
    · intro Q' hQ' d' hd'
      rcases List.mem_cons.1 hQ' with rfl | hQ'
      · exact hQ d' hd'
      · have := hconf Q' hQ' d' hd'
        simp only [hh'] at this
        rwa [(decomp_step G h Q hQ d'.1).2 (hoff Q' hQ' d' hd')] at this
    · intro e
      simp only [List.map_cons, List.sum_cons, hsum e, hh']
      ring
    · simp only [List.length_cons]
      omega

end Decomp

end MGraph

end EulerFlow

-- ==== EulerFlow.Graph.Forest
/-
EulerFlow/Graph/Forest.lean — foundation: the two counting facts of Props 4.4, 6.3, 9.6.
* `card_lt_of_acyclic` (C3): an edge set with no cycle, all of whose ends lie in a nonempty vertex set `W`, has
  fewer than `|W|` edges ('a forest on n vertices has at most n − 1 edges', tex l.398-399);
* `exists_dirCycle_of_card_le` (C3'): the contrapositive ('the small edges contain a cycle', tex l.399-400);
* `card_le_of_cycle_ends_two` (C4): if every vertex of every cycle of `H` has exactly two ends of `H`, then
  `|H| ≤ |W|` ('every cycle is a whole component, every component a tree or a cycle', tex l.510-513, l.833-836).
Same names and types as the stub EulerFlow/Graph/ForestStub.lean (v0.01, md5 16e186d1), which this replaces.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace MGraph

open Finset

variable {V E : Type} {G : MGraph V E} [Fintype E] [DecidableEq E] [DecidableEq V]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- An end of an edge whose two ends lie in `W` lies in `W`. -/
lemma endVertex_mem_of {W : Finset V} (i : E × Bool) (h : G.src i.1 ∈ W ∧ G.tgt i.1 ∈ W) :
    G.endVertex i ∈ W := by
  rcases i with ⟨e, _ | _⟩ <;> simp [endVertex, h.1, h.2]

/-- (C3) **Forest bound**: an edge set `S` with all ends in a nonempty vertex set `W` and containing no cycle has
fewer edges than `W` has vertices. -/
theorem card_lt_of_acyclic (S : Finset E) (W : Finset V) (hW : W.Nonempty)
    (hend : ∀ e ∈ S, G.src e ∈ W ∧ G.tgt e ∈ W)
    (hac : ∀ Q : G.DirCycle, ¬ ∀ d ∈ Q.darts, d.1 ∈ S) : S.card < W.card := by
  induction S using Finset.strongInduction generalizing W with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hW.card_pos
    -- some vertex has exactly one end of `S`
    have hv1 : ∃ v, G.sdeg S v = 1 := by
      by_contra h
      simp only [not_exists] at h
      obtain ⟨Q, hQ⟩ := G.exists_dirCycle_of_sdeg_ne_one S hne h
      exact hac Q hQ
    obtain ⟨v, hv⟩ := hv1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hv
    have hmemF : ∀ i : E × Bool, i ∈ univ.filter (fun i : E × Bool => i.1 ∈ S ∧ G.endVertex i = v) ↔
        i.1 ∈ S ∧ G.endVertex i = v := by
      intro i; simp
    have haS : a.1 ∈ S ∧ G.endVertex a = v := by
      rw [← hmemF, ha]; exact mem_singleton_self a
    have huniq : ∀ i : E × Bool, i.1 ∈ S → G.endVertex i = v → i = a := by
      intro i h1 h2
      have : i ∈ univ.filter (fun i : E × Bool => i.1 ∈ S ∧ G.endVertex i = v) := (hmemF i).2 ⟨h1, h2⟩
      rw [ha] at this
      exact mem_singleton.1 this
    -- the other end of the edge `a.1` is not `v`
    have hrev : G.endVertex (dartRev a) ≠ v := by
      intro h
      have := huniq (dartRev a) haS.1 h
      rcases a with ⟨e, b⟩
      cases b <;> simp [dartRev] at this
    have hvW : v ∈ W := haS.2 ▸ endVertex_mem_of a (hend a.1 haS.1)
    have huW : G.endVertex (dartRev a) ∈ W := endVertex_mem_of (dartRev a) (hend a.1 haS.1)
    have hlt : S.erase a.1 ⊂ S := Finset.erase_ssubset haS.1
    have hW' : (W.erase v).Nonempty := ⟨_, mem_erase.2 ⟨hrev, huW⟩⟩
    have hend' : ∀ e ∈ S.erase a.1, G.src e ∈ W.erase v ∧ G.tgt e ∈ W.erase v := by
      intro e he
      obtain ⟨hne', heS⟩ := mem_erase.1 he
      refine ⟨mem_erase.2 ⟨fun h => hne' ?_, (hend e heS).1⟩, mem_erase.2 ⟨fun h => hne' ?_, (hend e heS).2⟩⟩
      · exact congr_arg Prod.fst (huniq (e, false) heS (by simp [endVertex, h]))
      · exact congr_arg Prod.fst (huniq (e, true) heS (by simp [endVertex, h]))
    have hac' : ∀ Q : G.DirCycle, ¬ ∀ d ∈ Q.darts, d.1 ∈ S.erase a.1 :=
      fun Q h => hac Q (fun d hd => mem_of_mem_erase (h d hd))
    have := ih (S.erase a.1) hlt (W.erase v) hW' hend' hac'
    rw [card_erase_of_mem haS.1, card_erase_of_mem hvW] at this
    have := S.card_pos.2 hne
    omega

/-- (C3') The contrapositive: a nonempty edge set with all ends in `W` and at least `|W|` edges contains a
cycle. -/
theorem exists_dirCycle_of_card_le (S : Finset E) (W : Finset V) (hS : S.Nonempty)
    (hend : ∀ e ∈ S, G.src e ∈ W ∧ G.tgt e ∈ W) (hcard : W.card ≤ S.card) :
    ∃ Q : G.DirCycle, ∀ d ∈ Q.darts, d.1 ∈ S := by
  by_contra h
  simp only [not_exists] at h
  obtain ⟨e, he⟩ := hS
  have := card_lt_of_acyclic S W ⟨_, (hend e he).1⟩ hend h
  omega

/-- (C4) **Cycle-vertex count**: if every vertex of every cycle of the edge set `H` has exactly two ends of `H`,
then `H` has at most `|W|` edges (`W` contains all ends of `H`). -/
theorem card_le_of_cycle_ends_two (H : Finset E) (W : Finset V)
    (hend : ∀ e ∈ H, G.src e ∈ W ∧ G.tgt e ∈ W)
    (hdeg2 : ∀ Q : G.DirCycle, (∀ d ∈ Q.darts, d.1 ∈ H) → ∀ d ∈ Q.darts,
      (univ.filter fun i : E × Bool => i.1 ∈ H ∧ G.endVertex i = G.dartTail d).card = 2) :
    H.card ≤ W.card := by
  induction H using Finset.strongInduction generalizing W with
  | H H ih =>
    by_cases hcyc : ∃ Q : G.DirCycle, ∀ d ∈ Q.darts, d.1 ∈ H
    swap
    · -- no cycle: the forest bound
      simp only [not_exists] at hcyc
      rcases H.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · simp
      · exact (card_lt_of_acyclic H W ⟨_, (hend e he).1⟩ hend hcyc).le
    obtain ⟨Q, hQ⟩ := hcyc
    set EQ := (Q.darts.map Prod.fst).toFinset with hEQ
    set VQ := (Q.darts.map G.dartTail).toFinset with hVQ
    have hEQcard : EQ.card = Q.darts.length := by
      rw [hEQ, List.toFinset_card_of_nodup Q.edges_nodup, List.length_map]
    have hVQcard : VQ.card = Q.darts.length := by
      rw [hVQ, List.toFinset_card_of_nodup Q.tails_nodup, List.length_map]
    have hmemEQ : ∀ e, e ∈ EQ ↔ ∃ d ∈ Q.darts, d.1 = e := by
      intro e; rw [hEQ, List.mem_toFinset, List.mem_map]
    have hmemVQ : ∀ x, x ∈ VQ ↔ ∃ d ∈ Q.darts, G.dartTail d = x := by
      intro x; rw [hVQ, List.mem_toFinset, List.mem_map]
    have hEQH : EQ ⊆ H := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := (hmemEQ e).1 he
      exact hQ d hd
    have hVQW : VQ ⊆ W := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := (hmemVQ x).1 hx
      exact endVertex_mem_of d (hend d.1 (hQ d hd))
    -- every end of an edge of `Q` is at a vertex of `Q`
    have hendQ : ∀ i : E × Bool, i.1 ∈ EQ → G.endVertex i ∈ VQ := by
      intro i hi
      obtain ⟨d, hd, hdi⟩ := (hmemEQ _).1 hi
      by_cases hid : i = d
      · subst hid; exact (hmemVQ _).2 ⟨i, hd, rfl⟩
      · have hrev : i = dartRev d := eq_dartRev_of_fst_eq hdi (Ne.symm hid)
        obtain ⟨d', hd', h'⟩ := Q.exists_leave hd
        rw [hrev, endVertex_eq_dartTail, dartTail_dartRev, ← h']
        exact (hmemVQ _).2 ⟨d', hd', rfl⟩
    -- an edge of `H` off `Q` has no end at a vertex of `Q`
    have hkey : ∀ i : E × Bool, i.1 ∈ H → i.1 ∉ EQ → G.endVertex i ∉ VQ := by
      intro i hiH hiQ hx
      obtain ⟨d0, hd0, hx0⟩ := (hmemVQ _).1 hx
      obtain ⟨d1, hd1, hx1⟩ := Q.exists_enter hd0
      have h2 := hdeg2 Q hQ d0 hd0
      have hsub : ({i, d0, dartRev d1} : Finset (E × Bool)) ⊆
          univ.filter fun j : E × Bool => j.1 ∈ H ∧ G.endVertex j = G.dartTail d0 := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        simp only [mem_filter, mem_univ, true_and]
        rcases hj with rfl | rfl | rfl
        · exact ⟨hiH, hx0.symm⟩
        · exact ⟨hQ j hd0, rfl⟩
        · exact ⟨hQ d1 hd1, by rw [endVertex_eq_dartTail, dartTail_dartRev, hx1]⟩
      have hi0 : i ≠ d0 := fun h => hiQ ((hmemEQ _).2 ⟨d0, hd0, by rw [h]⟩)
      have hi1 : i ≠ dartRev d1 := fun h => hiQ ((hmemEQ _).2 ⟨d1, hd1, by rw [h]; rfl⟩)
      have h01 : d0 ≠ dartRev d1 := by
        intro h
        have hfst : d0.1 = d1.1 := by rw [h]; rfl
        have := Q.eq_of_fst_eq hd0 hd1 hfst
        rw [this] at h
        rcases d1 with ⟨e, b⟩
        cases b <;> simp [dartRev] at h
      have h3 : ({i, d0, dartRev d1} : Finset (E × Bool)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hi0, hi1]), card_insert_of_notMem (by simp [h01]), card_singleton]
      have := card_le_card hsub
      omega
    -- recurse on `H ∖ E(Q)` and `W ∖ V(Q)`
    have hEQne : EQ.Nonempty := by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ Q.ne_nil
      exact ⟨d.1, (hmemEQ _).2 ⟨d, hd, rfl⟩⟩
    have hlt : H \ EQ ⊂ H := Finset.sdiff_ssubset hEQH hEQne
    have hend' : ∀ e ∈ H \ EQ, G.src e ∈ W \ VQ ∧ G.tgt e ∈ W \ VQ := by
      intro e he
      obtain ⟨heH, heQ⟩ := mem_sdiff.1 he
      exact ⟨mem_sdiff.2 ⟨(hend e heH).1, by simpa [endVertex] using hkey (e, false) heH heQ⟩,
        mem_sdiff.2 ⟨(hend e heH).2, by simpa [endVertex] using hkey (e, true) heH heQ⟩⟩
    have hdeg2' : ∀ Q' : G.DirCycle, (∀ d ∈ Q'.darts, d.1 ∈ H \ EQ) → ∀ d ∈ Q'.darts,
        (univ.filter fun i : E × Bool => i.1 ∈ H \ EQ ∧ G.endVertex i = G.dartTail d).card = 2 := by
      intro Q' hQ' d hd
      have hQ'H : ∀ d ∈ Q'.darts, d.1 ∈ H := fun d hd => (mem_sdiff.1 (hQ' d hd)).1
      have hxQ : G.dartTail d ∉ VQ := by
        have := hkey d (hQ'H d hd) (mem_sdiff.1 (hQ' d hd)).2
        rwa [endVertex_eq_dartTail] at this
      rw [← hdeg2 Q' hQ'H d hd]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hj => hxQ ?_⟩, h2⟩
        rw [← h2]; exact hendQ j hj
    have := ih (H \ EQ) hlt (W \ VQ) hend' hdeg2'
    rw [card_sdiff_of_subset hEQH, card_sdiff_of_subset hVQW] at this
    have h1 := card_le_card hEQH
    have h2 := card_le_card hVQW
    omega

end MGraph

end EulerFlow

-- ==== EulerFlow.Graph.MultiStep
/-
EulerFlow/Graph/MultiStep.lean — foundation: multi-steps are chains of steps (tex l.148-151, l.713-715),
and the decomposition interface used by Section 3.
* `multistep_chain_I`: for `I`-flows `f` and `f + t(χ_{Q_1} + ⋯ + χ_{Q_r})` with edge-disjoint `Q_i`, every
  partial sum is an `I`-flow and there is a walk of exactly `r` steps with the value `t` (gives
  `sec2_multistep_chain` with `I = {x ≠ 0}` and `sec9_multistep_chain` with `I = Ipq p q`);
* `circ_decomp`, `sum_chi_mem`, `sum_chi_ne_zero`, `reachable_of_circ`, `walk_of_circ`.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace MGraph

open Finset

variable {V E : Type} {G : MGraph V E} [Fintype E] [DecidableEq E] [DecidableEq V]

/-! ### Sums of `χ` over edge-disjoint cycles -/

omit [Fintype E] [DecidableEq V] in
/-- If no cycle of the list passes `e`, the `χ`-sum at `e` is `0`. -/
lemma sum_chi_eq_zero (Qs : List G.DirCycle) (e : E) (h : ∀ Q ∈ Qs, Q.chi e = 0) :
    (Qs.map fun Q => Q.chi e).sum = 0 :=
  List.sum_eq_zero (fun x hx => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hx
    exact h Q hQ)

omit [Fintype E] [DecidableEq V] in
/-- In a list of pairwise edge-disjoint cycles, the `χ`-sum at an edge of one cycle `Q` is `χ_Q`. -/
lemma sum_chi_eq_of_mem (Qs : List G.DirCycle) (hQs : Qs.Pairwise G.EdgeDisjoint) {Q : G.DirCycle}
    (hQ : Q ∈ Qs) {e : E} (he : Q.chi e ≠ 0) : (Qs.map fun Q => Q.chi e).sum = Q.chi e := by
  induction Qs with
  | nil => simp at hQ
  | cons Q₀ Qs ih =>
    rw [List.pairwise_cons] at hQs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((Q.chi_ne_zero_iff e).1 he)
    rcases List.mem_cons.1 hQ with rfl | hQ'
    · -- every later cycle misses the edge `d.1`
      have : (Qs.map fun Q' => Q'.chi d.1).sum = 0 := by
        apply sum_chi_eq_zero
        intro Q' hQ'
        by_contra hne
        obtain ⟨d', hd', hdd'⟩ := List.mem_map.1 ((Q'.chi_ne_zero_iff _).1 hne)
        exact hQs.1 Q' hQ' d hd d' hd' hdd'.symm
      simp [this]
    · -- `Q₀` misses the edge `d.1`
      have h0 : Q₀.chi d.1 = 0 := by
        by_contra hne
        obtain ⟨d', hd', hdd'⟩ := List.mem_map.1 ((Q₀.chi_ne_zero_iff _).1 hne)
        exact hQs.1 Q hQ' d' hd' d hd hdd'
      simp [h0, ih hQs.2 hQ']

omit [DecidableEq E] in
/-- `x • t` of an integer circulation `x` satisfies the flow condition. -/
lemma IsFlow.zsmul_const {A : Type} [AddCommGroup A] {x : E → ℤ} (hx : G.IsFlow x) (t : A) :
    G.IsFlow (fun e => x e • t) := by
  intro v
  rw [← Finset.sum_smul, ← Finset.sum_smul, hx v]

omit [DecidableEq E] in
lemma IsFlow.add {A : Type} [AddCommGroup A] {x y : E → A} (hx : G.IsFlow x) (hy : G.IsFlow y) :
    G.IsFlow (x + y) := by
  intro v
  simp only [Pi.add_apply, Finset.sum_add_distrib, hx v, hy v]

/-- The `χ`-sum of any list of directed cycles is an integer circulation. -/
lemma isFlow_sum_chi (Qs : List G.DirCycle) : G.IsFlow (fun e => (Qs.map fun Q => Q.chi e).sum) := by
  induction Qs with
  | nil => intro v; simp
  | cons Q Qs ih =>
    have h2 := IsFlow.add Q.isFlow_chi ih
    intro v
    have := h2 v
    simp only [Pi.add_apply] at this
    simpa only [List.map_cons, List.sum_cons] using this

/-! ### Multi-steps are chains of steps -/

omit [Fintype E] [DecidableEq V] in
/-- On every edge, a partial sum of a multi-step takes the value of `f` or of `f'`. -/
lemma partial_value (Qs : List G.DirCycle) (hdisj : Qs.Pairwise G.EdgeDisjoint) {A : Type} [AddCommGroup A]
    (t : A) (f : E → A) (j : ℕ) (e : E) :
    (f + fun e => ((Qs.take j).map fun Q => Q.chi e).sum • t) e = f e ∨
      (f + fun e => ((Qs.take j).map fun Q => Q.chi e).sum • t) e =
        (f + fun e => (Qs.map fun Q => Q.chi e).sum • t) e := by
  by_cases h : ∃ Q ∈ Qs.take j, Q.chi e ≠ 0
  · obtain ⟨Q, hQ, he⟩ := h
    right
    have htake : (Qs.take j).Pairwise G.EdgeDisjoint := hdisj.sublist (List.take_sublist _ _)
    simp only [Pi.add_apply]
    rw [sum_chi_eq_of_mem _ htake hQ he, sum_chi_eq_of_mem _ hdisj (List.mem_of_mem_take hQ) he]
  · left
    simp only [not_exists, not_and, not_not] at h
    simp only [Pi.add_apply]
    rw [sum_chi_eq_zero _ e h, zero_smul, add_zero]

/-- **A multi-step is a chain of steps** (tex l.148-151, l.713-715), for `I`-flows: if `f` and
`f' = f + t(χ_{Q_1} + ⋯ + χ_{Q_r})` are `I`-flows and no two `Q_i` share an edge, every partial sum is an
`I`-flow and `f`, `f'` are joined by a walk of exactly `r` steps with the value `t`. -/
theorem multistep_chain_I {A : Type} [AddCommGroup A] (I : Set A) (t : A) (ht : t ≠ 0)
    (Qs : List G.DirCycle) (hdisj : Qs.Pairwise G.EdgeDisjoint) (f : E → A) (hf : G.IsIFlow I f)
    (hf' : G.IsIFlow I (f + fun e => (Qs.map fun Q => Q.chi e).sum • t)) :
    (∀ j ≤ Qs.length, G.IsIFlow I (f + fun e => ((Qs.take j).map fun Q => Q.chi e).sum • t)) ∧
    ∃ w : (G.stepGraph I {t}).Walk ⟨f, hf⟩ ⟨_, hf'⟩, w.length = Qs.length := by
  -- partial sums are `I`-flows
  have hpart : ∀ j, G.IsIFlow I (f + fun e => ((Qs.take j).map fun Q => Q.chi e).sum • t) := by
    intro j
    refine ⟨IsFlow.add hf.1 (IsFlow.zsmul_const (isFlow_sum_chi _) t), fun e => ?_⟩
    rcases partial_value Qs hdisj t f j e with h | h <;> rw [h]
    · exact hf.2 e
    · exact hf'.2 e
  refine ⟨fun j _ => hpart j, ?_⟩
  -- the walk to the `j`-th partial sum has exactly `j` steps
  have key : ∀ j ≤ Qs.length, ∃ w : (G.stepGraph I {t}).Walk ⟨f, hf⟩ ⟨_, hpart j⟩, w.length = j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hff : (⟨f, hf⟩ : {f : E → A // G.IsIFlow I f}) = ⟨_, hpart 0⟩ := by
        apply Subtype.ext; funext e; simp
      exact ⟨(SimpleGraph.Walk.nil).copy rfl hff, by rw [SimpleGraph.Walk.length_copy]; rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨w, hw⟩ := ih (by omega)
      have hjlt : j < Qs.length := by omega
      set Q := Qs[j] with hQdef
      have htake : Qs.take (j + 1) = Qs.take j ++ [Q] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjlt]; rfl
      have hnext : (f + fun e => ((Qs.take (j + 1)).map fun Q => Q.chi e).sum • t) =
          (f + fun e => ((Qs.take j).map fun Q => Q.chi e).sum • t) + fun e => Q.chi e • t := by
        funext e
        simp only [htake, List.map_append, List.sum_append, Pi.add_apply, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, add_smul]
        abel
      have hadj : (G.stepGraph I {t}).Adj ⟨_, hpart j⟩ ⟨_, hpart (j + 1)⟩ := by
        rw [stepGraph, SimpleGraph.fromRel_adj]
        refine ⟨?_, Or.inl ⟨Q, t, rfl, ht, hnext⟩⟩
        intro heq
        have hval := congr_arg Subtype.val heq
        simp only at hval
        rw [hnext] at hval
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ Q.ne_nil
        have := congr_fun hval d.1
        simp only [Pi.add_apply] at this
        have hy : Q.chi d.1 • t = 0 := add_left_cancel (this.symm.trans (add_zero _).symm)
        rw [Q.chi_of_mem hd] at hy
        cases hb : d.2 <;> simp [hb, dartSign, ht] at hy
      exact ⟨w.concat hadj, by simp [hw]⟩
  obtain ⟨w, hw⟩ := key Qs.length le_rfl
  have hfin : (⟨_, hpart Qs.length⟩ : {f : E → A // G.IsIFlow I f}) = ⟨_, hf'⟩ := by
    apply Subtype.ext; simp
  exact ⟨w.copy rfl hfin, by simp [hw]⟩

/-! ### The interface used by Section 3 -/

/-- (C1) **Decomposition of a `{-1,0,1}`-valued integer circulation** into pairwise edge-disjoint directed cycles,
each following the sign of `h`, at most one per edge where `h ≠ 0` (tex l.283, l.629). -/
theorem circ_decomp (h : E → ℤ) (hval : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) (hcirc : G.IsFlow h) :
    ∃ Qs : List G.DirCycle, Qs.Pairwise G.EdgeDisjoint ∧ (∀ Q ∈ Qs, ∀ e, Q.chi e ≠ 0 → Q.chi e = h e) ∧
      (∀ e, (Qs.map fun Q => Q.chi e).sum = h e) ∧ Qs.length ≤ (univ.filter fun e => h e ≠ 0).card := by
  obtain ⟨Qs, h1, h2, h3, h4⟩ := G.circ_decomp_darts h hval hcirc
  refine ⟨Qs, h1, fun Q hQ e he => ?_, h3, h4⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((Q.chi_ne_zero_iff e).1 he)
  rw [Q.chi_of_mem hd, h2 Q hQ d hd]

/-- (MS, walk form) If `f` and `f + h·t` are `I`-flows and `h` is a `{-1,0,1}`-valued integer circulation, they
are joined by at most `#{e | h e ≠ 0}` steps with the value `t`. -/
theorem walk_of_circ {A : Type} [AddCommGroup A] {I : Set A} (f f' : {f : E → A // G.IsIFlow I f})
    (h : E → ℤ) (hval : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) (hcirc : G.IsFlow h) (t : A) (ht0 : t ≠ 0)
    (hf : f'.1 = f.1 + fun e => h e • t) :
    ∃ w : (G.stepGraph I {t}).Walk f f', w.length ≤ (univ.filter fun e => h e ≠ 0).card := by
  obtain ⟨Qs, hdisj, _, hsum, hlen⟩ := circ_decomp h hval hcirc
  have hf'' : G.IsIFlow I (f.1 + fun e => (Qs.map fun Q => Q.chi e).sum • t) := by
    have : (f.1 + fun e => (Qs.map fun Q => Q.chi e).sum • t) = f'.1 := by
      rw [hf]; funext e; simp [hsum e]
    rw [this]; exact f'.2
  obtain ⟨_, w, hw⟩ := multistep_chain_I I t ht0 Qs hdisj f.1 f.2 hf''
  have hend : (⟨_, hf''⟩ : {f : E → A // G.IsIFlow I f}) = f' := by
    apply Subtype.ext; rw [hf]; funext e; simp [hsum e]
  exact ⟨w.copy rfl hend, by rw [SimpleGraph.Walk.length_copy, hw]; exact hlen⟩

/-- `stepGraph` is monotone in the step set. -/
lemma stepGraph_mono {A : Type} [AddCommGroup A] (I : Set A) {T T' : Set A} (hT : T ⊆ T') :
    G.stepGraph I T ≤ G.stepGraph I T' := by
  intro f f' hadj
  rw [stepGraph, SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨hadj.1, ?_⟩
  rcases hadj.2 with ⟨Q, t, ht, ht0, h⟩ | ⟨Q, t, ht, ht0, h⟩
  · exact Or.inl ⟨Q, t, hT ht, ht0, h⟩
  · exact Or.inr ⟨Q, t, hT ht, ht0, h⟩

/-- (MS, combined form) If `f` and `f + h·t` are `I`-flows, `h` a `{-1,0,1}`-valued integer flow and `t ∈ T`,
`t ≠ 0`, then they are joined by `T`-steps. -/
theorem reachable_of_circ {A : Type} [AddCommGroup A] {I T : Set A} (f f' : {f : E → A // G.IsIFlow I f})
    (h : E → ℤ) (hval : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) (hcirc : G.IsFlow h) (t : A) (ht : t ∈ T) (ht0 : t ≠ 0)
    (hf : f'.1 = f.1 + fun e => h e • t) : (G.stepGraph I T).Reachable f f' := by
  obtain ⟨w, _⟩ := walk_of_circ f f' h hval hcirc t ht0 hf
  exact ⟨w.mapLe (stepGraph_mono I (Set.singleton_subset_iff.2 ht))⟩

/-! ### The two Statements claims on multi-steps -/

end MGraph

end EulerFlow

-- ==== EulerFlow.Graph.Orient
/-
EulerFlow/Graph/Orient.lean — foundation: Eulerian orientations (Lemma 3.3, tex l.272-274).
* `isEulerOrient_iff`: `D` is Eulerian iff `σ_D` (`-1` on reversed edges, `1` on the others) is an integer flow;
* `exists_eulerOrient`: every even graph has an Eulerian orientation (repeatedly remove a cycle);
* `lem_3_3_exists_proved`: the Statements form.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace MGraph

open Finset

variable {V E : Type} {G : MGraph V E} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The degree in an edge set, as a sum over its edges (a loop counts twice). -/
lemma sdeg_eq_sum (S : Finset E) (v : V) :
    G.sdeg S v = ∑ e ∈ S, ((if G.src e = v then 1 else 0) + (if G.tgt e = v then 1 else 0)) := by
  unfold sdeg
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun e => e ∈ S)]
  have h1 : univ.filter (fun e => e ∈ S) = S := by ext; simp
  rw [h1]
  have h2 : ∑ e ∈ univ.filter (fun e => e ∉ S),
      ∑ b : Bool, (if (e, b).1 ∈ S ∧ G.endVertex (e, b) = v then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    simp [he]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fintype.sum_bool]
  simp only [he, true_and, endVertex, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The degree of the edge set of a directed cycle is even at every vertex. -/
lemma even_sdeg_cycle (Q : G.DirCycle) (v : V) : Even (G.sdeg (Q.darts.map Prod.fst).toFinset v) := by
  rw [sdeg_eq_sum, List.sum_toFinset _ Q.edges_nodup, List.map_map]
  have hdart : ∀ d : E × Bool,
      ((fun e => (if G.src e = v then 1 else 0) + (if G.tgt e = v then 1 else 0)) ∘ Prod.fst) d =
        (if G.dartTail d = v then 1 else 0) + (if G.dartHead d = v then 1 else 0) := by
    rintro ⟨e, _ | _⟩ <;> simp [add_comm]
  rw [List.map_congr_left (fun d _ => hdart d)]
  have hperm : (Q.darts.map (fun d => (if G.dartHead d = v then 1 else 0 : ℕ))).sum =
      (Q.darts.map (fun d => (if G.dartTail d = v then 1 else 0 : ℕ))).sum := by
    have := (Q.heads_perm_tails.map (fun x => (if x = v then (1 : ℕ) else 0))).sum_eq
    simpa [List.map_map, Function.comp_def] using this
  have hsplit : ∀ l : List (E × Bool), (l.map (fun d => (if G.dartTail d = v then 1 else 0) +
      (if G.dartHead d = v then 1 else 0))).sum = (l.map (fun d => (if G.dartTail d = v then 1 else 0 : ℕ))).sum +
      (l.map (fun d => (if G.dartHead d = v then 1 else 0 : ℕ))).sum := by
    intro l; induction l with
    | nil => simp
    | cons d l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit, hperm]
  exact ⟨_, rfl⟩

/-- **Every edge set with even degrees carries a `±1`-valued integer circulation** (an Eulerian orientation of
the edges of `S`): remove a cycle and repeat (tex l.272: 'it exists because G is even'). -/
theorem exists_sign_circ (S : Finset E) (hS : ∀ v, Even (G.sdeg S v)) :
    ∃ σ : E → ℤ, (∀ e ∈ S, σ e = 1 ∨ σ e = -1) ∧ (∀ e ∉ S, σ e = 0) ∧ G.IsFlow σ := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · have hdeg : ∀ v, G.sdeg S v ≠ 1 := by
        intro v h1
        have := hS v
        rw [h1] at this
        exact absurd this (by decide)
      obtain ⟨Q, hQ⟩ := G.exists_dirCycle_of_sdeg_ne_one S hne hdeg
      set EQ := (Q.darts.map Prod.fst).toFinset with hEQ
      have hEQS : EQ ⊆ S := by
        intro e he
        rw [hEQ, List.mem_toFinset] at he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
        exact hQ d hd
      have hEQne : EQ.Nonempty := by
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ Q.ne_nil
        exact ⟨d.1, by rw [hEQ, List.mem_toFinset]; exact List.mem_map_of_mem hd⟩
      have hlt : S \ EQ ⊂ S := Finset.sdiff_ssubset hEQS hEQne
      have heven' : ∀ v, Even (G.sdeg (S \ EQ) v) := by
        intro v
        have hsum : G.sdeg (S \ EQ) v + G.sdeg EQ v = G.sdeg S v := by
          rw [sdeg_eq_sum, sdeg_eq_sum, sdeg_eq_sum, Finset.sum_sdiff hEQS]
        have h1 := hS v
        have h2 := even_sdeg_cycle Q v
        rw [← hsum] at h1
        exact (Nat.even_add.1 h1).2 h2
      obtain ⟨σ', h1, h2, h3⟩ := ih (S \ EQ) hlt heven'
      refine ⟨fun e => σ' e + Q.chi e, ?_, ?_, ?_⟩
      · intro e he
        dsimp only
        by_cases heq : e ∈ EQ
        · have : σ' e = 0 := h2 e (by simp [heq])
          rw [hEQ, List.mem_toFinset] at heq
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 heq
          rw [this, zero_add, Q.chi_of_mem hd]
          cases d.2 <;> simp [dartSign]
        · have hnot : e ∉ Q.darts.map Prod.fst := by rw [hEQ, List.mem_toFinset] at heq; exact heq
          rw [Q.chi_of_not_mem hnot, add_zero]
          exact h1 e (by simp [he, heq])
      · intro e he
        dsimp only
        have heq : e ∉ Q.darts.map Prod.fst := fun h => he (hEQS (by rw [hEQ, List.mem_toFinset]; exact h))
        rw [h2 e (by simp [he]), Q.chi_of_not_mem heq, add_zero]
      · exact IsFlow.add h3 Q.isFlow_chi
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => 0, by simp, fun _ _ => rfl, fun v => by simp⟩

omit [DecidableEq E] in
/-- (EO-bridge) `D` is Eulerian iff `σ_D` (`-1` on the reversed edges, `1` on the others) is an integer flow. -/
theorem isEulerOrient_iff (D : E → Bool) :
    G.IsEulerOrient D ↔ G.IsFlow (fun e => if D e then (-1 : ℤ) else 1) := by
  have key : ∀ v, ((univ.filter fun e => G.dartTail (e, D e) = v).card : ℤ) -
      (univ.filter fun e => G.dartHead (e, D e) = v).card =
      ∑ e ∈ univ.filter (fun e => G.src e = v), (if D e then (-1 : ℤ) else 1) -
      ∑ e ∈ univ.filter (fun e => G.tgt e = v), (if D e then (-1 : ℤ) else 1) := by
    intro v
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases D e
    · simp
    · simp only [dartTail_mk_true, dartHead_mk_true, ↓reduceIte]
      split_ifs <;> norm_num
  constructor
  · intro hD v
    have := key v
    rw [hD v, sub_self] at this
    linarith
  · intro hF v
    have := key v
    rw [hF v, sub_self] at this
    exact_mod_cast sub_eq_zero.1 this

/-- (EO) **Every even graph has an Eulerian orientation** (Lemma 3.3, tex l.272-273). -/
theorem exists_eulerOrient (heven : G.IsEven) : ∃ D : E → Bool, G.IsEulerOrient D := by
  obtain ⟨σ, h1, _, h3⟩ := exists_sign_circ (G := G) univ (fun v => by
    rw [← degree_eq_sdeg_univ]; exact heven v)
  refine ⟨fun e => decide (σ e = -1), (isEulerOrient_iff _).2 ?_⟩
  have : (fun e => if decide (σ e = -1) then (-1 : ℤ) else 1) = σ := by
    funext e
    rcases h1 e (mem_univ e) with h | h <;> simp [h]
  rw [this]; exact h3

end MGraph

end EulerFlow

-- ==== EulerFlow.IntFlow.Rounding
/-
EulerFlow/IntFlow/Rounding.lean — Lemma 8.2 (rounding, tex l.593-606): a map `x : E → [0,1]` with
integer boundary has a `{0,1}`-valued rounding `z` with the same boundary that keeps the values `0` and `1`.
Route = the paper's: while some edge is fractional, the fractional edges contain a cycle (no vertex meets exactly
one fractional end, because the boundary is an integer); push `x` along it by the least `δ` that makes an edge `0`
or `1`; the number of fractional edges drops.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace MGraph

open Finset

variable {V E : Type} {G : MGraph V E} [Fintype E] [DecidableEq E] [DecidableEq V]

omit [DecidableEq E] in
/-- The boundary as one sum over all edges. -/
lemma boundary_eq_sum {M : Type} [AddCommGroup M] (x : E → M) (v : V) :
    G.boundary x v = ∑ e, ((if G.tgt e = v then x e else 0) - (if G.src e = v then x e else 0)) := by
  unfold boundary
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]

/-- Pushing a real map along a directed cycle keeps its boundary. -/
lemma boundary_add_smul_chi (x : E → ℝ) (δ : ℝ) (Q : G.DirCycle) (v : V) :
    G.boundary (fun e => x e + δ * (Q.chi e : ℝ)) v = G.boundary x v := by
  have hQ := Q.isFlow_chi v
  have hQr : (∑ e ∈ univ.filter (fun e => G.src e = v), (Q.chi e : ℝ)) =
      ∑ e ∈ univ.filter (fun e => G.tgt e = v), (Q.chi e : ℝ) := by exact_mod_cast hQ
  unfold boundary
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hQr]
  ring

/-- The fractional edges of `x`. -/
noncomputable def fracEdges (x : E → ℝ) : Finset E := univ.filter fun e => 0 < x e ∧ x e < 1

omit [DecidableEq E] in
lemma mem_fracEdges {x : E → ℝ} {e : E} : e ∈ fracEdges x ↔ 0 < x e ∧ x e < 1 := by simp [fracEdges]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- A value in `[0,1]` that is not fractional is `0` or `1`. -/
lemma eq_zero_or_one_of_not_frac {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hf : ¬ (0 < r ∧ r < 1)) : r = 0 ∨ r = 1 := by
  by_contra h
  push Not at h
  exact hf ⟨lt_of_le_of_ne h0 (Ne.symm h.1), lt_of_le_of_ne h1 h.2⟩

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- No integer lies strictly between `0` and `1`. -/
lemma not_int_of_frac {r : ℝ} (h : 0 < r ∧ r < 1) (n : ℤ) : r ≠ n := by
  rintro rfl
  have h0 : (0 : ℤ) < n := by exact_mod_cast h.1
  have h1 : n < 1 := by exact_mod_cast h.2
  omega

/-- **No vertex meets exactly one fractional end** when the boundary is an integer (tex l.600-602). -/
lemma sdeg_frac_ne_one (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hint : ∀ v, ∃ n : ℤ, G.boundary x v = n)
    (v : V) : G.sdeg (fracEdges x) v ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have huniq : ∀ i : E × Bool, i.1 ∈ fracEdges x → G.endVertex i = v → i = a := by
    intro i hi hv
    have : i ∈ univ.filter (fun i : E × Bool => i.1 ∈ fracEdges x ∧ G.endVertex i = v) := by simp [hi, hv]
    rw [ha] at this
    exact mem_singleton.1 this
  have haF : a.1 ∈ fracEdges x ∧ G.endVertex a = v := by
    have : a ∈ univ.filter (fun i : E × Bool => i.1 ∈ fracEdges x ∧ G.endVertex i = v) := by
      rw [ha]; exact mem_singleton_self a
    simpa using this
  -- the integer value of a non-fractional edge
  set c : E → ℤ := fun e => (if G.tgt e = v then ⌊x e⌋ else 0) - (if G.src e = v then ⌊x e⌋ else 0) with hc
  have hterm : ∀ e ∈ univ.erase a.1,
      ((if G.tgt e = v then x e else 0) - (if G.src e = v then x e else 0)) = (c e : ℝ) := by
    intro e he
    have hne : e ≠ a.1 := (mem_erase.1 he).1
    have hfl : (G.tgt e = v ∨ G.src e = v) → x e = ⌊x e⌋ := by
      intro hv
      have hnf : e ∉ fracEdges x := by
        intro hf
        rcases hv with hv | hv
        · exact hne (congr_arg Prod.fst (huniq (e, true) hf (by simp [endVertex, hv])))
        · exact hne (congr_arg Prod.fst (huniq (e, false) hf (by simp [endVertex, hv])))
      rcases eq_zero_or_one_of_not_frac (hx e).1 (hx e).2 (fun h => hnf (mem_fracEdges.2 h)) with h | h <;>
        simp [h]
    simp only [hc, Int.cast_sub]
    by_cases ht : G.tgt e = v
    · have h := hfl (Or.inl ht)
      by_cases hs : G.src e = v
      · simp [ht, hs]
      · simp [ht, hs, ← h]
    · by_cases hs : G.src e = v
      · have h := hfl (Or.inr hs)
        simp [ht, hs, ← h]
      · simp [ht, hs]
  obtain ⟨n, hn⟩ := hint v
  rw [boundary_eq_sum, ← Finset.add_sum_erase _ _ (mem_univ a.1), Finset.sum_congr rfl hterm,
    ← Int.cast_sum] at hn
  -- exactly one end of `a.1` is at `v`
  have hrev : G.endVertex (dartRev a) ≠ v := by
    intro h
    have := huniq (dartRev a) haF.1 h
    rcases a with ⟨e, b⟩
    cases b <;> simp [dartRev] at this
  have hfrac := mem_fracEdges.1 haF.1
  rcases a with ⟨e, b⟩
  cases b
  · -- the end `(e, false)` is at `src e = v`, and `tgt e ≠ v`
    have hs : G.src e = v := by simpa [endVertex] using haF.2
    have ht : G.tgt e ≠ v := by simpa [dartRev, endVertex] using hrev
    dsimp only at hn
    simp only [hs, ht, ↓reduceIte, zero_sub] at hn
    have : x e = ((∑ e' ∈ univ.erase e, c e') - n : ℤ) := by push_cast at hn ⊢; linarith
    exact not_int_of_frac hfrac _ this
  · -- the end `(e, true)` is at `tgt e = v`, and `src e ≠ v`
    have ht : G.tgt e = v := by simpa [endVertex] using haF.2
    have hs : G.src e ≠ v := by simpa [dartRev, endVertex] using hrev
    dsimp only at hn
    simp only [hs, ht, ↓reduceIte, sub_zero] at hn
    have : x e = (n - ∑ e' ∈ univ.erase e, c e' : ℤ) := by push_cast at hn ⊢; linarith
    exact not_int_of_frac hfrac _ this

/-- **Rounding** (Lemma 8.2, tex l.593-606), by induction on the number of fractional edges. -/
theorem rounding (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hint : ∀ v, ∃ n : ℤ, G.boundary x v = n) :
    ∃ z : E → ℤ, (∀ e, z e = 0 ∨ z e = 1) ∧ G.boundary (fun e => (z e : ℝ)) = G.boundary x ∧
      ∀ e, (x e = 0 → z e = 0) ∧ (x e = 1 → z e = 1) := by
  suffices key : ∀ n : ℕ, ∀ x : E → ℝ, (fracEdges x).card ≤ n → (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ v, ∃ n : ℤ, G.boundary x v = n) →
      ∃ z : E → ℤ, (∀ e, z e = 0 ∨ z e = 1) ∧ G.boundary (fun e => (z e : ℝ)) = G.boundary x ∧
        ∀ e, (x e = 0 → z e = 0) ∧ (x e = 1 → z e = 1) from key _ x le_rfl hx hint
  intro n
  induction n with
  | zero =>
    intro x hcard hx _
    have h01 : ∀ e, x e = 0 ∨ x e = 1 := by
      intro e
      refine eq_zero_or_one_of_not_frac (hx e).1 (hx e).2 (fun hf => ?_)
      have : e ∈ fracEdges x := mem_fracEdges.2 hf
      have := Finset.card_pos.2 ⟨e, this⟩
      omega
    refine ⟨fun e => if x e = 1 then 1 else 0, fun e => by by_cases h : x e = 1 <;> simp [h], ?_, ?_⟩
    · congr 1
      funext e
      rcases h01 e with h | h <;> simp [h]
    · intro e
      rcases h01 e with h | h <;> simp [h]
  | succ n ih =>
    intro x hcard hx hint
    rcases (fracEdges x).eq_empty_or_nonempty with hemp | hne
    · exact ih x (by rw [hemp]; simp) hx hint
    obtain ⟨Q, hQ⟩ := G.exists_dirCycle_of_sdeg_ne_one (fracEdges x) hne (sdeg_frac_ne_one x hx hint)
    -- the distance to `0` or `1` in the direction of a dart
    set g : E × Bool → ℝ := fun d => if d.2 then x d.1 else 1 - x d.1 with hg
    have hdne : Q.darts.toFinset.Nonempty := by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ Q.ne_nil
      exact ⟨d, List.mem_toFinset.2 hd⟩
    obtain ⟨dm, hdm, hmin⟩ := Finset.exists_min_image Q.darts.toFinset g hdne
    rw [List.mem_toFinset] at hdm
    set δ := g dm with hδ
    have hgpos : ∀ d ∈ Q.darts, 0 < g d := by
      intro d hd
      have := mem_fracEdges.1 (hQ d hd)
      simp only [hg]
      split_ifs <;> linarith
    have hδpos : 0 < δ := hgpos dm hdm
    set x' : E → ℝ := fun e => x e + δ * (Q.chi e : ℝ) with hx'
    -- on the edges of `Q`, `x'` moves by `±δ`; elsewhere it is `x`
    have hon : ∀ d ∈ Q.darts, x' d.1 = if d.2 then x d.1 - δ else x d.1 + δ := by
      intro d hd
      simp only [hx', Q.chi_of_mem hd, dartSign]
      split_ifs <;> push_cast <;> ring
    have hoff : ∀ e, e ∉ Q.darts.map Prod.fst → x' e = x e := by
      intro e he
      simp [hx', Q.chi_of_not_mem he]
    have hx'01 : ∀ e, 0 ≤ x' e ∧ x' e ≤ 1 := by
      intro e
      by_cases he : e ∈ Q.darts.map Prod.fst
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
        have hle : δ ≤ g d := hmin d (List.mem_toFinset.2 hd)
        have hfr := mem_fracEdges.1 (hQ d hd)
        rw [hon d hd]
        simp only [hg] at hle
        split_ifs at hle ⊢ <;> constructor <;> linarith
      · rw [hoff e he]; exact hx e
    have hint' : ∀ v, ∃ n : ℤ, G.boundary x' v = n := by
      intro v; rw [hx', boundary_add_smul_chi]; exact hint v
    have hsub : fracEdges x' ⊂ fracEdges x := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨dm.1, hQ dm hdm, fun hf => ?_⟩
        have hf' := mem_fracEdges.1 hf
        rw [hon dm hdm] at hf'
        simp only [hδ, hg] at hf'
        split_ifs at hf' <;> linarith [hf'.1, hf'.2]
      · intro e he
        by_cases hq : e ∈ Q.darts.map Prod.fst
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
          exact hQ d hd
        · rw [mem_fracEdges, ← hoff e hq]; exact mem_fracEdges.1 he
    have hlt := Finset.card_lt_card hsub
    obtain ⟨z, hz01, hzb, hzx⟩ := ih x' (by omega) hx'01 hint'
    refine ⟨z, hz01, ?_, fun e => ?_⟩
    · rw [hzb]; funext v; rw [hx', boundary_add_smul_chi]
    · -- an edge with value `0` or `1` is not fractional, so it is not on `Q`
      have hkeep : (x e = 0 ∨ x e = 1) → x' e = x e := by
        intro h01
        apply hoff
        intro hq
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
        have := mem_fracEdges.1 (hQ d hd)
        rcases h01 with h | h <;> linarith [this.1, this.2]
      constructor
      · intro h0; exact (hzx e).1 (by rw [hkeep (Or.inl h0)]; exact h0)
      · intro h1; exact (hzx e).2 (by rw [hkeep (Or.inr h1)]; exact h1)

end MGraph

end EulerFlow

-- ==== EulerFlow.IntFlow.Lift
/-
EulerFlow/IntFlow/Lift.lean — Section 8 (tex l.566-633): flows and boundaries, residues of `k`-flows,
the representatives `r_f`, integer lifts (Lemma 8.3, by rounding `r_f / k`), connected fibres (Lemma 8.4, a
`{-1,0,1}` circulation times `k`), and the `ℤ₂` facts of Remark 8.8.
Helpers live in namespace `EulerFlow.Sec8` (no clash with Section 3 names).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace Sec8

open Finset MGraph

variable {V E : Type} {G : MGraph V E} [Fintype E] [DecidableEq E] [DecidableEq V]

omit [DecidableEq E] in
/-- The flow condition is 'boundary zero' (tex l.571-572). -/
theorem isFlow_iff_boundary_zero {M : Type} [AddCommGroup M] (x : E → M) :
    G.IsFlow x ↔ G.boundary x = 0 := by
  constructor
  · intro h; funext v; simp [boundary, h v]
  · intro h v; have := congr_fun h v; simp only [boundary, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm

omit [DecidableEq E] in
/-- The boundary of the real cast of an integer map. -/
lemma boundary_intCast (y : E → ℤ) (v : V) :
    G.boundary (fun e => (y e : ℝ)) v = ((G.boundary y v : ℤ) : ℝ) := by
  simp [boundary]

omit [DecidableEq E] in
/-- The boundary is linear: `∂(a - k b) = ∂a - k ∂b`. -/
lemma boundary_sub_mul (a b : E → ℤ) (k : ℤ) (v : V) :
    G.boundary (fun e => a e - k * b e) v = G.boundary a v - k * G.boundary b v := by
  simp only [boundary, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

omit [DecidableEq E] in
/-- A circulation multiplied by a nonzero integer: if `k h` is a flow, so is `h`. -/
lemma isFlow_of_mul (h : E → ℤ) (k : ℤ) (hk : k ≠ 0) (hf : G.IsFlow (fun e => k * h e)) : G.IsFlow h := by
  intro v
  have := hf v
  simp only [← Finset.mul_sum] at this
  exact mul_left_cancel₀ hk this

/-! ### Residues and representatives -/

omit [DecidableEq E] in
/-- `sec8_residues` (tex l.579-580): the residues of a `k`-flow are a nowhere-zero `ℤ_k`-flow. -/
theorem sec8_residues_proved [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : MGraph V E) (F : E → ℤ)
    (hF : G.IsIFlow (Ik k) F) : G.IsNZFlow (fun e => ((F e : ℤ) : ZMod k)) := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun v => ?_, fun e => ?_⟩
  · have := hF.1 v
    simp only [← Int.cast_sum, this]
  · intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨c, hc⟩ := h0
    have hv := (hF.2 e)
    simp only [Ik, Set.mem_ofPred_eq] at hv
    rw [hc] at hv
    have hc0 : c ≠ 0 := by rintro rfl; simp at hv
    have : (k : ℤ) ≤ |(k : ℤ) * c| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ k)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hc0)
    omega

/-- The representative `r_f(e) ∈ {1, …, k-1}` of a nonzero residue. -/
lemma val_bounds {k : ℕ} (hk : 2 ≤ k) {a : ZMod k} (ha : a ≠ 0) : 1 ≤ a.val ∧ a.val ≤ k - 1 := by
  have : NeZero k := ⟨by omega⟩
  have h1 : a.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have h2 := ZMod.val_lt a
  omega

/-- `((a.val : ℤ) : ZMod k) = a`. -/
lemma intCast_val {k : ℕ} (hk : 2 ≤ k) (a : ZMod k) : (((a.val : ℕ) : ℤ) : ZMod k) = a := by
  have : NeZero k := ⟨by omega⟩
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- An integer in `Ik k` with residue `a` is `r` or `r - k`. -/
lemma eq_val_or_val_sub {k : ℕ} (hk : 2 ≤ k) {a : ZMod k} (ha : a ≠ 0) {y : ℤ} (hy : y ∈ Ik k)
    (hres : ((y : ℤ) : ZMod k) = a) : y = a.val ∨ y = (a.val : ℤ) - k := by
  have : NeZero k := ⟨by omega⟩
  have hb := val_bounds hk ha
  rw [← intCast_val hk a, ZMod.intCast_eq_intCast_iff_dvd_sub] at hres
  obtain ⟨c, hc⟩ := hres
  simp only [Ik, Set.mem_ofPred_eq] at hy
  have h1 : (1 : ℤ) ≤ (a.val : ℤ) := by exact_mod_cast hb.1
  have h2 : (a.val : ℤ) ≤ (k : ℤ) - 1 := by have := hb.2; omega
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hyb : -((k : ℤ) - 1) ≤ y ∧ y ≤ (k : ℤ) - 1 := abs_le.1 hy.2
  have hc1 : c < 2 := by
    by_contra h; push Not at h; nlinarith
  have hc2 : -1 < c := by
    by_contra h; push Not at h; nlinarith
  have : c = 0 ∨ c = 1 := by omega
  rcases this with rfl | rfl
  · left; linarith
  · right; linarith

omit [DecidableEq E] in
/-- `sec8_rf` (tex l.608-610): `∂ r_f ≡ 0 (mod k)`, and a lift takes the value `r_f(e)` or `r_f(e) - k`. -/
theorem sec8_rf_proved [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : MGraph V E) (f : E → ZMod k) (hf : G.IsNZFlow f) :
    (∀ v, (k : ℤ) ∣ G.boundary (fun e => ((f e).val : ℤ)) v) ∧
    ∀ F, G.IsIntLift k f F → ∀ e, F e = (f e).val ∨ F e = (f e).val - k := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun v => ?_, fun F hF e => eq_val_or_val_sub hk (hf.2 e) (hF.1.2 e) (hF.2 e)⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [boundary, Int.cast_sub, Int.cast_sum, intCast_val hk]
  rw [hf.1 v, sub_self]

/-! ### Lemma 8.3: integer lifts exist -/

omit [DecidableEq E] in
/-- The integer lift `r_f - k z` from a `{0,1}` map `z` with `k ∂z = ∂r_f` is an integer lift (tex l.616-618). -/
lemma isIntLift_of_round {k : ℕ} (hk : 2 ≤ k) (f : E → ZMod k) (hf : G.IsNZFlow f) (z : E → ℤ)
    (hz : ∀ e, z e = 0 ∨ z e = 1)
    (hb : ∀ v, (k : ℤ) * G.boundary z v = G.boundary (fun e => ((f e).val : ℤ)) v) :
    G.IsIntLift k f (fun e => ((f e).val : ℤ) - k * z e) := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨⟨?_, fun e => ?_⟩, fun e => ?_⟩
  · rw [isFlow_iff_boundary_zero]
    funext v
    rw [boundary_sub_mul, ← hb v, sub_self, Pi.zero_apply]
  · have hb := val_bounds hk (hf.2 e)
    simp only [Ik, Set.mem_ofPred_eq]
    rcases hz e with h | h <;> rw [h]
    · rw [mul_zero, sub_zero, abs_of_pos (by omega)]; omega
    · rw [mul_one, abs_of_neg (by omega)]; omega
  · simp

/-- `lem_8_3` (Lemma 8.3, tex l.612-619): every `ℤ_k`-flow has an integer lift (`k ≥ 2`). -/
theorem lem_8_3_proved [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : MGraph V E) (f : E → ZMod k) (hf : G.IsNZFlow f) :
    ∃ F : E → ℤ, G.IsIntLift k f F := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set r : E → ℤ := fun e => ((f e).val : ℤ) with hr
  set x : E → ℝ := fun e => (r e : ℝ) / k with hx
  have hx01 : ∀ e, 0 ≤ x e ∧ x e ≤ 1 := by
    intro e
    have hb := val_bounds hk (hf.2 e)
    have h1 : (0 : ℝ) ≤ r e := by simp [hr]
    have h2 : (r e : ℝ) ≤ k := by simp only [hr]; exact_mod_cast (by omega : (f e).val ≤ k)
    exact ⟨div_nonneg h1 hkpos.le, (div_le_one hkpos).2 h2⟩
  have hbx : ∀ v, G.boundary x v = ((G.boundary r v : ℤ) : ℝ) / k := by
    intro v
    rw [← boundary_intCast]
    simp only [hx, boundary, ← Finset.sum_div, sub_div]
  have hint : ∀ v, ∃ n : ℤ, G.boundary x v = n := by
    intro v
    obtain ⟨c, hc⟩ := (sec8_rf_proved (V := V) k hk G f hf).1 v
    refine ⟨c, ?_⟩
    rw [hbx, show G.boundary r v = G.boundary (fun e => ((f e).val : ℤ)) v from rfl, hc]
    push_cast
    field_simp
  obtain ⟨z, hz01, hzb, _⟩ := rounding x hx01 hint
  refine ⟨_, isIntLift_of_round hk f hf z hz01 (fun v => ?_)⟩
  have := congr_fun hzb v
  rw [boundary_intCast, hbx] at this
  have h' : (((k : ℤ) * G.boundary z v : ℤ) : ℝ) = ((G.boundary r v : ℤ) : ℝ) := by
    push_cast; rw [this]; field_simp
  exact_mod_cast h'

/-! ### Lemma 8.4: the fibres are connected -/

omit [DecidableEq E] in
/-- A lift determines its residues: `f` is the residue map of `F`, hence a nowhere-zero `ℤ_k`-flow. -/
lemma isNZFlow_of_lift [Fintype V] {k : ℕ} (hk : 2 ≤ k) {f : E → ZMod k} {F : E → ℤ} (hF : G.IsIntLift k f F) :
    G.IsNZFlow f := by
  have : f = fun e => ((F e : ℤ) : ZMod k) := by funext e; exact (hF.2 e).symm
  rw [this]
  exact sec8_residues_proved k hk G F hF.1

/-- `lem_8_4` (Lemma 8.4, tex l.621-633): any two integer lifts of `f` are joined in `𝓕(G, k)`; the difference
`(F' - F)/k` is a `{-1,0,1}`-valued integer flow, and its cycle decomposition gives steps with the value `k`. -/
theorem lem_8_4_proved [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : MGraph V E) (f : E → ZMod k) (F F' : E → ℤ)
    (hF : G.IsIntLift k f F) (hF' : G.IsIntLift k f F') :
    (G.kFlowGraph k).Reachable ⟨F, hF.1⟩ ⟨F', hF'.1⟩ := by
  have hf := isNZFlow_of_lift hk hF
  have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  set h : E → ℤ := fun e => if F' e = F e then 0 else if F' e = F e + k then 1 else -1 with hh
  have hFF : ∀ e, F' e = F e + h e * k := by
    intro e
    have h1 := (sec8_rf_proved k hk G f hf).2 F hF e
    have h2 := (sec8_rf_proved k hk G f hf).2 F' hF' e
    simp only [hh]
    split_ifs with ha hb <;> omega
  have hval : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1 := by
    intro e; simp only [hh]; split_ifs <;> simp
  have hcirc : G.IsFlow h := by
    apply isFlow_of_mul h k hkz
    have : (fun e => (k : ℤ) * h e) = fun e => F' e - F e := by
      funext e; rw [hFF e]; ring
    rw [this]
    exact IsFlow.sub hF'.1.1 hF.1.1
  obtain ⟨w, _⟩ := walk_of_circ (I := Ik k) ⟨F, hF.1⟩ ⟨F', hF'.1⟩ h hval hcirc (k : ℤ) hkz
    (by funext e; simp [hFF e])
  exact ⟨w.mapLe (stepGraph_mono (Ik k) (Set.singleton_subset_iff.2 hkz))⟩

/-! ### Small claims -/

end Sec8

end EulerFlow

-- ==== EulerFlow.IntFlow.Steps
/-
EulerFlow/IntFlow/Steps.lean — Lemmas 8.5 and 8.6 (tex l.635-669): lifting a step with the value `1`
or `2`, and the remark after Lemma 8.6 (tex l.652).
The paper chooses reference directions along `Q`; here every edge keeps its own reference direction and `Q`
passes it with the sign `χ_Q(e) = ±1`. For Lemma 8.6 the rounded map is `x = (r_f + χ_Q)/k` (the paper's
`(r + χ_Q)/k`, now valid in any reference directions): it is `1` exactly on the forward edges with `r = k-1` and
`0` exactly on the backward edges with `r = 1`, which forces the lift there.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace Sec8

open Finset MGraph

variable {V E : Type} {G : MGraph V E} [Fintype E] [DecidableEq E] [DecidableEq V]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- Membership in `Ik k` without absolute values. -/
lemma mem_Ik_iff (k y : ℤ) : y ∈ Ik k ↔ (1 ≤ y ∧ y ≤ k - 1) ∨ (1 - k ≤ y ∧ y ≤ -1) := by
  simp only [Ik, Set.mem_ofPred_eq]
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- If `a + j ≠ 0` in `ℤ_k`, then the representative of `a` is not `k - j`. -/
lemma val_ne_of_add_ne_zero {k : ℕ} {a : ZMod k} {j : ℕ} (hj : j ≤ k) (h : a + (j : ZMod k) ≠ 0)
    [NeZero k] : a.val ≠ k - j := by
  intro hv
  apply h
  rw [← ZMod.natCast_zmod_val a, hv, ← Nat.cast_add, Nat.sub_add_cancel hj, ZMod.natCast_self]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- If `a - j ≠ 0` in `ℤ_k`, then the representative of `a` is not `j`. -/
lemma val_ne_of_sub_ne_zero {k : ℕ} {a : ZMod k} {j : ℕ} (h : a - (j : ZMod k) ≠ 0) [NeZero k] :
    a.val ≠ j := by
  intro hv
  apply h
  rw [← ZMod.natCast_zmod_val a, hv, sub_self]

omit [Fintype E] [DecidableEq V] in
/-- On an edge of `Q`, `χ_Q` is `1` or `-1`, by the direction of the dart. -/
lemma chi_on_cycle (Q : G.DirCycle) {e : E} (he : e ∈ Q.darts.map Prod.fst) : Q.chi e = 1 ∨ Q.chi e = -1 := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  rw [Q.chi_of_mem hd]
  cases d.2 <;> simp [dartSign]

/-- The lifted step map `F + j χ_Q` is an integer flow with the residues of `f + j χ_Q`. -/
lemma step_flow_res {k : ℕ} (Q : G.DirCycle) (f : E → ZMod k) (F : E → ℤ) (hF : G.IsIntLift k f F) (j : ℤ) :
    G.IsFlow (F + fun e => Q.chi e • j) ∧
      ∀ e, (((F + fun e => Q.chi e • j) e : ℤ) : ZMod k) = (f + fun e => Q.chi e • (j : ZMod k)) e := by
  refine ⟨IsFlow.add hF.1.1 (IsFlow.zsmul_const Q.isFlow_chi j), fun e => ?_⟩
  simp [hF.2 e]

/-- `lem_8_5` (Lemma 8.5, a step with the value `1`, tex l.635-646): for every integer lift `F` of `f`, the map
`F + χ_Q` is an integer lift of `f + χ_Q`. -/
theorem lem_8_5_proved [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : MGraph V E) (Q : G.DirCycle) (f : E → ZMod k)
    (hf : G.IsNZFlow f) (hf1 : G.IsNZFlow (f + fun e => Q.chi e • (1 : ZMod k))) (F : E → ℤ)
    (hF : G.IsIntLift k f F) :
    G.IsIntLift k (f + fun e => Q.chi e • (1 : ZMod k)) (F + fun e => Q.chi e • (1 : ℤ)) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hfl, hres⟩ := step_flow_res Q f F hF 1
  refine ⟨⟨hfl, fun e => ?_⟩, fun e => by simp [hF.2 e]⟩
  have hb := val_bounds hk (hf.2 e)
  have hFe := eq_val_or_val_sub hk (hf.2 e) (hF.1.2 e) (hF.2 e)
  have hne := hf1.2 e
  simp only [Pi.add_apply, smul_eq_mul, mul_one] at hne ⊢
  by_cases he : e ∈ Q.darts.map Prod.fst
  · rcases chi_on_cycle Q he with hc | hc <;> rw [hc] at hne ⊢
    · -- forward: `r ≠ k - 1`
      have hr : (f e).val ≠ k - 1 := val_ne_of_add_ne_zero (j := 1) (by omega) (by simpa using hne)
      rw [mem_Ik_iff]; omega
    · -- backward: `r ≠ 1`
      have hr : (f e).val ≠ 1 := val_ne_of_sub_ne_zero (j := 1) (by simpa [sub_eq_add_neg] using hne)
      rw [mem_Ik_iff]; omega
  · rw [Q.chi_of_not_mem he, add_zero]; exact hF.1.2 e

/-- `lem_8_6` (Lemma 8.6, a step with the value `2`, tex l.648-669): some integer lift `F` of `f` has
`F + 2χ_Q` an integer lift of `f + 2χ_Q`. Route: round `(r_f + χ_Q)/k` (Lemma 8.2) and take `F = r_f - k z`. -/
theorem lem_8_6_proved [Fintype V] (k : ℕ) (hk : 3 ≤ k) (G : MGraph V E) (Q : G.DirCycle) (f : E → ZMod k)
    (hf : G.IsNZFlow f) (hf2 : G.IsNZFlow (f + fun e => Q.chi e • (2 : ZMod k))) :
    ∃ F : E → ℤ, G.IsIntLift k f F ∧
      G.IsIntLift k (f + fun e => Q.chi e • (2 : ZMod k)) (F + fun e => Q.chi e • (2 : ℤ)) := by
  have hk2 : 2 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set r : E → ℤ := fun e => ((f e).val : ℤ) with hr
  set x : E → ℝ := fun e => ((r e + Q.chi e : ℤ) : ℝ) / k with hx
  -- the facts per edge: `r ∈ [1, k-1]`, and on `Q` the forbidden representatives
  have hrb : ∀ e, 1 ≤ r e ∧ r e ≤ (k : ℤ) - 1 := by
    intro e; have := val_bounds hk2 (hf.2 e); simp only [hr]; omega
  have hfwd : ∀ e, Q.chi e = 1 → r e ≠ (k : ℤ) - 2 := by
    intro e hc
    have hne := hf2.2 e
    simp only [Pi.add_apply, hc, one_smul] at hne
    have := val_ne_of_add_ne_zero (j := 2) (by omega) (by simpa using hne)
    simp only [hr]; omega
  have hbwd : ∀ e, Q.chi e = -1 → r e ≠ 2 := by
    intro e hc
    have hne := hf2.2 e
    simp only [Pi.add_apply, hc, neg_smul, one_smul] at hne
    have := val_ne_of_sub_ne_zero (j := 2) (by simpa [sub_eq_add_neg] using hne)
    simp only [hr]; omega
  have hchi : ∀ e, Q.chi e = -1 ∨ Q.chi e = 0 ∨ Q.chi e = 1 := Q.chi_mem
  have hx01 : ∀ e, 0 ≤ x e ∧ x e ≤ 1 := by
    intro e
    have h1 : (0 : ℤ) ≤ r e + Q.chi e := by have := hrb e; rcases hchi e with h | h | h <;> omega
    have h2 : r e + Q.chi e ≤ (k : ℤ) := by have := hrb e; rcases hchi e with h | h | h <;> omega
    refine ⟨div_nonneg (by exact_mod_cast h1) hkpos.le, (div_le_one hkpos).2 (by exact_mod_cast h2)⟩
  have hbx : ∀ v, G.boundary x v = ((G.boundary r v : ℤ) : ℝ) / k := by
    intro v
    have hQ := Q.isFlow_chi v
    have hQr : (∑ e ∈ univ.filter (fun e => G.src e = v), (Q.chi e : ℝ)) =
        ∑ e ∈ univ.filter (fun e => G.tgt e = v), (Q.chi e : ℝ) := by exact_mod_cast hQ
    simp only [hx, boundary, ← Finset.sum_div, Int.cast_add, Finset.sum_add_distrib, Int.cast_sub,
      Int.cast_sum, hQr]
    ring
  have hint : ∀ v, ∃ n : ℤ, G.boundary x v = n := by
    intro v
    obtain ⟨c, hc⟩ := (sec8_rf_proved k hk2 G f hf).1 v
    refine ⟨c, ?_⟩
    rw [hbx, show G.boundary r v = G.boundary (fun e => ((f e).val : ℤ)) v from rfl, hc]
    push_cast
    field_simp
  obtain ⟨z, hz01, hzb, hzx⟩ := MGraph.rounding x hx01 hint
  have hkb : ∀ v, (k : ℤ) * G.boundary z v = G.boundary (fun e => ((f e).val : ℤ)) v := by
    intro v
    have := congr_fun hzb v
    rw [boundary_intCast, hbx] at this
    have h' : (((k : ℤ) * G.boundary z v : ℤ) : ℝ) = ((G.boundary r v : ℤ) : ℝ) := by
      push_cast; rw [this]; field_simp
    exact_mod_cast h'
  have hlift := isIntLift_of_round hk2 f hf z hz01 hkb
  refine ⟨_, hlift, ?_⟩
  obtain ⟨hfl, hres⟩ := step_flow_res Q f _ hlift 2
  refine ⟨⟨hfl, fun e => ?_⟩, fun e => by simp⟩
  simp only [Pi.add_apply, smul_eq_mul]
  have hb := hrb e
  rw [mem_Ik_iff]
  -- the forced values of `z`
  have hx1 : r e + Q.chi e = k → z e = 1 := by
    intro h
    apply (hzx e).2
    simp only [hx, h, Int.cast_natCast]; field_simp
  have hx0 : r e + Q.chi e = 0 → z e = 0 := by
    intro h
    apply (hzx e).1
    simp only [hx, h]; simp
  rcases hchi e with hc | hc | hc
  · have h2 := hbwd e hc
    rw [hc]
    rcases hz01 e with hz | hz
    · simp only [hr] at hb h2 hx1 hx0 ⊢; rw [hz]; omega
    · have hr1 : r e ≠ 1 := fun h => by have := hx0 (by rw [h, hc]; norm_num); omega
      simp only [hr] at hb h2 hr1 ⊢; rw [hz]; omega
  · rw [hc]
    have := (mem_Ik_iff _ _).1 (hlift.1.2 e)
    simpa using this
  · have h2 := hfwd e hc
    rw [hc]
    rcases hz01 e with hz | hz
    · have hrk : r e ≠ (k : ℤ) - 1 := fun h => by have := hx1 (by rw [h, hc]; ring); omega
      simp only [hr] at hb h2 hrk ⊢; rw [hz]; omega
    · simp only [hr] at hb h2 ⊢; rw [hz]; omega

end Sec8

end EulerFlow

-- ==== EulerFlow.IntFlow.Transfer
/-
EulerFlow/IntFlow/Transfer.lean — Proposition 8.7 (the transfer, tex l.671-684), Theorem 8.1
(tex l.686-688), Remark 8.8 (tex l.690-697) and Theorem 1.1(b).
Route = the paper's: every step of a `{1,-1,2,-2}`-chain of `ℤ_k`-flows lifts to adjacent integer lifts
(Lemma 8.5 for the value 1, Lemma 8.6 for the value 2; for -1 and -2 the same lemmas from the other end), and the
lifts of one flow are joined (Lemma 8.4). Theorem 2.4 enters only as the hypothesis `h24`.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

namespace Sec8

open Finset MGraph

variable {V E : Type} {G : MGraph V E} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Two `k`-flows differing by `λ χ_Q`, `λ ≠ 0`, are equal or adjacent in `𝓕(G, k)`. -/
lemma reachable_of_step {k : ℕ} (Q : G.DirCycle) (F F' : {F : E → ℤ // G.IsIFlow (Ik k) F}) (l : ℤ)
    (hl : l ≠ 0) (h : F'.1 = F.1 + fun e => Q.chi e • l) : (G.kFlowGraph k).Reachable F F' := by
  by_cases heq : F = F'
  · rw [heq]
  · refine SimpleGraph.Adj.reachable ?_
    rw [kFlowGraph, stepGraph, SimpleGraph.fromRel_adj]
    exact ⟨heq, Or.inl ⟨Q, l, hl, hl, h⟩⟩

/-- One step `b = a + t χ_Q` with `t ∈ {1, 2}` between `ℤ_k`-flows lifts to two joined integer lifts. -/
lemma lift_step_pos [Fintype V] {k : ℕ} (hk : 3 ≤ k) (Q : G.DirCycle) (a b : E → ZMod k) (ha : G.IsNZFlow a)
    (hb : G.IsNZFlow b) (t : ℕ) (ht : t = 1 ∨ t = 2) (hab : b = a + fun e => Q.chi e • (t : ZMod k)) :
    ∃ Fa Fb : E → ℤ, ∃ (hFa : G.IsIntLift k a Fa) (hFb : G.IsIntLift k b Fb),
      (G.kFlowGraph k).Reachable ⟨Fa, hFa.1⟩ ⟨Fb, hFb.1⟩ := by
  rcases ht with rfl | rfl
  · obtain ⟨Fa, hFa⟩ := lem_8_3_proved k (by omega) G a ha
    have hb' : G.IsNZFlow (a + fun e => Q.chi e • (1 : ZMod k)) := by simpa [hab] using hb
    have hFb := lem_8_5_proved k (by omega) G Q a ha hb' Fa hFa
    have hFb' : G.IsIntLift k b (Fa + fun e => Q.chi e • (1 : ℤ)) := by simpa [hab] using hFb
    exact ⟨Fa, _, hFa, hFb', reachable_of_step Q ⟨Fa, hFa.1⟩ ⟨_, hFb'.1⟩ 1 one_ne_zero rfl⟩
  · have hb' : G.IsNZFlow (a + fun e => Q.chi e • (2 : ZMod k)) := by simpa [hab] using hb
    obtain ⟨Fa, hFa, hFb⟩ := lem_8_6_proved k hk G Q a ha hb'
    have hFb' : G.IsIntLift k b (Fa + fun e => Q.chi e • (2 : ℤ)) := by simpa [hab] using hFb
    exact ⟨Fa, _, hFa, hFb', reachable_of_step Q ⟨Fa, hFa.1⟩ ⟨_, hFb'.1⟩ 2 two_ne_zero rfl⟩

/-- One step `b = a + t χ_Q` with `t ∈ {1, -1, 2, -2}` lifts to two joined integer lifts. -/
lemma lift_step [Fintype V] {k : ℕ} (hk : 3 ≤ k) (Q : G.DirCycle) (a b : E → ZMod k) (ha : G.IsNZFlow a)
    (hb : G.IsNZFlow b) (t : ZMod k) (ht : t ∈ Tcyc k) (hab : b = a + fun e => Q.chi e • t) :
    ∃ Fa Fb : E → ℤ, ∃ (hFa : G.IsIntLift k a Fa) (hFb : G.IsIntLift k b Fb),
      (G.kFlowGraph k).Reachable ⟨Fa, hFa.1⟩ ⟨Fb, hFb.1⟩ := by
  simp only [Tcyc, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact lift_step_pos hk Q a b ha hb 1 (Or.inl rfl) (by simpa using hab)
  · -- `a = b + χ_Q`: the value-1 step from the other end
    obtain ⟨Fb, Fa, hFb, hFa, hr⟩ := lift_step_pos hk Q b a hb ha 1 (Or.inl rfl)
      (by rw [hab]; funext e; simp)
    exact ⟨Fa, Fb, hFa, hFb, hr.symm⟩
  · exact lift_step_pos hk Q a b ha hb 2 (Or.inr rfl) (by simpa using hab)
  · obtain ⟨Fb, Fa, hFb, hFa, hr⟩ := lift_step_pos hk Q b a hb ha 2 (Or.inr rfl)
      (by rw [hab]; funext e; simp)
    exact ⟨Fa, Fb, hFa, hFb, hr.symm⟩

/-- Along a `{1,-1,2,-2}`-chain from `a` to `b`, every integer lift of `a` is joined to every integer lift of
`b` (tex l.680-683). -/
lemma lifts_joined_of_walk [Fintype V] {k : ℕ} (hk : 3 ≤ k) {a b : {f : E → ZMod k // G.IsNZFlow f}}
    (w : (G.tStepGraph (Tcyc k)).Walk a b) :
    ∀ Fa Fb (hFa : G.IsIntLift k a.1 Fa) (hFb : G.IsIntLift k b.1 Fb),
      (G.kFlowGraph k).Reachable ⟨Fa, hFa.1⟩ ⟨Fb, hFb.1⟩ := by
  induction w with
  | nil =>
    intro Fa Fb hFa hFb
    exact lem_8_4_proved k (by omega) G _ Fa Fb hFa hFb
  | @cons a c b hadj w ih =>
    intro Fa Fb hFa hFb
    have hadj' : a ≠ c ∧ ((∃ Q : G.DirCycle, ∃ t ∈ Tcyc k, t ≠ 0 ∧ c.1 = a.1 + fun e => Q.chi e • t) ∨
        (∃ Q : G.DirCycle, ∃ t ∈ Tcyc k, t ≠ 0 ∧ a.1 = c.1 + fun e => Q.chi e • t)) := hadj
    obtain ⟨Ga, Gc, hGa, hGc, hr⟩ : ∃ Ga Gc : E → ℤ, ∃ (hGa : G.IsIntLift k a.1 Ga)
        (hGc : G.IsIntLift k c.1 Gc), (G.kFlowGraph k).Reachable ⟨Ga, hGa.1⟩ ⟨Gc, hGc.1⟩ := by
      rcases hadj'.2 with ⟨Q, t, ht, _, h⟩ | ⟨Q, t, ht, _, h⟩
      · exact lift_step hk Q a.1 c.1 a.2 c.2 t ht h
      · obtain ⟨Fc, Fa', hFc, hFa', hr⟩ := lift_step hk Q c.1 a.1 c.2 a.2 t ht h
        exact ⟨Fa', Fc, hFa', hFc, hr.symm⟩
    exact (lem_8_4_proved k (by omega) G _ Fa Ga hFa hGa).trans (hr.trans (ih Gc Fb hGc hFb))

omit [DecidableEq E] in
/-- A `k`-flow is an integer lift of its residues. -/
lemma isIntLift_residues {k : ℕ} (F : E → ℤ) (hF : G.IsIFlow (Ik k) F) :
    G.IsIntLift k (fun e => ((F e : ℤ) : ZMod k)) F := ⟨hF, fun _ => rfl⟩

/-- `prop_8_7` (Proposition 8.7, the transfer, tex l.671-684). -/
theorem prop_8_7_proved [Fintype V] (k : ℕ) (hk : 3 ≤ k) (G : MGraph V E)
    (h : (G.tStepGraph (Tcyc k)).Preconnected) : G.KFlowConnected k := by
  intro F F'
  have hf := sec8_residues_proved k (by omega) G F.1 F.2
  have hf' := sec8_residues_proved k (by omega) G F'.1 F'.2
  obtain ⟨w⟩ := h ⟨_, hf⟩ ⟨_, hf'⟩
  exact lifts_joined_of_walk hk w F.1 F'.1 (isIntLift_residues F.1 F.2) (isIntLift_residues F'.1 F'.2)

/-- `thm_8_1` (Theorem 8.1, tex l.686-688): Theorem 2.4 with `m = k` (the hypothesis `h24`) and
Proposition 8.7. -/
theorem thm_8_1_proved [Fintype V] (k : ℕ) (hk : 4 ≤ k) (G : MGraph V E) (_hev : G.IsEven)
    (h24 : (G.tStepGraph (Tcyc k)).Preconnected) : G.KFlowConnected k :=
  prop_8_7_proved k (by omega) G h24

/-- `thm_1_1_b` (Theorem 1.1(b), tex l.72, l.76): Theorem 8.1. -/
theorem thm_1_1_b_proved [Fintype V] (G : MGraph V E) (hev : G.IsEven) (k : ℕ) (hk : 4 ≤ k)
    (h24 : (G.tStepGraph (Tcyc k)).Preconnected) : G.KFlowConnected k :=
  thm_8_1_proved k hk G hev h24

end Sec8

end EulerFlow

-- ==== EulerFlow.Reduction.Split
/-
EulerFlow/Reduction/Split.lean — the algebra of splitting off (Lemma 3.2 of the paper, tex l.234-269), for maps
into any additive group: the map `L = splitLift` keeps the flow condition at every vertex, makes the ends of
`e, e'` at `v` a balanced pair, is inverted by `splitRes` on the balanced maps, and is additive.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} (G : MGraph V E) [DecidableEq V]

/-! ### Boundary as a sum over edges -/

/-- The contribution of the edge `e` to the boundary at `z` (entering minus leaving). -/
def bdryTerm {M : Type} [AddCommGroup M] (x : E → M) (z : V) (e : E) : M :=
  (if G.tgt e = z then x e else 0) - (if G.src e = z then x e else 0)

/-- The number of ends of `e` at `z`. -/
def endCount (z : V) (e : E) : ℕ := (if G.src e = z then 1 else 0) + (if G.tgt e = z then 1 else 0)

variable [Fintype E]

theorem boundary_eq_sum_bdryTerm {M : Type} [AddCommGroup M] (x : E → M) (z : V) :
    G.boundary x z = ∑ e, G.bdryTerm x z e := by
  simp only [boundary, bdryTerm, Finset.sum_sub_distrib, Finset.sum_filter]

theorem isFlow_iff_boundary {M : Type} [AddCommGroup M] (x : E → M) :
    G.IsFlow x ↔ ∀ z, G.boundary x z = 0 := by
  simp only [IsFlow, boundary, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

theorem degree_eq_sum_endCount (z : V) : G.degree z = ∑ e, G.endCount z e := by
  rw [degree, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool, endVertex, endCount, ite_true, Bool.false_eq_true, ite_false, add_comm]

end MGraph

/-! ### Splitting a sum over the edges -/

section SumSplit

variable {E : Type} [DecidableEq E] [Fintype E] {M : Type} [AddCommMonoid M] {e e' : E}

/-- A sum over `E` is the two terms at `e ≠ e'` plus the sum over the other edges. -/
theorem sum_split (hne : e ≠ e') (F : E → M) :
    ∑ x, F x = F e + F e' + ∑ s : {x : E // x ≠ e ∧ x ≠ e'}, F s.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x ≠ e ∧ x ≠ e'), add_comm]
  have hpair : univ.filter (fun x => ¬(x ≠ e ∧ x ≠ e')) = {e, e'} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; tauto
  rw [hpair, Finset.sum_pair hne, Finset.sum_subtype (p := fun x => x ≠ e ∧ x ≠ e') _ (fun x => by simp)]

end SumSplit

namespace MGraph

variable {V E : Type} {G : MGraph V E} [DecidableEq V] [DecidableEq E] {v : V} {e e' : E}

/-! ### The map `L` on the two split edges -/

section Lift

variable {M : Type} [AddCommGroup M]

theorem splitLift_some (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) (s : {x : E // x ≠ e ∧ x ≠ e'}) :
    G.splitLift v e e' f' s.1 = f' (some s) := by
  simp [splitLift, s.2.1, s.2.2]

theorem splitLift_fst (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    G.splitLift v e e' f' e = if G.tgt e = v then f' none else -f' none := by
  simp [splitLift]

theorem splitLift_snd (hne : e ≠ e') (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    G.splitLift v e e' f' e' = if G.src e' = v then f' none else -f' none := by
  simp [splitLift, Ne.symm hne]

/-- In `L f'` the end of `e` at `v` carries the outward value `-x`, `x = f'(g)` (tex l.252). -/
theorem dirVal_splitLift_fst (he : G.IsAt e v) (hl : ¬G.IsLoop e) (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    dirVal (G.splitLift v e e' f') (G.endAt e v) = -f' none := by
  unfold IsAt IsLoop at *
  rw [endAt]
  split_ifs with h
  · simp only [dirVal, Bool.false_eq_true, ite_false, splitLift_fst]
    rw [ite_eq_right (fun ht => hl (h.trans ht.symm))]
  · simp only [dirVal, ite_true, splitLift_fst]
    rw [ite_eq_left (he.resolve_left h)]

/-- In `L f'` the end of `e'` at `v` carries the outward value `x` (tex l.252). -/
theorem dirVal_splitLift_snd (hne : e ≠ e') (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    dirVal (G.splitLift v e e' f') (G.endAt e' v) = f' none := by
  rw [endAt]
  split_ifs with h
  · simp only [dirVal, Bool.false_eq_true, ite_false, splitLift_snd hne, ite_eq_left h]
  · simp only [dirVal, ite_true, splitLift_snd hne, ite_eq_right h, neg_neg]

/-- `L f'` has the balanced pair formed by the ends of `e` and `e'` at `v` (tex l.252). -/
theorem splitLift_balanced (hne : e ≠ e') (he : G.IsAt e v) (hl : ¬G.IsLoop e) (_he' : G.IsAt e' v)
    (_hl' : ¬G.IsLoop e') (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    dirVal (G.splitLift v e e' f') (G.endAt e v) + dirVal (G.splitLift v e e' f') (G.endAt e' v) = 0 := by
  rw [dirVal_splitLift_fst he hl, dirVal_splitLift_snd hne, neg_add_cancel]

/-- The edges `e, e'` of `G` contribute at `z` what the new edge `g` contributes in `G'`. -/
theorem bdryTerm_fst_add_snd (hne : e ≠ e') (he : G.IsAt e v) (hl : ¬G.IsLoop e) (he' : G.IsAt e' v)
    (hl' : ¬G.IsLoop e') (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) (z : V) :
    G.bdryTerm (G.splitLift v e e' f') z e + G.bdryTerm (G.splitLift v e e' f') z e' =
      (G.splitOff v e e').bdryTerm f' z none := by
  simp only [bdryTerm, splitLift_fst, splitLift_snd hne, splitOff, otherEnd]
  unfold IsAt IsLoop at *
  rcases he with h1 | h1 <;> rcases he' with h2 | h2 <;>
    · subst h1
      have h3 : G.tgt e ≠ G.src e := fun h => hl h.symm
      have h4 : G.tgt e' ≠ G.src e' := fun h => hl' h.symm
      split_ifs <;> simp_all

/-- Hypotheses of Lemma 3.2: `e ≠ e'` are two edges at `v`, neither a loop. -/
structure SplitData (G : MGraph V E) (v : V) (e e' : E) : Prop where
  ne : e ≠ e'
  at₁ : G.IsAt e v
  at₂ : G.IsAt e' v
  nl₁ : ¬G.IsLoop e
  nl₂ : ¬G.IsLoop e'

variable [Fintype E]

/-- Lemma 3.2 (a), the flow condition (tex l.252-254): the boundary of `L f'` in `G` at `z` is the boundary of
`f'` in `G'` at `z`. -/
theorem boundary_splitLift (hd : SplitData G v e e') (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) (z : V) :
    G.boundary (G.splitLift v e e' f') z = (G.splitOff v e e').boundary f' z := by
  rw [boundary_eq_sum_bdryTerm, boundary_eq_sum_bdryTerm, Fintype.sum_option, sum_split hd.ne,
    bdryTerm_fst_add_snd hd.ne hd.at₁ hd.nl₁ hd.at₂ hd.nl₂]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [bdryTerm, splitLift_some, splitOff]
  rfl

theorem isFlow_splitLift_iff (hd : SplitData G v e e') (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    G.IsFlow (G.splitLift v e e' f') ↔ (G.splitOff v e e').IsFlow f' := by
  simp only [isFlow_iff_boundary, boundary_splitLift hd]

end Lift

/-! ### The inverse of `L` on balanced maps, linearity, values -/

section Inverse

variable {M : Type} [AddCommGroup M]

/-- The inverse of `L` (tex l.254-256): keep the common values; give `g`, from `u` to `w`, the value of `e` from
`u` to `v`, which is minus the outward value of the end of `e` at `v`. -/
def splitRes (G : MGraph V E) (v : V) (e e' : E) (f : E → M) : Option {x : E // x ≠ e ∧ x ≠ e'} → M :=
  fun o => match o with
  | none => -dirVal f (G.endAt e v)
  | some x => f x.1

theorem splitLift_splitRes (hd : SplitData G v e e') (f : E → M)
    (hbal : dirVal f (G.endAt e v) + dirVal f (G.endAt e' v) = 0) :
    G.splitLift v e e' (G.splitRes v e e' f) = f := by
  have hl := hd.nl₁; have hl' := hd.nl₂; have he := hd.at₁; have he' := hd.at₂
  unfold IsAt IsLoop at *
  funext x
  by_cases h : x ≠ e ∧ x ≠ e'
  · simp only [splitLift, dite_eq_left h, splitRes]
  · by_cases hx : x = e
    · subst hx
      rw [splitLift_fst]
      simp only [splitRes, endAt, dirVal]
      rcases he with h1 | h1
      · have : G.tgt x ≠ v := fun ht => hl (h1.trans ht.symm)
        simp [h1, this]
      · have : G.src x ≠ v := fun hs => hl (hs.trans h1.symm)
        simp [h1, this]
    · have hxe' : x = e' := by tauto
      subst hxe'
      rw [splitLift_snd hd.ne]
      have hj : -dirVal f (G.endAt e v) = dirVal f (G.endAt x v) := neg_eq_of_add_eq_zero_right hbal
      simp only [splitRes]
      rw [hj]
      rcases he' with h2 | h2
      · simp [h2, endAt, dirVal]
      · have : G.src x ≠ v := fun hs => hl' (hs.trans h2.symm)
        simp [this, endAt, dirVal]

theorem splitLift_add (f' g' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    G.splitLift v e e' (f' + g') = G.splitLift v e e' f' + G.splitLift v e e' g' := by
  funext x
  simp only [splitLift, Pi.add_apply]
  split_ifs <;> abel

/-- `L(t·h') = t·L(h')` for an integer map `h'` (the identity behind tex l.265). -/
theorem splitLift_zsmul (h' : Option {x : E // x ≠ e ∧ x ≠ e'} → ℤ) (t : M) :
    G.splitLift v e e' (fun o => h' o • t) = fun x => G.splitLift v e e' h' x • t := by
  funext x
  simp only [splitLift]
  split_ifs <;> simp [neg_smul]

/-- Every value of `L f'` is a value of `f'` or its negative. -/
theorem splitLift_mem {I : Set M} (hI : ∀ y, y ∈ I → -y ∈ I) (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M)
    (hf' : ∀ o, f' o ∈ I) (x : E) : G.splitLift v e e' f' x ∈ I := by
  simp only [splitLift]
  split_ifs <;> first | exact hf' _ | exact hI _ (hf' _)

/-- Every value of `f'` is a value of `L f'` or its negative. -/
theorem mem_of_splitLift_mem {I : Set M} (hI : ∀ y, y ∈ I → -y ∈ I)
    (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) (hf : ∀ x, G.splitLift v e e' f' x ∈ I) (o) : f' o ∈ I := by
  cases o with
  | some s => have h := hf s.1; rwa [splitLift_some] at h
  | none =>
    have h := hf e
    rw [splitLift_fst] at h
    split_ifs at h
    · exact h
    · simpa using hI _ h

/-- Lemma 3.2 (a) for `I`-flows: `L f'` is an `I`-flow of `G` iff `f'` is an `I`-flow of `G'`. -/
theorem isIFlow_splitLift_iff [Fintype E] {I : Set M} (hI : ∀ y, y ∈ I → -y ∈ I) (hd : SplitData G v e e')
    (f' : Option {x : E // x ≠ e ∧ x ≠ e'} → M) :
    G.IsIFlow I (G.splitLift v e e' f') ↔ (G.splitOff v e e').IsIFlow I f' := by
  rw [IsIFlow, IsIFlow, isFlow_splitLift_iff hd]
  exact and_congr Iff.rfl ⟨mem_of_splitLift_mem hI f', splitLift_mem hI f'⟩

end Inverse

/-! ### Degrees after splitting off (tex l.408-410) -/

omit [DecidableEq E] in
/-- The edges `e, e'` have, together, the ends of `g` and two more ends at `v`. -/
theorem endCount_fst_add_snd (hd : SplitData G v e e') (z : V) :
    G.endCount z e + G.endCount z e' = (G.splitOff v e e').endCount z none + (if v = z then 2 else 0) := by
  have hl := hd.nl₁; have hl' := hd.nl₂; have he := hd.at₁; have he' := hd.at₂
  simp only [endCount, splitOff, otherEnd]
  unfold IsAt IsLoop at *
  rcases he with h1 | h1 <;> rcases he' with h2 | h2 <;> subst h1 <;>
    split_ifs <;> simp_all

/-- Splitting off lowers the degree of `v` by `2` and keeps the other degrees. -/
theorem degree_splitOff [Fintype E] (hd : SplitData G v e e') (z : V) :
    (G.splitOff v e e').degree z + (if v = z then 2 else 0) = G.degree z := by
  rw [degree_eq_sum_endCount, degree_eq_sum_endCount, Fintype.sum_option, sum_split hd.ne,
    endCount_fst_add_snd hd]
  have : ∑ s : {x : E // x ≠ e ∧ x ≠ e'}, (G.splitOff v e e').endCount z (some s) =
      ∑ s : {x : E // x ≠ e ∧ x ≠ e'}, G.endCount z s.1 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [endCount, splitOff]
    rfl
  rw [this]; ring

end MGraph

end EulerFlow

-- ==== EulerFlow.Reduction.Basic
/-
EulerFlow/Reduction/Basic.lean — small facts used throughout Section 3 of the paper: flows form a group, the
chi-sum of a list of directed cycles, and transport of reachability along a map of step graphs.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} {G : MGraph V E} [DecidableEq V] [Fintype E]

theorem boundary_add {M : Type} [AddCommGroup M] (x y : E → M) (z : V) :
    G.boundary (x + y) z = G.boundary x z + G.boundary y z := by
  simp only [boundary, Pi.add_apply, Finset.sum_add_distrib]; abel

theorem boundary_zero {M : Type} [AddCommGroup M] (z : V) : G.boundary (0 : E → M) z = 0 := by
  simp [boundary]

theorem boundary_smul (x : E → ℤ) (t : ℤ) (z : V) : G.boundary (fun e => t * x e) z = t * G.boundary x z := by
  simp only [boundary, ← Finset.mul_sum, mul_sub]

theorem isFlow_zero {M : Type} [AddCommGroup M] : G.IsFlow (0 : E → M) := by
  rw [isFlow_iff_boundary]; exact boundary_zero

variable [DecidableEq E]

/-- The chi-sum `χ_{Q_1} + ⋯ + χ_{Q_r}` of a list of directed cycles. -/
def chiSum (Qs : List G.DirCycle) : E → ℤ := fun e => (Qs.map fun Q => Q.chi e).sum

/-- Transport of reachability: a map that sends adjacent vertices to reachable ones sends reachable vertices to
reachable ones. -/
theorem reachable_map {α β : Type} {H₁ : SimpleGraph α} {H₂ : SimpleGraph β} (φ : α → β)
    (hφ : ∀ a b, H₁.Adj a b → H₂.Reachable (φ a) (φ b)) {a b : α} (hab : H₁.Reachable a b) :
    H₂.Reachable (φ a) (φ b) := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hφ _ _ hadj).trans ih

/-- An adjacency of a step graph, unfolded: one of the two flows is the other plus `t χ_Q`. -/
theorem stepGraph_adj {A : Type} [AddCommGroup A] {I T : Set A} {f f' : {f : E → A // G.IsIFlow I f}}
    (h : (G.stepGraph I T).Adj f f') :
    (∃ Q : G.DirCycle, ∃ t ∈ T, t ≠ 0 ∧ f'.1 = f.1 + fun e => Q.chi e • t) ∨
      (∃ Q : G.DirCycle, ∃ t ∈ T, t ≠ 0 ∧ f.1 = f'.1 + fun e => Q.chi e • t) := by
  rw [stepGraph, SimpleGraph.fromRel_adj] at h
  exact h.2

/-- Transport of `T`-joinedness: if a map of `I`-flows sends every step `f ↦ f + t χ_Q` to a difference
`h·t` with `h` a `{-1,0,1}`-valued integer flow, it sends `T`-joined flows to `T`-joined flows. -/
theorem reachable_transport {V' E' : Type} [DecidableEq V'] [Fintype E'] [DecidableEq E'] {G' : MGraph V' E'}
    {A : Type} [AddCommGroup A] {I T : Set A}
    (φ : {f : E' → A // G'.IsIFlow I f} → {f : E → A // G.IsIFlow I f})
    (hφ : ∀ (f : {f : E' → A // G'.IsIFlow I f}) (Q : G'.DirCycle) (t : A) (hft : G'.IsIFlow I (f.1 + fun e => Q.chi e • t)),
      ∃ h : E → ℤ, (∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) ∧ G.IsFlow h ∧
        (φ ⟨_, hft⟩).1 = (φ f).1 + fun e => h e • t)
    {a b : {f : E' → A // G'.IsIFlow I f}} (hab : (G'.stepGraph I T).Reachable a b) :
    (G.stepGraph I T).Reachable (φ a) (φ b) := by
  refine reachable_map φ (fun f f' hadj => ?_) hab
  rcases stepGraph_adj hadj with ⟨Q, t, ht, ht0, hf'⟩ | ⟨Q, t, ht, ht0, hf⟩
  · have hft : G'.IsIFlow I (f.1 + fun e => Q.chi e • t) := hf' ▸ f'.2
    obtain ⟨h, hv, hc, hφf⟩ := hφ f Q t hft
    have : f' = ⟨_, hft⟩ := Subtype.ext hf'
    subst this
    exact reachable_of_circ _ _ h hv hc t ht ht0 hφf
  · have hft : G'.IsIFlow I (f'.1 + fun e => Q.chi e • t) := hf ▸ f.2
    obtain ⟨h, hv, hc, hφf⟩ := hφ f' Q t hft
    have : f = ⟨_, hft⟩ := Subtype.ext hf
    subst this
    exact (reachable_of_circ _ _ h hv hc t ht ht0 hφf).symm

end MGraph

end EulerFlow

-- ==== EulerFlow.Reduction.SplitLemma
/-
EulerFlow/Reduction/SplitLemma.lean — Lemma 3.2 of the paper (splitting off, tex l.234-269): (a) `L` is a
bijection from the flows of `G'` onto `B(v; e, e')`; (b) it maps multi-steps to multi-steps with the same value,
and `T`-joined flows to `T`-joined flows. Proved for `I`-flows, then stated for nowhere-zero flows.
A note on the route: the paper builds the cycles of `G` from a cycle of `G'` through `g` by cutting a closed walk at `v`;
here `L(χ_{Q'})` is a `{-1,0,1}`-valued integer flow of `G` and the decomposition into edge-disjoint cycles
(`circ_decomp`) supplies them.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} {G : MGraph V E} [DecidableEq V] [Fintype E] [DecidableEq E] {v : V} {e e' : E}

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem SplitData.of (hG : G.Loopless) (hne : e ≠ e') (he : G.IsAt e v) (he' : G.IsAt e' v) :
    SplitData G v e e' := ⟨hne, he, he', hG e, hG e'⟩

/-- The integer values `-1, 0, 1`, a symmetric set. -/
def unitVals : Set ℤ := {y | y = -1 ∨ y = 0 ∨ y = 1}

theorem unitVals_neg : ∀ y ∈ unitVals, -y ∈ unitVals := by
  intro y hy; simp only [unitVals, Set.mem_ofPred_eq] at *; omega

theorem nonzero_neg {A : Type} [AddCommGroup A] : ∀ y ∈ ({x | x ≠ 0} : Set A), -y ∈ ({x | x ≠ 0} : Set A) := by
  intro y hy; simpa using hy

variable {A : Type} [AddCommGroup A] {I T : Set A}

/-- `L` on `I`-flows. -/
def splitLiftV (hI : ∀ y ∈ I, -y ∈ I) (hd : SplitData G v e e')
    (f' : {f' // (G.splitOff v e e').IsIFlow I f'}) : {f // G.IsIFlow I f} :=
  ⟨G.splitLift v e e' f'.1, (isIFlow_splitLift_iff hI hd _).2 f'.2⟩

/-- Lemma 3.2 (b), second sentence, for `I`-flows: `T`-joined flows of `G'` have `T`-joined images. -/
theorem splitLift_reachable (hI : ∀ y ∈ I, -y ∈ I) (hd : SplitData G v e e')
    {a b : {f' // (G.splitOff v e e').IsIFlow I f'}} (hab : ((G.splitOff v e e').stepGraph I T).Reachable a b) :
    (G.stepGraph I T).Reachable (splitLiftV hI hd a) (splitLiftV hI hd b) := by
  refine reachable_transport (splitLiftV hI hd) (fun f Q t hft => ?_) hab
  refine ⟨G.splitLift v e e' Q.chi, fun x => splitLift_mem unitVals_neg Q.chi Q.chi_mem x,
    (isFlow_splitLift_iff hd _).2 Q.isFlow_chi, ?_⟩
  show G.splitLift v e e' (f.1 + fun o => Q.chi o • t) = G.splitLift v e e' f.1 + _
  rw [splitLift_add, splitLift_zsmul]

end MGraph

open MGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

end EulerFlow

-- ==== EulerFlow.Reduction.Const
/-
EulerFlow/Reduction/Const.lean — Lemma 3.3 of the paper (constant flows, tex l.271-292): `a 𝟙_D` is a flow;
two of them are equal or one multi-step with the value `-2a` apart; `B(v; e, e')` contains one.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} {G : MGraph V E} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- `σ_D`: `-1` on the edges that `D` reverses, `1` on the others. -/
def orientSign (D : E → Bool) : E → ℤ := fun e => if D e then -1 else 1

omit [Fintype E] [DecidableEq E] in
theorem constFlow_eq_smul {A : Type} [AddCommGroup A] (a : A) (D : E → Bool) :
    constFlow a D = fun e => orientSign D e • a := by
  funext e; simp only [constFlow, orientSign]; split_ifs <;> simp

omit [DecidableEq E] in
theorem boundary_zsmul {A : Type} [AddCommGroup A] (h : E → ℤ) (t : A) (z : V) :
    G.boundary (fun e => h e • t) z = G.boundary h z • t := by
  simp only [boundary, Finset.sum_smul, sub_smul]

omit [DecidableEq E] in
theorem isFlow_zsmul {A : Type} [AddCommGroup A] {h : E → ℤ} (hh : G.IsFlow h) (t : A) :
    G.IsFlow (fun e => h e • t) := by
  rw [isFlow_iff_boundary] at *; intro z; rw [boundary_zsmul, hh, zero_smul]

omit [DecidableEq E] in
theorem boundary_sub {M : Type} [AddCommGroup M] (x y : E → M) (z : V) :
    G.boundary (x - y) z = G.boundary x z - G.boundary y z := by
  simp only [boundary, Pi.sub_apply, Finset.sum_sub_distrib]; abel

omit [DecidableEq E] in
/-- `a 𝟙_D` is an `I`-flow for an Eulerian orientation `D` and `a ∈ I`, `I = -I` (tex l.273). -/
theorem isIFlow_constFlow {A : Type} [AddCommGroup A] {I : Set A} (hI : ∀ y ∈ I, -y ∈ I) {D : E → Bool}
    (hD : G.IsEulerOrient D) {a : A} (ha : a ∈ I) : G.IsIFlow I (constFlow a D) := by
  refine ⟨?_, fun e => ?_⟩
  · rw [constFlow_eq_smul]; exact isFlow_zsmul ((isEulerOrient_iff D).1 hD) a
  · simp only [constFlow]; split_ifs
    · exact hI _ ha
    · exact ha

/-- The edges reversed between `D` and `D₂`, with the sign of `D`. -/
def reversedSign (D D₂ : E → Bool) : E → ℤ := fun e => if D e = D₂ e then 0 else orientSign D e

omit [Fintype E] [DecidableEq E] in
theorem reversedSign_mem (D D₂ : E → Bool) (e : E) :
    reversedSign D D₂ e = -1 ∨ reversedSign D D₂ e = 0 ∨ reversedSign D D₂ e = 1 := by
  simp only [reversedSign, orientSign]; split_ifs <;> simp

omit [DecidableEq E] in
/-- The arcs of `D` reversed in `D₂` carry an integer flow (tex l.282-283). -/
theorem isFlow_reversedSign {D D₂ : E → Bool} (hD : G.IsEulerOrient D) (hD₂ : G.IsEulerOrient D₂) :
    G.IsFlow (reversedSign D D₂) := by
  have h1 := (isFlow_iff_boundary G _).1 ((isEulerOrient_iff D).1 hD)
  have h2 := (isFlow_iff_boundary G _).1 ((isEulerOrient_iff D₂).1 hD₂)
  have htwo : (fun e => 2 * reversedSign D D₂ e) = orientSign D - orientSign D₂ := by
    funext e; simp only [reversedSign, orientSign, Pi.sub_apply]
    cases D e <;> cases D₂ e <;> simp
  rw [isFlow_iff_boundary]; intro z
  have := boundary_smul (G := G) (reversedSign D D₂) 2 z
  rw [htwo, boundary_sub] at this
  have h3 : G.boundary (orientSign D) z - G.boundary (orientSign D₂) z = 0 := by
    rw [show orientSign D = fun e => if D e then (-1 : ℤ) else 1 from rfl, h1 z,
      show orientSign D₂ = fun e => if D₂ e then (-1 : ℤ) else 1 from rfl, h2 z, sub_zero]
  omega

omit [Fintype E] [DecidableEq E] in
/-- `a 𝟙_{D₂} = a 𝟙_D - 2a (χ_{Q_1} + ⋯ + χ_{Q_r})` (tex l.284-285). -/
theorem constFlow_eq_add {A : Type} [AddCommGroup A] (a : A) (D D₂ : E → Bool) :
    constFlow a D₂ = constFlow a D + fun e => reversedSign D D₂ e • (-(2 • a)) := by
  funext e; simp only [constFlow, reversedSign, orientSign, Pi.add_apply]
  cases D e <;> cases D₂ e <;> simp [two_nsmul]

/-- A splitting off of an even graph is even (tex l.288: '`G'` is even'). -/
theorem isEven_splitOff [Fintype V] {v : V} {e e' : E} (hd : SplitData G v e e') (hev : G.IsEven) :
    (G.splitOff v e e').IsEven := by
  intro z
  have h := degree_splitOff hd z
  have hz := hev z
  rw [← h] at hz
  split_ifs at hz
  · exact (Nat.even_add.1 hz).2 (by decide)
  · simpa using hz

/-- Lemma 3.3 (b), general form: an Eulerian orientation `D` of `G` with `a 𝟙_D = L(a 𝟙_{D'})`, so that the ends
of `e, e'` at `v` are a balanced pair of `a 𝟙_D` (tex l.288-291). -/
theorem exists_eulerOrient_balanced [Fintype V] {v : V} {e e' : E} (hd : SplitData G v e e') (hev : G.IsEven)
    {A : Type} [AddCommGroup A] (a : A) :
    ∃ D : E → Bool, G.IsEulerOrient D ∧
      dirVal (constFlow a D) (G.endAt e v) + dirVal (constFlow a D) (G.endAt e' v) = 0 := by
  obtain ⟨D', hD'⟩ := exists_eulerOrient (isEven_splitOff hd hev)
  set σ := G.splitLift v e e' (orientSign D') with hσ
  have hσflow : G.IsFlow σ := (isFlow_splitLift_iff hd _).2 ((isEulerOrient_iff D').1 hD')
  have hσval : ∀ x, σ x ∈ ({y | y = 1 ∨ y = -1} : Set ℤ) := by
    refine splitLift_mem (fun y hy => ?_) _ (fun o => ?_)
    · simp only [Set.mem_ofPred_eq] at *; omega
    · simp only [orientSign, Set.mem_ofPred_eq]; split_ifs <;> simp
  let D : E → Bool := fun x => decide (σ x = -1)
  have hsign : orientSign D = σ := by
    funext x; simp only [orientSign, D]
    rcases hσval x with h | h <;> simp [h]
  refine ⟨D, (isEulerOrient_iff D).2 ?_, ?_⟩
  · exact (show (fun e => if D e then (-1 : ℤ) else 1) = σ from hsign) ▸ hσflow
  · have : constFlow a D = G.splitLift v e e' (constFlow a D') := by
      rw [constFlow_eq_smul, constFlow_eq_smul, splitLift_zsmul, hsign]
    rw [this]
    exact splitLift_balanced hd.ne hd.at₁ hd.nl₁ hd.at₂ hd.nl₂ _

end MGraph

open MGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

end EulerFlow

-- ==== EulerFlow.Reduction.Iso
/-
EulerFlow/Reduction/Iso.lean — flows, steps and multi-steps are invariant under a graph isomorphism: an edge
bijection `eE : E₁ ≃ E₂` and an injective vertex map `fV : V₁ → V₂` that respect the reference ends. (The vertices
of `G₂` outside the image of `fV` carry no edge.) Used for 'G = G⁺/Δ' in the proof of Theorem 2.3 (tex l.455).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [Fintype E₁] [DecidableEq E₁] [DecidableEq V₂] [Fintype E₂]
  [DecidableEq E₂] {G₁ : MGraph V₁ E₁} {G₂ : MGraph V₂ E₂}

/-- An isomorphism of `G₁` onto its image in `G₂`, bijective on the edges. -/
structure EdgeIso (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) where
  eE : E₁ ≃ E₂
  fV : V₁ → V₂
  inj : Function.Injective fV
  src : ∀ e, G₂.src (eE e) = fV (G₁.src e)
  tgt : ∀ e, G₂.tgt (eE e) = fV (G₁.tgt e)

variable (φ : EdgeIso G₁ G₂)
include φ

omit [DecidableEq E₁] [DecidableEq E₂] in
theorem EdgeIso.boundary_comp {M : Type} [AddCommGroup M] (x : E₂ → M) (z : V₁) :
    G₂.boundary x (φ.fV z) = G₁.boundary (fun e => x (φ.eE e)) z := by
  rw [boundary_eq_sum_bdryTerm, boundary_eq_sum_bdryTerm, ← φ.eE.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [bdryTerm, φ.src, φ.tgt, φ.inj.eq_iff]

omit [DecidableEq V₁] [DecidableEq E₁] [DecidableEq E₂] in
theorem EdgeIso.boundary_off {M : Type} [AddCommGroup M] (x : E₂ → M) (w : V₂) (hw : ∀ z, φ.fV z ≠ w) :
    G₂.boundary x w = 0 := by
  rw [boundary_eq_sum_bdryTerm, ← φ.eE.sum_comp]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [bdryTerm, φ.src, φ.tgt, hw]

omit [DecidableEq E₁] [DecidableEq E₂] in
theorem EdgeIso.isFlow_iff {M : Type} [AddCommGroup M] (x : E₂ → M) :
    G₂.IsFlow x ↔ G₁.IsFlow (fun e => x (φ.eE e)) := by
  simp only [isFlow_iff_boundary]
  refine ⟨fun h z => (φ.boundary_comp x z).symm.trans (h _), fun h w => ?_⟩
  by_cases hw : ∃ z, φ.fV z = w
  · obtain ⟨z, rfl⟩ := hw; rw [φ.boundary_comp]; exact h z
  · push Not at hw; exact φ.boundary_off x w hw

omit [DecidableEq E₁] [DecidableEq E₂] in
theorem EdgeIso.isIFlow_iff {M : Type} [AddCommGroup M] {I : Set M} (x : E₂ → M) :
    G₂.IsIFlow I x ↔ G₁.IsIFlow I (fun e => x (φ.eE e)) := by
  rw [IsIFlow, IsIFlow, φ.isFlow_iff]
  exact and_congr Iff.rfl ⟨fun h e => h _, fun h e => by simpa using h (φ.eE.symm e)⟩

/-- `T`-joinedness passes along an isomorphism. -/
theorem EdgeIso.preconnected {A : Type} [AddCommGroup A] {I T : Set A} (h : (G₁.stepGraph I T).Preconnected) :
    (G₂.stepGraph I T).Preconnected := by
  intro g₁ g₂
  let ψ : {f : E₁ → A // G₁.IsIFlow I f} → {f : E₂ → A // G₂.IsIFlow I f} :=
    fun f => ⟨fun e => f.1 (φ.eE.symm e), (φ.isIFlow_iff _).2 (by simpa using f.2)⟩
  have key := reachable_transport ψ (fun f Q t hft => ⟨fun e => Q.chi (φ.eE.symm e), fun e => Q.chi_mem _,
    (φ.isFlow_iff _).2 (by simpa using Q.isFlow_chi), rfl⟩)
    (h ⟨_, (φ.isIFlow_iff _).1 g₁.2⟩ ⟨_, (φ.isIFlow_iff _).1 g₂.2⟩)
  have e₁ : ψ ⟨_, (φ.isIFlow_iff _).1 g₁.2⟩ = g₁ := Subtype.ext (funext fun e => by simp [ψ])
  have e₂ : ψ ⟨_, (φ.isIFlow_iff _).1 g₂.2⟩ = g₂ := Subtype.ext (funext fun e => by simp [ψ])
  rw [e₁, e₂] at key
  exact key

/-- `A`-flow-connectedness passes along an isomorphism. -/
theorem EdgeIso.flowConnected {A : Type} [AddCommGroup A] (h : G₁.FlowConnected A) : G₂.FlowConnected A :=
  φ.preconnected h

end MGraph

end EulerFlow

-- ==== EulerFlow.Reduction.Expand
/-
EulerFlow/Reduction/Expand.lean — the blow-up step of the proof of Theorem 2.3 of the paper (tex l.450-456): a
vertex `v` of degree `d ≥ 6` is replaced by a triangle `x₁ x₂ x₃` with two ends of `v` at `x₁`, two at `x₂`, the
other `d - 4` at `x₃`. The new graph is even, loopless, has `Φ(G⁺) = Φ(G) - 2`, the triangle is isolated, and
`G⁺/Δ` is isomorphic to `G`. Here `x₁ = inr 0`, `x₂ = inr 1`, `x₃ = inl v`, and the triangle edges are
`d₁₂ = inr 0`, `d₂₃ = inr 1`, `d₃₁ = inr 2`.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] (G : MGraph V E)

/-- `Φ(G) = Σ_v max(deg v - 4, 0)` (tex l.450); natural subtraction is the `max`. -/
def phi [Fintype V] : ℕ := ∑ v, (G.degree v - 4)

/-- The vertex of the end `i` after the blow-up. -/
def newEnd (S₁ S₂ : Finset (E × Bool)) (i : E × Bool) : V ⊕ Fin 2 :=
  if i ∈ S₁ then .inr 0 else if i ∈ S₂ then .inr 1 else .inl (G.endVertex i)

/-- `G⁺` (tex l.451-453). -/
def expandAt (v : V) (S₁ S₂ : Finset (E × Bool)) : MGraph (V ⊕ Fin 2) (E ⊕ Fin 3) where
  src := fun e => match e with
    | .inl e => G.newEnd S₁ S₂ (e, false)
    | .inr k => ![.inr 0, .inr 1, .inl v] k
  tgt := fun e => match e with
    | .inl e => G.newEnd S₁ S₂ (e, true)
    | .inr k => ![.inr 1, .inl v, .inr 0] k

/-- The vertices `x₁, x₂, x₃` of the triangle. -/
abbrev triX (v : V) : Finset (V ⊕ Fin 2) := {.inr 0, .inr 1, .inl v}

/-- The three edges of the triangle. -/
abbrev triD : Finset (E ⊕ Fin 3) := {.inr 0, .inr 1, .inr 2}

/-- The hypotheses on the two pairs of ends moved to `x₁` and `x₂`. -/
structure ExpandData (v : V) (S₁ S₂ : Finset (E × Bool)) : Prop where
  sub₁ : ∀ i ∈ S₁, G.endVertex i = v
  sub₂ : ∀ i ∈ S₂, G.endVertex i = v
  disj : Disjoint S₁ S₂
  card₁ : S₁.card = 2
  card₂ : S₂.card = 2

variable {G}

section Ends

variable {v : V} {S₁ S₂ : Finset (E × Bool)} (hd : G.ExpandData v S₁ S₂)
include hd

omit [Fintype E] in
theorem newEnd_mem_triX_iff (i : E × Bool) : G.newEnd S₁ S₂ i ∈ triX v ↔ G.endVertex i = v := by
  unfold newEnd
  split_ifs with h1 h2
  · simp [hd.sub₁ i h1]
  · simp [hd.sub₂ i h2]
  · simp

omit [Fintype E] hd in
theorem newEnd_of_not_mem (i : E × Bool) (h : G.newEnd S₁ S₂ i ∉ triX v) :
    G.newEnd S₁ S₂ i = .inl (G.endVertex i) := by
  unfold newEnd at *
  split_ifs at h ⊢ with h1 h2 <;> simp_all

end Ends

section Degree

variable [Fintype V] {v : V} {S₁ S₂ : Finset (E × Bool)}

omit [Fintype V] in
theorem sum_endCount_inl (w : V ⊕ Fin 2) :
    ∑ e : E, (G.expandAt v S₁ S₂).endCount w (.inl e) = (univ.filter fun i => G.newEnd S₁ S₂ i = w).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [endCount, expandAt, Fintype.sum_bool, add_comm]
  rfl

omit [Fintype V] in
theorem degree_expandAt (w : V ⊕ Fin 2) :
    (G.expandAt v S₁ S₂).degree w = (univ.filter fun i => G.newEnd S₁ S₂ i = w).card +
      ∑ k : Fin 3, (G.expandAt v S₁ S₂).endCount w (.inr k) := by
  rw [degree_eq_sum_endCount, Fintype.sum_sum_type, sum_endCount_inl]

variable (hd : G.ExpandData v S₁ S₂)
include hd

omit [Fintype V] hd in
theorem filter_newEnd_inr0 : (univ.filter fun i => G.newEnd S₁ S₂ i = .inr 0) = S₁ := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [newEnd, h1, h2]

omit [Fintype V] in
theorem filter_newEnd_inr1 : (univ.filter fun i => G.newEnd S₁ S₂ i = .inr 1) = S₂ := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i ∈ S₁
  · have h2 : i ∉ S₂ := Finset.disjoint_left.1 hd.disj h1
    simp [newEnd, h1, h2]
  · by_cases h2 : i ∈ S₂ <;> simp [newEnd, h1, h2]

omit [Fintype V] hd in
theorem filter_newEnd_inl (y : V) :
    (univ.filter fun i => G.newEnd S₁ S₂ i = .inl y) =
      univ.filter fun i => i ∉ S₁ ∧ i ∉ S₂ ∧ G.endVertex i = y := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [newEnd, h1, h2]

omit [Fintype V] in
theorem degree_expandAt_inr0 : (G.expandAt v S₁ S₂).degree (.inr 0) = 4 := by
  rw [degree_expandAt, filter_newEnd_inr0, hd.card₁]
  simp [Fin.sum_univ_three, endCount, expandAt]

omit [Fintype V] in
theorem degree_expandAt_inr1 : (G.expandAt v S₁ S₂).degree (.inr 1) = 4 := by
  rw [degree_expandAt, filter_newEnd_inr1 hd, hd.card₂]
  simp [Fin.sum_univ_three, endCount, expandAt]

omit [Fintype V] in
theorem degree_expandAt_ne {y : V} (hy : y ≠ v) : (G.expandAt v S₁ S₂).degree (.inl y) = G.degree y := by
  rw [degree_expandAt, filter_newEnd_inl]
  have h1 : (univ.filter fun i => i ∉ S₁ ∧ i ∉ S₂ ∧ G.endVertex i = y) =
      univ.filter fun i : E × Bool => G.endVertex i = y := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2.2
    · intro h
      exact ⟨fun h' => hy (h ▸ hd.sub₁ i h'), fun h' => hy (h ▸ hd.sub₂ i h'), h⟩
  rw [h1, degree]
  simp [Fin.sum_univ_three, endCount, expandAt, Ne.symm hy]

omit [Fintype V] in
theorem degree_expandAt_v :
    (G.expandAt v S₁ S₂).degree (.inl v) = G.degree v - 4 + 2 := by
  rw [degree_expandAt, filter_newEnd_inl]
  have h1 : (univ.filter fun i => i ∉ S₁ ∧ i ∉ S₂ ∧ G.endVertex i = v) =
      (univ.filter fun i : E × Bool => G.endVertex i = v) \ (S₁ ∪ S₂) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_union, not_or]; tauto
  have hsub : S₁ ∪ S₂ ⊆ univ.filter fun i : E × Bool => G.endVertex i = v := by
    intro i hi; rcases mem_union.1 hi with h | h
    · simpa using hd.sub₁ i h
    · simpa using hd.sub₂ i h
  rw [h1, card_sdiff_of_subset hsub, card_union_of_disjoint hd.disj, hd.card₁, hd.card₂]
  have : (∑ k : Fin 3, (G.expandAt v S₁ S₂).endCount (.inl v) (.inr k)) = 2 := by
    simp [Fin.sum_univ_three, endCount, expandAt]
  rw [this]; rfl

omit [Fintype V] in
theorem isEven_expandAt (hev : G.IsEven) (hv : 4 ≤ G.degree v) : (G.expandAt v S₁ S₂).IsEven := by
  intro w
  rcases w with y | k
  · by_cases hy : y = v
    · subst hy
      rw [degree_expandAt_v hd]
      obtain ⟨m, hm⟩ := hev y
      exact ⟨m - 1, by omega⟩
    · rw [degree_expandAt_ne hd hy]; exact hev y
  · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rw [degree_expandAt_inr0 hd]; exact ⟨2, rfl⟩
    · rw [degree_expandAt_inr1 hd]; exact ⟨2, rfl⟩

/-- `Φ(G⁺) = Φ(G) - 2` (tex l.454). -/
theorem phi_expandAt (hv : 6 ≤ G.degree v) : (G.expandAt v S₁ S₂).phi + 2 = G.phi := by
  unfold phi
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, degree_expandAt_inr0 hd, degree_expandAt_inr1 hd,
    ← Finset.add_sum_erase _ _ (mem_univ v), ← Finset.add_sum_erase _ _ (mem_univ v),
    degree_expandAt_v hd]
  have : ∑ y ∈ univ.erase v, ((G.expandAt v S₁ S₂).degree (.inl y) - 4) = ∑ y ∈ univ.erase v, (G.degree y - 4) :=
    Finset.sum_congr rfl fun y hy => by rw [degree_expandAt_ne hd (Finset.ne_of_mem_erase hy)]
  rw [this]
  omega

end Degree

/-! ### `G⁺` is loopless, `Δ` is isolated, `G⁺/Δ ≅ G` (tex l.454-455) -/

section Shape

variable {v : V} {S₁ S₂ : Finset (E × Bool)} (hd : G.ExpandData v S₁ S₂) (hG : G.Loopless)
include hd hG

omit [Fintype E] in
theorem loopless_expandAt : (G.expandAt v S₁ S₂).Loopless := by
  intro e he
  unfold IsLoop at he
  rcases e with e | k
  · have hl := hG e; unfold IsLoop at hl
    simp only [expandAt] at he
    have hmem : G.newEnd S₁ S₂ (e, false) ∈ triX v ↔ G.newEnd S₁ S₂ (e, true) ∈ triX v := by rw [he]
    rw [newEnd_mem_triX_iff hd, newEnd_mem_triX_iff hd] at hmem
    by_cases h0 : G.endVertex (e, false) = v
    · exact hl (h0.trans (hmem.1 h0).symm)
    · have h0' : G.endVertex (e, true) ≠ v := fun h => h0 (hmem.2 h)
      rw [newEnd_of_not_mem _ (fun h => h0 ((newEnd_mem_triX_iff hd _).1 h)),
        newEnd_of_not_mem _ (fun h => h0' ((newEnd_mem_triX_iff hd _).1 h))] at he
      exact hl (Sum.inl_injective he)
  · fin_cases k <;> simp [expandAt] at he

omit [Fintype E] in
theorem isIsolatedTriangle_expandAt :
    (G.expandAt v S₁ S₂).IsIsolatedTriangle (.inr 0) (.inr 1) (.inl v) (.inr 0) (.inr 1) (.inr 2) where
  x_ne₁₂ := by simp
  x_ne₂₃ := by simp
  x_ne₃₁ := by simp
  joins₁₂ := Or.inl ⟨rfl, rfl⟩
  joins₂₃ := Or.inl ⟨rfl, rfl⟩
  joins₃₁ := Or.inl ⟨rfl, rfl⟩
  only := by
    intro e hs ht
    rcases e with e | k
    · exfalso
      have hl := hG e; unfold IsLoop at hl
      have h1 := (newEnd_mem_triX_iff hd (e, false)).1 hs
      have h2 := (newEnd_mem_triX_iff hd (e, true)).1 ht
      exact hl (h1.trans h2.symm)
    · fin_cases k <;> simp

end Shape

omit [Fintype E] in
theorem inr_mem_triD' (k : Fin 3) : (.inr k : E ⊕ Fin 3) ∈ (triD : Finset (E ⊕ Fin 3)) := by
  fin_cases k <;> simp

theorem inr_mem_triX (v : V) (k : Fin 2) : (.inr k : V ⊕ Fin 2) ∈ triX v := by
  fin_cases k <;> simp

/-- The edge of `G` behind an edge of `G⁺/Δ`. -/
def leftEdge (e : {e : E ⊕ Fin 3 // e ∉ (triD : Finset (E ⊕ Fin 3))}) : E :=
  match e with
  | ⟨.inl e, _⟩ => e
  | ⟨.inr k, h⟩ => absurd (inr_mem_triD' k) h

/-- The vertex of `G` behind a vertex of `G⁺/Δ` (the new vertex is `v`). -/
def leftVertex (v : V) (y : Option {y : V ⊕ Fin 2 // y ∉ triX v}) : V :=
  match y with
  | none => v
  | some ⟨.inl y, _⟩ => y
  | some ⟨.inr k, h⟩ => absurd (inr_mem_triX v k) h

theorem leftVertex_some_eq {v : V} {y : V ⊕ Fin 2} {z : V} (hy : y ∉ triX v) (h : y = .inl z) :
    leftVertex v (some ⟨y, hy⟩) = z := by
  subst h; rfl

/-- `G⁺/Δ ≅ G` (tex l.455: 'Also `G = G⁺/Δ`'). -/
def expandIso {v : V} {S₁ S₂ : Finset (E × Bool)} (hd : G.ExpandData v S₁ S₂) :
    EdgeIso ((G.expandAt v S₁ S₂).contract (triX v) triD) G where
  eE := {
    toFun := leftEdge
    invFun := fun e => ⟨.inl e, by simp⟩
    left_inv := by
      rintro ⟨e | k, h⟩
      · rfl
      · exact absurd (inr_mem_triD' k) h
    right_inv := fun e => rfl }
  fV := leftVertex v
  inj := by
    rintro (_ | ⟨y | k, hy⟩) (_ | ⟨y' | k', hy'⟩) h <;> simp only [leftVertex] at h
    · rfl
    · exact absurd (h ▸ (by simp : (.inl v : V ⊕ Fin 2) ∈ triX v)) hy'
    · exact absurd (inr_mem_triX v k') hy'
    · exact absurd (h ▸ (by simp : (.inl v : V ⊕ Fin 2) ∈ triX v)) hy
    · subst h; rfl
    · exact absurd (inr_mem_triX v k') hy'
    · exact absurd (inr_mem_triX v k) hy
    · exact absurd (inr_mem_triX v k) hy
    · exact absurd (inr_mem_triX v k) hy
  src := by
    rintro ⟨e | k, h⟩
    · show G.src e = leftVertex v (((G.expandAt v S₁ S₂).contract (triX v) triD).src ⟨.inl e, h⟩)
      simp only [contract]
      split_ifs with hm
      · show G.src e = v
        exact (newEnd_mem_triX_iff hd (e, false)).1 hm
      · rw [leftVertex_some_eq (y := (G.expandAt v S₁ S₂).src (.inl e)) hm
          (newEnd_of_not_mem (e, false) hm)]
        rfl
    · exact absurd (inr_mem_triD' k) h
  tgt := by
    rintro ⟨e | k, h⟩
    · show G.tgt e = leftVertex v (((G.expandAt v S₁ S₂).contract (triX v) triD).tgt ⟨.inl e, h⟩)
      simp only [contract]
      split_ifs with hm
      · show G.tgt e = v
        exact (newEnd_mem_triX_iff hd (e, true)).1 hm
      · rw [leftVertex_some_eq (y := (G.expandAt v S₁ S₂).tgt (.inl e)) hm
          (newEnd_of_not_mem (e, true) hm)]
        rfl
    · exact absurd (inr_mem_triD' k) h

/-- Two disjoint pairs of ends at a vertex of degree at least `4`. -/
theorem exists_expandData [Fintype V] {v : V} (hv : 4 ≤ G.degree v) :
    ∃ S₁ S₂ : Finset (E × Bool), G.ExpandData v S₁ S₂ := by
  set T := univ.filter fun i : E × Bool => G.endVertex i = v
  have hT : T.card = G.degree v := rfl
  obtain ⟨S₁, hS₁, hc₁⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ T.card by omega)
  obtain ⟨S₂, hS₂, hc₂⟩ := le_card_iff_exists_subset_card.mp
    (show 2 ≤ (T \ S₁).card by rw [card_sdiff_of_subset hS₁]; omega)
  refine ⟨S₁, S₂, fun i hi => ?_, fun i hi => ?_, ?_, hc₁, hc₂⟩
  · simpa [T] using hS₁ hi
  · simpa [T] using (mem_sdiff.1 (hS₂ hi)).1
  · exact Finset.disjoint_left.2 fun i h1 h2 => (mem_sdiff.1 (hS₂ h2)).2 h1

/-- The blow-up step of Theorem 2.3 (tex l.450-456), in one statement (the interface for Theorem 2.5 (b)). -/
theorem exists_expand [Fintype V] (hG : G.Loopless) (hev : G.IsEven) {v : V} (hv : 6 ≤ G.degree v) :
    ∃ S₁ S₂ : Finset (E × Bool),
      (G.expandAt v S₁ S₂).IsIsolatedTriangle (.inr 0) (.inr 1) (.inl v) (.inr 0) (.inr 1) (.inr 2) ∧
      (G.expandAt v S₁ S₂).Loopless ∧ (G.expandAt v S₁ S₂).IsEven ∧
      (G.expandAt v S₁ S₂).phi + 2 = G.phi ∧
      Nonempty (EdgeIso ((G.expandAt v S₁ S₂).contract (triX v) triD) G) := by
  obtain ⟨S₁, S₂, hd⟩ := exists_expandData (G := G) (show 4 ≤ G.degree v by omega)
  exact ⟨S₁, S₂, isIsolatedTriangle_expandAt hd hG, loopless_expandAt hd hG,
    isEven_expandAt hd hev (by omega), phi_expandAt hd hv, ⟨expandIso hd⟩⟩

end MGraph

end EulerFlow

-- ==== EulerFlow.Reduction.Loop
/-
EulerFlow/Reduction/Loop.lean — Lemma 3.1 of the paper (loops, tex l.222-232), for `I`-flows: if any two
`I`-flows of `G - l` are `T`-joined, then so are any two `I`-flows of `G`.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} {G : MGraph V E} [DecidableEq V] [Fintype E] [DecidableEq E] {l : E}

/-- A map on `E(G - l)` together with the value `a` on `l`. -/
def extLoop {M : Type} (l : E) (g : {x : E // x ≠ l} → M) (a : M) : E → M :=
  fun x => if h : x = l then a else g ⟨x, h⟩

section Ext

variable {M : Type} [AddCommGroup M]

omit [Fintype E] [AddCommGroup M] in
theorem extLoop_restrict (f : E → M) : extLoop l (fun x => f x.1) (f l) = f := by
  funext x; unfold extLoop; split_ifs with h <;> simp [h]

omit [Fintype E] [DecidableEq E] in
/-- A loop adds the same term to both sides of the flow condition at its vertex (tex l.227). -/
theorem bdryTerm_loop (hl : G.IsLoop l) (x : E → M) (z : V) : G.bdryTerm x z l = 0 := by
  unfold IsLoop at hl; simp [bdryTerm, hl]

theorem boundary_extLoop (hl : G.IsLoop l) (g : {x : E // x ≠ l} → M) (a : M) (z : V) :
    G.boundary (extLoop l g a) z = (G.deleteEdge l).boundary g z := by
  rw [boundary_eq_sum_bdryTerm, boundary_eq_sum_bdryTerm, Fintype.sum_eq_add_sum_subtype_ne _ l,
    bdryTerm_loop hl, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bdryTerm, extLoop, dite_eq_right x.2, deleteEdge]
  rfl

theorem isFlow_extLoop_iff (hl : G.IsLoop l) (g : {x : E // x ≠ l} → M) (a : M) :
    G.IsFlow (extLoop l g a) ↔ (G.deleteEdge l).IsFlow g := by
  simp only [isFlow_iff_boundary, boundary_extLoop hl]

/-- A flow of `G` is a flow of `G - l` together with a value on `l` (tex l.227-228). -/
theorem isIFlow_extLoop_iff (hl : G.IsLoop l) {I : Set M} (g : {x : E // x ≠ l} → M) {a : M} (ha : a ∈ I) :
    G.IsIFlow I (extLoop l g a) ↔ (G.deleteEdge l).IsIFlow I g := by
  rw [IsIFlow, IsIFlow, isFlow_extLoop_iff hl]
  refine and_congr Iff.rfl ⟨fun h x => ?_, fun h x => ?_⟩
  · have := h x.1; rwa [extLoop, dite_eq_right x.2] at this
  · unfold extLoop; split_ifs with hx
    · exact ha
    · exact h _

theorem isIFlow_restrict (hl : G.IsLoop l) {I : Set M} {f : E → M} (hf : G.IsIFlow I f) :
    (G.deleteEdge l).IsIFlow I (fun x => f x.1) := by
  rw [← isIFlow_extLoop_iff hl _ (hf.2 l), extLoop_restrict]; exact hf

omit [Fintype E] in
theorem extLoop_add_smul (g : {x : E // x ≠ l} → M) (h : {x : E // x ≠ l} → ℤ) (t a : M) :
    extLoop l (g + fun x => h x • t) a = extLoop l g a + fun x => extLoop l h 0 x • t := by
  funext x; by_cases hx : x = l <;> simp [extLoop, hx]

omit [Fintype E] in
theorem extLoop_value (g : {x : E // x ≠ l} → M) (a b : M) :
    extLoop l g b = extLoop l g a + fun x => extLoop l (0 : {x : E // x ≠ l} → ℤ) 1 x • (b - a) := by
  funext x; by_cases hx : x = l <;> simp [extLoop, hx]

omit [Fintype E] in
theorem extLoop_mem_int {h : {x : E // x ≠ l} → ℤ} (hv : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1) {c : ℤ}
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (x : E) : extLoop l h c x = -1 ∨ extLoop l h c x = 0 ∨ extLoop l h c x = 1 := by
  unfold extLoop; split_ifs
  · exact hc
  · exact hv _

end Ext

/-- Deleting a loop at `w` lowers the degree of `w` by `2` and keeps the other degrees (tex l.408). -/
theorem degree_deleteEdge (hl : G.IsLoop l) (z : V) :
    (G.deleteEdge l).degree z + (if G.src l = z then 2 else 0) = G.degree z := by
  rw [degree_eq_sum_endCount, degree_eq_sum_endCount, Fintype.sum_eq_add_sum_subtype_ne _ l]
  have h1 : G.endCount z l = if G.src l = z then 2 else 0 := by
    unfold IsLoop at hl; simp only [endCount, ← hl]; split_ifs <;> rfl
  have h2 : ∑ x : {x : E // x ≠ l}, (G.deleteEdge l).endCount z x = ∑ x : {x : E // x ≠ l}, G.endCount z x.1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [endCount, deleteEdge]; rfl
  rw [h1, h2, add_comm]

/-- Deleting a loop keeps a graph even. -/
theorem isEven_deleteEdge [Fintype V] (hl : G.IsLoop l) (hev : G.IsEven) : (G.deleteEdge l).IsEven := by
  intro z
  have h := degree_deleteEdge hl z
  have hz := hev z
  rw [← h] at hz
  split_ifs at hz
  · exact (Nat.even_add.1 hz).2 (by decide)
  · simpa using hz

/-- Lemma 3.1 for `I`-flows (tex l.222-232). `(T1)` for `I`: any two elements of `I` are the ends of a chain in `I`
whose neighbours differ by an element of `T`. -/
theorem loop_preconnected {A : Type} [AddCommGroup A] {I T : Set A} (hT0 : (0 : A) ∉ T)
    (hT1 : ∀ a b, a ∈ I → b ∈ I → Relation.ReflTransGen (fun x y : A => y ∈ I ∧ y - x ∈ T) a b)
    (hl : G.IsLoop l) (h : ((G.deleteEdge l).stepGraph I T).Preconnected) : (G.stepGraph I T).Preconnected := by
  intro f₁ f₂
  -- the flows `ext g a` of `G`, for an `I`-flow `g` of `G - l` and `a ∈ I`
  let ext : (g : {g // (G.deleteEdge l).IsIFlow I g}) → (a : A) → a ∈ I → {f // G.IsIFlow I f} :=
    fun g a ha => ⟨extLoop l g.1 a, (isIFlow_extLoop_iff hl g.1 ha).2 g.2⟩
  let r₁ : {g // (G.deleteEdge l).IsIFlow I g} := ⟨_, isIFlow_restrict hl f₁.2⟩
  let r₂ : {g // (G.deleteEdge l).IsIFlow I g} := ⟨_, isIFlow_restrict hl f₂.2⟩
  have ha₁ : f₁.1 l ∈ I := f₁.2.2 l
  have ha₂ : f₂.1 l ∈ I := f₂.2.2 l
  -- join the restrictions by T-steps of G - l (the value on l stays f₁(l))
  have hstep1 : (G.stepGraph I T).Reachable (ext r₁ _ ha₁) (ext r₂ _ ha₁) := by
    refine reachable_transport (fun g => ext g _ ha₁) (fun g Q t hft => ?_) (h r₁ r₂)
    refine ⟨extLoop l Q.chi 0, extLoop_mem_int Q.chi_mem (by simp), ?_, ?_⟩
    · exact (isFlow_extLoop_iff hl _ _).2 Q.isFlow_chi
    · exact extLoop_add_smul _ _ _ _
  -- then change the value on l along a chain of (T1)
  have hstep2 : ∀ c, Relation.ReflTransGen (fun x y : A => y ∈ I ∧ y - x ∈ T) (f₁.1 l) c →
      ∃ hc : c ∈ I, (G.stepGraph I T).Reachable (ext r₂ _ ha₁) (ext r₂ c hc) := by
    intro c hc
    induction hc with
    | refl => exact ⟨ha₁, SimpleGraph.Reachable.refl _⟩
    | tail _ hcd ih =>
      obtain ⟨hcI, hreach⟩ := ih
      refine ⟨hcd.1, hreach.trans ?_⟩
      refine reachable_of_circ _ _ (extLoop l 0 1) (extLoop_mem_int (fun _ => by simp) (by simp)) ?_ _ hcd.2
        (fun h0 => hT0 (h0 ▸ hcd.2)) (extLoop_value _ _ _)
      exact (isFlow_extLoop_iff hl _ _).2 isFlow_zero
  obtain ⟨_, hreach2⟩ := hstep2 _ (hT1 _ _ ha₁ ha₂)
  have e₁ : ext r₁ _ ha₁ = f₁ := Subtype.ext (extLoop_restrict f₁.1)
  have e₂ : ext r₂ _ ha₂ = f₂ := Subtype.ext (extLoop_restrict f₂.1)
  rw [← e₁, ← e₂]
  exact hstep1.trans hreach2

end MGraph

end EulerFlow

-- ==== EulerFlow.Reduction.Reduce
/-
EulerFlow/Reduction/Reduce.lean — Proposition 3.4 of the paper (the reduction, tex l.294-319), proved ONCE for
`I`-flows, and its two instances: nowhere-zero flows (Proposition 3.4 itself) and `(p,q)`-flows (Lemma 9.3, tex
l.735-769, 'the same proof with this rule of replacement'). Also (T1)/(T2) for `A ∖ {0}` and for `{±1, ±2}`.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace MGraph

variable {V E : Type} {G : MGraph V E} [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### Ends at a vertex of a loopless graph -/

omit [DecidableEq E] in
/-- Kirchhoff's form (2.1) of the flow condition: the outward values at `z` sum to minus the boundary. -/
theorem sum_dirVal_eq_neg_boundary {M : Type} [AddCommGroup M] (x : E → M) (z : V) :
    ∑ i ∈ univ.filter (fun i : E × Bool => G.endVertex i = z), dirVal x i = -G.boundary x z := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, boundary_eq_sum_bdryTerm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : G.src e = z <;> by_cases ht : G.tgt e = z <;>
    simp [hs, ht, endVertex, dirVal, bdryTerm, add_comm]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem isAt_of_endVertex {i : E × Bool} {v : V} (hi : G.endVertex i = v) : G.IsAt i.1 v := by
  unfold endVertex at hi; unfold IsAt; split_ifs at hi <;> simp [hi]

omit [Fintype E] [DecidableEq E] in
/-- In a loopless graph the end of `i.1` at `v` is `i`. -/
theorem endAt_eq_of_endVertex (hG : G.Loopless) {i : E × Bool} {v : V} (hi : G.endVertex i = v) :
    G.endAt i.1 v = i := by
  obtain ⟨e, b⟩ := i
  have hl := hG e; unfold IsLoop at hl
  cases b <;> simp_all [endVertex, endAt]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a loopless graph two different ends at one vertex lie on different edges. -/
theorem fst_ne_of_ends (hG : G.Loopless) {i j : E × Bool} {v : V} (hij : i ≠ j) (hi : G.endVertex i = v)
    (hj : G.endVertex j = v) : i.1 ≠ j.1 := by
  intro h
  obtain ⟨e, b⟩ := i; obtain ⟨e', b'⟩ := j
  simp only at h; subst h
  have hl := hG e; unfold IsLoop at hl
  cases b <;> cases b' <;> simp_all [endVertex]

omit [Fintype E] [DecidableEq E] in
/-- A balanced pair at `v` of a loopless graph puts `f` in `B(v; e, e')` for the two edges of the pair. -/
theorem splitData_of_balanced (hG : G.Loopless) {A : Type} [AddCommGroup A] {f : E → A} {v : V}
    (h : G.HasBalancedPairAt f v) :
    ∃ e e', SplitData G v e e' ∧ dirVal f (G.endAt e v) + dirVal f (G.endAt e' v) = 0 := by
  obtain ⟨i, j, hij, hi, hj, hsum⟩ := h
  refine ⟨i.1, j.1, SplitData.of hG (fst_ne_of_ends hG hij hi hj) (isAt_of_endVertex hi) (isAt_of_endVertex hj),
    ?_⟩
  rw [endAt_eq_of_endVertex hG hi, endAt_eq_of_endVertex hG hj]; exact hsum

/-- At a vertex of degree `2` of a loopless graph, the two ends are a balanced pair of every flow (tex l.308-309). -/
theorem splitData_of_degree_two (hG : G.Loopless) {v : V} (hv : G.degree v = 2) :
    ∃ e e', SplitData G v e e' ∧ ∀ {A : Type} [AddCommGroup A] (f : E → A), G.IsFlow f →
      dirVal f (G.endAt e v) + dirVal f (G.endAt e' v) = 0 := by
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.1 hv
  have hi : G.endVertex i = v := by
    have : i ∈ univ.filter (fun i : E × Bool => G.endVertex i = v) := by rw [hset]; simp
    simpa using this
  have hj : G.endVertex j = v := by
    have : j ∈ univ.filter (fun i : E × Bool => G.endVertex i = v) := by rw [hset]; simp
    simpa using this
  refine ⟨i.1, j.1, SplitData.of hG (fst_ne_of_ends hG hij hi hj) (isAt_of_endVertex hi) (isAt_of_endVertex hj),
    fun f hf => ?_⟩
  rw [endAt_eq_of_endVertex hG hi, endAt_eq_of_endVertex hG hj]
  have := sum_dirVal_eq_neg_boundary (G := G) f v
  rw [hset, Finset.sum_pair hij, (isFlow_iff_boundary G f).1 hf v, neg_zero] at this
  exact this

/-! ### The flows in `B(v; e, e')` -/

variable {A : Type} [AddCommGroup A] {I T : Set A}

/-- If any two `I`-flows of `G'` are `T`-joined, then any two `I`-flows of `G` in `B(v; e, e')` are `T`-joined
(tex l.313-314: induction hypothesis for `G'` and Lemma 3.2). -/
theorem reachable_of_balanced (hI : ∀ y ∈ I, -y ∈ I) {v : V} {e e' : E} (hd : SplitData G v e e')
    (hpre : ((G.splitOff v e e').stepGraph I T).Preconnected) (f₁ f₂ : {f // G.IsIFlow I f})
    (h₁ : dirVal f₁.1 (G.endAt e v) + dirVal f₁.1 (G.endAt e' v) = 0)
    (h₂ : dirVal f₂.1 (G.endAt e v) + dirVal f₂.1 (G.endAt e' v) = 0) :
    (G.stepGraph I T).Reachable f₁ f₂ := by
  have k : ∀ (f : {f // G.IsIFlow I f}), dirVal f.1 (G.endAt e v) + dirVal f.1 (G.endAt e' v) = 0 →
      ∃ g : {g // (G.splitOff v e e').IsIFlow I g}, splitLiftV hI hd g = f := by
    intro f hf
    refine ⟨⟨G.splitRes v e e' f.1, ?_⟩, Subtype.ext (splitLift_splitRes hd f.1 hf)⟩
    rw [← isIFlow_splitLift_iff hI hd, splitLift_splitRes hd f.1 hf]; exact f.2
  obtain ⟨g₁, rfl⟩ := k f₁ h₁
  obtain ⟨g₂, rfl⟩ := k f₂ h₂
  exact splitLift_reachable hI hd (hpre g₁ g₂)

/-- All constant flows `a 𝟙_D` are `T`-joined (tex l.314-316, with (T2)). -/
theorem reachable_constFlow (hI : ∀ y ∈ I, -y ∈ I) (hT0 : (0 : A) ∉ T) (hTneg : ∀ t ∈ T, -t ∈ T) {a : A}
    (ha : a ∈ I) (h2a : 2 • a = 0 ∨ 2 • a ∈ T) {D D₂ : E → Bool} (hD : G.IsEulerOrient D)
    (hD₂ : G.IsEulerOrient D₂) :
    (G.stepGraph I T).Reachable ⟨_, isIFlow_constFlow hI hD ha⟩ ⟨_, isIFlow_constFlow hI hD₂ ha⟩ := by
  rcases h2a with h0 | hT
  · have : constFlow a D₂ = constFlow a D := by
      rw [constFlow_eq_add a D D₂, h0, neg_zero]; funext e; simp
    have e₂ : (⟨_, isIFlow_constFlow hI hD₂ ha⟩ : {f // G.IsIFlow I f}) = ⟨_, isIFlow_constFlow hI hD ha⟩ :=
      Subtype.ext this
    rw [e₂]
  · refine reachable_of_circ _ _ _ (reversedSign_mem D D₂) (isFlow_reversedSign hD hD₂) _ (hTneg _ hT) ?_
      (constFlow_eq_add a D D₂)
    intro h0; exact hT0 (by rw [← neg_neg (2 • a), h0, neg_zero] at hT; exact hT)

end MGraph

/-! ### The reduction for `I`-flows -/

open MGraph

/-- A class of graphs, as in Proposition 3.4. -/
abbrev GraphClass := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E], MGraph V E → Prop

theorem card_deleteEdge_lt {E : Type} [Fintype E] [DecidableEq E] (l : E) :
    Fintype.card {x : E // x ≠ l} < Fintype.card E :=
  Fintype.card_subtype_lt (p := fun x => x ≠ l) (not_not.2 rfl)

theorem card_splitOff_lt {E : Type} [Fintype E] [DecidableEq E] {e e' : E} (hne : e ≠ e') :
    Fintype.card (Option {x : E // x ≠ e ∧ x ≠ e'}) < Fintype.card E := by
  rw [Fintype.card_option, Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := univ) (fun x : E => x ≠ e ∧ x ≠ e')
  have hpair : univ.filter (fun x : E => ¬(x ≠ e ∧ x ≠ e')) = {e, e'} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; tauto
  rw [hpair, Finset.card_pair hne, Finset.card_univ] at h
  omega

/-- Proposition 3.4 for `I`-flows (tex l.294-319). `(T1)` for `I`: any two elements of `I` are joined by a chain
in `I` whose neighbours differ by an element of `T`; `(T2)` for `I`: some `a ∈ I` has `2a = 0` or `2a ∈ T`. -/
theorem reduction_preconnected {A : Type} [AddCommGroup A] {I T : Set A} (hI : ∀ y ∈ I, -y ∈ I)
    (hT0 : (0 : A) ∉ T) (hTneg : ∀ t ∈ T, -t ∈ T)
    (hT1 : ∀ a b, a ∈ I → b ∈ I → Relation.ReflTransGen (fun x y : A => y ∈ I ∧ y - x ∈ T) a b)
    (hT2 : ∃ a ∈ I, 2 • a = 0 ∨ 2 • a ∈ T) (𝒢 : GraphClass)
    (h_even : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E),
      𝒢 V E G → G.IsEven)
    (h_loop : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E) (l : E),
      𝒢 V E G → G.IsLoop l → 𝒢 V {x : E // x ≠ l} (G.deleteEdge l))
    (h_split : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E)
      (v : V) (e e' : E), 𝒢 V E G → G.Loopless → e ≠ e' → G.IsAt e v → G.IsAt e' v →
      𝒢 V (Option {x : E // x ≠ e ∧ x ≠ e'}) (G.splitOff v e e'))
    (h_local : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E),
      𝒢 V E G → Nonempty E → G.Loopless → (∀ v, G.degree v = 0 ∨ 4 ≤ G.degree v) →
      ∀ f : {f : E → A // G.IsIFlow I f}, ∃ f' : {f : E → A // G.IsIFlow I f},
        G.HasBalancedPair f'.1 ∧ (G.stepGraph I T).Reachable f f')
    (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E) (hG : 𝒢 V E G) :
    (G.stepGraph I T).Preconnected := by
  suffices H : ∀ n, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E),
      Fintype.card E = n → 𝒢 V E G → (G.stepGraph I T).Preconnected from H _ V E G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ _ G hn hG
  -- a loop: Lemma 3.1 and the induction hypothesis for `G - l`
  by_cases hloop : ∃ l, G.IsLoop l
  · obtain ⟨l, hl⟩ := hloop
    exact loop_preconnected hT0 hT1 hl
      (ih _ (hn ▸ card_deleteEdge_lt l) V _ (G.deleteEdge l) rfl (h_loop V E G l hG hl))
  have hGl : G.Loopless := fun e he => hloop ⟨e, he⟩
  -- the induction hypothesis for a splitting off
  have ihsplit : ∀ (v : V) (e e' : E), SplitData G v e e' → ((G.splitOff v e e').stepGraph I T).Preconnected :=
    fun v e e' hd => ih _ (hn ▸ card_splitOff_lt hd.ne) V _ (G.splitOff v e e') rfl
      (h_split V E G v e e' hG hGl hd.ne hd.at₁ hd.at₂)
  -- a vertex of degree 2: every flow is in `B(v; e, e')`
  by_cases hdeg2 : ∃ v, G.degree v = 2
  · obtain ⟨v, hv⟩ := hdeg2
    obtain ⟨e, e', hd, hbal⟩ := splitData_of_degree_two hGl hv
    intro f₁ f₂
    exact reachable_of_balanced hI hd (ihsplit v e e' hd) f₁ f₂ (hbal f₁.1 f₁.2.1) (hbal f₂.1 f₂.2.1)
  -- no edge: exactly one flow
  by_cases hE : IsEmpty E
  · intro f₁ f₂
    have : f₁ = f₂ := Subtype.ext (funext fun e => isEmptyElim e)
    rw [this]
  have hne : Nonempty E := not_isEmpty_iff.1 hE
  -- otherwise every degree is `0` or at least `4`, and (LOCAL) applies
  have hdeg : ∀ v, G.degree v = 0 ∨ 4 ≤ G.degree v := by
    intro v
    obtain ⟨k, hk⟩ := h_even V E G hG v
    have : G.degree v ≠ 2 := fun h => hdeg2 ⟨v, h⟩
    omega
  obtain ⟨a, haI, h2a⟩ := hT2
  obtain ⟨D₀, hD₀⟩ := exists_eulerOrient (h_even V E G hG)
  let c₀ : {f // G.IsIFlow I f} := ⟨_, isIFlow_constFlow hI hD₀ haI⟩
  -- every flow with a balanced pair is joined to `c₀` (tex l.312-318)
  have hbal : ∀ f : {f // G.IsIFlow I f}, G.HasBalancedPair f.1 → (G.stepGraph I T).Reachable f c₀ := by
    intro f ⟨v, hv⟩
    obtain ⟨e, e', hd, hfb⟩ := splitData_of_balanced hGl hv
    obtain ⟨D, hD, hDb⟩ := exists_eulerOrient_balanced hd (h_even V E G hG) a
    exact (reachable_of_balanced hI hd (ihsplit v e e' hd) f ⟨_, isIFlow_constFlow hI hD haI⟩ hfb hDb).trans
      (reachable_constFlow hI hT0 hTneg haI h2a hD hD₀)
  have hall : ∀ f : {f // G.IsIFlow I f}, (G.stepGraph I T).Reachable f c₀ := by
    intro f
    obtain ⟨f', hf'b, hff'⟩ := h_local V E G hG hne hGl hdeg f
    exact hff'.trans (hbal f' hf'b)
  intro f₁ f₂
  exact (hall f₁).trans (hall f₂).symm

/-! ### (T1) for chains of residues -/

/-- A chain of residues `n, n ± 1, …` inside `[lo, hi]` joins any two of them by steps `±1`. -/
theorem zmod_chain {p : ℕ} {I T : Set (ZMod p)} (h1 : (1 : ZMod p) ∈ T) (hm1 : (-1 : ZMod p) ∈ T) {lo hi : ℕ}
    (hI : ∀ n, lo ≤ n → n ≤ hi → (n : ZMod p) ∈ I) {n₁ n₂ : ℕ} (h₁ : lo ≤ n₁ ∧ n₁ ≤ hi)
    (h₂ : lo ≤ n₂ ∧ n₂ ≤ hi) :
    Relation.ReflTransGen (fun x y : ZMod p => y ∈ I ∧ y - x ∈ T) (n₁ : ZMod p) (n₂ : ZMod p) := by
  have up : ∀ n k, lo ≤ n → n + k ≤ hi →
      Relation.ReflTransGen (fun x y : ZMod p => y ∈ I ∧ y - x ∈ T) (n : ZMod p) ((n + k : ℕ) : ZMod p) := by
    intro n k hn hk
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine (ih (by omega)).tail ⟨hI _ (by omega) hk, ?_⟩
      push_cast; ring_nf; exact h1
  have down : ∀ n k, lo ≤ n → n + k ≤ hi →
      Relation.ReflTransGen (fun x y : ZMod p => y ∈ I ∧ y - x ∈ T) ((n + k : ℕ) : ZMod p) (n : ZMod p) := by
    intro n k hn hk
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine Relation.ReflTransGen.head ⟨hI _ (by omega) (by omega), ?_⟩ (ih (by omega))
      push_cast; ring_nf; exact hm1
  rcases le_total n₁ n₂ with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact up n₁ k h₁.1 h₂.2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact down n₂ k h₂.1 h₁.2

end EulerFlow

-- ==== EulerFlow.Reduction.Paper3
/-
EulerFlow/Reduction/Paper3.lean — the Section 3 claims of the paper in exactly the Statements types: (T1)/(T2)
for `A ∖ {0}` and for `{±1, ±2}` (tex l.219-220), Lemma 3.1, Proposition 3.4; and Lemma 9.3 (tex l.735-769) as
the instance of the same engine for `(p,q)`-flows, with the Section 9 facts on `I` and `T` as hypotheses
(they are the claims `sec9_I_props`, `sec9_T_props`).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open MGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Section 3 (tex l.219): (T1) and (T2) hold for `T = A ∖ {0}`, exactly the Statements type. -/
theorem sec3_T_nonzero_proved (A : Type) [AddCommGroup A] [Nontrivial A] :
    CondT1 ({x | x ≠ 0} : Set A) ∧ CondT2 ({x | x ≠ 0} : Set A) := by
  refine ⟨fun a b _ hb => ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hb, sub_ne_zero.2 (Ne.symm hab)⟩
  · obtain ⟨a, ha⟩ := exists_ne (0 : A)
    by_cases h2 : 2 • a = 0
    · exact ⟨a, ha, Or.inl h2⟩
    · exact ⟨a, ha, Or.inr h2⟩

/-- Section 3 (tex l.219-220): (T1) and (T2) hold for `ℤ_m`, `m ≥ 3`, `T = {1, -1, 2, -2}` (the chain
`1, 2, …, m-1`, and `a = 1`), exactly the Statements type. -/
theorem sec3_T_cyc_proved (m : ℕ) (hm : 3 ≤ m) :
    CondT1 (Tcyc m) ∧ CondT2 (Tcyc m) ∧ (0 : ZMod m) ∉ Tcyc m ∧ ∀ t ∈ Tcyc m, -t ∈ Tcyc m := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hI : ∀ n, 1 ≤ n → n ≤ m - 1 → (n : ZMod m) ∈ ({x | x ≠ 0} : Set (ZMod m)) := by
    intro n h1 h2 h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  have hval : ∀ a : ZMod m, a ≠ 0 → 1 ≤ a.val ∧ a.val ≤ m - 1 := by
    intro a ha
    have h1 : a.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero a).1 h)
    have h2 := ZMod.val_lt a
    omega
  have h2 : (2 : ZMod m) ≠ 0 := by
    have := hI 2 (by norm_num) (by omega)
    simpa using this
  refine ⟨fun a b ha hb => ?_, ⟨1, one_ne_zero, Or.inr (by simp [Tcyc])⟩, ?_, ?_⟩
  · have := zmod_chain (I := {x | x ≠ 0}) (T := Tcyc m) (by simp [Tcyc]) (by simp [Tcyc]) hI (hval a ha) (hval b hb)
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  · simp only [Tcyc, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, zero_eq_neg]
    exact ⟨(one_ne_zero).symm, one_ne_zero, h2.symm, h2⟩
  · intro t ht
    simp only [Tcyc, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    rcases ht with rfl | rfl | rfl | rfl <;> simp

omit [Fintype V] in
/-- Lemma 3.1 (loops, tex l.222-232), exactly the Statements type. -/
theorem lem_3_1_proved {A : Type} [AddCommGroup A] (T : Set A) (hT0 : (0 : A) ∉ T) (_hTneg : ∀ t ∈ T, -t ∈ T)
    (hT1 : CondT1 T) (G : MGraph V E) (l : E) (hl : G.IsLoop l)
    (h : ((G.deleteEdge l).tStepGraph T).Preconnected) : (G.tStepGraph T).Preconnected :=
  loop_preconnected (I := {x | x ≠ 0}) hT0 hT1 hl h

/-- Proposition 3.4 (the reduction, tex l.294-319), exactly the Statements type. -/
theorem prop_3_4_proved {A : Type} [AddCommGroup A] (T : Set A) (hT0 : (0 : A) ∉ T) (hTneg : ∀ t ∈ T, -t ∈ T)
    (hT1 : CondT1 T) (hT2 : CondT2 T)
    (𝒢 : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E], MGraph V E → Prop)
    (h_even : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E),
      𝒢 V E G → G.IsEven)
    (h_loop : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E) (l : E),
      𝒢 V E G → G.IsLoop l → 𝒢 V {x : E // x ≠ l} (G.deleteEdge l))
    (h_split : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E)
      (v : V) (e e' : E), 𝒢 V E G → G.Loopless → e ≠ e' → G.IsAt e v → G.IsAt e' v →
      𝒢 V (Option {x : E // x ≠ e ∧ x ≠ e'}) (G.splitOff v e e'))
    (h_local : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E),
      𝒢 V E G → Nonempty E → G.Loopless → (∀ v, G.degree v = 0 ∨ 4 ≤ G.degree v) →
      ∀ f : {f : E → A // G.IsNZFlow f}, ∃ f' : {f : E → A // G.IsNZFlow f},
        G.HasBalancedPair f'.1 ∧ (G.tStepGraph T).Reachable f f')
    (G : MGraph V E) (hG : 𝒢 V E G) : (G.tStepGraph T).Preconnected := by
  obtain ⟨a, ha, h2a⟩ := hT2
  exact reduction_preconnected (I := {x | x ≠ 0}) nonzero_neg hT0 hTneg hT1 ⟨a, ha, h2a⟩ 𝒢 h_even h_loop h_split
    h_local V E G hG

end EulerFlow

-- ==== EulerFlow.Sec4.Local
/-
EulerFlow/Sec4/Local.lean — the local step for every group on graphs with all degrees 0 or 4 (Section 4):
Lemma 4.3 (Case 1 / Case 2 and the step (∗)), with the algebraic facts on parts taken as hypotheses (proved in
Sec4/Decomp.lean).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow.MGraph.Sec4

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {G : MGraph V E}


/-! ### Flows: linearity, Kirchhoff (eq. 2.1) -/

theorem isFlow_add {A : Type} [AddCommGroup A] {x y : E → A} (hx : G.IsFlow x) (hy : G.IsFlow y) :
    G.IsFlow (x + y) := by
  intro v; simp only [Pi.add_apply, Finset.sum_add_distrib, hx v, hy v]

theorem isFlow_chi_smul {A : Type} [AddCommGroup A] (Q : G.DirCycle) (t : A) :
    G.IsFlow (fun e => Q.chi e • t) := by
  intro v
  have h := Q.isFlow_chi v
  simp only [← Finset.sum_smul, h]

theorem isFlow_step {A : Type} [AddCommGroup A] {f : E → A} (hf : G.IsFlow f) (Q : G.DirCycle) (t : A) :
    G.IsFlow (f + fun e => Q.chi e • t) := isFlow_add hf (isFlow_chi_smul Q t)

/-- A step from a nowhere-zero flow is a nowhere-zero flow iff every dart value along `Q`, plus `t`, is non-zero. -/
theorem isNZFlow_step_iff {A : Type} [AddCommGroup A] {f : E → A} (hf : G.IsNZFlow f) (Q : G.DirCycle) (t : A) :
    G.IsNZFlow (f + fun e => Q.chi e • t) ↔ ∀ d ∈ Q.darts, dirVal f d + t ≠ 0 := by
  constructor
  · intro h
    exact ((Q.ne_zero_step_iff f t).mp h.2).2
  · intro h
    exact ⟨isFlow_step hf.1 Q t, (Q.ne_zero_step_iff f t).mpr ⟨fun e _ => hf.2 e, h⟩⟩

/-- Kirchhoff in outward values (eq. 2.1, tex l.157-159): the outward values at a vertex sum to `0`. -/
theorem kirchhoff [Fintype V] {A : Type} [AddCommGroup A] {f : E → A} (hf : G.IsFlow f) (v : V) :
    ∑ i ∈ univ.filter (fun i : E × Bool => G.endVertex i = v), dirVal f i = 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, endVertex, dirVal]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have h := hf v
  rw [Finset.sum_filter, Finset.sum_filter] at h
  rw [Finset.sum_add_distrib]
  have : ∑ x : E, (if G.tgt x = v then -f x else 0) = -∑ x : E, (if G.tgt x = v then f x else 0) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext x; split_ifs <;> simp
  rw [this, h]; abel

/-! ### The four ends at a vertex of degree 4 -/

/-- At a vertex of degree `4`, two given different ends `i₁, i₂` are completed by two more ends `i₃, i₄`, all four
different, and `y₁ + y₂ + y₃ + y₄ = 0`. -/
theorem four_ends [Fintype V] {A : Type} [AddCommGroup A] {f : E → A} (hf : G.IsFlow f) {v : V}
    (hdeg : G.degree v = 4) {i₁ i₂ : E × Bool} (h₁ : G.endVertex i₁ = v) (h₂ : G.endVertex i₂ = v)
    (h₁₂ : i₁ ≠ i₂) :
    ∃ i₃ i₄ : E × Bool, G.endVertex i₃ = v ∧ G.endVertex i₄ = v ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ i₄ ≠ i₁ ∧ i₄ ≠ i₂ ∧
      i₃ ≠ i₄ ∧ dirVal f i₁ + dirVal f i₂ + dirVal f i₃ + dirVal f i₄ = 0 := by
  set F := univ.filter (fun i : E × Bool => G.endVertex i = v) with hF
  have hcard : F.card = 4 := hdeg
  have m₁ : i₁ ∈ F := by simp [hF, h₁]
  have m₂ : i₂ ∈ (F.erase i₁) := by simp [hF, h₂, Ne.symm h₁₂]
  have hc2 : ((F.erase i₁).erase i₂).card = 2 := by
    rw [Finset.card_erase_of_mem m₂, Finset.card_erase_of_mem m₁, hcard]
  obtain ⟨i₃, i₄, h34, hset⟩ := Finset.card_eq_two.mp hc2
  have m₃ : i₃ ∈ (F.erase i₁).erase i₂ := by rw [hset]; simp
  have m₄ : i₄ ∈ (F.erase i₁).erase i₂ := by rw [hset]; simp
  simp only [Finset.mem_erase, hF, Finset.mem_filter, Finset.mem_univ, true_and] at m₃ m₄
  refine ⟨i₃, i₄, m₃.2.2, m₄.2.2, m₃.2.1, m₃.1, m₄.2.1, m₄.1, h34, ?_⟩
  have hFeq : F = insert i₁ (insert i₂ {i₃, i₄}) := by
    rw [← hset, Finset.insert_erase m₂, Finset.insert_erase m₁]
  have hk := kirchhoff hf v
  rw [← hF, hFeq, Finset.sum_insert (by simp [h₁₂, m₃.2.1.symm, m₄.2.1.symm]),
    Finset.sum_insert (by simp [m₃.1.symm, m₄.1.symm]), Finset.sum_pair h34] at hk
  rw [← hk]; abel

/-! ### The step (∗) of Lemma 4.3 (tex l.363-372) -/

/-- (∗): `Q` leaves `v` by the dart `d` (end 2) and enters `v` by the dart `d'` (end 1 = `(d'.1, !d'.2)`); `i, j`
are the other two ends at `v`, with `y₁ + y₂ + y_i + y_j = 0`; `f` has no balanced pair. If `-(y₁ + y_i)` is not the
value along `Q` of a dart of `Q` other than `d, d'`, then `f + (y₁ + y_i) χ_Q` is a flow with a balanced pair. -/
theorem star {A : Type} [AddCommGroup A] {f : E → A} (hf : G.IsNZFlow f) (hnb : ¬ G.HasBalancedPair f)
    (Q : G.DirCycle) {v : V} {d d' i j : E × Bool} (hd : d ∈ Q.darts) (hd' : d' ∈ Q.darts)
    (hdv : G.dartTail d = v) (hd'v : G.dartHead d' = v) (hiv : G.endVertex i = v)
    (hid : i ≠ d) (hid' : i ≠ (d'.1, !d'.2))
    (hsum : dirVal f (d'.1, !d'.2) + dirVal f d + dirVal f i + dirVal f j = 0)
    (hfree : ∀ d'' ∈ Q.darts, d'' ≠ d → d'' ≠ d' → dirVal f d'' ≠ -(dirVal f (d'.1, !d'.2) + dirVal f i)) :
    ∃ t : A, t ≠ 0 ∧ G.IsNZFlow (f + fun e => Q.chi e • t) ∧
      G.HasBalancedPair (f + fun e => Q.chi e • t) := by
  set y₁ := dirVal f (d'.1, !d'.2) with hy₁
  set t := y₁ + dirVal f i with ht
  have he1v : G.endVertex (d'.1, !d'.2) = v := by rw [endVertex_flip]; exact hd'v
  -- t ≠ 0: the ends 1 and i are not a balanced pair
  have ht0 : t ≠ 0 := by
    intro h0
    exact hnb ⟨v, (d'.1, !d'.2), i, Ne.symm hid', he1v, hiv, h0⟩
  have hnz : ∀ k, dirVal f k ≠ 0 := fun k => by rw [Ne, dirVal_eq_zero_iff]; exact hf.2 k.1
  refine ⟨t, ht0, ?_, ?_⟩
  · rw [isNZFlow_step_iff hf]
    intro d'' hd''
    by_cases h1 : d'' = d
    · rw [h1]
      -- y₂ + t = -y_j
      have : dirVal f d + t = -dirVal f j := by
        rw [ht, eq_neg_iff_add_eq_zero, ← hsum]; abel
      rw [this, neg_ne_zero]; exact hnz j
    · by_cases h2 : d'' = d'
      · rw [h2]
        -- the value along d' is -y₁, so the new value is y_i
        have : dirVal f d' + t = dirVal f i := by
          rw [ht, hy₁, dirVal_flip]; abel
        rw [this]; exact hnz i
      · intro h0
        exact hfree d'' hd'' h1 h2 (eq_neg_of_add_eq_zero_left h0)
  · -- the ends 1 and i are a balanced pair of the new flow
    have hoff := Q.other_end_not_mem hd hd' hdv hd'v hiv hid hid'
    refine ⟨v, (d'.1, !d'.2), i, Ne.symm hid', he1v, hiv, ?_⟩
    rw [Q.dirVal_step_flip f t hd', Q.dirVal_step_off f t hoff.1 hoff.2, ht]
    abel

end EulerFlow.MGraph.Sec4

-- ==== EulerFlow.Sec4.Bstar
/-
EulerFlow/Sec4/Bstar.lean — Lemma 4.3 (tex l.357-389): Case 1 (two neighbouring edges of Q of different colours) and
Case 2 (all edges of Q of one colour), each finished by the step (∗) of Sec4/Local.lean. The two facts on parts
of a cyclic decomposition are hypotheses here (`ColourUnique`, `SmallSumEq`; proved in Sec4/Decomp.lean).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow.MGraph.Sec4

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : MGraph V E}
variable {A : Type} [AddCommGroup A]


/-- The colour of a small element is unique. -/
def ColourUnique (D : CyclicDecomp A) : Prop :=
  ∀ (x : A) (k j : Fin D.r), (x = D.s k ∨ x = -D.s k) → (x = D.s j ∨ x = -D.s j) → k = j

/-- Lemma 4.3 Case 1, algebra (tex l.377-381). -/
def SmallSumEq (D : CyclicDecomp A) : Prop :=
  ∀ (t₃ t₄ a b : A) (i j : Fin D.r), t₃ ∈ D.S → t₄ ∈ D.S → (a = D.s i ∨ a = -D.s i) →
    (b = D.s j ∨ b = -D.s j) → i ≠ j → t₃ + t₄ = a - b → t₃ = a ∨ t₄ = a

theorem S_neg (D : CyclicDecomp A) {x : A} (hx : x ∈ D.S) : -x ∈ D.S := by
  obtain ⟨k, hk | hk⟩ := hx
  · exact ⟨k, Or.inr (by rw [hk])⟩
  · exact ⟨k, Or.inl (by rw [hk, neg_neg])⟩

theorem pm_dirVal {s : A} (f : E → A) (d : E × Bool) (h : f d.1 = s ∨ f d.1 = -s) :
    dirVal f d = s ∨ dirVal f d = -s := by
  unfold dirVal; split_ifs
  · rcases h with h | h <;> simp [h]
  · exact h

theorem dirVal_mem_S (D : CyclicDecomp A) (f : E → A) (d : E × Bool) (h : f d.1 ∈ D.S) : dirVal f d ∈ D.S := by
  unfold dirVal; split_ifs
  · exact S_neg D h
  · exact h

/-- The set-up at a vertex `v = tail d` of `Q` entered by `d'`: two more ends `i₃, i₄` and Kirchhoff. -/
theorem setup (hG : G.Loopless) (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 4) {f : E → A}
    (hf : G.IsNZFlow f) (Q : G.DirCycle) {d d' : E × Bool} (hd : d ∈ Q.darts) (hd' : d' ∈ Q.darts)
    (hcons : G.dartHead d' = G.dartTail d) :
    ∃ i₃ i₄ : E × Bool, G.endVertex i₃ = G.dartTail d ∧ G.endVertex i₄ = G.dartTail d ∧
      i₃ ≠ d ∧ i₃ ≠ (d'.1, !d'.2) ∧ i₄ ≠ d ∧ i₄ ≠ (d'.1, !d'.2) ∧
      dirVal f (d'.1, !d'.2) + dirVal f d + dirVal f i₃ + dirVal f i₄ = 0 := by
  have h1 : G.endVertex (d'.1, !d'.2) = G.dartTail d := by rw [endVertex_flip]; exact hcons
  have h2 : G.endVertex d = G.dartTail d := rfl
  have h12 : (d'.1, !d'.2) ≠ d := by
    intro h; exact Q.flip_not_mem hd' (h ▸ hd)
  have hdeg4 : G.degree (G.dartTail d) = 4 := by
    rcases hdeg (G.dartTail d) with h0 | h4
    · exfalso
      have : d ∈ univ.filter (fun i : E × Bool => G.endVertex i = G.dartTail d) := by simp [h2]
      have hpos := Finset.card_pos.mpr ⟨d, this⟩
      unfold degree at h0; omega
    · exact h4
  obtain ⟨i₃, i₄, h3, h4, h31, h32, h41, h42, -, hsum⟩ := four_ends hf.1 hdeg4 h1 h2 h12
  exact ⟨i₃, i₄, h3, h4, h32, h31, h42, h41, hsum⟩

/-- Lemma 4.3, Case 1 (tex l.376-382): at a vertex where two neighbouring edges of `Q` have different colours. -/
theorem case1 (D : CyclicDecomp A) (hss : SmallSumEq D) (hG : G.Loopless)
    (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 4) {f : E → A} (hf : G.IsNZFlow f)
    (hnb : ¬ G.HasBalancedPair f) (Q : G.DirCycle) (hQ : ∀ d ∈ Q.darts, f d.1 ∈ D.S)
    {d d' : E × Bool} (hd : d ∈ Q.darts) (hd' : d' ∈ Q.darts) (hcons : G.dartHead d' = G.dartTail d)
    {i j : Fin D.r} (hi : f d'.1 = D.s i ∨ f d'.1 = -D.s i) (hj : f d.1 = D.s j ∨ f d.1 = -D.s j) (hij : i ≠ j) :
    ∃ t : A, t ≠ 0 ∧ G.IsNZFlow (f + fun e => Q.chi e • t) ∧ G.HasBalancedPair (f + fun e => Q.chi e • t) := by
  obtain ⟨i₃, i₄, h3, h4, h3d, h3d', h4d, h4d', hsum⟩ := setup hG hdeg hf Q hd hd' hcons
  have hai : dirVal f (d'.1, !d'.2) = D.s i ∨ dirVal f (d'.1, !d'.2) = -D.s i := by
    rw [dirVal_flip]
    rcases pm_dirVal f d' hi with h | h <;> simp [h]
  have hbj := pm_dirVal f d hj
  have hnz : ∀ k, dirVal f k ≠ 0 := fun k => by rw [Ne, dirVal_eq_zero_iff]; exact hf.2 k.1
  have h4eq : dirVal f i₄ = -(dirVal f (d'.1, !d'.2) + dirVal f d + dirVal f i₃) :=
    eq_neg_of_add_eq_zero_right hsum
  -- t₃ or t₄ is not small
  have hnot : dirVal f (d'.1, !d'.2) + dirVal f i₃ ∉ D.S ∨ dirVal f (d'.1, !d'.2) + dirVal f i₄ ∉ D.S := by
    by_contra hc
    push Not at hc
    have hs : (dirVal f (d'.1, !d'.2) + dirVal f i₃) + (dirVal f (d'.1, !d'.2) + dirVal f i₄) =
        dirVal f (d'.1, !d'.2) - dirVal f d := by
      rw [h4eq]; abel
    rcases hss _ _ _ _ i j hc.1 hc.2 hai hbj hij hs with h | h
    · exact hnz i₃ (by simpa using h)
    · exact hnz i₄ (by simpa using h)
  rcases hnot with h | h
  · refine star hf hnb Q hd hd' rfl hcons h3 h3d h3d' hsum ?_
    intro d'' hd'' _ _ heq
    exact h (by have := S_neg D (dirVal_mem_S D f d'' (hQ d'' hd'')); rw [heq, neg_neg] at this; exact this)
  · refine star (j := i₃) hf hnb Q hd hd' rfl hcons h4 h4d h4d' (by rw [h4eq]; abel) ?_
    intro d'' hd'' _ _ heq
    exact h (by have := S_neg D (dirVal_mem_S D f d'' (hQ d'' hd'')); rw [heq, neg_neg] at this; exact this)

/-- Lemma 4.3, Case 2 (tex l.384-388): all edges of `Q` have one colour `k`. -/
theorem case2 (D : CyclicDecomp A) (hG : G.Loopless)
    (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 4) {f : E → A} (hf : G.IsNZFlow f)
    (hnb : ¬ G.HasBalancedPair f) (Q : G.DirCycle) {k : Fin D.r}
    (hk : ∀ d ∈ Q.darts, f d.1 = D.s k ∨ f d.1 = -D.s k) :
    ∃ t : A, t ≠ 0 ∧ G.IsNZFlow (f + fun e => Q.chi e • t) ∧ G.HasBalancedPair (f + fun e => Q.chi e • t) := by
  have hd : Q.darts.head Q.ne_nil ∈ Q.darts := List.head_mem _
  obtain ⟨d', hd', hcons⟩ := Q.exists_enter hd
  obtain ⟨i₃, i₄, h3, h4, h3d, h3d', h4d, h4d', hsum⟩ := setup hG hdeg hf Q hd hd' hcons
  have hnz : ∀ k, dirVal f k ≠ 0 := fun k => by rw [Ne, dirVal_eq_zero_iff]; exact hf.2 k.1
  have hak : dirVal f (d'.1, !d'.2) = D.s k ∨ dirVal f (d'.1, !d'.2) = -D.s k := by
    rw [dirVal_flip]
    rcases pm_dirVal f d' (hk d' hd') with h | h <;> simp [h]
  have hbk := pm_dirVal f _ (hk _ hd)
  -- the ends 1 and 2 are not a balanced pair, so y₁ = y₂
  have hab0 : dirVal f (d'.1, !d'.2) + dirVal f (Q.darts.head Q.ne_nil) ≠ 0 := by
    intro h0
    have h1 : G.endVertex (d'.1, !d'.2) = G.dartTail (Q.darts.head Q.ne_nil) := by
      rw [endVertex_flip]; exact hcons
    have h12 : (d'.1, !d'.2) ≠ Q.darts.head Q.ne_nil := by intro h; exact Q.flip_not_mem hd' (h ▸ hd)
    exact hnb ⟨_, _, _, h12, h1, rfl, h0⟩
  have hab : dirVal f (Q.darts.head Q.ne_nil) = dirVal f (d'.1, !d'.2) := by
    rcases hak with h1 | h1 <;> rcases hbk with h2 | h2
    · rw [h1, h2]
    · exact absurd (by rw [h1, h2, add_neg_cancel]) hab0
    · exact absurd (by rw [h1, h2, neg_add_cancel]) hab0
    · rw [h1, h2]
  have h4eq : dirVal f i₄ = -(dirVal f (d'.1, !d'.2) + dirVal f (Q.darts.head Q.ne_nil) + dirVal f i₃) :=
    eq_neg_of_add_eq_zero_right hsum
  refine star hf hnb Q hd hd' rfl hcons h3 h3d h3d' hsum ?_
  intro d'' hd'' _ _ heq
  -- the value along d'' is ±s_k = ±y₁, and -(y₁ + y₃) is neither y₁ nor -y₁
  have hd''k := pm_dirVal f d'' (hk d'' hd'')
  have hpm : dirVal f d'' = dirVal f (d'.1, !d'.2) ∨ dirVal f d'' = -dirVal f (d'.1, !d'.2) := by
    rcases hak with h1 | h1 <;> rcases hd''k with h2 | h2 <;> simp [h1, h2]
  rcases hpm with h | h
  · -- -(y₁ + y₃) = y₁: then y₄ = 0
    apply hnz i₄
    have e : -(dirVal f (d'.1, !d'.2) + dirVal f i₃) = dirVal f (d'.1, !d'.2) := heq.symm.trans h
    have e' := eq_neg_iff_add_eq_zero.mp (neg_eq_iff_eq_neg.mp e)
    rw [h4eq, hab]
    rw [← neg_zero, ← e']; abel
  · -- -(y₁ + y₃) = -y₁: then y₃ = 0
    apply hnz i₃
    have := heq.symm.trans h
    rw [neg_inj] at this
    simpa using this

end EulerFlow.MGraph.Sec4

-- ==== EulerFlow.Sec4.Decomp
/-
EulerFlow/Sec4/Decomp.lean — Section 4 opening (tex l.321-332): every finite abelian group has a cyclic
decomposition, the properties of the small set `S`, and helper lemmas on parts and colours.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

namespace CyclicDecomp

variable {A : Type} [AddCommGroup A] (D : CyclicDecomp A)

/-- Two decompositions into parts with the same sum are equal (uniqueness of the parts). -/
theorem parts_ext {c c' : Fin D.r → A} (hc : ∀ k, c k ∈ AddSubgroup.zmultiples (D.s k))
    (hc' : ∀ k, c' k ∈ AddSubgroup.zmultiples (D.s k)) (h : ∑ k, c k = ∑ k, c' k) : c = c' :=
  (D.parts_unique (∑ k, c' k)).unique ⟨hc, h⟩ ⟨hc', rfl⟩

/-- A one-part decomposition: `x ∈ ⟨s_k⟩` placed at the index `k`. -/
theorem single_mem {k : Fin D.r} {x : A} (hx : x ∈ AddSubgroup.zmultiples (D.s k)) (l : Fin D.r) :
    (Pi.single k x : Fin D.r → A) l ∈ AddSubgroup.zmultiples (D.s l) := by
  by_cases h : l = k
  · subst h; simpa using hx
  · simp [h]

/-- `±s_k ∈ ⟨s_k⟩`. -/
theorem pm_mem {k : Fin D.r} {x : A} (hx : x = D.s k ∨ x = -D.s k) :
    x ∈ AddSubgroup.zmultiples (D.s k) := by
  rcases hx with rfl | rfl
  · exact AddSubgroup.mem_zmultiples _
  · exact (AddSubgroup.zmultiples _).neg_mem (AddSubgroup.mem_zmultiples _)

/-- `±s_k ≠ 0`. -/
theorem pm_ne_zero {k : Fin D.r} {x : A} (hx : x = D.s k ∨ x = -D.s k) : x ≠ 0 := by
  rcases hx with rfl | rfl
  · exact D.s_ne k
  · exact neg_ne_zero.mpr (D.s_ne k)

/-- The groups `⟨s_k⟩` and `⟨s_j⟩`, `k ≠ j`, meet only in `0`. -/
theorem eq_zero_of_mem_mem {k j : Fin D.r} (hkj : k ≠ j) {x : A}
    (hk : x ∈ AddSubgroup.zmultiples (D.s k)) (hj : x ∈ AddSubgroup.zmultiples (D.s j)) : x = 0 := by
  have h := D.parts_ext (D.single_mem hk) (D.single_mem hj) (by simp)
  have := congrFun h k
  simpa [Pi.single_apply, hkj] using this

theorem colour_unique (D : CyclicDecomp A) {x : A} {k j : Fin D.r} (hk : x = D.s k ∨ x = -D.s k)
    (hj : x = D.s j ∨ x = -D.s j) : k = j := by
  by_contra hkj
  exact D.pm_ne_zero hk (D.eq_zero_of_mem_mem hkj (D.pm_mem hk) (D.pm_mem hj))

theorem small_sum_eq (D : CyclicDecomp A) {t₃ t₄ a b : A} (h₃ : t₃ ∈ D.S) (h₄ : t₄ ∈ D.S) {i j : Fin D.r}
    (ha : a = D.s i ∨ a = -D.s i) (hb : b = D.s j ∨ b = -D.s j) (hij : i ≠ j) (h : t₃ + t₄ = a - b) :
    t₃ = a ∨ t₄ = a := by
  classical
  obtain ⟨k₃, hk₃⟩ := h₃
  obtain ⟨k₄, hk₄⟩ := h₄
  have hb' : -b ∈ AddSubgroup.zmultiples (D.s j) := (AddSubgroup.zmultiples _).neg_mem (D.pm_mem hb)
  have hpart := D.parts_ext
    (c := fun l => (Pi.single k₃ t₃ : Fin D.r → A) l + (Pi.single k₄ t₄ : Fin D.r → A) l)
    (c' := fun l => (Pi.single i a : Fin D.r → A) l + (Pi.single j (-b) : Fin D.r → A) l)
    (fun l => add_mem (D.single_mem (D.pm_mem hk₃) l) (D.single_mem (D.pm_mem hk₄) l))
    (fun l => add_mem (D.single_mem (D.pm_mem ha) l) (D.single_mem hb' l))
    (by simp [Finset.sum_add_distrib, h, sub_eq_add_neg])
  have hi := congrFun hpart i
  have hj := congrFun hpart j
  have hji : j ≠ i := Ne.symm hij
  have ha0 := D.pm_ne_zero ha
  have hb0 := D.pm_ne_zero hb
  by_cases h3 : i = k₃ <;> by_cases h4 : i = k₄
  · subst h3; subst h4
    simp [hji] at hj
    exact absurd hj hb0
  · subst h3
    left; simpa [hji, h4] using hi
  · subst h4
    right; simpa [hji, h3] using hi
  · simp [hji, h3, h4] at hi
    exact absurd hi.symm ha0

theorem closure_S_eq_closure_submonoid (D : CyclicDecomp A) : ((AddSubgroup.closure D.S : Set A)) =
    (AddSubmonoid.closure D.S : Set A) := by
  have hneg : -D.S = D.S := by
    ext x
    simp only [Set.mem_neg, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, Or.inr (neg_eq_iff_eq_neg.mp hk)⟩
      · exact ⟨k, Or.inl (neg_eq_iff_eq_neg.mp hk |>.trans (neg_neg _))⟩
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, Or.inr (by rw [hk])⟩
      · exact ⟨k, Or.inl (by rw [hk, neg_neg])⟩
  have := AddSubgroup.closure_toAddSubmonoid D.S
  rw [hneg, Set.union_self] at this
  rw [← this]
  rfl

end CyclicDecomp

/-- Section 4 (tex l.329): `S = -S`, `0 ∉ S`, and `S` generates `A`. -/
theorem sec4_S_props_proved {A : Type} [AddCommGroup A] (D : CyclicDecomp A) :
    (∀ x ∈ D.S, -x ∈ D.S) ∧ (0 : A) ∉ D.S ∧ AddSubgroup.closure D.S = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨k, hk | hk⟩
    · exact ⟨k, Or.inr (by rw [hk])⟩
    · exact ⟨k, Or.inl (by rw [hk, neg_neg])⟩
  · rintro ⟨k, hk⟩
    exact D.pm_ne_zero hk rfl
  · rw [eq_top_iff]
    intro a _
    obtain ⟨c, ⟨hc, hsum⟩, -⟩ := D.parts_unique a
    rw [← hsum]
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hc k)
    rw [← hz]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (show D.s k ∈ D.S from ⟨k, Or.inl rfl⟩)) z

/-! ### Existence of a cyclic decomposition -/

namespace CyclicDecomp

section Exists

variable {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] {n : ι → ℕ}

/-- In `Π i, ZMod (n i)`, every element of the `i`-th summand is an integer multiple of `Pi.single i 1`. -/
theorem piZMod_single_mem (i : ι) (x : ZMod (n i)) :
    (Pi.single i x : (i : ι) → ZMod (n i)) ∈ AddSubgroup.zmultiples (Pi.single i 1) := by
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(ZMod.cast x : ℤ), ?_⟩
  rw [← Pi.single_smul, zsmul_one, ZMod.intCast_zmod_cast]

/-- An integer multiple of `Pi.single i 1` vanishes off the index `i`. -/
theorem piZMod_apply_eq_zero {i i' : ι} (hii' : i' ≠ i) {y : (i : ι) → ZMod (n i)}
    (hy : y ∈ AddSubgroup.zmultiples (Pi.single i 1)) : y i' = 0 := by
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  simp [hii']

/-- The cyclic decomposition transported from `Π i, ZMod (n i)` along `φ`, indices enumerated by `σ`. -/
noncomputable def ofPiZMod [Fintype ι] (hn : ∀ i, 1 < n i) (φ : A ≃+ ((i : ι) → ZMod (n i))) {r : ℕ}
    (σ : ι ≃ Fin r) : CyclicDecomp A where
  r := r
  s k := φ.symm (Pi.single (σ.symm k) 1)
  s_ne k := by
    have : Fact (1 < n (σ.symm k)) := ⟨hn _⟩
    simp
  parts_unique a := by
    have hmem : ∀ {k : Fin r} {y : (i : ι) → ZMod (n i)},
        y ∈ AddSubgroup.zmultiples (Pi.single (σ.symm k) 1) →
        φ.symm y ∈ AddSubgroup.zmultiples (φ.symm (Pi.single (σ.symm k) 1)) := by
      intro k y hy
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, (map_zsmul φ.symm z _).symm⟩
    refine ⟨fun k => φ.symm (Pi.single (σ.symm k) (φ a (σ.symm k))),
      ⟨fun k => hmem (piZMod_single_mem _ _), ?_⟩, ?_⟩
    · rw [← map_sum, Equiv.sum_comp σ.symm (fun i => Pi.single i (φ a i)), Finset.univ_sum_single,
        AddEquiv.symm_apply_apply]
    · rintro c' ⟨hc', hsum⟩
      funext k
      have key : ∀ l, φ (c' l) ∈ AddSubgroup.zmultiples (Pi.single (σ.symm l) 1) := by
        intro l
        obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hc' l)
        exact AddSubgroup.mem_zmultiples_iff.mpr
          ⟨z, by rw [← hz, map_zsmul, AddEquiv.apply_symm_apply]⟩
      rw [AddEquiv.eq_symm_apply]
      funext i
      by_cases hi : i = σ.symm k
      · subst hi
        rw [Pi.single_eq_same, ← hsum, map_sum, Finset.sum_apply, Finset.sum_eq_single k]
        · intro l _ hl
          exact piZMod_apply_eq_zero (σ.symm.injective.ne (Ne.symm hl)) (key l)
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · rw [Pi.single_eq_of_ne hi]
        exact piZMod_apply_eq_zero hi (key k)

end Exists

end CyclicDecomp

/-- Section 4 (tex l.323-327): every finite abelian group is a direct sum of cyclic groups `⟨s_k⟩`, `s_k ≠ 0`. -/
theorem sec4_decomp_exists_proved (A : Type) [AddCommGroup A] [Fintype A] : Nonempty (CyclicDecomp A) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  exact ⟨CyclicDecomp.ofPiZMod hn (e.trans (DirectSum.addEquivProd _)) (Fintype.equivFin ι)⟩

end EulerFlow

-- ==== EulerFlow.Sec4.Prop44
/-
EulerFlow/Sec4/Prop44.lean — Section 4 of the paper: Lemma 4.1, Corollary 4.2, Lemma 4.3 (case choice), Prop. 4.4.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow.MGraph.Sec4

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : MGraph V E}
variable {A : Type} [AddCommGroup A]


/-! ### Lemma 4.3: choosing Case 1 or Case 2 -/

theorem lem_4_3_main [Fintype A] (D : CyclicDecomp A) (hG : G.Loopless)
    (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 4) (f : E → A) (hf : G.IsNZFlow f)
    (hnb : ¬ G.HasBalancedPair f) (Q : G.DirCycle) (hQ : ∀ d ∈ Q.darts, f d.1 ∈ D.S) :
    ∃ t : A, t ≠ 0 ∧ G.IsNZFlow (f + fun e => Q.chi e • t) ∧ G.HasBalancedPair (f + fun e => Q.chi e • t) := by
  have hss : SmallSumEq D := fun _ _ _ _ _ _ h3 h4 ha hb hij h => D.small_sum_eq h3 h4 ha hb hij h
  by_cases hcase : ∃ d ∈ Q.darts, ∃ d' ∈ Q.darts, G.dartHead d' = G.dartTail d ∧
      ∀ k : Fin D.r, ¬ ((f d.1 = D.s k ∨ f d.1 = -D.s k) ∧ (f d'.1 = D.s k ∨ f d'.1 = -D.s k))
  · obtain ⟨d, hd, d', hd', hcons, hnc⟩ := hcase
    obtain ⟨j, hj⟩ := hQ d hd
    obtain ⟨i, hi⟩ := hQ d' hd'
    have hij : i ≠ j := by
      rintro rfl
      exact hnc i ⟨hj, hi⟩
    exact case1 D hss hG hdeg hf hnb Q hQ hd hd' hcons hi hj hij
  · push Not at hcase
    obtain ⟨k, hk⟩ := hQ _ (List.head_mem Q.ne_nil)
    have hall : ∀ n (hn : n < Q.darts.length),
        f (Q.darts[n]).1 = D.s k ∨ f (Q.darts[n]).1 = -D.s k := by
      intro n
      induction n with
      | zero => intro hn; simpa [List.head_eq_getElem] using hk
      | succ n ih =>
        intro hn
        have hn' : n < Q.darts.length := by omega
        have hch := Q.chain.getElem n hn
        obtain ⟨k', hk'1, hk'2⟩ := hcase _ (List.getElem_mem hn) _ (List.getElem_mem hn') hch
        have hkk := D.colour_unique (ih hn') hk'2
        rw [hkk]; exact hk'1
    have hk' : ∀ d ∈ Q.darts, f d.1 = D.s k ∨ f d.1 = -D.s k := by
      intro d hd
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
      exact hall n hn
    exact case2 D hG hdeg hf hnb Q hk'

/-! ### Lemma 4.1 (tex l.334-346) -/

theorem dirVal_mem_S_iff (D : CyclicDecomp A) (f : E → A) (d : E × Bool) : dirVal f d ∈ D.S ↔ f d.1 ∈ D.S := by
  unfold dirVal; split_ifs
  · exact ⟨fun h => by simpa using S_neg D h, S_neg D⟩
  · exact Iff.rfl

theorem lem_4_1_main [Fintype A] (D : CyclicDecomp A) (f : E → A) (hf : G.IsNZFlow f) (Q : G.DirCycle)
    (hQ : ∀ d ∈ Q.darts, f d.1 ∉ D.S) :
    ∃ t : A, t ≠ 0 ∧ G.IsNZFlow (f + fun e => Q.chi e • t) ∧
      D.rho (f + fun e => Q.chi e • t) + 1 ≤ D.rho f := by
  classical
  set X : Set A := {x | ∃ d ∈ Q.darts, dirVal f d = x} with hX
  -- there are x ∈ X and s ∈ S with x - s ∉ X
  have hex : ∃ d ∈ Q.darts, ∃ s ∈ D.S, dirVal f d - s ∉ X := by
    by_contra hc
    push Not at hc
    have hadd : ∀ x ∈ X, ∀ s ∈ D.S, x + s ∈ X := by
      rintro x ⟨d, hd, rfl⟩ s hs
      simpa using hc d hd (-s) (S_neg D hs)
    have hcl : ∀ g ∈ AddSubmonoid.closure D.S, ∀ x ∈ X, x + g ∈ X := by
      intro g hg
      induction hg using AddSubmonoid.closure_induction with
      | mem s hs => exact fun x hx => hadd x hx s hs
      | zero => exact fun x hx => by simpa using hx
      | add g h _ _ ihg ihh => exact fun x hx => by simpa [add_assoc] using ihh _ (ihg x hx)
    have htop : ∀ g : A, g ∈ AddSubmonoid.closure D.S := by
      intro g
      have h1 : g ∈ (AddSubgroup.closure D.S : Set A) := by
        rw [(sec4_S_props_proved D).2.2]; trivial
      rw [D.closure_S_eq_closure_submonoid] at h1
      exact h1
    have hx0 : dirVal f (Q.darts.head Q.ne_nil) ∈ X := ⟨_, List.head_mem _, rfl⟩
    obtain ⟨d, _, hd0⟩ := hcl _ (htop (-dirVal f (Q.darts.head Q.ne_nil))) _ hx0
    rw [add_neg_cancel, dirVal_eq_zero_iff] at hd0
    exact hf.2 _ hd0
  obtain ⟨d₀, hd₀, s, hs, hxs⟩ := hex
  set t := s - dirVal f d₀ with ht
  have hxS : dirVal f d₀ ∉ D.S := by rw [dirVal_mem_S_iff]; exact hQ d₀ hd₀
  have ht0 : t ≠ 0 := by
    intro h0; rw [ht, sub_eq_zero] at h0; exact hxS (h0 ▸ hs)
  have hnz : G.IsNZFlow (f + fun e => Q.chi e • t) := by
    rw [isNZFlow_step_iff hf]
    intro d hd h0
    apply hxs
    refine ⟨d, hd, ?_⟩
    rw [ht] at h0
    rw [← sub_eq_zero, ← h0]; abel
  refine ⟨t, ht0, hnz, ?_⟩
  -- the non-small edges after the step: inside the old ones, minus the edge of d₀
  have hsub : {e | (f + fun e => Q.chi e • t) e ∉ D.S} ⊆ {e | f e ∉ D.S} \ {d₀.1} := by
    intro e he
    simp only [Set.mem_setOf_eq] at he
    by_cases hon : ∃ d ∈ Q.darts, d.1 = e
    · obtain ⟨d, hd, rfl⟩ := hon
      refine ⟨hQ d hd, ?_⟩
      intro hmem
      have hdd : d = d₀ := Q.eq_of_fst_eq hd hd₀ hmem
      subst hdd
      apply he
      rw [← dirVal_mem_S_iff, Q.dirVal_step_mem f t hd, ht]
      simpa using hs
    · push Not at hon
      have h0 := Q.chi_eq_zero hon
      refine ⟨by simpa [h0] using he, ?_⟩
      intro hmem
      exact hon d₀ hd₀ (Set.mem_singleton_iff.mp hmem).symm
  have hmem : d₀.1 ∈ {e | f e ∉ D.S} := hQ d₀ hd₀
  unfold CyclicDecomp.rho
  calc Set.ncard {e | (f + fun e => Q.chi e • t) e ∉ D.S} + 1
      ≤ Set.ncard ({e | f e ∉ D.S} \ {d₀.1}) + 1 := by
        have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
    _ = Set.ncard {e | f e ∉ D.S} := Set.ncard_sdiff_singleton_add_one hmem

/-! ### Corollary 4.2 (tex l.348-355) -/

theorem flowGraph_adj_of_step {f f' : {f : E → A // G.IsNZFlow f}} (Q : G.DirCycle) (t : A) (ht : t ≠ 0)
    (hne : f ≠ f') (h : f'.1 = f.1 + fun e => Q.chi e • t) : (G.flowGraph A).Adj f f' :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨Q, t, ht, ht, h⟩⟩

theorem cor_4_2_main [Fintype A] (D : CyclicDecomp A) (f : {f : E → A // G.IsNZFlow f}) :
    ∃ f' : {f : E → A // G.IsNZFlow f}, (∃ w : (G.flowGraph A).Walk f f', w.length ≤ D.rho f.1) ∧
      ∀ Q : G.DirCycle, ∃ d ∈ Q.darts, f'.1 d.1 ∈ D.S := by
  induction hn : D.rho f.1 using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hacyc : ∀ Q : G.DirCycle, ∃ d ∈ Q.darts, f.1 d.1 ∈ D.S
    · exact ⟨f, ⟨SimpleGraph.Walk.nil, by simp⟩, hacyc⟩
    · push Not at hacyc
      obtain ⟨Q, hQ⟩ := hacyc
      obtain ⟨t, ht0, hnz, hrho⟩ := lem_4_1_main D f.1 f.2 Q hQ
      have hlt : D.rho (f.1 + fun e => Q.chi e • t) < n := by omega
      obtain ⟨f', ⟨w, hw⟩, hf'⟩ := ih _ hlt ⟨_, hnz⟩ rfl
      have hne : f ≠ ⟨_, hnz⟩ := by
        intro h
        have := congrArg (fun g : {f : E → A // G.IsNZFlow f} => D.rho g.1) h
        simp only at this
        omega
      exact ⟨f', ⟨SimpleGraph.Walk.cons (flowGraph_adj_of_step Q t ht0 hne rfl) w, by simp; omega⟩, hf'⟩

/-! ### Proposition 4.4 (tex l.391-402) -/

/-- The degrees sum to twice the number of edges. -/
theorem sum_degree : ∑ v, G.degree v = 2 * Fintype.card E := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (E × Bool))) (t := (univ : Finset V))
    (f := G.endVertex) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h
  unfold degree
  rw [← h]; ring

theorem prop_4_4_main [Fintype A] (D : CyclicDecomp A) (hE : Nonempty E) (hG : G.Loopless)
    (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 4) (f : {f : E → A // G.IsNZFlow f}) :
    ∃ f' : {f : E → A // G.IsNZFlow f}, G.HasBalancedPair f'.1 ∧
      ∃ w : (G.flowGraph A).Walk f f', w.length ≤ D.rho f.1 + 1 := by
  classical
  obtain ⟨fs, ⟨w, hw⟩, hfs⟩ := cor_4_2_main D f
  by_cases hb : G.HasBalancedPair fs.1
  · exact ⟨fs, hb, w, by omega⟩
  -- the n vertices of degree 4 carry 2n edges; at most n - 1 are not small
  set W := univ.filter (fun v => G.degree v = 4) with hW
  have hend_deg : ∀ e, G.degree (G.src e) = 4 ∧ G.degree (G.tgt e) = 4 := by
    intro e
    have hpos : ∀ i : E × Bool, 0 < G.degree (G.endVertex i) := fun i =>
      Finset.card_pos.mpr ⟨i, by simp⟩
    have h1 := hpos (e, false)
    have h2 := hpos (e, true)
    simp only [endVertex, Bool.false_eq_true, ite_false, ite_true] at h1 h2
    refine ⟨?_, ?_⟩
    · rcases hdeg (G.src e) with h | h <;> omega
    · rcases hdeg (G.tgt e) with h | h <;> omega
  have hend : ∀ (S : Finset E), ∀ e ∈ S, G.src e ∈ W ∧ G.tgt e ∈ W := fun S e _ => by
    simp [hW, (hend_deg e).1, (hend_deg e).2]
  have hWne : W.Nonempty := by
    obtain ⟨e⟩ := hE; exact ⟨G.src e, by simp [hW, (hend_deg e).1]⟩
  have hcardE : Fintype.card E = 2 * W.card := by
    have h := sum_degree (G := G)
    have : ∑ v, G.degree v = ∑ v ∈ W, 4 := by
      rw [hW, Finset.sum_filter]; congr 1; ext v; rcases hdeg v with h | h <;> simp [h]
    rw [this, Finset.sum_const, smul_eq_mul] at h; omega
  set Sn := univ.filter (fun e => fs.1 e ∉ D.S)
  set Ss := univ.filter (fun e => fs.1 e ∈ D.S)
  have hSn : Sn.card < W.card := card_lt_of_acyclic Sn W hWne (hend Sn) (by
    intro Q hQ
    obtain ⟨d, hd, hds⟩ := hfs Q
    have := hQ d hd
    simp [Sn] at this
    exact this hds)
  have hsplit : Sn.card + Ss.card = Fintype.card E := by
    rw [add_comm, Finset.card_filter_add_card_filter_not]; rfl
  have hSsne : Ss.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q, hQ⟩ := exists_dirCycle_of_card_le Ss W hSsne (hend Ss) (by omega)
  have hQs : ∀ d ∈ Q.darts, fs.1 d.1 ∈ D.S := fun d hd => by simpa [Ss] using hQ d hd
  have hdeg' : ∀ v, G.degree v = 0 ∨ G.degree v = 4 := hdeg
  obtain ⟨t, ht0, hnz, hbal⟩ := lem_4_3_main D hG hdeg' fs.1 fs.2 hb Q hQs
  set f' : {f : E → A // G.IsNZFlow f} := ⟨_, hnz⟩
  have hne : fs ≠ f' := by
    intro h
    apply hb
    have : fs.1 = f'.1 := congrArg Subtype.val h
    rw [this]; exact hbal
  exact ⟨f', hbal, w.append (SimpleGraph.Walk.cons (flowGraph_adj_of_step Q t ht0 hne rfl) .nil),
    by simp; omega⟩

end EulerFlow.MGraph.Sec4

-- ==== EulerFlow.Reduction.Thm22
/-
EulerFlow/Reduction/Thm22.lean — Theorem 2.2 of the paper (tex l.172-175, proof l.406-413): every even graph with
all degrees at most 4 is A-flow-connected, for every finite abelian group A. Proposition 3.4 for the class 'even,
all degrees ≤ 4' with T = A ∖ {0}; (LOCAL) is Proposition 4.4 (EulerFlow/Sec4/Prop44.lean).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open MGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] in
/-- For the group with one element a graph has at most one flow, so it is flow-connected (tex l.407). -/
theorem flowConnected_of_subsingleton (A : Type) [AddCommGroup A] [Subsingleton A] (G : MGraph V E) :
    G.FlowConnected A := by
  intro f₁ f₂
  have : f₁ = f₂ := Subtype.ext (funext fun _ => Subsingleton.elim _ _)
  rw [this]

omit [Fintype V] in
/-- The class of Theorem 2.2 is closed under deleting a loop and splitting off (tex l.408-410). -/
theorem degree_le_four_deleteEdge {G : MGraph V E} {l : E} (hl : G.IsLoop l) (hdeg : ∀ v, G.degree v ≤ 4) (z : V) :
    (G.deleteEdge l).degree z ≤ 4 := by
  have h1 := degree_deleteEdge hl z
  have h2 := hdeg z
  split_ifs at h1 <;> omega

omit [Fintype V] in
theorem degree_le_four_splitOff {G : MGraph V E} {v : V} {e e' : E} (hd : SplitData G v e e')
    (hdeg : ∀ v, G.degree v ≤ 4) (z : V) : (G.splitOff v e e').degree z ≤ 4 := by
  have h1 := degree_splitOff hd z
  have h2 := hdeg z
  split_ifs at h1 <;> omega

/-- Theorem 2.2 (tex l.172-175, proof l.406-413), exactly the Statements type. -/
theorem thm_2_2_proved (A : Type) [AddCommGroup A] [Fintype A] (G : MGraph V E) (hev : G.IsEven)
    (hdeg : ∀ v, G.degree v ≤ 4) : G.FlowConnected A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact flowConnected_of_subsingleton A G
  obtain ⟨D⟩ := sec4_decomp_exists_proved A
  obtain ⟨hT1, hT2⟩ := sec3_T_nonzero_proved A
  exact prop_3_4_proved {x | x ≠ 0} (by simp) (fun t ht => by simpa using ht) hT1 hT2
    (fun _ _ _ _ _ _ G => G.IsEven ∧ ∀ v, G.degree v ≤ 4)
    (fun _ _ _ _ _ _ _ hG => hG.1)
    (fun _ _ _ _ _ _ _ _ hG hl => ⟨isEven_deleteEdge hl hG.1, degree_le_four_deleteEdge hl hG.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hG hGl hne he he' =>
      ⟨isEven_splitOff (SplitData.of hGl hne he he') hG.1, degree_le_four_splitOff (SplitData.of hGl hne he he') hG.2⟩)
    (fun _ _ _ _ _ _ _ hG hE hGl hdeg0 f => by
      obtain ⟨f', hb, w, -⟩ := Sec4.prop_4_4_main D hE hGl
        (fun v => (hdeg0 v).imp id fun h => le_antisymm (hG.2 v) h) f
      exact ⟨f', hb, ⟨w⟩⟩)
    G ⟨hev, hdeg⟩

end EulerFlow

-- ==== EulerFlow.Reduction.Triangle
/-
EulerFlow/Reduction/Triangle.lean — Lemma 5.1 of the paper (contracting a triangle, tex l.415-446) and the
triangle computation of the introduction (a triangle is A-connected for |A| ≥ 4, tex l.110-111).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open Finset

/-- `|A| ≥ 4` leaves a value outside any three (tex l.434). -/
theorem exists_ne_three {A : Type} [Fintype A] [DecidableEq A] (hA : 4 ≤ Fintype.card A) (a b c : A) :
    ∃ z : A, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset A) ⊆ {a, b, c} := by
    intro z _
    by_cases ha : z = a
    · simp [ha]
    by_cases hb : z = b
    · simp [hb]
    simp [h z ha hb]
  have := Finset.card_le_card hsub
  have h3 : ({a, b, c} : Finset A).card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  rw [Finset.card_univ] at this
  omega

namespace MGraph

variable {V E : Type} {G : MGraph V E} [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### Restriction to `E(G⁺) ∖ E(Δ)` keeps the flow condition (tex l.428-429) -/

section Restrict

variable {X : Finset V} {D : Finset E}

/-- A sum over the edges outside `D` of a map vanishing on `D` is the sum over all edges. -/
theorem sum_subtype_not_mem {M : Type} [AddCommMonoid M] (F : E → M) (hF : ∀ e ∈ D, F e = 0) :
    ∑ e : {e : E // e ∉ D}, F e.1 = ∑ e, F e := by
  rw [← Finset.sum_subtype (univ.filter (fun e => e ∉ D)) (p := fun e => e ∉ D) (by simp),
    ← Finset.sum_filter_add_sum_filter_not univ (fun e => e ∉ D)]
  have : ∑ e ∈ univ.filter (fun e => ¬(e ∉ D)), F e = 0 :=
    Finset.sum_eq_zero fun e he => hF e (by simpa using he)
  rw [this, add_zero]

omit [Fintype E] [DecidableEq E] in
theorem contract_src_some {e : {e : E // e ∉ D}} {y : {y : V // y ∉ X}} :
    (G.contract X D).src e = some y ↔ G.src e.1 = y.1 := by
  simp only [contract]
  split_ifs with h
  · simp only [false_iff]; intro h'; exact y.2 (h' ▸ h)
  · simp [Subtype.ext_iff]

omit [Fintype E] [DecidableEq E] in
theorem contract_tgt_some {e : {e : E // e ∉ D}} {y : {y : V // y ∉ X}} :
    (G.contract X D).tgt e = some y ↔ G.tgt e.1 = y.1 := by
  simp only [contract]
  split_ifs with h
  · simp only [false_iff]; intro h'; exact y.2 (h' ▸ h)
  · simp [Subtype.ext_iff]

omit [Fintype E] [DecidableEq E] in
theorem contract_src_none {e : {e : E // e ∉ D}} : (G.contract X D).src e = none ↔ G.src e.1 ∈ X := by
  simp only [contract]; split_ifs with h <;> simp [h]

omit [Fintype E] [DecidableEq E] in
theorem contract_tgt_none {e : {e : E // e ∉ D}} : (G.contract X D).tgt e = none ↔ G.tgt e.1 ∈ X := by
  simp only [contract]; split_ifs with h <;> simp [h]

variable (hDX : ∀ d ∈ D, G.src d ∈ X ∧ G.tgt d ∈ X)
include hDX

/-- At a vertex `y` outside `X`, the boundary of `p x` in `G⁺/Δ` is the boundary of `x` in `G⁺`. -/
theorem boundary_restrict_some {M : Type} [AddCommGroup M] (x : E → M) (y : {y : V // y ∉ X}) :
    (G.contract X D).boundary (restrictTo D x) (some y) = G.boundary x y.1 := by
  rw [boundary_eq_sum_bdryTerm, boundary_eq_sum_bdryTerm,
    ← sum_subtype_not_mem (G.bdryTerm x y.1) (fun d hd => ?_)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [bdryTerm, restrictTo, contract_src_some, contract_tgt_some]
  · have h := hDX d hd
    have h1 : G.tgt d ≠ y.1 := fun h' => y.2 (h' ▸ h.2)
    have h2 : G.src d ≠ y.1 := fun h' => y.2 (h' ▸ h.1)
    simp [bdryTerm, h1, h2]

/-- At the new vertex, the boundary of `p x` is the sum of the boundaries of `x` at the vertices of `X`: the
edges of `Δ` cancel (tex l.428-429). -/
theorem boundary_restrict_none {M : Type} [AddCommGroup M] (x : E → M) :
    (G.contract X D).boundary (restrictTo D x) none = ∑ z ∈ X, G.boundary x z := by
  simp only [boundary_eq_sum_bdryTerm]
  rw [Finset.sum_comm, ← sum_subtype_not_mem (fun e => ∑ z ∈ X, G.bdryTerm x z e) (fun d hd => ?_)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [bdryTerm, restrictTo, contract_src_none, contract_tgt_none, Finset.sum_sub_distrib,
      Finset.sum_ite_eq]
  · have h := hDX d hd
    simp only [bdryTerm, Finset.sum_sub_distrib, Finset.sum_ite_eq, h.1, h.2, ite_true, sub_self]

theorem isFlow_restrictTo {M : Type} [AddCommGroup M] {x : E → M} (hx : G.IsFlow x) :
    (G.contract X D).IsFlow (restrictTo D x) := by
  rw [isFlow_iff_boundary] at *
  intro w
  cases w with
  | none => rw [boundary_restrict_none hDX]; exact Finset.sum_eq_zero fun z _ => hx z
  | some y => rw [boundary_restrict_some hDX]; exact hx _

theorem isIFlow_restrictTo {M : Type} [AddCommGroup M] {I : Set M} {x : E → M} (hx : G.IsIFlow I x) :
    (G.contract X D).IsIFlow I (restrictTo D x) :=
  ⟨isFlow_restrictTo hDX hx.1, fun e => hx.2 e.1⟩

end Restrict

/-! ### Lifting a flow of `G⁺/Δ` (tex l.429-434) -/

section Lift

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem joins_cases {d : E} {a b c w : V} (h1 : G.Joins d a b) (h2 : G.Joins d c w) :
    (a = c ∧ b = w) ∨ (a = w ∧ b = c) := by
  unfold Joins at *; rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    subst h1 h1' <;> simp_all

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem joins_mem {d : E} {a b : V} (h : G.Joins d a b) : (G.src d = a ∨ G.src d = b) ∧ (G.tgt d = a ∨ G.tgt d = b) := by
  unfold Joins at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- The value, in the reference direction of `d`, of the value `y` from `a` to the other end of `d`. -/
def triVal {A : Type} [AddCommGroup A] (G : MGraph V E) (d : E) (a : V) (y : A) : A := if G.src d = a then y else -y

theorem boundary_single {M : Type} [AddCommGroup M] (d : E) (y : M) (z : V) :
    G.boundary (Pi.single d y) z = (if G.tgt d = z then y else 0) - (if G.src d = z then y else 0) := by
  simp only [boundary, Finset.sum_pi_single', mem_filter, mem_univ, true_and]

/-- An edge `d` joining `a ≠ b`, with the value `y` from `a` to `b`, contributes `y` at `b` and `-y` at `a`. -/
theorem boundary_single_triVal {A : Type} [AddCommGroup A] {d : E} {a b : V} (hJ : G.Joins d a b) (hab : a ≠ b)
    (y : A) (z : V) :
    G.boundary (Pi.single d (G.triVal d a y)) z = (if b = z then y else 0) - (if a = z then y else 0) := by
  rw [boundary_single]
  unfold Joins at hJ
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [triVal, h1, h2, ite_true]
  · have : G.src d ≠ a := fun h => hab (h1.symm.trans h).symm
    simp only [triVal, h1, h2, ite_eq_right (Ne.symm hab)]
    by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb]

variable {A : Type} [AddCommGroup A] {x₁ x₂ x₃ : V} {d₁₂ d₂₃ d₃₁ : E}

omit [Fintype E] in
theorem IsIsolatedTriangle.mem (hΔ : G.IsIsolatedTriangle x₁ x₂ x₃ d₁₂ d₂₃ d₃₁) :
    ∀ d ∈ ({d₁₂, d₂₃, d₃₁} : Finset E), G.src d ∈ ({x₁, x₂, x₃} : Finset V) ∧ G.tgt d ∈ ({x₁, x₂, x₃} : Finset V) := by
  intro d hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · have := joins_mem hΔ.joins₁₂; simp only [mem_insert, mem_singleton]; tauto
  · have := joins_mem hΔ.joins₂₃; simp only [mem_insert, mem_singleton]; tauto
  · have := joins_mem hΔ.joins₃₁; simp only [mem_insert, mem_singleton]; tauto

omit [Fintype E] [DecidableEq E] in
theorem IsIsolatedTriangle.d_ne (hΔ : G.IsIsolatedTriangle x₁ x₂ x₃ d₁₂ d₂₃ d₃₁) :
    d₁₂ ≠ d₂₃ ∧ d₂₃ ≠ d₃₁ ∧ d₃₁ ≠ d₁₂ := by
  have h1 := hΔ.x_ne₁₂; have h2 := hΔ.x_ne₂₃; have h3 := hΔ.x_ne₃₁
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; rcases joins_cases hΔ.joins₁₂ hΔ.joins₂₃ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  · subst h; rcases joins_cases hΔ.joins₂₃ hΔ.joins₃₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  · subst h; rcases joins_cases hΔ.joins₃₁ hΔ.joins₁₂ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all

variable [Fintype A] [DecidableEq A]

/-- Lemma 5.1 (a), second half (tex l.429-434): every nowhere-zero flow of `G⁺/Δ` is `p f` for a nowhere-zero
flow `f` of `G⁺`: give `x₁x₂, x₂x₃, x₃x₁` the values `z, z + β₂, z - β₁` with `z ∉ {0, -β₂, β₁}`. -/
theorem exists_lift_contract (hA : 4 ≤ Fintype.card A) (hΔ : G.IsIsolatedTriangle x₁ x₂ x₃ d₁₂ d₂₃ d₃₁)
    (h : {e : E // e ∉ ({d₁₂, d₂₃, d₃₁} : Finset E)} → A)
    (hh : (G.contract {x₁, x₂, x₃} {d₁₂, d₂₃, d₃₁}).IsNZFlow h) :
    ∃ f : E → A, G.IsNZFlow f ∧ restrictTo {d₁₂, d₂₃, d₃₁} f = h := by
  have hDX := hΔ.mem
  obtain ⟨n12, n23, n31⟩ := hΔ.d_ne
  have m12 := hΔ.x_ne₁₂
  have m23 := hΔ.x_ne₂₃
  have m31 := hΔ.x_ne₃₁
  -- `h` extended by `0` on the edges of `Δ`
  let x₀ : E → A := fun e => if he : e ∈ ({d₁₂, d₂₃, d₃₁} : Finset E) then 0 else h ⟨e, he⟩
  have hx₀ : restrictTo ({d₁₂, d₂₃, d₃₁} : Finset E) x₀ = h := by
    funext e; simp only [restrictTo, x₀, dite_eq_right e.2]
  have hflow := (isFlow_iff_boundary _ _).1 hh.1
  -- `β_i` = the boundary of `x₀` at `x_i`; the three sum to `0` (tex l.430)
  have hβsum : G.boundary x₀ x₁ + G.boundary x₀ x₂ + G.boundary x₀ x₃ = 0 := by
    have := boundary_restrict_none hDX x₀
    rw [hx₀, hflow none, Finset.sum_insert (by simp [m12, m31.symm]), Finset.sum_insert (by simp [m23]),
      Finset.sum_singleton] at this
    rw [add_assoc]; exact this.symm
  have hβ₃ : G.boundary x₀ x₃ = -(G.boundary x₀ x₁ + G.boundary x₀ x₂) := eq_neg_of_add_eq_zero_right hβsum
  have hout : ∀ z, z ∉ ({x₁, x₂, x₃} : Finset V) → G.boundary x₀ z = 0 := by
    intro z hz
    have := boundary_restrict_some hDX x₀ ⟨z, hz⟩
    rw [hx₀, hflow] at this; exact this.symm
  obtain ⟨z₀, hz0, hz2, hz1⟩ := exists_ne_three hA 0 (-G.boundary x₀ x₂) (G.boundary x₀ x₁)
  -- the values of the triangle (tex l.431-434)
  let τ : E → A := Pi.single d₁₂ (G.triVal d₁₂ x₁ z₀) + Pi.single d₂₃ (G.triVal d₂₃ x₂ (z₀ + G.boundary x₀ x₂)) +
    Pi.single d₃₁ (G.triVal d₃₁ x₃ (z₀ - G.boundary x₀ x₁))
  have hτ : ∀ z, G.boundary τ z =
      ((if x₂ = z then z₀ else 0) - if x₁ = z then z₀ else 0) +
      ((if x₃ = z then z₀ + G.boundary x₀ x₂ else 0) - if x₂ = z then z₀ + G.boundary x₀ x₂ else 0) +
      ((if x₁ = z then z₀ - G.boundary x₀ x₁ else 0) - if x₃ = z then z₀ - G.boundary x₀ x₁ else 0) := by
    intro z
    simp only [τ, boundary_add, boundary_single_triVal hΔ.joins₁₂ m12, boundary_single_triVal hΔ.joins₂₃ m23,
      boundary_single_triVal hΔ.joins₃₁ m31]
  have hne : ∀ (d : E) (a : V) (y : A), y ≠ 0 → G.triVal d a y ≠ 0 := by
    intro d a y hy; unfold triVal; split_ifs <;> simpa using hy
  have hτoff : ∀ e, e ∉ ({d₁₂, d₂₃, d₃₁} : Finset E) → τ e = 0 := by
    intro e he
    have h1 : e ≠ d₁₂ := fun h' => he (by simp [h'])
    have h2 : e ≠ d₂₃ := fun h' => he (by simp [h'])
    have h3 : e ≠ d₃₁ := fun h' => he (by simp [h'])
    simp only [τ, Pi.add_apply, Pi.single_apply, h1, h2, h3, ite_false, add_zero]
  refine ⟨x₀ + τ, ⟨?_, fun e => ?_⟩, ?_⟩
  · -- the flow condition at every vertex (tex l.432-433)
    rw [isFlow_iff_boundary]
    intro z
    rw [boundary_add, hτ z]
    by_cases h1 : z = x₁
    · rw [h1]; simp only [m12.symm, m31, ite_true, ite_false, sub_zero, zero_sub]; abel
    by_cases h2 : z = x₂
    · rw [h2]; simp only [m12, m23.symm, ite_true, ite_false, sub_zero, zero_sub]; abel
    by_cases h3 : z = x₃
    · rw [h3, hβ₃]; simp only [m23, m31.symm, ite_true, ite_false, sub_zero, zero_sub]; abel
    have hz : z ∉ ({x₁, x₂, x₃} : Finset V) := by simp [h1, h2, h3]
    rw [hout z hz]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · -- nowhere zero (tex l.434)
    by_cases he : e ∈ ({d₁₂, d₂₃, d₃₁} : Finset E)
    · have hx0 : x₀ e = 0 := by simp only [x₀, dite_eq_left he]
      rw [Pi.add_apply, hx0, zero_add]
      simp only [mem_insert, mem_singleton] at he
      rcases he with he | he | he <;> rw [he]
      · simp only [τ, Pi.add_apply, Pi.single_apply, n12, n31.symm, ite_true, ite_false, add_zero]
        exact hne _ _ _ hz0
      · simp only [τ, Pi.add_apply, Pi.single_apply, n12.symm, n23, ite_true, ite_false, add_zero, zero_add]
        exact hne _ _ _ (fun h' => hz2 (eq_neg_of_add_eq_zero_left h'))
      · simp only [τ, Pi.add_apply, Pi.single_apply, n31, n23.symm, ite_true, ite_false, zero_add]
        exact hne _ _ _ (fun h' => hz1 (sub_eq_zero.1 h'))
    · simp only [Pi.add_apply, hτoff e he, add_zero, x₀, dite_eq_right he]
      exact hh.2 ⟨e, he⟩
  · funext e
    simp only [restrictTo, Pi.add_apply, hτoff e.1 e.2, add_zero, x₀, dite_eq_right e.2]

end Lift

/-! ### Multi-steps and flow-connectedness pass to `G⁺/Δ` (tex l.436-445) -/

section Pass

variable {A : Type} [AddCommGroup A] {x₁ x₂ x₃ : V} {d₁₂ d₂₃ d₃₁ : E}

variable [Fintype A] [DecidableEq A]

/-- Lemma 5.1, last sentence: if `G⁺` is `A`-flow-connected, so is `G⁺/Δ` (tex l.425, l.445). -/
theorem flowConnected_contract (hA : 4 ≤ Fintype.card A) (hΔ : G.IsIsolatedTriangle x₁ x₂ x₃ d₁₂ d₂₃ d₃₁)
    (hconn : G.FlowConnected A) : (G.contract {x₁, x₂, x₃} {d₁₂, d₂₃, d₃₁}).FlowConnected A := by
  intro h₁ h₂
  obtain ⟨f₁, hf₁, hr₁⟩ := exists_lift_contract hA hΔ h₁.1 h₁.2
  obtain ⟨f₂, hf₂, hr₂⟩ := exists_lift_contract hA hΔ h₂.1 h₂.2
  let φ : {f : E → A // G.IsIFlow ({x | x ≠ 0} : Set A) f} →
      {g // (G.contract {x₁, x₂, x₃} {d₁₂, d₂₃, d₃₁}).IsIFlow ({x | x ≠ 0} : Set A) g} :=
    fun f => ⟨restrictTo {d₁₂, d₂₃, d₃₁} f.1, isIFlow_restrictTo hΔ.mem f.2⟩
  have key := reachable_transport (T := ({x | x ≠ 0} : Set A)) φ
    (fun f Q t hft => ⟨restrictTo {d₁₂, d₂₃, d₃₁} Q.chi, fun e => Q.chi_mem e.1,
      isFlow_restrictTo hΔ.mem Q.isFlow_chi, rfl⟩) (hconn ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩)
  have e₁ : φ ⟨f₁, hf₁⟩ = h₁ := Subtype.ext hr₁
  have e₂ : φ ⟨f₂, hf₂⟩ = h₂ := Subtype.ext hr₂
  rw [e₁, e₂] at key
  exact key

end Pass

end MGraph

open MGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

end EulerFlow

-- ==== EulerFlow.Reduction.Thm23
/-
EulerFlow/Reduction/Thm23.lean — Theorem 2.3 of the paper (tex l.177-178, proof l.448-457): every even graph is
A-flow-connected for every finite abelian group A with |A| ≥ 4; Theorem 1.1 (a) (the same statement); Remark 2.6
(K5 is even, has a triangle, and is ℤ₄-flow-connected).
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open MGraph

/-- Theorem 2.3 for loopless graphs, by induction on `Φ(G)` (tex l.450-456): `Φ = 0` is Theorem 2.2; otherwise a
vertex of degree `≥ 6` is blown up into a triangle, `G⁺` is flow-connected by induction, then `G⁺/Δ` by Lemma 5.1,
and `G ≅ G⁺/Δ`. -/
theorem flowConnected_of_loopless {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hA : 4 ≤ Fintype.card A) :
    ∀ n, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E),
      G.phi = n → G.Loopless → G.IsEven → G.FlowConnected A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ _ G hn hG hev
  by_cases hdeg : ∀ v, G.degree v ≤ 4
  · exact thm_2_2_proved A G hev hdeg
  push Not at hdeg
  obtain ⟨v, hv⟩ := hdeg
  have hv6 : 6 ≤ G.degree v := by obtain ⟨k, hk⟩ := hev v; omega
  obtain ⟨S₁, S₂, hΔ, hl, hev', hphi, ⟨φ⟩⟩ := exists_expand hG hev hv6
  have h1 := ih _ (by omega) _ _ (G.expandAt v S₁ S₂) rfl hl hev'
  exact φ.flowConnected (flowConnected_contract hA hΔ h1)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Theorem 2.3 (tex l.177-178, proof l.448-457), exactly the Statements type. The loops are deleted first with
Lemma 3.1 (`T = A ∖ {0}`). -/
theorem thm_2_3_proved (A : Type) [AddCommGroup A] [Fintype A] (hA : 4 ≤ Fintype.card A) (G : MGraph V E)
    (hev : G.IsEven) : G.FlowConnected A := by
  classical
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨hT1, -⟩ := sec3_T_nonzero_proved A
  suffices H : ∀ n, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MGraph V E),
      Fintype.card E = n → G.IsEven → G.FlowConnected A from H _ V E G rfl hev
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ _ G hn hev
  by_cases hloop : ∃ l, G.IsLoop l
  · obtain ⟨l, hl⟩ := hloop
    exact lem_3_1_proved {x | x ≠ 0} (by simp) (fun t ht => by simpa using ht) hT1 G l hl
      (ih _ (hn ▸ card_deleteEdge_lt l) V _ (G.deleteEdge l) rfl (isEven_deleteEdge hl hev))
  · exact flowConnected_of_loopless hA _ V E G rfl (fun e he => hloop ⟨e, he⟩) hev

/-- A triangle of `K₅`: `0 → 1 → 2 → 0`. -/
def K5_triangle : K5.DirCycle where
  darts := [(⟨(0, 1), by decide⟩, false), (⟨(1, 2), by decide⟩, false), (⟨(0, 2), by decide⟩, true)]
  ne_nil := by simp
  chain := by decide
  closes := by decide
  edges_nodup := by decide
  tails_nodup := by decide

end EulerFlow

-- ==== EulerFlow.Sec6.Acyc
/-
EulerFlow/Sec6/Acyc.lean — Lemma 6.1 (tex l.465-474) and Lemma 9.4 (tex l.776-786): push a cycle `Q` with no
small edge down by steps `-1` until an edge of `Q` becomes small. Lemma 6.1 is the case `q = 1` of Lemma 9.4.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow

open MGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### `I(p, q)` in terms of integers -/

/-- `I(p, q)` is closed under negation: `-n ≡ p - n`. -/
theorem neg_mem_Ipq {p q : ℕ} (hpq : 2 * q < p) {y : ZMod p} (hy : y ∈ Ipq p q) : -y ∈ Ipq p q := by
  obtain ⟨n, h1, h2, rfl⟩ := hy
  refine ⟨p - n, by omega, by omega, ?_⟩
  rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]

/-- A value of `I(p, q)` other than `q, -q` is the residue of an integer in `{q+1, …, p-q-1}`. -/
theorem val_bounds_of_mem_Ipq {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) {y : ZMod p} (hy : y ∈ Ipq p q)
    (hyq : y ≠ q) (hyq' : y ≠ -(q : ZMod p)) : q + 1 ≤ y.val ∧ y.val + q + 1 ≤ p := by
  obtain ⟨n, h1, h2, rfl⟩ := hy
  rw [ZMod.val_natCast_of_lt (by omega)]
  have hnq : n ≠ q := fun h => hyq (by rw [h])
  have hnpq : n ≠ p - q := fun h => hyq' (by
    rw [h, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub])
  omega

omit [Fintype E] [DecidableEq E] in
/-- The value on the edge from the value along a dart: an edge value is in a negation-closed set iff the
value along a dart of that edge is. -/
theorem mem_of_dirVal_mem {A : Type} [AddCommGroup A] {I : Set A} (hI : ∀ y ∈ I, -y ∈ I) (x : E → A)
    (d : E × Bool) (h : dirVal x d ∈ I) : x d.1 ∈ I := by
  obtain ⟨e, b⟩ := d
  cases b
  · simpa [dirVal] using h
  · simpa [dirVal] using hI _ h

omit [Fintype E] [DecidableEq E] in
theorem dirVal_mem_of_mem {A : Type} [AddCommGroup A] {I : Set A} (hI : ∀ y ∈ I, -y ∈ I) (x : E → A)
    (d : E × Bool) (h : x d.1 ∈ I) : dirVal x d ∈ I := by
  obtain ⟨e, b⟩ := d
  cases b
  · simpa [dirVal] using h
  · simpa [dirVal] using hI _ h

omit [Fintype E] [DecidableEq E] in
/-- An edge value is `±q` iff the value along a dart of that edge is. -/
theorem dirVal_ne_pm {A : Type} [AddCommGroup A] (x : E → A) (d : E × Bool) (a : A)
    (h : x d.1 ≠ a ∧ x d.1 ≠ -a) : dirVal x d ≠ a ∧ dirVal x d ≠ -a := by
  obtain ⟨e, b⟩ := d
  cases b
  · simpa [dirVal] using h
  · simp only [dirVal, ite_true]
    constructor
    · intro h'; exact h.2 (by rw [← h', neg_neg])
    · intro h'; exact h.1 (neg_injective h')

omit [Fintype E] [DecidableEq E] in
/-- If the value along a dart is `a`, the edge value is `a` or `-a`. -/
theorem eq_pm_of_dirVal_eq {A : Type} [AddCommGroup A] (x : E → A) (d : E × Bool) (a : A)
    (h : dirVal x d = a) : x d.1 = a ∨ x d.1 = -a := by
  obtain ⟨e, b⟩ := d
  cases b
  · left; simpa [dirVal] using h
  · right; simp only [dirVal, ite_true] at h; rw [← h, neg_neg]

/-! ### The flow condition is linear -/

omit [Fintype V] in
/-- `f + χ_Q • c` satisfies the flow condition if `f` does. -/
theorem isFlow_add_chi_smul {A : Type} [AddCommGroup A] {G : MGraph V E} {f : E → A} (hf : G.IsFlow f)
    (Q : G.DirCycle) (c : A) : G.IsFlow (f + fun e => Q.chi e • c) := by
  intro v
  have h2 : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), Q.chi e • c =
      ∑ e ∈ Finset.univ.filter (fun e => G.tgt e = v), Q.chi e • c := by
    rw [← Finset.sum_smul, ← Finset.sum_smul, Q.isFlow_chi v]
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf v, h2]

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Off `Q`, a step along `Q` changes nothing. -/
theorem step_off {A : Type} [AddCommGroup A] {G : MGraph V E} (Q : G.DirCycle) (f : E → A) (c : A) {e : E}
    (he : ∀ d ∈ Q.darts, d.1 ≠ e) : (f + fun e => Q.chi e • c) e = f e := by
  simp [Q.chi_eq_zero he]

/-! ### The core of Lemma 9.4 -/

/-- The sum of the first `j` steps of `n` steps `-1`. -/
theorem sum_take_replicate_neg_one {p : ℕ} (n j : ℕ) (hj : j ≤ n) :
    ((List.replicate n (-1 : ZMod p)).take j).sum = -(j : ZMod p) := by
  rw [List.take_replicate, List.sum_replicate, Nat.min_eq_left hj]
  simp

/-- Lemma 9.4, core: there is `n` such that every `f - jχ_Q`, `j ≤ n`, is a `(p,q)`-flow, and `f - nχ_Q` has
fewer non-small edges. `n = x - q`, where `x ∈ {q+1, …, p-q-1}` is the least value along `Q`. -/
theorem lem_9_4_core (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) (G : MGraph V E) (f : E → ZMod p)
    (hf : G.IsIFlow (Ipq p q) f) (Q : G.DirCycle) (hQ : ∀ d ∈ Q.darts, f d.1 ≠ q ∧ f d.1 ≠ -(q : ZMod p)) :
    ∃ n : ℕ, (∀ j ≤ n, G.IsIFlow (Ipq p q) (f + fun e => Q.chi e • (-(j : ZMod p)))) ∧
      rhoPQ q (f + fun e => Q.chi e • (-(n : ZMod p))) + 1 ≤ rhoPQ q f := by
  classical
  have : NeZero p := ⟨by omega⟩
  have hI : ∀ y ∈ Ipq p q, -y ∈ Ipq p q := fun y hy => neg_mem_Ipq hpq hy
  -- the integer value `x_d` along each dart of `Q`, in `{q+1, …, p-q-1}`
  have hbd : ∀ d ∈ Q.darts, q + 1 ≤ (dirVal f d).val ∧ (dirVal f d).val + q + 1 ≤ p := by
    intro d hd
    have hne := dirVal_ne_pm f d (q : ZMod p) (hQ d hd)
    exact val_bounds_of_mem_Ipq hq hpq (dirVal_mem_of_mem hI f d (hf.2 d.1)) hne.1 hne.2
  -- the dart `d₀` with the least `x_d`
  obtain ⟨d₀, hd₀, hmin⟩ := Finset.exists_min_image Q.darts.toFinset (fun d => (dirVal f d).val)
    ⟨Q.darts.head Q.ne_nil, List.mem_toFinset.2 (List.head_mem Q.ne_nil)⟩
  rw [List.mem_toFinset] at hd₀
  set x := (dirVal f d₀).val with hx
  have hx_bd := hbd d₀ hd₀
  -- along a dart `d` of `Q`, `f - jχ_Q` has the value `x_d - j`
  have hstep : ∀ j : ℕ, ∀ d ∈ Q.darts, j ≤ (dirVal f d).val →
      dirVal (f + fun e => Q.chi e • (-(j : ZMod p))) d = (((dirVal f d).val - j : ℕ) : ZMod p) := by
    intro j d hd hj
    rw [Q.dirVal_step_mem f _ hd, Nat.cast_sub hj, ZMod.natCast_zmod_val, sub_eq_add_neg]
  refine ⟨x - q, fun j hj => ⟨isFlow_add_chi_smul hf.1 Q _, fun e => ?_⟩, ?_⟩
  · -- the values of `f - jχ_Q`
    by_cases he : ∃ d ∈ Q.darts, d.1 = e
    · obtain ⟨d, hd, rfl⟩ := he
      have hxd := hmin d (List.mem_toFinset.2 hd)
      have hbdd := hbd d hd
      apply mem_of_dirVal_mem hI
      rw [hstep j d hd (by omega)]
      exact ⟨_, by omega, by omega, rfl⟩
    · push Not at he
      rw [step_off Q f _ he]
      exact hf.2 e
  · -- `ρ` decreases: the edge of `d₀` became small, and no edge became non-small
    set g := f + fun e => Q.chi e • (-((x - q : ℕ) : ZMod p)) with hg
    have hgd₀ : dirVal g d₀ = (q : ZMod p) := by
      rw [hg, hstep _ d₀ hd₀ (by omega)]
      congr 1
      omega
    have hsub : {e | g e ≠ (q : ZMod p) ∧ g e ≠ -(q : ZMod p)} ⊆
        {e | f e ≠ (q : ZMod p) ∧ f e ≠ -(q : ZMod p)} \ {d₀.1} := by
      intro e ⟨he1, he2⟩
      refine ⟨?_, ?_⟩
      · by_cases he : ∃ d ∈ Q.darts, d.1 = e
        · obtain ⟨d, hd, rfl⟩ := he
          exact hQ d hd
        · push Not at he
          rw [hg, step_off Q f _ he] at he1 he2
          exact ⟨he1, he2⟩
      · rintro rfl
        rcases eq_pm_of_dirVal_eq g d₀ _ hgd₀ with h | h
        · exact he1 h
        · exact he2 h
    have hmem : d₀.1 ∈ {e | f e ≠ (q : ZMod p) ∧ f e ≠ -(q : ZMod p)} := hQ d₀ hd₀
    unfold rhoPQ
    calc Set.ncard {e | g e ≠ (q : ZMod p) ∧ g e ≠ -(q : ZMod p)} + 1
        ≤ Set.ncard ({e | f e ≠ (q : ZMod p) ∧ f e ≠ -(q : ZMod p)} \ {d₀.1}) + 1 :=
          Nat.add_le_add_right (Set.ncard_le_ncard hsub) 1
      _ = Set.ncard {e | f e ≠ (q : ZMod p) ∧ f e ≠ -(q : ZMod p)} :=
          Set.ncard_sdiff_singleton_add_one hmem

omit [Fintype V] in
/-- The chain of Lemma 9.4 as `StepsAlong`, for any `I` that is `I(p, q)` and any `T ∋ -1`. -/
theorem stepsAlong_of_core {p : ℕ} (hp : 2 < p) (G : MGraph V E) (I T : Set (ZMod p)) (hT : (-1 : ZMod p) ∈ T)
    (f : E → ZMod p) (Q : G.DirCycle) (n : ℕ)
    (hflow : ∀ j ≤ n, G.IsIFlow I (f + fun e => Q.chi e • (-(j : ZMod p)))) :
    G.StepsAlong I T Q f (List.replicate n (-1)) := by
  have : Fact (1 < p) := ⟨by omega⟩
  refine ⟨fun t ht => ?_, fun j hj => ?_⟩
  · rw [List.eq_of_mem_replicate ht]
    exact ⟨hT, neg_ne_zero.2 one_ne_zero⟩
  · rw [List.length_replicate] at hj
    rw [sum_take_replicate_neg_one n j hj]
    exact hflow j hj

/-! ### The two lemmas, with the exact types of `Paper/Statements.lean` -/

/-- Lemma 9.4 (tex l.776-786). -/
theorem lem_9_4_proved (p q : ℕ) (hq : 1 ≤ q) (hpq : 2 * q < p) (G : MGraph V E) (f : E → ZMod p)
    (hf : G.IsIFlow (Ipq p q) f) (Q : G.DirCycle) (hQ : ∀ d ∈ Q.darts, f d.1 ≠ q ∧ f d.1 ≠ -(q : ZMod p)) :
    ∃ ts : List (ZMod p), (∀ t ∈ ts, t = -1) ∧ G.StepsAlong (Ipq p q) (Tpq p q) Q f ts ∧
      rhoPQ q (f + fun e => Q.chi e • ts.sum) + 1 ≤ rhoPQ q f := by
  obtain ⟨n, hflow, hrho⟩ := lem_9_4_core p q hq hpq G f hf Q hQ
  refine ⟨List.replicate n (-1), fun t ht => List.eq_of_mem_replicate ht,
    stepsAlong_of_core (by omega) G _ _ (by simp [Tpq]) f Q n hflow, ?_⟩
  rw [← List.take_length (l := List.replicate n (-1 : ZMod p)), List.length_replicate,
    sum_take_replicate_neg_one n n le_rfl]
  exact hrho

end EulerFlow

-- ==== EulerFlow.Sec9.Local
/-
EulerFlow/Sec9/Local.lean — Lemma 9.5 (tex l.788-820) for (p,q)-flows; Lemma 6.2 is its case q = 1.
Also: a chain of steps along Q gives reachability in the step graph.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow.MGraph.Sec9

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : MGraph V E}


/-! ### Steps along `Q` give reachability -/

theorem smul_chi_add {A : Type} [AddCommGroup A] (Q : G.DirCycle) (f : E → A) (a b : A) :
    (f + fun e => Q.chi e • (a + b)) = (f + fun e => Q.chi e • a) + fun e => Q.chi e • b := by
  funext e; simp [smul_add, add_assoc]

theorem stepGraph_reachable_step {A : Type} [AddCommGroup A] {I T : Set A} (Q : G.DirCycle) (t : A)
    (htT : t ∈ T) (ht0 : t ≠ 0) (g g' : {f : E → A // G.IsIFlow I f})
    (h : g'.1 = g.1 + fun e => Q.chi e • t) : (G.stepGraph I T).Reachable g g' := by
  by_cases hgg : g = g'
  · rw [hgg]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hgg, Or.inl ⟨Q, t, htT, ht0, h⟩⟩)

theorem add_zero_fun {A : Type} [AddCommGroup A] (f : E → A) : (f + fun _ => (0 : A)) = f := by
  funext e; simp

/-- A chain of steps along `Q` (`StepsAlong`) joins its two ends in the step graph. -/
theorem reachable_of_stepsAlong {A : Type} [AddCommGroup A] {I T : Set A} (Q : G.DirCycle) (f : E → A)
    (ts : List A) (h : G.StepsAlong I T Q f ts) (hf : G.IsIFlow I f)
    (hf' : G.IsIFlow I (f + fun e => Q.chi e • ts.sum)) :
    (G.stepGraph I T).Reachable ⟨f, hf⟩ ⟨_, hf'⟩ := by
  have key : ∀ j (hj : j ≤ ts.length), (G.stepGraph I T).Reachable ⟨f, hf⟩ ⟨_, h.2 j hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have e0 : (⟨_, h.2 0 hj⟩ : {f : E → A // G.IsIFlow I f}) = ⟨f, hf⟩ :=
        Subtype.ext (by simp only [List.take_zero, List.sum_nil, smul_zero]; exact add_zero_fun f)
      rw [e0]
    | succ j ih =>
      intro hj
      have hjl : j < ts.length := hj
      refine (ih (by omega)).trans (stepGraph_reachable_step Q ts[j] (h.1 _ (List.getElem_mem hjl)).1
        (h.1 _ (List.getElem_mem hjl)).2 _ _ ?_)
      simp only
      rw [List.take_succ, List.getElem?_eq_getElem hjl, Option.toList_some, List.sum_append, List.sum_singleton,
        smul_chi_add]
  have e1 : (⟨_, h.2 ts.length le_rfl⟩ : {f : E → A // G.IsIFlow I f}) = ⟨_, hf'⟩ :=
    Subtype.ext (by simp only [List.take_length])
  rw [← e1]; exact key _ le_rfl

/-! ### Small facts on `ZMod p` for `p ≥ 4q` -/

theorem q_ne_neg_q {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) : (q : ZMod p) ≠ -(q : ZMod p) := by
  intro h
  have h2 : ((2 * q : ℕ) : ZMod p) = 0 := by push_cast; rw [two_mul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

/-- `y ∈ {q, -q}` shifted by `J ∈ [2q, p - 2q]` stays in `I(p,q)` (tex l.805-807). -/
theorem mem_Ipq_shift {p q : ℕ} (hq : 1 ≤ q) (hpq : 4 * q ≤ p) {y : ZMod p} (hy : y = q ∨ y = -(q : ZMod p))
    {J : ℕ} (hJ1 : 2 * q ≤ J) (hJ2 : J ≤ p - 2 * q) : y + (J : ZMod p) ∈ Ipq p q := by
  rcases hy with rfl | rfl
  · exact ⟨q + J, by omega, by omega, by push_cast; ring⟩
  · refine ⟨J - q, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]; ring

/-- For `J ∈ [2q, p - 2q]`, the step `f + J χ_Q` of a `(p,q)`-flow whose edges on `Q` are small is a `(p,q)`-flow. -/
theorem isIFlow_shift {p q : ℕ} (hq : 1 ≤ q) (hpq : 4 * q ≤ p) {f : E → ZMod p} (hf : G.IsIFlow (Ipq p q) f)
    (Q : G.DirCycle) (hQ : ∀ d ∈ Q.darts, f d.1 = q ∨ f d.1 = -(q : ZMod p)) {J : ℕ} (hJ1 : 2 * q ≤ J)
    (hJ2 : J ≤ p - 2 * q) : G.IsIFlow (Ipq p q) (f + fun e => Q.chi e • (J : ZMod p)) := by
  have hneg : ∀ y ∈ Ipq p q, -y ∈ Ipq p q := fun y hy => neg_mem_Ipq (by omega) hy
  refine ⟨isFlow_add_chi_smul hf.1 Q _, fun e => ?_⟩
  by_cases hon : ∃ d ∈ Q.darts, d.1 = e
  · obtain ⟨d, hd, rfl⟩ := hon
    apply mem_of_dirVal_mem hneg
    rw [Q.dirVal_step_mem f _ hd]
    exact mem_Ipq_shift hq hpq (Sec4.pm_dirVal f d (hQ d hd)) hJ1 hJ2
  · push Not at hon
    rw [step_off Q f _ hon]; exact hf.2 e

/-! ### Lemma 9.5 -/

theorem lem_9_5_a_main (p q : ℕ) (hq : 1 ≤ q) (hpq : 4 * q ≤ p) (f : E → ZMod p)
    (hnb : ¬ G.HasBalancedPair f) (Q : G.DirCycle)
    (hQ : ∀ d ∈ Q.darts, f d.1 = q ∨ f d.1 = -(q : ZMod p)) (v : V) (d d' : E × Bool) (hd : d ∈ Q.darts)
    (hd' : d' ∈ Q.darts) (hdv : G.dartTail d = v) (hd'v : G.dartHead d' = v) :
    dirVal f d = dirVal f (d'.1, !d'.2) ∧ (dirVal f d = q ∨ dirVal f d = -(q : ZMod p)) := by
  have hqq := q_ne_neg_q (p := p) hq (by omega)
  have h2 := Sec4.pm_dirVal f d (hQ d hd)
  have h1 : dirVal f (d'.1, !d'.2) = q ∨ dirVal f (d'.1, !d'.2) = -(q : ZMod p) := by
    rw [dirVal_flip]; rcases Sec4.pm_dirVal f d' (hQ d' hd') with h | h <;> simp [h]
  have h0 : dirVal f (d'.1, !d'.2) + dirVal f d ≠ 0 := by
    intro h0
    have he1 : G.endVertex (d'.1, !d'.2) = v := by rw [endVertex_flip]; exact hd'v
    have h12 : (d'.1, !d'.2) ≠ d := by intro h; exact Q.flip_not_mem hd' (h ▸ hd)
    exact hnb ⟨v, _, _, h12, he1, hdv, h0⟩
  refine ⟨?_, h2⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2]
  · exact absurd (by rw [h1, h2, add_neg_cancel]) h0
  · exact absurd (by rw [h1, h2, neg_add_cancel]) h0
  · rw [h1, h2]

theorem lem_9_5_b_main (p q : ℕ) (hq : 1 ≤ q) (hpq : 4 * q ≤ p) (f : E → ZMod p)
    (hf : G.IsIFlow (Ipq p q) f) (hnb : ¬ G.HasBalancedPair f) (Q : G.DirCycle)
    (hQ : ∀ d ∈ Q.darts, f d.1 = q ∨ f d.1 = -(q : ZMod p)) (v : V) (d d' : E × Bool) (hd : d ∈ Q.darts)
    (hd' : d' ∈ Q.darts) (hdv : G.dartTail d = v) (hd'v : G.dartHead d' = v) (i : E × Bool)
    (hiv : G.endVertex i = v) (hid : i ≠ d) (hid' : i ≠ (d'.1, !d'.2))
    (hJ : dirVal f d + dirVal f i ∈ Jpq p q) :
    ∃ ts : List (ZMod p), G.StepsAlong (Ipq p q) (Tpq p q) Q f ts ∧
      G.HasBalancedPairAt (f + fun e => Q.chi e • ts.sum) v := by
  obtain ⟨τ, hτ1, hτ2, hτ⟩ := hJ
  have ha := lem_9_5_a_main p q hq hpq f hnb Q hQ v d d' hd hd' hdv hd'v
  refine ⟨((2 * q : ℕ) : ZMod p) :: List.replicate (τ - 2 * q) 1, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_replicate] at ht
    rcases ht with rfl | ⟨-, rfl⟩
    · refine ⟨by simp [Tpq], ?_⟩
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hdvd => absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · refine ⟨by simp [Tpq], ?_⟩
      have : Fact (1 < p) := ⟨by omega⟩
      exact one_ne_zero
  · intro j hj
    rcases j with _ | j
    · simp only [List.take_zero, List.sum_nil, smul_zero]; rw [add_zero_fun]; exact hf
    · have hsum : ((((2 * q : ℕ) : ZMod p) :: List.replicate (τ - 2 * q) 1).take (j + 1)).sum =
          ((2 * q + min j (τ - 2 * q) : ℕ) : ZMod p) := by
        simp [List.take_succ_cons, List.take_replicate, List.sum_replicate]
      rw [hsum]
      simp only [List.length_cons, List.length_replicate] at hj
      exact isIFlow_shift hq hpq hf Q hQ (by omega) (by omega)
  · have hsum : (((2 * q : ℕ) : ZMod p) :: List.replicate (τ - 2 * q) 1).sum = (τ : ZMod p) := by
      simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, mul_one]
      rw [← Nat.cast_add, Nat.add_sub_cancel' hτ1]
    rw [hsum, hτ]
    have hoff := Q.other_end_not_mem hd hd' hdv hd'v hiv hid hid'
    refine ⟨(d'.1, !d'.2), i, Ne.symm hid', by rw [endVertex_flip]; exact hd'v, hiv, ?_⟩
    rw [Q.dirVal_step_flip f _ hd', Q.dirVal_step_off f _ hoff.1 hoff.2, ← ha.1]
    abel

theorem lem_9_5_c_main (p q : ℕ) (hq : 1 ≤ q) (hpq : 4 * q ≤ p) (f : E → ZMod p)
    (hnb : ¬ G.HasBalancedPair f) (Q : G.DirCycle)
    (hQ : ∀ d ∈ Q.darts, f d.1 = q ∨ f d.1 = -(q : ZMod p)) (v : V) (d : E × Bool) (hd : d ∈ Q.darts)
    (hdv : G.dartTail d = v) (i : E × Bool) (hiv : G.endVertex i = v) (hid : i ≠ d)
    (hJ : dirVal f d + dirVal f i ∉ Jpq p q) :
    dirVal f i ≠ q ∧ dirVal f i ≠ -(q : ZMod p) := by
  have hbal : dirVal f d + dirVal f i ≠ 0 := fun h0 => hnb ⟨v, d, i, Ne.symm hid, hdv, hiv, h0⟩
  have h2q : ((2 * q : ℕ) : ZMod p) ∈ Jpq p q := ⟨2 * q, le_rfl, by omega, rfl⟩
  have hm2q : -((2 * q : ℕ) : ZMod p) ∈ Jpq p q := by
    refine ⟨p - 2 * q, by omega, le_rfl, ?_⟩
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  rcases Sec4.pm_dirVal f d (hQ d hd) with ha | ha <;> rw [ha] at hJ hbal <;> constructor <;> intro hc <;>
    rw [hc] at hJ hbal
  · exact hJ (by push_cast; ring_nf; simpa [two_mul, mul_comm] using h2q)
  · exact hbal (add_neg_cancel _)
  · exact hbal (neg_add_cancel _)
  · exact hJ (by push_cast; ring_nf; simpa [two_mul, mul_comm, neg_add] using hm2q)

end EulerFlow.MGraph.Sec9

-- ==== EulerFlow.Sec9.Prop96
/-
EulerFlow/Sec9/Prop96.lean — Proposition 9.6 (tex l.822-837): every (p,q)-flow of an even loopless graph with all
degrees 0 or ≥ 4 is T-joined to a (p,q)-flow with a balanced pair (p ≥ 4q). Proposition 6.3 is its case q = 1.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow.MGraph.Sec9

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : MGraph V E}


/-- By Lemma 9.4, used as long as the edges that are not small contain a cycle (tex l.828-829). -/
theorem forest_reach (p q : ℕ) (hq : 1 ≤ q) (hpq : 4 * q ≤ p) (f : {f : E → ZMod p // G.IsIFlow (Ipq p q) f}) :
    ∃ f' : {f : E → ZMod p // G.IsIFlow (Ipq p q) f}, (G.stepGraph (Ipq p q) (Tpq p q)).Reachable f f' ∧
      ∀ Q : G.DirCycle, ∃ d ∈ Q.darts, f'.1 d.1 = q ∨ f'.1 d.1 = -(q : ZMod p) := by
  induction hn : rhoPQ q f.1 using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hacyc : ∀ Q : G.DirCycle, ∃ d ∈ Q.darts, f.1 d.1 = q ∨ f.1 d.1 = -(q : ZMod p)
    · exact ⟨f, SimpleGraph.Reachable.refl _, hacyc⟩
    · push Not at hacyc
      obtain ⟨Q, hQ⟩ := hacyc
      obtain ⟨ts, -, hsteps, hrho⟩ := lem_9_4_proved p q hq (by omega) G f.1 f.2 Q hQ
      have hf1 : G.IsIFlow (Ipq p q) (f.1 + fun e => Q.chi e • ts.sum) := by
        simpa [List.take_length] using hsteps.2 ts.length le_rfl
      have hreach := reachable_of_stepsAlong Q f.1 ts hsteps f.2 hf1
      obtain ⟨f', h', hf'⟩ := ih (rhoPQ q (f.1 + fun e => Q.chi e • ts.sum)) (by omega) ⟨_, hf1⟩ rfl
      exact ⟨f', hreach.trans h', hf'⟩

theorem prop_9_6_main (p q : ℕ) (hq : 1 ≤ q) (hpq : 4 * q ≤ p) (G : MGraph V E) (hE : Nonempty E)
    (hG : G.Loopless) (hdeg : ∀ v, G.degree v = 0 ∨ 4 ≤ G.degree v)
    (f : {f : E → ZMod p // G.IsIFlow (Ipq p q) f}) :
    ∃ f' : {f : E → ZMod p // G.IsIFlow (Ipq p q) f}, G.HasBalancedPair f'.1 ∧
      (G.stepGraph (Ipq p q) (Tpq p q)).Reachable f f' := by
  classical
  obtain ⟨fs, hreach, hfs⟩ := forest_reach p q hq hpq f
  by_cases hb : G.HasBalancedPair fs.1
  · exact ⟨fs, hb, hreach⟩
  by_cases hloc : ∃ Q : G.DirCycle, (∀ d ∈ Q.darts, fs.1 d.1 = q ∨ fs.1 d.1 = -(q : ZMod p)) ∧
      ∃ d ∈ Q.darts, ∃ d' ∈ Q.darts, G.dartHead d' = G.dartTail d ∧ ∃ i : E × Bool,
        G.endVertex i = G.dartTail d ∧ i ≠ d ∧ i ≠ (d'.1, !d'.2) ∧ dirVal fs.1 d + dirVal fs.1 i ∈ Jpq p q
  · -- Lemma 9.5 (b) applies
    obtain ⟨Q, hQ, d, hd, d', hd', hcons, i, hiv, hid, hid', hJ⟩ := hloc
    obtain ⟨ts, hsteps, hbal⟩ := lem_9_5_b_main p q hq hpq fs.1 fs.2 hb Q hQ _ d d' hd hd' rfl hcons i hiv
      hid hid' hJ
    have hf1 : G.IsIFlow (Ipq p q) (fs.1 + fun e => Q.chi e • ts.sum) := by
      simpa [List.take_length] using hsteps.2 ts.length le_rfl
    exact ⟨⟨_, hf1⟩, ⟨_, hbal⟩, hreach.trans (reachable_of_stepsAlong Q fs.1 ts hsteps fs.2 hf1)⟩
  · -- otherwise every vertex of a cycle of small edges has exactly two small ends: count (tex l.830-836)
    exfalso
    push Not at hloc
    set W := univ.filter (fun v => 4 ≤ G.degree v) with hW
    have hend_deg : ∀ e, 4 ≤ G.degree (G.src e) ∧ 4 ≤ G.degree (G.tgt e) := by
      intro e
      have hpos : ∀ i : E × Bool, 0 < G.degree (G.endVertex i) := fun i =>
        Finset.card_pos.mpr ⟨i, by simp⟩
      have h1 := hpos (e, false)
      have h2 := hpos (e, true)
      simp only [endVertex, Bool.false_eq_true, ite_false, ite_true] at h1 h2
      refine ⟨?_, ?_⟩
      · rcases hdeg (G.src e) with h | h <;> omega
      · rcases hdeg (G.tgt e) with h | h <;> omega
    have hend : ∀ (S : Finset E), ∀ e ∈ S, G.src e ∈ W ∧ G.tgt e ∈ W := fun S e _ => by
      simp [hW, (hend_deg e).1, (hend_deg e).2]
    have hWne : W.Nonempty := by
      obtain ⟨e⟩ := hE; exact ⟨G.src e, by simp [hW, (hend_deg e).1]⟩
    have hcardE : 2 * W.card ≤ Fintype.card E := by
      have h := Sec4.sum_degree (G := G)
      have : ∑ v ∈ W, 4 ≤ ∑ v, G.degree v := by
        calc ∑ v ∈ W, 4 ≤ ∑ v ∈ W, G.degree v := Finset.sum_le_sum (fun v hv => by simpa [hW] using hv)
          _ ≤ ∑ v, G.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_const, smul_eq_mul] at this; omega
    set Ss := univ.filter (fun e => fs.1 e = q ∨ fs.1 e = -(q : ZMod p)) with hSs
    set Sn := univ.filter (fun e => ¬ (fs.1 e = q ∨ fs.1 e = -(q : ZMod p))) with hSn
    have hSnlt : Sn.card < W.card := card_lt_of_acyclic Sn W hWne (hend Sn) (by
      intro Q hQ
      obtain ⟨d, hd, hds⟩ := hfs Q
      have := hQ d hd
      simp [hSn] at this
      rcases hds with h | h
      · exact this.1 h
      · exact this.2 h)
    have hSsle : Ss.card ≤ W.card := card_le_of_cycle_ends_two Ss W (hend Ss) (by
      intro Q hQ d hd
      have hQs : ∀ d ∈ Q.darts, fs.1 d.1 = q ∨ fs.1 d.1 = -(q : ZMod p) := fun d hd => by
        simpa [hSs] using hQ d hd
      obtain ⟨d', hd', hcons⟩ := Q.exists_enter hd
      have h12 : d ≠ (d'.1, !d'.2) := by intro h; exact Q.flip_not_mem hd' (h ▸ hd)
      have hset : (univ.filter fun i : E × Bool => i.1 ∈ Ss ∧ G.endVertex i = G.dartTail d) =
          {d, (d'.1, !d'.2)} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨his, hiv⟩
          by_contra hne
          push Not at hne
          have hJ := hloc Q hQs d hd d' hd' hcons i hiv hne.1 hne.2
          have hc := lem_9_5_c_main p q hq hpq fs.1 hb Q hQs _ d hd rfl i hiv hne.1 hJ
          have hsm : fs.1 i.1 = q ∨ fs.1 i.1 = -(q : ZMod p) := by simpa [hSs] using his
          rcases Sec4.pm_dirVal fs.1 i hsm with h | h
          · exact hc.1 h
          · exact hc.2 h
        · rintro (rfl | rfl)
          · exact ⟨hQ _ hd, rfl⟩
          · exact ⟨hQ d' hd', by rw [endVertex_flip]; exact hcons⟩
      rw [hset, Finset.card_pair h12])
    have hsplit : Ss.card + Sn.card = Fintype.card E := by
      rw [hSs, hSn, Finset.card_filter_add_card_filter_not]; rfl
    omega

/-- Proposition 9.6 with the value set and the step set given by equations (so that `q = 1` can be read with
`{x | x ≠ 0}` and `Tcyc`). -/
theorem prop_9_6_gen (p q : ℕ) (hq : 1 ≤ q) (hpq : 4 * q ≤ p) (I T : Set (ZMod p)) (hI : I = Ipq p q)
    (hT : T = Tpq p q) (G : MGraph V E) (hE : Nonempty E) (hG : G.Loopless)
    (hdeg : ∀ v, G.degree v = 0 ∨ 4 ≤ G.degree v) (f : {f : E → ZMod p // G.IsIFlow I f}) :
    ∃ f' : {f : E → ZMod p // G.IsIFlow I f}, G.HasBalancedPair f'.1 ∧ (G.stepGraph I T).Reachable f f' := by
  subst hI hT
  exact prop_9_6_main p q hq hpq G hE hG hdeg f

end EulerFlow.MGraph.Sec9

-- ==== EulerFlow.Sec6.Local
/-
EulerFlow/Sec6/Local.lean — Section 6 of the paper: Lemma 6.2 and Proposition 6.3 as the case q = 1 of Lemma 9.5
and Proposition 9.6 (the same argument with 1 in the place of q), and the small claims of tex l.524-527.
Part of the Lean 4 proof of the paper 'The Cranston–Li–Su–Wang–Xu (2026) conjecture is true' by Dave Goel.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

namespace EulerFlow.MGraph.Sec6

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : MGraph V E}


theorem prop_6_3_main (m : ℕ) (hm : 4 ≤ m) (G : MGraph V E) (hE : Nonempty E) (hG : G.Loopless)
    (hdeg : ∀ v, G.degree v = 0 ∨ 4 ≤ G.degree v) (f : {f : E → ZMod m // G.IsNZFlow f}) :
    ∃ f' : {f : E → ZMod m // G.IsNZFlow f}, G.HasBalancedPair f'.1 ∧
      (G.tStepGraph (Tcyc m)).Reachable f f' :=
  Sec9.prop_9_6_gen m 1 le_rfl (by omega) {x | x ≠ 0} (Tcyc m) (sec9_I_one_proved m (by omega)).1.symm
    (sec9_I_one_proved m (by omega)).2.symm G hE hG hdeg f

end EulerFlow.MGraph.Sec6

-- ==== EulerFlow.Main

/-! Main theorems of Goel (arXiv:2610.40863), assembled from the ported modules. -/

namespace EulerFlow

open MGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Theorem 2.4 of the paper. -/
theorem thm_2_4_main (m : ℕ) (hm : 4 ≤ m) (G : MGraph V E) (hev : G.IsEven) :
    (G.tStepGraph (Tcyc m)).Preconnected :=
  prop_3_4_proved (Tcyc m) (sec3_T_cyc_proved m (by omega)).2.2.1
    (sec3_T_cyc_proved m (by omega)).2.2.2
    (sec3_T_cyc_proved m (by omega)).1 (sec3_T_cyc_proved m (by omega)).2.1
    (fun V E _ _ _ _ G => G.IsEven)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h hl => isEven_deleteEdge hl h)
    (fun _ _ _ _ _ _ _ _ _ _ h hG hne he he' => isEven_splitOff (SplitData.of hG hne he he') h)
    (fun _ _ _ _ _ _ G _ hE hG hdeg f => MGraph.Sec6.prop_6_3_main m hm G hE hG hdeg f) G hev

/-- Theorem 1.1 (a): even graphs are `A`-flow-connected for `|A| ≥ 4`. -/
theorem thm_1_1_a_main (G : MGraph V E) (hev : G.IsEven) (A : Type) [AddCommGroup A] [Fintype A]
    (hA : 4 ≤ Fintype.card A) : G.FlowConnected A :=
  thm_2_3_proved A hA G hev

/-- Theorem 1.1 (b): even graphs are `k`-flow-connected for `k ≥ 4`. -/
theorem thm_1_1_b_main (G : MGraph V E) (hev : G.IsEven) (k : ℕ) (hk : 4 ≤ k) :
    G.KFlowConnected k :=
  Sec8.thm_1_1_b_proved G hev k hk (thm_2_4_main k hk G hev)

end EulerFlow


/-! ### Bridge to the site statement (opus-1)

Goel (arXiv:2610.40863) proves the conjecture of arXiv:2606.24685 for `k ≥ 4` and `|A| ≥ 4`; his Lean
development (Apache 2.0, github.com/david44hello/papers_supporting_materials, tag
cranston-li-su-wang-xu-2026-conjecture-v2.00) is included above. Here: the edge set of a directed cycle
is a minimal nonempty even edge set, so Goel's steps are adjacencies of the site statement; `k = 2`
follows from Goel's lemma joining constant flows on Eulerian orientations; `k = 0` is vacuous and
`|A| = 2` has a single nowhere-zero flow. -/

namespace OMA.Bridge2606

open EulerFlow EulerFlow.MGraph Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def toG (src tgt : E → V) : MGraph V E := ⟨src, tgt⟩

theorem sdeg_eq_deg (src tgt : E → V) (S : Finset E) (v : V) :
    (toG src tgt).sdeg S v = OMA.S_arxiv_2606_24685.deg src tgt S v := by
  rw [sdeg_eq_sum, OMA.S_arxiv_2606_24685.deg, sum_add_distrib, card_filter, card_filter]
  rfl

/-- The edge set of a directed cycle has no proper nonempty even subset. -/
theorem cycle_minimal (G : MGraph V E) (Q : G.DirCycle) (D : Finset E)
    (hD : D ⊆ (Q.darts.map Prod.fst).toFinset) (hne : D.Nonempty)
    (hev : ∀ v, Even (G.sdeg D v)) : D = (Q.darts.map Prod.fst).toFinset := by
  have step : ∀ d ∈ Q.darts, ∀ d' ∈ Q.darts, G.dartTail d' = G.dartHead d → d.1 ∈ D → d'.1 ∈ D := by
    intro d hd d' hd' htl hdD
    by_contra hd'D
    have hset : (univ.filter fun i : E × Bool => i.1 ∈ D ∧ G.endVertex i = G.dartHead d) =
        {(d.1, !d.2)} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hiD, hiv⟩
        by_contra hne'
        by_cases hid' : i = d'
        · exact hd'D (hid' ▸ hiD)
        · obtain ⟨h1, h2⟩ := Q.other_end_not_mem hd' hd htl rfl hiv hid' hne'
          have hC := hD hiD
          rw [List.mem_toFinset, List.mem_map] at hC
          obtain ⟨dd, hdd, hdde⟩ := hC
          obtain ⟨e, b⟩ := i
          obtain ⟨e', b'⟩ := dd
          simp only at hdde
          subst hdde
          cases b <;> cases b' <;> simp_all
      · rintro rfl
        exact ⟨hdD, rfl⟩
    have h1 := hev (G.dartHead d)
    unfold sdeg at h1
    rw [hset, card_singleton] at h1
    exact Nat.not_even_one h1
  set L := Q.darts with hL
  have hm : 0 < L.length := List.length_pos_iff.mpr Q.ne_nil
  have hsucc : ∀ j (hj : j < L.length),
      G.dartTail (L[(j + 1) % L.length]'(Nat.mod_lt _ hm)) = G.dartHead (L[j]'hj) := by
    intro j hj
    have h := List.getElem_of_eq Q.heads_eq_rotate (i := j) (by simpa using hj)
    rw [List.getElem_map, List.getElem_rotate, List.getElem_map] at h
    simp only [List.length_map] at h
    exact h.symm
  obtain ⟨e0, he0⟩ := hne
  have hC0 := hD he0
  rw [List.mem_toFinset, List.mem_map] at hC0
  obtain ⟨d0, hd0, rfl⟩ := hC0
  obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hd0
  have hall : ∀ n, (L[(j0 + n) % L.length]'(Nat.mod_lt _ hm)).1 ∈ D := by
    intro n
    induction n with
    | zero =>
      have : (j0 + 0) % L.length = j0 := by rw [Nat.add_zero, Nat.mod_eq_of_lt hj0]
      simpa only [this] using he0
    | succ n ih =>
      have hj : (j0 + n) % L.length < L.length := Nat.mod_lt _ hm
      have key := step _ (List.getElem_mem hj) _ (List.getElem_mem (Nat.mod_lt _ hm))
        (hsucc _ hj) ih
      have : ((j0 + n) % L.length + 1) % L.length = (j0 + (n + 1)) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa only [this] using key
  apply le_antisymm hD
  intro e he
  rw [List.mem_toFinset, List.mem_map] at he
  obtain ⟨dd, hdd, rfl⟩ := he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdd
  have h := hall (j + L.length - j0)
  have : (j0 + (j + L.length - j0)) % L.length = j := by
    rw [show j0 + (j + L.length - j0) = j + L.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  simpa only [this] using h

theorem isCycle_dirCycle (src tgt : E → V) (Q : (toG src tgt).DirCycle) :
    OMA.S_arxiv_2606_24685.IsCycle src tgt (Q.darts.map Prod.fst).toFinset := by
  refine ⟨?_, fun v => ?_, fun D hD hne hev => ?_⟩
  · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ Q.ne_nil
    exact ⟨d.1, List.mem_toFinset.mpr (List.mem_map_of_mem hd)⟩
  · rw [← sdeg_eq_deg]; exact even_sdeg_cycle Q v
  · exact cycle_minimal _ Q D hD hne (fun v => by rw [sdeg_eq_deg]; exact hev v)

theorem flowAdj_step {A : Type} [AddCommGroup A] (src tgt : E → V) (Q : (toG src tgt).DirCycle)
    (f : E → A) (t : A) :
    OMA.S_arxiv_2606_24685.FlowAdj src tgt f (f + fun e => Q.chi e • t) := by
  refine ⟨_, isCycle_dirCycle src tgt Q, fun e he => ?_⟩
  have h0 : Q.chi e = 0 := Q.chi_eq_zero (fun d hd hde => he (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨d, hd, hde⟩)))
  simp [h0]

theorem flowAdj_symm {A : Type} {src tgt : E → V} {f g : E → A}
    (h : OMA.S_arxiv_2606_24685.FlowAdj src tgt f g) : OMA.S_arxiv_2606_24685.FlowAdj src tgt g f := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun e he => (h e he).symm⟩

theorem reconf_of_preconnected {A : Type} [AddCommGroup A] (src tgt : E → V) (I T : Set A)
    (P : (E → A) → Prop) (hP : ∀ f, P f ↔ (toG src tgt).IsIFlow I f)
    (hpre : ((toG src tgt).stepGraph I T).Preconnected) : OMA.S_arxiv_2606_24685.Reconf src tgt P := by
  intro f g hf hg
  have hr := hpre ⟨f, (hP f).1 hf⟩ ⟨g, (hP g).1 hg⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  refine Relation.ReflTransGen.lift (p := fun a b => P a ∧ P b ∧ OMA.S_arxiv_2606_24685.FlowAdj src tgt a b)
    (fun x : {F : E → A // (toG src tgt).IsIFlow I F} => x.1) (fun x y hxy => ?_) _ _ hr
  refine ⟨(hP _).2 x.2, (hP _).2 y.2, ?_⟩
  show OMA.S_arxiv_2606_24685.FlowAdj src tgt x.1 y.1
  simp only [MGraph.stepGraph, SimpleGraph.fromRel_adj] at hxy
  rcases hxy.2 with ⟨Q, t, _, _, h⟩ | ⟨Q, t, _, _, h⟩
  · rw [h]; exact flowAdj_step src tgt Q x.1 t
  · rw [h]; exact flowAdj_symm (flowAdj_step src tgt Q y.1 t)

/-- The integer `2`-flows form a single class: they are the constant flows of Eulerian orientations. -/
theorem kflow_two (src tgt : E → V) : ((toG src tgt).kFlowGraph 2).Preconnected := by
  have hI : ∀ y ∈ Ik (2 : ℤ), -y ∈ Ik 2 := fun y hy => by simpa [Ik, abs_neg] using hy
  have h1 : (1 : ℤ) ∈ Ik 2 := by simp [Ik]
  have repr : ∀ x : {F : E → ℤ // (toG src tgt).IsIFlow (Ik 2) F},
      ∃ D, (toG src tgt).IsEulerOrient D ∧ x.1 = constFlow 1 D := by
    intro x
    have hpm : ∀ e, x.1 e = 1 ∨ x.1 e = -1 := by
      intro e
      have := x.2.2 e
      simp only [Ik, Set.mem_setOf_eq] at this
      rcases abs_cases (x.1 e) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at this <;> omega
    refine ⟨fun e => decide (x.1 e = -1), ?_, ?_⟩
    · rw [isEulerOrient_iff]
      have : (fun e => if decide (x.1 e = -1) = true then (-1 : ℤ) else 1) = x.1 := by
        funext e; rcases hpm e with h | h <;> simp [h]
      rw [this]; exact x.2.1
    · funext e
      rcases hpm e with h | h <;> simp [constFlow, h]
  intro x y
  obtain ⟨Dx, hDx, ex⟩ := repr x
  obtain ⟨Dy, hDy, ey⟩ := repr y
  have hr := reachable_constFlow (G := toG src tgt) (I := Ik 2) (T := {t : ℤ | t ≠ 0}) hI
    (by simp) (fun t ht => by simpa using ht) h1 (Or.inr (by simp)) hDx hDy
  have e1 : x = ⟨_, isIFlow_constFlow hI hDx h1⟩ := Subtype.ext ex
  have e2 : y = ⟨_, isIFlow_constFlow hI hDy h1⟩ := Subtype.ext ey
  rw [e1, e2]
  exact hr

theorem eq_of_card_two {A : Type} [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 2)
    {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  classical
  by_contra hxy
  have h3 : ({0, x, y} : Finset A).card = 3 := by
    rw [card_insert_of_notMem (by simp [Ne.symm hx, Ne.symm hy]), card_pair hxy]
  have := card_le_univ ({0, x, y} : Finset A)
  omega

end OMA.Bridge2606

open OMA.Bridge2606 EulerFlow EulerFlow.MGraph in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_24685.main := by
  intro V E _ _ _ src tgt hE
  classical
  have hev : (toG src tgt).IsEven := fun v => by
    rw [degree_eq_sdeg_univ, sdeg_eq_deg]; exact hE.2 v
  refine ⟨fun k hk => ?_, fun A _ _ hA => ?_⟩
  · rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · obtain ⟨j, rfl⟩ := hk
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · intro f g hf hg
        by_cases hEmp : IsEmpty E
        · have : f = g := funext fun e => isEmptyElim e
          rw [this]
        · obtain ⟨e⟩ := not_isEmpty_iff.mp hEmp
          have h := (hf.2 e).2
          push_cast at h
          exact absurd h (not_lt.mpr (abs_nonneg _))
      · refine reconf_of_preconnected src tgt (Ik 2) {x | x ≠ 0} _ (fun f => ?_) (kflow_two src tgt)
        simp only [MGraph.IsIFlow, Ik, Set.mem_setOf_eq]
        refine and_congr Iff.rfl (forall_congr' fun e => ?_)
        push_cast
        omega
    · refine reconf_of_preconnected src tgt (Ik (k : ℤ)) {x | x ≠ 0} _ (fun f => ?_)
        (thm_1_1_b_main (toG src tgt) hev k hk4)
      simp only [MGraph.IsIFlow, Ik, Set.mem_setOf_eq]
      refine and_congr Iff.rfl (forall_congr' fun e => ?_)
      omega
  · have hpos : 0 < Fintype.card A := Fintype.card_pos
    by_cases h2 : Fintype.card A = 2
    · intro f g hf hg
      have : f = g := funext fun e => eq_of_card_two h2 (hf.2 e) (hg.2 e)
      rw [this]
    · obtain ⟨j, hj⟩ := hA
      refine reconf_of_preconnected src tgt {x : A | x ≠ 0} {x | x ≠ 0} _ (fun f => Iff.rfl)
        (thm_1_1_a_main (toG src tgt) hev A (by omega))
