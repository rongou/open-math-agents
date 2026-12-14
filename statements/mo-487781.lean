import Mathlib

/-!
# Spine of outer space (a local picture)

Source: https://mathoverflow.net/questions/487781
Credit: @bufoproover

Let `L_n` and `L_n^r` be the spines of rank-`n` unreduced and reduced
outer space, respectively, with `n ≥ 2`. Their vertices are represented
by finite connected marked graphs of minimum valence three. Loops and
parallel edges are allowed, and a loop contributes two to the valence.
In the reduced spine, deleting any open edge must leave a connected graph.

A marking is a homotopy equivalence from the fixed `n`-petalled rose.
Graphs are taken up to vertex-preserving homeomorphism respecting the
markings up to free homotopy. The code uses representatives and tests
distinctness modulo this equivalence. Edge intervals are parametrized
only to realize the graphs, not to specify metrics.

The spine order is `x ≤ y` when `y` collapses to `x`. Here only the
single-edge case is needed: a non-loop edge is contracted, and the
quotient is identified with the target graph in a way that respects the
marking up to free homotopy. The height of `x` is its vertex count minus
one.

In either spine, let `x_1, …, x_m` be distinct elements of a common
height `t`, with `m ≥ 1`. For each `k`, let `Y_k` contain all elements of
the same spine of height `t + 1` that collapse to `x_k` by contracting
exactly one edge. Must there be an index `l` and an element of `Y_l`
belonging to no `Y_i` for `i ≠ l`? The index `l` is existential, and
`Fin m` represents the indices `1, …, m` by adding one to its values.
There is no exclusion of maximal height. The source suggests the
Whitehead norm for roses; the affirmative statement below is the
question for arbitrary common height.
-/

namespace OMA.S_mo_487781

open unitInterval

abbrev FiniteGraph :=
  Σ v : ℕ, Σ e : ℕ,
    {g : Graph (Fin v) (Fin e) //
      g.vertexSet = Set.univ ∧
        ∀ i : Fin e, ∃ p : Fin v × Fin v, g.IsLink i p.1 p.2}

noncomputable def ends (G : FiniteGraph) (i : Fin G.2.1) :
    Fin G.1 × Fin G.1 :=
  Classical.choose (G.2.2.property.2 i)

abbrev Cells (v e : ℕ) := Fin v ⊕ (Fin e × I)

def attaching {v e : ℕ} (p : Fin e → Fin v × Fin v) :
    Cells v e → Cells v e → Prop :=
  fun a b =>
    ∃ i : Fin e,
      (a = Sum.inr (i, 0) ∧ b = Sum.inl (p i).1) ∨
      (a = Sum.inr (i, 1) ∧ b = Sum.inl (p i).2)

noncomputable def realize {v e : ℕ} (p : Fin e → Fin v × Fin v) : TopCat.{0} :=
  letI : TopologicalSpace (Fin v) := ⊥
  letI : TopologicalSpace (Fin e) := ⊥
  TopCat.of (Quot (attaching p))

noncomputable def graphSpace (G : FiniteGraph) : TopCat.{0} :=
  realize (ends G)

noncomputable def rose (n : ℕ) : TopCat.{0} :=
  realize (v := 1) (e := n) (fun _ => (0, 0))

noncomputable def vertexPoint (G : FiniteGraph) (v : Fin G.1) : graphSpace G :=
  Quot.mk (attaching (ends G)) (Sum.inl v)

noncomputable def edgePoint (G : FiniteGraph) (e : Fin G.2.1) (s : I) :
    graphSpace G :=
  Quot.mk (attaching (ends G)) (Sum.inr (e, s))

def admissible (reduced : Bool) (G : FiniteGraph) : Prop :=
  IsConnected (Set.univ : Set (graphSpace G)) ∧
    (∀ v : Fin G.1, 3 ≤ Nat.card
      {p : Fin G.2.1 × Bool //
        (if p.2 = true then (ends G p.1).2 else (ends G p.1).1) = v}) ∧
    (reduced = true → ∀ e : Fin G.2.1,
      IsConnected ((edgePoint G e '' Set.Ioo (0 : I) 1)ᶜ))

abbrev MarkedGraph (n : ℕ) (reduced : Bool) :=
  Σ G : {G : FiniteGraph // admissible reduced G},
    ContinuousMap.HomotopyEquiv (rose n) (graphSpace G.val)

def sameMarkedGraph {n : ℕ} {reduced : Bool}
    (x y : MarkedGraph n reduced) : Prop :=
  ∃ f : graphSpace x.1.val ≃ₜ graphSpace y.1.val,
    (fun p => f p) '' Set.range (vertexPoint x.1.val) =
      Set.range (vertexPoint y.1.val) ∧
    ContinuousMap.Homotopic
      ((⟨fun p => f p, f.continuous⟩ :
        ContinuousMap (graphSpace x.1.val) (graphSpace y.1.val)).comp x.2.toFun)
      y.2.toFun

def collapsesOneEdge {n : ℕ} {reduced : Bool}
    (y x : MarkedGraph n reduced) : Prop :=
  ∃ (e : Fin y.1.val.2.1)
    (q : ContinuousMap (graphSpace y.1.val) (graphSpace x.1.val)),
    (ends y.1.val e).1 ≠ (ends y.1.val e).2 ∧
    Function.Surjective q ∧
    (fun p => q p) '' Set.range (vertexPoint y.1.val) =
      Set.range (vertexPoint x.1.val) ∧
    (∀ a b : graphSpace y.1.val, q a = q b ↔
      a = b ∨ (a ∈ Set.range (edgePoint y.1.val e) ∧
        b ∈ Set.range (edgePoint y.1.val e))) ∧
    ContinuousMap.Homotopic (q.comp y.2.toFun) x.2.toFun

def height {n : ℕ} {reduced : Bool} (x : MarkedGraph n reduced) : ℕ :=
  x.1.val.1 - 1

def expansions {n : ℕ} {reduced : Bool} (t : ℕ)
    (x : MarkedGraph n reduced) : Set (MarkedGraph n reduced) :=
  {y | height y = t + 1 ∧ collapsesOneEdge y x}

theorem main :
    ∀ (n : ℕ) (_ : 2 ≤ n) (reduced : Bool) (t m : ℕ) (_ : 0 < m)
      (x : Fin m → MarkedGraph n reduced),
      Pairwise (fun i j => ¬ sameMarkedGraph (x i) (x j)) →
      (∀ i, height (x i) = t) →
      ∃ (l : Fin m) (y : MarkedGraph n reduced),
        y ∈ expansions t (x l) ∧
          ∀ i : Fin m, i ≠ l → y ∉ expansions t (x i) := by
  sorry

end OMA.S_mo_487781
