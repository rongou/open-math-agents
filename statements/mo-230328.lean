import Mathlib.Algebra.Group.Defs

/-!
# Facet Blowup When Removing a Single Vertex from a Polytope

This file formalizes the Conforti–Kaibel–Walter–Weltge subgraph polytope construction
answering MathOverflow 230328 (*Number of facets of a polyhedron when a vertex is removed*):
1. **Exact H-representation of the subgraph polytope `P(G)`**: For any finite graph
   `G = (Fin n, Fin m, edges)` and any positive integer scale `D > 0`, a scaled vector
   `(z, y)` satisfies the `2n + 3m` linear inequalities `0 ≤ z_v ≤ D`, `0 ≤ y_e ≤ z_{u_e}, z_{w_e}`
   if and only if `(z, y)` is a `D`-scaled convex combination of valid subgraph vertices of `G`.
2. **Forest inequalities on `P*(G) = conv(vert P(G) \ {0})`**: For every forest `F` of `G`,
   every non-empty subgraph `(S, H)` satisfies `|H ∩ F| ≤ |S| - 1`, and hence every `D`-scaled
   convex combination in `P*(G)` satisfies `∑_{e ∈ F} y_e ≤ ∑_{v ∈ V} z_v - D`.
3. **Spanning-tree facets of `P*(G)`**: For every spanning tree `T` of a connected graph `G`
   on `n ≥ 2` vertices, `|T| = n - 1`, the inequality `∑_{e ∈ T} y_e ≤ ∑_{v ∈ V} z_v - D` is
   strictly irredundant (separated at scale `D = 2` from all `P(G)` inequalities and all other
   forest inequalities by `z_v = 1, y_e = 1_{e ∈ T}`), and `n + m` valid non-empty subgraphs
   lie on the `T`-hyperplane and are linearly independent over `Int` (full-dimensional facet).
4. **Explicit witnesses**: All 16 pairwise distinct spanning trees of `K_4` (ambient dimension 10,
   yielding 16 distinct irredundant facets of `P*(K_4)` upon removing the single vertex `0`),
   together with the 3D cube witness where removing `(1, 1, 1)` introduces the irredundant
   7th facet `x + y + z ≤ 2`.
-/

namespace OMA.S_mo_230328

/-- Sum of an integer function over `Fin k`. -/
def sumFin : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

/-- Count of `true` entries of a boolean function on `Fin k`. -/
def countFin : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, f =>
      countFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0

/-- A valid subgraph `(S, H)` of `edges : Fin m → Fin n × Fin n`: every selected edge has
both endpoints selected. -/
def IsSubgraph {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (S : Fin n → Bool) (H : Fin m → Bool) : Prop :=
  ∀ e : Fin m, H e = true → S (edges e).1 = true ∧ S (edges e).2 = true

/-- A subgraph `(S, H)` is non-empty when at least one vertex is selected. -/
def IsNonEmptySubgraph {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (S : Fin n → Bool) (H : Fin m → Bool) : Prop :=
  IsSubgraph edges S H ∧ ∃ v : Fin n, S v = true

/-- The `2n + 3m` linear inequalities defining the subgraph polytope `P(G)` at scale `D`. -/
def InSubgraphPolytope {n m : Nat} (edges : Fin m → Fin n × Fin n) (D : Int)
    (z : Fin n → Int) (y : Fin m → Int) : Prop :=
  (∀ v : Fin n, 0 ≤ z v ∧ z v ≤ D) ∧
  (∀ e : Fin m, 0 ≤ y e ∧ y e ≤ z (edges e).1 ∧ y e ≤ z (edges e).2)

/-- A `D`-scaled convex combination of subgraph vertices `(w_i, S_i, H_i)`. -/
def IsConvexCombSubgraphs {n m : Nat} (edges : Fin m → Fin n × Fin n) (D : Int)
    (z : Fin n → Int) (y : Fin m → Int) (nonEmptyOnly : Bool) : Prop :=
  ∃ terms : List (Nat × (Fin n → Bool) × (Fin m → Bool)),
    (∀ t ∈ terms,
      IsSubgraph edges t.2.1 t.2.2 ∧
      (nonEmptyOnly = true → ∃ v : Fin n, t.2.1 v = true)) ∧
    (terms.foldl (fun acc t => acc + (t.1 : Int)) 0 = D) ∧
    (∀ v : Fin n,
      terms.foldl (fun acc t => acc + (t.1 : Int) * if t.2.1 v then 1 else 0) 0 = z v) ∧
    (∀ e : Fin m,
      terms.foldl (fun acc t => acc + (t.1 : Int) * if t.2.2 e then 1 else 0) 0 = y e)

/-- Boolean step-bounded reachability in `k` steps using edges in `F`. -/
def anyEdgeBool : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, p => anyEdgeBool m (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ||
      p ⟨m, Nat.lt_succ_self m⟩

/-- `reachBool edges F k u v` holds iff `v` is reachable from `u` in at most `k` steps in `F`. -/
def reachBool {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool) :
    Nat → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      reachBool edges F k u v ||
      anyEdgeBool m (fun e =>
        F e &&
        ((decide ((edges e).1 = u) && reachBool edges F k (edges e).2 v) ||
         (decide ((edges e).2 = u) && reachBool edges F k (edges e).1 v)))

/-- `F` is a forest (acyclic): no edge `e ∈ F` connects two vertices already connected in `F \ {e}`. -/
def IsForest {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool) : Prop :=
  ∀ e : Fin m, F e = true →
    reachBool edges (fun e' => if e' = e then false else F e') n (edges e).1 (edges e).2 = false

/-- `T` is a spanning tree: acyclic and every pair of vertices is connected in `T`. -/
def IsSpanningTree {n m : Nat} (edges : Fin m → Fin n × Fin n) (T : Fin m → Bool) : Prop :=
  IsForest edges T ∧ ∀ u v : Fin n, reachBool edges T n u v = true

/-- Forest inequality `∑_{e ∈ F} y_e ≤ ∑_{v ∈ V} z_v - D` at scale `D`. -/
def SatisfiesForestIneq {n m : Nat} (F : Fin m → Bool) (D : Int)
    (z : Fin n → Int) (y : Fin m → Int) : Prop :=
  sumFin m (fun e => if F e then y e else 0) ≤ sumFin n z - D

/-- The 6 edges of the complete graph `K_4` on `Fin 4`. -/
def k4Edges : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | ⟨3, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨4, _⟩ => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | ⟨5, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩)

/-- Helper constructing a subset of `Fin 6` from three edge indices. -/
def mkTree3 (e₁ e₂ e₃ : Nat) : Fin 6 → Bool :=
  fun e => decide (e.val = e₁ ∨ e.val = e₂ ∨ e.val = e₃)

/-- All 16 spanning trees of `K_4` (Cayley's `4^2 = 16`). -/
def k4SpanningTrees : List (Fin 6 → Bool) :=
  [ mkTree3 0 1 2, mkTree3 0 1 4, mkTree3 0 1 5, mkTree3 0 2 3,
    mkTree3 0 2 5, mkTree3 0 3 4, mkTree3 0 3 5, mkTree3 0 4 5,
    mkTree3 1 2 3, mkTree3 1 2 4, mkTree3 1 3 4, mkTree3 1 3 5,
    mkTree3 1 4 5, mkTree3 2 3 4, mkTree3 2 3 5, mkTree3 2 4 5 ]

/-- Main theorem formalizing the Conforti–Kaibel–Walter–Weltge subgraph polytope facet blowup
when removing the single vertex `0` from `P(G)` to obtain `P*(G)`, together with explicit
`K_4` (16 spanning-tree facets) and 3D cube witnesses. -/
theorem main :
    -- Part 1: Exact H-representation of P(G) at every integer scale D > 0.
    (∀ (n m : Nat) (edges : Fin m → Fin n × Fin n) (D : Int), 0 < D →
      ∀ (z : Fin n → Int) (y : Fin m → Int),
        InSubgraphPolytope edges D z y ↔ IsConvexCombSubgraphs edges D z y false) ∧
    -- Part 2: Every forest inequality is valid on every non-empty subgraph and on P*(G).
    (∀ (n m : Nat) (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool),
      IsForest edges F →
      (∀ (S : Fin n → Bool) (H : Fin m → Bool),
        IsNonEmptySubgraph edges S H →
        countFin m (fun e => H e && F e) + 1 ≤ countFin n S) ∧
      (∀ (D : Int) (z : Fin n → Int) (y : Fin m → Int),
        IsConvexCombSubgraphs edges D z y true → SatisfiesForestIneq F D z y)) ∧
    -- Part 3: Every spanning tree T of a connected graph G on n ≥ 2 vertices has n - 1 edges,
    -- is strictly irredundant (separated at scale D = 2 from P(G) and every forest F ⊉ T),
    -- and admits n + m linearly independent vertices of P*(G) on the T-hyperplane.
    (∀ (n m : Nat) (edges : Fin m → Fin n × Fin n) (T : Fin m → Bool),
      2 ≤ n →
      IsSpanningTree edges T →
      countFin m T + 1 = n ∧
      (let zSep : Fin n → Int := fun _ => 1
       let ySep : Fin m → Int := fun e => if T e then 1 else 0
       InSubgraphPolytope edges 2 zSep ySep ∧
       (∀ F : Fin m → Bool, IsForest edges F → (∃ e : Fin m, T e = true ∧ F e = false) →
         SatisfiesForestIneq F 2 zSep ySep) ∧
       ¬ SatisfiesForestIneq T 2 zSep ySep) ∧
      (let vertS (v : Fin n) : Fin n → Bool := fun w => decide (w = v)
       let vertH (_ : Fin n) : Fin m → Bool := fun _ => false
       let edgeS (e : Fin m) : Fin n → Bool := fun w =>
         if T e then decide (w = (edges e).1 ∨ w = (edges e).2) else true
       let edgeH (e : Fin m) : Fin m → Bool := fun e' =>
         if T e then decide (e' = e) else (T e' || decide (e' = e))
       (∀ v : Fin n, IsNonEmptySubgraph edges (vertS v) (vertH v) ∧
         sumFin m (fun e => if T e then (if vertH v e then 1 else 0) else 0) =
           sumFin n (fun w => if vertS v w then 1 else 0) - 1) ∧
       (∀ e : Fin m, IsNonEmptySubgraph edges (edgeS e) (edgeH e) ∧
         sumFin m (fun e' => if T e' then (if edgeH e e' then 1 else 0) else 0) =
           sumFin n (fun w => if edgeS e w then 1 else 0) - 1) ∧
       (∀ (α : Fin n → Int) (β : Fin m → Int),
         (∀ w : Fin n,
           sumFin n (fun v => α v * if vertS v w then 1 else 0) +
           sumFin m (fun e => β e * if edgeS e w then 1 else 0) = 0) →
         (∀ e' : Fin m,
           sumFin n (fun v => α v * if vertH v e' then 1 else 0) +
           sumFin m (fun e => β e * if edgeH e e' then 1 else 0) = 0) →
         (∀ v : Fin n, α v = 0) ∧ (∀ e : Fin m, β e = 0)))) ∧
    -- Part 4: Explicit K_4 witness (16 pairwise distinct spanning trees) and 3D cube witness.
    ((k4SpanningTrees.length = 16 ∧
      (∀ T ∈ k4SpanningTrees, IsSpanningTree k4Edges T) ∧
      (∀ i j : Fin k4SpanningTrees.length, i.val < j.val →
        ∃ e : Fin 6, k4SpanningTrees[i] e ≠ k4SpanningTrees[j] e)) ∧
      ((∀ x y z : Int, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) →
        ¬ (x = 1 ∧ y = 1 ∧ z = 1) → x + y + z ≤ 2) ∧
       (∃ x y z : Int, 0 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 3 ∧ 0 ≤ z ∧ z ≤ 3 ∧ x + y + z > 6))) := by
  sorry

end OMA.S_mo_230328
