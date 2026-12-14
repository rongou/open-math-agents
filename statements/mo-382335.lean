import Mathlib.Logic.Basic

/-!
# MathOverflow 382335: Multivariate Spinor-Contraction Polynomials Associated to Finite Graphs

Formalization of the spinor-contraction graph polynomials `I_G` (affine and homogeneous
`I_G^{hom}`), the Vandermonde-type denominator `J_G`, and the neighbor-equivalence
local-permutation representation from MathOverflow 382335:

1. **Spinor contraction equals neighbor-equivalence sum (Edit 4)**:
   For every valid finite simple oriented graph `G = (V, E)`, the full Einstein-summation
   contraction of symmetrized vertex spinors `p^i` against `∏_{(i,j) ∈ E} ω^{A_{ij} A_{ji}}`
   equals the sum over all local neighbor-permutation tuples `π ∈ ∏_{v ∈ V} S(N(v))` of
   `∏_{(i,j) ∈ E} (x_{π_i(j)} y_{π_j(i)} - y_{π_i(j)} x_{π_j(i)})`.
2. **Orientation sign-invariance, homogeneity, translation, `GL_2`/`SL_2`-covariance, and
   projective `(ℂ×)^n`-scaling (Properties 1, 2 & Edit 2)**:
   - Reversing any oriented edge negates `I_G^{hom}` and `I_G`.
   - `I_G` is homogeneous of degree `|E|` and translation-invariant.
   - Under `M = [[a, b], [c, d]]`, both `I_G^{hom}` and `J_G` scale by `(ad - bc)^{|E|}`
     (in particular strictly `SL_2`-invariant when `ad - bc = 1`).
   - Under independent vertex rescalings `(x_v, y_v) ↦ (λ_v x_v, λ_v y_v)`, both `I_G^{hom}`
     and `J_G` scale by the identical factor `∏_{v < n} λ_v^{deg(v)}`, so `Z_G = I_G^{hom} / J_G`
     is projectively well-defined on `(ℙ^1)^n`.
3. **Graph automorphism covariance (Property 3)**:
   For every graph automorphism `σ`, `I_G^{hom}(x ∘ σ, y ∘ σ) = (-1)^{rev(E, σ)} I_G^{hom}(x, y)`
   and `I_G(x ∘ σ) = (-1)^{rev(E, σ)} I_G(x)`.
4. **Disjoint union multiplicativity (Property 4)**:
   `I_{G_1 ⊔ G_2}^{hom} = I_{G_1}^{hom} · I_{G_2}^{hom}` and `I_{G_1 ⊔ G_2} = I_{G_1} · I_{G_2}`.
5. **Complete graphs `K_n` (Property 5)**:
   Every transposition `τ_{u,v}` (`u < v < n`) reverses `2(v - u - 1) + 1` edges, so `I_{K_n}`
   is alternating and vanishes whenever `x_u = x_v`.
6. **All four explicit examples from the post**:
   Exact universal polynomial identities over `Int` for `K_3`, `P_3`, `K_4`, and `K_{2,2}`.
-/

namespace OMA.S_mo_382335

/-- A finite simple oriented graph on `{0, ..., n - 1}`: endpoints in range, no loops,
no duplicate edges, and no opposite edge pairs. -/
def isValidGraph (n : Nat) (edges : List (Nat × Nat)) : Prop :=
  edges.Nodup ∧
  (∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
  (∀ e ∈ edges, (e.2, e.1) ∉ edges)

/-- The neighbor list of vertex `v` in an oriented simple graph. -/
def neighbors (edges : List (Nat × Nat)) (v : Nat) : List Nat :=
  edges.filterMap fun e =>
    if e.1 == v then some e.2
    else if e.2 == v then some e.1
    else none

/-- Insert `x` at every position in a list. -/
def insertEverywhere {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

/-- All permutations of a list. -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

/-- Association-list lookup with fallback to the key itself. -/
def lookupAssoc (pairs : List (Nat × Nat)) (k : Nat) : Nat :=
  match pairs with
  | [] => k
  | (a, b) :: rest => if a == k then b else lookupAssoc rest k

/-- Homogeneous spinor component `p^{ij}_A = (x_j, y_j)` with `false ↦ 1`, `true ↦ 2`. -/
def spinorHom (x y : Nat → Int) (j : Nat) (idx : Bool) : Int :=
  if idx then y j else x j

/-- Symmetrized vertex tensor `p^v_{A_{v j_1}, ..., A_{v j_κ}}` at vertex `v`. -/
def vertexTensorHom (edges : List (Nat × Nat)) (x y : Nat → Int)
    (A : Nat → Nat → Bool) (v : Nat) : Int :=
  let nbrs := neighbors edges v
  ((perms nbrs).map fun p =>
    ((nbrs.zip p).map fun jp => spinorHom x y jp.2 (A v jp.1)).prod).sum

/-- Full tensor product `p = ∏_{v < n} p^v` over all vertices. -/
def fullTensorHom (n : Nat) (edges : List (Nat × Nat)) (x y : Nat → Int)
    (A : Nat → Nat → Bool) : Int :=
  ((List.range n).map (vertexTensorHom edges x y A)).prod

/-- Symplectic contraction matrix `ω = [[0, 1], [-1, 0]]`. -/
def omegaForm (a b : Bool) : Int :=
  match a, b with
  | false, true => 1
  | true, false => -1
  | _, _ => 0

/-- All assignments of spinor indices `(A_{ij}, A_{ji}) ∈ {1, 2}^2` to the half-edges of `edges`. -/
def allEdgeAssignments : List (Nat × Nat) → List (Nat → Nat → Bool)
  | [] => [fun _ _ => false]
  | (i, j) :: rest =>
    (allEdgeAssignments rest).flatMap fun A =>
      [(false, false), (false, true), (true, false), (true, true)].map fun ab =>
        fun u v =>
          if u == i && v == j then ab.1
          else if u == j && v == i then ab.2
          else A u v

/-- Product `∏_{(i,j) ∈ E} ω^{A_{ij} A_{ji}}`. -/
def omegaProd (edges : List (Nat × Nat)) (A : Nat → Nat → Bool) : Int :=
  (edges.map fun e => omegaForm (A e.1 e.2) (A e.2 e.1)).prod

/-- Homogeneous spinor-contraction graph polynomial `I_G^{hom}(x, y)` (Edit 2). -/
def spinorIGHom (n : Nat) (edges : List (Nat × Nat)) (x y : Nat → Int) : Int :=
  ((allEdgeAssignments edges).map fun A => omegaProd edges A * fullTensorHom n edges x y A).sum

/-- Affine spinor-contraction graph polynomial `I_G(x) = I_G^{hom}(1, x)`. -/
def spinorIG (n : Nat) (edges : List (Nat × Nat)) (x : Nat → Int) : Int :=
  spinorIGHom n edges (fun _ => 1) x

/-- All tuples of local neighbor permutations `∏_{v < n} S(N(v))`. -/
def allLocalPerms (n : Nat) (edges : List (Nat × Nat)) : List (List (List Nat)) :=
  (List.range n).foldr
    (fun v acc => (perms (neighbors edges v)).flatMap fun p => acc.map (p :: ·))
    [[]]

/-- Evaluate the local permutation `π_v` on a neighbor `u ∈ N(v)`. -/
def applyLocalPerm (edges : List (Nat × Nat)) (ps : List (List Nat)) (v u : Nat) : Nat :=
  lookupAssoc ((neighbors edges v).zip (ps.getD v [])) u

/-- Neighbor-equivalence / local-permutation sum representation of `I_G^{hom}` (Edit 4). -/
def permIGHom (n : Nat) (edges : List (Nat × Nat)) (x y : Nat → Int) : Int :=
  ((allLocalPerms n edges).map fun ps =>
    (edges.map fun e =>
      let pi_ij := applyLocalPerm edges ps e.1 e.2
      let pi_ji := applyLocalPerm edges ps e.2 e.1
      x pi_ij * y pi_ji - y pi_ij * x pi_ji).prod).sum

/-- Neighbor-equivalence / local-permutation sum representation of `I_G` (Edit 4). -/
def permIG (n : Nat) (edges : List (Nat × Nat)) (x : Nat → Int) : Int :=
  permIGHom n edges (fun _ => 1) x

/-- The Vandermonde-type graph denominator `J_G(x, y) = ∏_{(i,j) ∈ E} (x_i y_j - y_i x_j)`. -/
def jGraphHom (edges : List (Nat × Nat)) (x y : Nat → Int) : Int :=
  (edges.map fun e => x e.1 * y e.2 - y e.1 * x e.2).prod

/-- A bijection `σ` on `{0, ..., n - 1}` preserving undirected adjacency of `edges`. -/
def isGraphAuto (n : Nat) (edges : List (Nat × Nat)) (σ σInv : Nat → Nat) : Prop :=
  (∀ v, v < n → σ v < n ∧ σInv v < n ∧ σInv (σ v) = v ∧ σ (σInv v) = v) ∧
  (∀ i j, i < n → j < n →
    (((i, j) ∈ edges ∨ (j, i) ∈ edges) ↔ ((σ i, σ j) ∈ edges ∨ (σ j, σ i) ∈ edges)))

/-- Number of oriented edges in `edges` whose orientation is reversed by `σ`. -/
def reversedEdgesCount (edges : List (Nat × Nat)) (σ : Nat → Nat) : Nat :=
  (edges.filter fun e => edges.contains (σ e.2, σ e.1)).length

/-- Edge list of the disjoint union `G_1 ⊔ G_2` on `n1 + n2` vertices. -/
def disjointUnionEdges (n1 : Nat) (edges1 edges2 : List (Nat × Nat)) : List (Nat × Nat) :=
  edges1 ++ edges2.map (fun e => (e.1 + n1, e.2 + n1))

/-- Oriented edge list of the complete graph `K_n` on `{0, ..., n - 1}` with `i < j`. -/
def completeEdges (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => i < j).map fun j => (i, j)

/-- Transposition of two vertices `u` and `v`. -/
def swapVert (u v k : Nat) : Nat :=
  if k == u then v else if k == v then u else k

/-- Helper to package three variables into a function `Nat → Int`. -/
def vec3 (x0 x1 x2 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => 0

/-- Helper to package four variables into a function `Nat → Int`. -/
def vec4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => 0

/--
Main theorem for MathOverflow 382335:
1. Universal equivalence between the spinor-tensor contraction `spinorIGHom` / `spinorIG`
   and the neighbor-equivalence local-permutation sum `permIGHom` / `permIG`.
2. Universal single-edge orientation negation, homogeneity of degree `|E|`, translation
   invariance, `GL_2`/`SL_2`-covariance, and identical projective vertex-scaling of `I_G^{hom}`
   and `J_G` (establishing projective well-definedness and `SL_2`-invariance of `Z_G = I_G / J_G`).
3. Universal graph automorphism covariance with exact sign `(-1)^{reversedEdgesCount edges σ}`.
4. Universal disjoint union multiplicativity.
5. Universal completeness validity, odd edge-reversal count for transpositions, alternating
   property, and Vandermonde root vanishing on `K_n`.
6. Exact universal polynomial identities for all four examples in the post (`K_3`, `P_3`, `K_4`,
   and `K_{2,2}`).
-/
theorem main :
    -- Part 1: Spinor contraction equals neighbor-equivalence sum
    (∀ n edges, isValidGraph n edges → ∀ x y : Nat → Int,
      spinorIGHom n edges x y = permIGHom n edges x y ∧
      spinorIG n edges x = permIG n edges x) ∧
    -- Part 2: Orientation sign, homogeneity, translation, GL_2/SL_2, and projective scaling
    (∀ n pre i j post, isValidGraph n (pre ++ (i, j) :: post) → ∀ x y : Nat → Int,
      spinorIGHom n (pre ++ (j, i) :: post) x y = - spinorIGHom n (pre ++ (i, j) :: post) x y ∧
      spinorIG n (pre ++ (j, i) :: post) x = - spinorIG n (pre ++ (i, j) :: post) x) ∧
    (∀ n edges, isValidGraph n edges → ∀ (c t : Int) (x : Nat → Int),
      spinorIG n edges (fun v => c * x v) = c ^ edges.length * spinorIG n edges x ∧
      spinorIG n edges (fun v => x v + t) = spinorIG n edges x) ∧
    (∀ n edges, isValidGraph n edges → ∀ (a b c d : Int) (x y : Nat → Int),
      spinorIGHom n edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
        (a * d - b * c) ^ edges.length * spinorIGHom n edges x y ∧
      jGraphHom edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
        (a * d - b * c) ^ edges.length * jGraphHom edges x y) ∧
    (∀ n edges, isValidGraph n edges → ∀ (lam x y : Nat → Int),
      spinorIGHom n edges (fun v => lam v * x v) (fun v => lam v * y v) =
        ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
          spinorIGHom n edges x y ∧
      jGraphHom edges (fun v => lam v * x v) (fun v => lam v * y v) =
        ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
          jGraphHom edges x y) ∧
    -- Part 3: Graph automorphism covariance
    (∀ n edges σ σInv, isValidGraph n edges → isGraphAuto n edges σ σInv → ∀ x y : Nat → Int,
      spinorIGHom n edges (fun v => x (σ v)) (fun v => y (σ v)) =
        (-1 : Int) ^ (reversedEdgesCount edges σ) * spinorIGHom n edges x y ∧
      spinorIG n edges (fun v => x (σ v)) =
        (-1 : Int) ^ (reversedEdgesCount edges σ) * spinorIG n edges x) ∧
    -- Part 4: Disjoint union multiplicativity
    (∀ n1 n2 edges1 edges2, isValidGraph n1 edges1 → isValidGraph n2 edges2 → ∀ x y : Nat → Int,
      spinorIGHom (n1 + n2) (disjointUnionEdges n1 edges1 edges2) x y =
        spinorIGHom n1 edges1 x y *
        spinorIGHom n2 edges2 (fun v => x (v + n1)) (fun v => y (v + n1)) ∧
      spinorIG (n1 + n2) (disjointUnionEdges n1 edges1 edges2) x =
        spinorIG n1 edges1 x * spinorIG n2 edges2 (fun v => x (v + n1))) ∧
    -- Part 5: Complete graph K_n alternating & Vandermonde vanishing
    (∀ n, isValidGraph n (completeEdges n)) ∧
    (∀ n u v, u < v → v < n → ∀ x : Nat → Int,
      reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v - u - 1) + 1 ∧
      spinorIG n (completeEdges n) (fun k => x (swapVert u v k)) =
        - spinorIG n (completeEdges n) x ∧
      (x u = x v → spinorIG n (completeEdges n) x = 0)) ∧
    -- Part 6: All four explicit examples from the post
    (∀ x0 x1 x2 : Int,
      spinorIG 3 (completeEdges 3) (vec3 x0 x1 x2) =
        4 * (x0 - x1) * (x0 - x2) * (x1 - x2) ∧
      spinorIG 3 [(0, 1), (0, 2)] (vec3 x0 x1 x2) =
        2 * (x0 - x1) * (x0 - x2)) ∧
    (∀ x0 x1 x2 x3 : Int,
      spinorIG 4 (completeEdges 4) (vec4 x0 x1 x2 x3) =
        144 * (x0 - x1) * (x0 - x2) * (x0 - x3) * (x1 - x2) * (x1 - x3) * (x2 - x3) ∧
      spinorIG 4 [(0, 2), (0, 3), (1, 2), (1, 3)] (vec4 x0 x1 x2 x3) =
        16 * x0 ^ 2 * x1 ^ 2 - 16 * x0 ^ 2 * x1 * x2 - 16 * x0 ^ 2 * x1 * x3 +
        2 * x0 ^ 2 * x2 ^ 2 + 12 * x0 ^ 2 * x2 * x3 + 2 * x0 ^ 2 * x3 ^ 2 -
        16 * x0 * x1 ^ 2 * x2 - 16 * x0 * x1 ^ 2 * x3 + 12 * x0 * x1 * x2 ^ 2 +
        40 * x0 * x1 * x2 * x3 + 12 * x0 * x1 * x3 ^ 2 - 16 * x0 * x2 ^ 2 * x3 -
        16 * x0 * x2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2 + 12 * x1 ^ 2 * x2 * x3 +
        2 * x1 ^ 2 * x3 ^ 2 - 16 * x1 * x2 ^ 2 * x3 - 16 * x1 * x2 * x3 ^ 2 +
        16 * x2 ^ 2 * x3 ^ 2) := by
  sorry

end OMA.S_mo_382335
