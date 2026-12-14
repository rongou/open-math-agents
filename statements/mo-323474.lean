import Mathlib.Logic.Basic

/-!
# Problem mo-323474: Chromatic polynomial and the circle

MathOverflow 323474 asks why the algebra `A = Z[x] / (x^2)` appearing in the
Baranovsky-Sazdanovic spectral sequence for the graph configuration space `M^G`
(when `A = H^*(S^1, Z)` with `deg x = 1`, or `A = H^*(S^2, Z)` with `deg x = 2`)
is the same algebra used in the Helme-Guizon-Rong chromatic graph cohomology
complex `C_A(G)` whose graded Euler characteristic is the chromatic polynomial.

We formalize:
1. Finite loopless graphs `FinGraph`, proper `k`-colorings, and Whitney's
   subset-expansion formula `P_G(k) = sum_{S subseteq E(G)} (-1)^|S| k^{c(G|_S)}`.
2. The genuine bigraded chromatic graph cochain complex `C_A(G)` over
   `A = Z[x] / (x^2)` with explicit edge-merging differential `chromDiff`,
   proving preservation of internal `x`-degree, cohomological degree shift `+1`,
   and `d^2 = 0`.
3. The categorification theorem: for every sphere dimension `d >= 1`
   (`A_d = H^*(S^d, Z)` with `deg x = d`) and every `t : Int`, the graded Euler
   characteristic of `C_{A_d}(G)` equals `P_G(1 + t^d)`; in particular for `d = 1`
   and `t = k - 1`, it recovers the exact number of proper `k`-colorings of `G`.
4. The `S^1` vs `S^2` topological specialization dichotomy (`t = -1`): for odd `d`
   (such as `S^1`, `d = 1`), the topological Euler characteristic vanishes on every
   nonempty graph (`P_G(0) = 0`), whereas for even `d >= 2` (such as `S^2`, `d = 2`),
   it equals the number of proper 2-colorings `P_G(2)`, sharply separated on `K_2`
   and `K_3`.
-/

namespace OMA.S_mo_323474

/-- A finite loopless graph on vertex set `Fin numVerts` with distinct edges. -/
structure FinGraph where
  numVerts : Nat
  edges : List (Fin numVerts × Fin numVerts)
  loopless : ∀ e ∈ edges, e.1 ≠ e.2
  nodup : edges.Nodup

/-- Number of `1`-bits of `mask` among indices `< len`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, mask => popcount n mask + (if Nat.testBit mask n then 1 else 0)

/-- Signed power `(-1)^k : Int`. -/
def negOnePow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Single-step adjacency in the spanning subgraph `(V, S)` where `S` is an edge bitmask. -/
def stepReach (G : FinGraph) (S : Nat) (u v : Fin G.numVerts) : Bool :=
  (u == v) ||
    (List.finRange G.edges.length).any fun idx =>
      Nat.testBit S idx.val &&
        let e := G.edges.get idx
        ((e.1 == u && e.2 == v) || (e.2 == u && e.1 == v))

/-- `k`-step reachability in `(V, S)`. -/
def reachN (G : FinGraph) (S : Nat) : Nat → Fin G.numVerts → Fin G.numVerts → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
    reachN G S k u v ||
      (List.finRange G.numVerts).any fun w => reachN G S k u w && stepReach G S w v

/-- Connectedness in the spanning subgraph `(V, S)`. -/
def connected (G : FinGraph) (S : Nat) (u v : Fin G.numVerts) : Bool :=
  reachN G S G.numVerts u v

/-- Canonical representative (minimum vertex) of the connected component of `u` in `(V, S)`. -/
def compRep (G : FinGraph) (S : Nat) (u : Fin G.numVerts) : Fin G.numVerts :=
  ((List.finRange G.numVerts).filter (fun w => connected G S u w)).headD u

/-- Predicate testing whether `u` is the canonical representative of its component in `(V, S)`. -/
def isCompRep (G : FinGraph) (S : Nat) (u : Fin G.numVerts) : Bool :=
  compRep G S u == u

/-- Number of connected components `c(G|_S)` of the spanning subgraph `(V, S)`. -/
def numComponents (G : FinGraph) (S : Nat) : Nat :=
  ((List.finRange G.numVerts).filter (isCompRep G S)).length

/-- Base-`k` digit at vertex index `i` of a coloring code `c < k ^ n`. -/
def decodeColor (k c i : Nat) : Nat :=
  (c / k ^ i) % k

/-- Test whether coloring code `c` assigns distinct colors to the endpoints of every edge of `G`. -/
def isProperColorCode (G : FinGraph) (k c : Nat) : Bool :=
  G.edges.all fun e => decide (decodeColor k c e.1.val ≠ decodeColor k c e.2.val)

/-- Number of proper `k`-colorings of `G`. -/
def properColoringCount (G : FinGraph) (k : Nat) : Nat :=
  ((List.range (k ^ G.numVerts)).filter (isProperColorCode G k)).length

/-- Sum of an `Int`-valued function over a list. -/
def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

/-- Whitney / Birkhoff subset-expansion chromatic polynomial `P_G(x)` evaluated at `x : Int`. -/
def whitneyPoly (G : FinGraph) (x : Int) : Int :=
  sumInt (List.range (2 ^ G.edges.length)) fun S =>
    negOnePow (popcount G.edges.length S) * x ^ (numComponents G S)

/-- A valid basis state `(S, mask)` of the chromatic graph complex `C_A(G)` over `A = Z[x]/(x^2)`:
`S` is an edge bitmask (`S < 2^|E|`) and `mask` marks a subset of connected components of `(V, S)`
carrying the generator `x` (supported only on canonical component representatives). -/
def isValidState (G : FinGraph) (S mask : Nat) : Bool :=
  decide (S < 2 ^ G.edges.length) &&
    decide (mask < 2 ^ G.numVerts) &&
    (List.finRange G.numVerts).all fun v =>
      !Nat.testBit mask v.val || isCompRep G S v

/-- Number of `x`-labeled components of `(V, S)` contained in the `(V, T)`-component of `u`. -/
def countXInTarget (G : FinGraph) (S T maskS : Nat) (u : Fin G.numVerts) : Nat :=
  ((List.finRange G.numVerts).filter fun w =>
    isCompRep G S w && Nat.testBit maskS w.val && (compRep G T w == u)).length

/-- Multiplication map `Phi_{S subseteq T} : A^{otimes c(G|_S)} -> A^{otimes c(G|_T)}` on basis
states for `A = Z[x]/(x^2)`: returns `none` if two `x`-labeled components merge (`x^2 = 0`),
otherwise returns `some maskT`. -/
def mergeMask (G : FinGraph) (S T maskS : Nat) : Option Nat :=
  let repsT := (List.finRange G.numVerts).filter (isCompRep G T)
  if repsT.any (fun u => decide (2 ≤ countXInTarget G S T maskS u)) then
    none
  else
    some (repsT.foldl (fun acc u =>
      if countXInTarget G S T maskS u == 1 then acc + 2 ^ u.val else acc) 0)

/-- A cochain in the chromatic graph complex `C_A(G)` assigning integer coefficients to states `(S, mask)`. -/
abbrev Cochain : Type := Nat → Nat → Int

/-- The Helme-Guizon-Rong chromatic graph differential `d : C_A(G) -> C_A(G)`. -/
def chromDiff (G : FinGraph) (v : Cochain) : Cochain :=
  fun T maskT =>
    if isValidState G T maskT then
      sumInt (List.finRange G.edges.length) fun idx =>
        if Nat.testBit T idx.val then
          let S := T - 2 ^ idx.val
          negOnePow (popcount idx.val S) *
            sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
              if isValidState G S maskS && (mergeMask G S T maskS == some maskT) then
                v S maskS
              else 0
        else 0
    else 0

/-- Bigraded rank `rank C_A^{i, j}(G)`: number of valid basis states with `|S| = i` and `x`-degree `j`. -/
def chainRank (G : FinGraph) (i j : Nat) : Nat :=
  ((List.range (2 ^ G.edges.length)).foldl (fun acc S =>
    if popcount G.edges.length S == i then
      acc + ((List.range (2 ^ G.numVerts)).filter fun mask =>
        isValidState G S mask && (popcount G.numVerts mask == j)).length
    else acc) 0)

/-- Graded Euler characteristic of `C_{A_d}(G)` for `A_d = H^*(S^d, Z) = Z[x]/(x^2)` with `deg x = d`,
evaluated at `t : Int`: `sum_{i, j} (-1)^i t^{d * j} rank C_A^{i, j}(G)`. -/
def gradedEuler (G : FinGraph) (d : Nat) (t : Int) : Int :=
  sumInt (List.range (G.edges.length + 1)) fun i =>
    negOnePow i *
      sumInt (List.range (G.numVerts + 1)) fun j =>
        t ^ (d * j) * (chainRank G i j : Int)

/-- The complete graph `K_2` on 2 vertices with 1 edge. -/
def graphK2 : FinGraph where
  numVerts := 2
  edges := [(⟨0, by decide⟩, ⟨1, by decide⟩)]
  loopless := by decide
  nodup := by decide

/-- The complete graph `K_3` (triangle) on 3 vertices with 3 edges. -/
def graphK3 : FinGraph where
  numVerts := 3
  edges := [(⟨0, by decide⟩, ⟨1, by decide⟩),
            (⟨0, by decide⟩, ⟨2, by decide⟩),
            (⟨1, by decide⟩, ⟨2, by decide⟩)]
  loopless := by decide
  nodup := by decide

/-- Main theorem for `mo-323474` (*Chromatic polynomial and the circle*):
1. Whitney's theorem: `properColoringCount G k = whitneyPoly G k`.
2. `C_A(G)` with `chromDiff` is a genuine bigraded cochain complex (`d` shifts cohomological degree
   by `+1`, preserves internal `x`-degree, and satisfies `d^2 = 0`).
3. Categorification: for every sphere dimension `d >= 1` and `t : Int`,
   `gradedEuler G d t = whitneyPoly G (1 + t^d)`, recovering `properColoringCount G k` at `d = 1, t = k - 1`.
4. `S^1` vs `S^2` topological Euler characteristic dichotomy (`t = -1`): vanishes on all nonempty graphs
   for odd `d` (such as `S^1`), equals the 2-coloring count `P_G(2)` for even `d >= 2` (such as `S^2`),
   sharply separated on `K_2` and `K_3`. -/
theorem main :
    -- (1) Whitney's theorem for proper k-colorings
    (∀ (G : FinGraph) (k : Nat), (properColoringCount G k : Int) = whitneyPoly G k) ∧
    -- (2) Genuine bigraded cochain complex: degree shift +1, x-degree preservation, and d^2 = 0
    (∀ (G : FinGraph) (i j : Nat) (v : Cochain),
      (∀ S maskS, (popcount G.edges.length S ≠ i ∨ popcount G.numVerts maskS ≠ j) → v S maskS = 0) →
      ∀ T maskT, (popcount G.edges.length T ≠ i + 1 ∨ popcount G.numVerts maskT ≠ j) →
        chromDiff G v T maskT = 0) ∧
    (∀ (G : FinGraph) (v : Cochain) (T maskT : Nat),
      chromDiff G (chromDiff G v) T maskT = 0) ∧
    -- (3) Graded Euler characteristic equals chromatic polynomial evaluated at 1 + t^d
    (∀ (G : FinGraph) (d : Nat) (t : Int),
      gradedEuler G d t = whitneyPoly G (1 + t ^ d)) ∧
    (∀ (G : FinGraph) (k : Nat),
      gradedEuler G 1 ((k : Int) - 1) = (properColoringCount G k : Int)) ∧
    -- (4) S^1 vs S^2 topological specialization (t = -1) and K_2 / K_3 separation
    (∀ (G : FinGraph) (d : Nat),
      d % 2 = 1 → 1 ≤ G.numVerts → gradedEuler G d (-1) = 0) ∧
    (∀ (G : FinGraph) (d : Nat),
      d % 2 = 0 → gradedEuler G d (-1) = (properColoringCount G 2 : Int)) ∧
    (gradedEuler graphK2 1 (-1) = 0 ∧
      gradedEuler graphK2 2 (-1) = 2 ∧
      gradedEuler graphK3 1 (-1) = 0 ∧
      gradedEuler graphK3 2 (-1) = 0 ∧
      gradedEuler graphK3 1 2 = 6) := by
  sorry

end OMA.S_mo_323474
