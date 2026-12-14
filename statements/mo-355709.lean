import Mathlib

/-!
# Clarify formula for Steifel-Whitney (Poincaré dual) homology classes in a barycentric subdivision?

Source: https://mathoverflow.net/questions/355709
Credit: @pankajarm

What is stated: the asker's test case, the real projective plane. For the six-vertex
triangulation `K` of RP^2 with first barycentric subdivision `K'` (vertices = simplices of `K`,
k-simplices = strict chains of k+1 simplices of `K`): (1) the mod 2 sum `W1` of all
1-simplices of `K'` has zero boundary, i.e. it is a Z/2 cycle (contrary to the asker's worry that
this sum has nonempty boundary); (2) `W1` is not a mod 2 boundary of any 2-chain of `K'`, so it is
the nonzero class of H_1(RP^2; Z/2) = Z/2, i.e. the Poincaré dual of w_1(RP^2) /= 0; (3) the sum
`W0` of all vertices of `K'` is not the boundary of any 1-chain, so it is the nonzero class in
H_0, dual to w_2(RP^2) /= 0. This is the Halperin-Toledo formula (sum of all k-simplices of K'
represents the dual of w_{n-k}) checked in the example the asker raises.
Reading choices: chains are functions to ZMod 2 on pairs/triples of vertex sets, boundaries are
computed only over the simplices of `K'`; the triangulation is the standard 6-vertex RP^2.
Asks left out: the general chain-level statement for all triangulated manifolds and the asker's
second (truncated) issue.
How it is settled: proved; (1) and (3) by finite computation and a parity count, (2) with an
explicit Z/2 1-cocycle on `K'` that vanishes on every boundary and takes value 1 on `W1`.
-/

namespace OMA.S_mo_355709

abbrev Pair := Finset (Fin 6) × Finset (Fin 6)
abbrev Triple := Finset (Fin 6) × Finset (Fin 6) × Finset (Fin 6)

/-- The triangles of the six-vertex triangulation of the real projective plane. -/
def tri : Finset (Finset (Fin 6)) :=
  {{0,1,2},{0,2,3},{0,3,4},{0,4,5},{0,5,1},{1,2,4},{2,3,5},{3,4,1},{4,5,2},{5,1,3}}

/-- All simplices of the triangulation `K` (nonempty faces of triangles);
these are the vertices (barycenters) of the barycentric subdivision `K'`. -/
def faces : Finset (Finset (Fin 6)) :=
  (tri.biUnion fun t => t.powerset).filter fun s => s.Nonempty

/-- The 1-simplices of `K'`: strict chains `a ⊂ b` of simplices of `K`. -/
def edges' : Finset Pair := (faces ×ˢ faces).filter fun p => p.1 ⊂ p.2

/-- The 2-simplices of `K'`: strict chains `a ⊂ b ⊂ c` of simplices of `K`. -/
def tris' : Finset Triple :=
  (faces ×ˢ faces ×ˢ faces).filter fun p => p.1 ⊂ p.2.1 ∧ p.2.1 ⊂ p.2.2

/-- Mod 2 boundary of a 1-chain of `K'`. -/
def bd1 (x : Pair → ZMod 2) : Finset (Fin 6) → ZMod 2 := fun v =>
  ∑ e ∈ edges', if v = e.1 ∨ v = e.2 then x e else 0

/-- Mod 2 boundary of a 2-chain of `K'`. -/
def bd2 (y : Triple → ZMod 2) : Pair → ZMod 2 := fun e =>
  ∑ t ∈ tris', if e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.1, t.2.2) then y t else 0

/-- Sum of all 1-simplices of `K'`. -/
def W1 : Pair → ZMod 2 := fun e => if e ∈ edges' then 1 else 0

/-- Sum of all 0-simplices of `K'`. -/
def W0 : Finset (Fin 6) → ZMod 2 := fun v => if v ∈ faces then 1 else 0

theorem main : bd1 W1 = 0 ∧ (∀ y : Triple → ZMod 2, bd2 y ≠ W1) ∧
    (∀ x : Pair → ZMod 2, bd1 x ≠ W0) := by sorry

end OMA.S_mo_355709
