import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs

/-!
# Directional self-dual splitting of the cubic honeycomb

Source: https://mathoverflow.net/questions/331697

This finite periodic incidence model subdivides only the x-directed
cubic edges and duplicates only the perpendicular yz faces. The primal
and dual modifications are exchanged by the half-cell translation.
The geometric realization uses a thin 3-cell between each pair of
duplicate yz disks, with the two disks sharing a boundary.
-/

namespace OMA.S_mo_331697

abbrev Coordinate := ZMod 3
abbrev Plane := Coordinate × Coordinate
abbrev PlanarEdge := Plane × Bool
abbrev MarkedX := Coordinate × Bool
abbrev Vertex := MarkedX × Plane
abbrev Edge := (MarkedX × Plane) ⊕ (Coordinate × PlanarEdge)
abbrev Face := (MarkedX × Plane) ⊕ (Coordinate × PlanarEdge)
abbrev Cell := MarkedX × Plane

def step (direction : Bool) : Plane := if direction then (0, 1) else (1, 0)

def corner (v : Plane) (e : PlanarEdge) : Prop :=
  v = e.1 ∨ v = e.1 + step e.2

def squareSide (e : PlanarEdge) (q : Plane) : Prop :=
  e.1 = q ∨ e.1 = q + step (!e.2)

def planarDual (e : PlanarEdge) : PlanarEdge := (e.1 + step e.2, !e.2)

/-- A flag on a yz disk records planar orientation and side. A flag on
a longitudinal face records either a transverse edge or an x half-edge. -/
abbrev Flag :=
  ((MarkedX × Plane) × (Bool × Bool)) ⊕ ((Coordinate × PlanarEdge) × (Bool ⊕ (Bool × Bool)))

def flagFace : Flag → Face
  | .inl (f, _) => .inl f
  | .inr (f, _) => .inr f

def flagEdge : Flag → Edge
  | .inl (((x, _), q), direction, side) =>
      .inr (x, (q + (if side then step (!direction) else 0), direction))
  | .inr ((x, e), .inl side) => .inr (x + (if side then 1 else 0), e)
  | .inr ((x, e), .inr (part, side)) =>
      .inl ((x, part), e.1 + (if side then step e.2 else 0))

/-- Vertex-edge incidence. The marked vertex lies inside the original x-edge. -/
def vertexEdge (v : Vertex) : Edge → Prop
  | .inl ((x, part), p) =>
      v.2 = p ∧ ((v.1.2 = true ∧ v.1.1 = x) ∨
        (v.1.2 = false ∧ v.1.1 = x + (if part then 1 else 0)))
  | .inr (x, e) => v.1.2 = false ∧ v.1.1 = x ∧ corner v.2 e

/-- Edge-face incidence. Disk faces meet only the transverse edges. -/
def edgeFace : Edge → Face → Prop
  | .inl ((x, _), p), .inr (y, e) => x = y ∧ corner p e
  | .inr (x, e), .inl ((y, _), q) => x = y ∧ squareSide e q
  | .inr (x, e), .inr (y, u) => e = u ∧ (x = y ∨ x = y + 1)
  | .inl _, .inl _ => False

/-- Face-cell incidence. A marked cell is a bubble between the two disks. -/
def faceCell : Face → Cell → Prop
  | .inl ((x, upper), q), c =>
      c.2 = q ∧ ((c.1.2 = true ∧ c.1.1 = x) ∨
        (c.1.2 = false ∧ x = c.1.1 + (if upper then 0 else 1)))
  | .inr (x, e), c => c.1.2 = false ∧ c.1.1 = x ∧ squareSide e c.2

def dualVertex (v : Vertex) : Cell :=
  ((v.1.1 + (if v.1.2 then 1 else 0), v.1.2), v.2)

def dualCell (c : Cell) : Vertex :=
  ((c.1.1 + (if c.1.2 then 0 else 1), c.1.2), c.2 + (1, 1))

def dualEdge : Edge → Face
  | .inl ((x, t), p) => .inl ((x + 1, t), p)
  | .inr (x, e) => .inr (x, planarDual e)

def dualFace : Face → Edge
  | .inl (s, q) => .inl (s, q + (1, 1))
  | .inr (x, e) => .inr (x + 1, planarDual e)

theorem main :
    Function.Bijective dualVertex ∧ Function.Bijective dualEdge ∧
    Function.Bijective dualFace ∧ Function.Bijective dualCell ∧
    (∀ v e, vertexEdge v e ↔ faceCell (dualEdge e) (dualVertex v)) ∧
    (∀ e f, edgeFace e f ↔ edgeFace (dualFace f) (dualEdge e)) ∧
    (∀ f c, faceCell f c ↔ vertexEdge (dualCell c) (dualFace f)) ∧
    Function.Injective (fun p : Flag ↦ (flagEdge p, flagFace p)) ∧
    (∀ e f, edgeFace e f ↔ ∃ p : Flag, flagEdge p = e ∧ flagFace p = f) ∧
    Nat.card Vertex = 54 ∧ Nat.card Edge = 108 ∧ Nat.card Face = 108 ∧
    Nat.card Cell = 54 ∧ Nat.card Flag = 540 ∧
    (Nat.card Edge : ℚ) / Nat.card Vertex = 2 ∧ (Nat.card Face : ℚ) / Nat.card Cell = 2 ∧
    (Nat.card Flag : ℚ) / Nat.card Edge = 5 ∧ (Nat.card Flag : ℚ) / Nat.card Face = 5 ∧
    (Nat.card Flag : ℚ) / Nat.card Vertex = 10 ∧ (Nat.card Flag : ℚ) / Nat.card Cell = 10 ∧
    (Nat.card Flag : ℚ) / Nat.card Vertex < 12 := by
  sorry

end OMA.S_mo_331697
