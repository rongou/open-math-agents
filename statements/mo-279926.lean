import Mathlib

/-!
# Making the meridian exponents even
https://mathoverflow.net/questions/279926

Use the medial cellulation of the cusp link. Its vertices are side midpoints,
its arcs cut off triangle corners, and its faces are central triangles and
polygons around link vertices. Each arc inherits the opposite-edge type of
its corner in the parent tetrahedron. Record a normal meridian by its signed
arc word (true for a positive turn). For each internal edge record the cyclic
list of incident types with multiplicities, all positive. This is also the
corner list around either end of the edge, up to order. The theorem works
for arbitrary lists, so needs no embeddedness or distinctness assumptions.

The criterion uses cellular two-sheeted covers with sheets numbered at
each midpoint and the same transition on all arcs of a given tetrahedron
and type. Glue across an arc by preserving or swapping sheets. Such data
extend across the disks precisely when their boundary walks return to the
starting sheet. These are the two face tests below. The test for the
meridian asks whether it lifts closed in every such cover.
-/

namespace OMA.S_mo_279926

inductive Shape where
  | z | prime | doublePrime

abbrev Arc (k : ℕ) := Fin k × Shape
abbrev Walk (k : ℕ) := List (Arc k × Bool)
abbrev Coord (k : ℕ) := Fin k × Bool

variable {k : ℕ}

/-- The two coordinates per tetrahedron are z and z'' = 1 - 1/z.
The third parameter z' = -1/(z z'') contributes two negative powers.
Constant signs do not enter the exponent question. -/
def powers (a : Arc k) : Coord k → ℤ :=
  match a.2 with
  | .z => Pi.single (a.1, false) 1
  | .prime => -(Pi.single (a.1, false) 1 + Pi.single (a.1, true) 1)
  | .doublePrime => Pi.single (a.1, true) 1

def row : Walk k → Coord k → ℤ
  | [] => 0
  | (a, s) :: w => (if s then powers a else -powers a) + row w

def around (l : List (Arc k)) : Walk k := l.map fun a => (a, true)

def adjustable (edges : Fin k → List (Arc k)) (m : Walk k) : Prop :=
  ∃ n : Fin k → ℤ, ∀ j : Coord k,
    2 ∣ row m j + ∑ i, n i * row (around (edges i)) j

/-- Transport a sheet along successive arcs. Reversing an arc uses the
same permutation because both permutations of two sheets are involutions. -/
def liftSheet (t : Arc k → ZMod 2) : Walk k → ZMod 2 → ZMod 2
  | [], b => b
  | (a, _) :: w, b => liftSheet t w (b + t a)

def triangle (i : Fin k) : Walk k :=
  around [(i, .z), (i, .prime), (i, .doublePrime)]

def coversLink (edges : Fin k → List (Arc k)) (t : Arc k → ZMod 2) : Prop :=
  (∀ i b, liftSheet t (triangle i) b = b) ∧
  (∀ i b, liftSheet t (around (edges i)) b = b)

theorem main :
    ∀ (k : ℕ) (edges : Fin k → List (Arc k)) (m : Walk k),
    adjustable edges m ↔
      ∀ t, coversLink edges t → ∀ b, liftSheet t m b = b := by
  sorry

end OMA.S_mo_279926
