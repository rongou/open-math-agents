import Mathlib

/-!
# Counting rectangular tilings with two right isosceles triangles

Source: https://mathoverflow.net/questions/446645
Credit: @strickvl

The side lengths of the small tile are 1, 1, sqrt 2. The large tile splits
uniquely along its altitude into two small tiles. A rectangle is fixed in the
plane. Each unit square records its diagonal. At each lattice vertex, one may
fuse disjoint pairs of adjacent small triangles having their right angle there.
The geometric clause rules out tilted small tiles using arbitrary paired
subdivisions of the tile edges and of an integer-sided rectangle.
-/

namespace OMA.S_mo_446645

namespace TriangleGrid
open Finset

abbrev Row (m : ℕ) := Fin m → Bool

abbrev Pattern (m n : ℕ) := Fin n → Row m

abbrev Vertex (m n : ℕ) := Fin (n+1) × Fin (m+1)

abbrev Mask := Bool × Bool × Bool × Bool

def legal (q e : Mask) : Bool :=
  (!e.1 || (q.1 && q.2.1 && !e.2.1 && !e.2.2.2)) &&
  (!e.2.1 || (q.2.1 && q.2.2.1 && !e.2.2.1)) &&
  (!e.2.2.1 || (q.2.2.1 && q.2.2.2 && !e.2.2.2)) &&
  (!e.2.2.2 || (q.2.2.2 && q.1))

def factor (q : Mask) : ℕ :=
  let a := q.1.toNat
  let b := q.2.1.toNat
  let c := q.2.2.1.toNat
  let d := q.2.2.2.toNat
  1+a*b+b*c+c*d+d*a+2*a*b*c*d

def occupies {m : ℕ} (r : Option (Row m)) (x : ℤ) (colour : Bool) : Bool :=
  match r with
  | none => false
  | some a => if h : 0 ≤ x ∧ x.toNat < m then a ⟨x.toNat,h.2⟩ == colour else false

def sectors {m : ℕ} (below above : Option (Row m)) (x : Fin (m+1)) : Mask :=
  (occupies above x.val true, occupies above ((x.val:ℤ)-1) false,
   occupies below ((x.val:ℤ)-1) true, occupies below x.val false)

def interface {m : ℕ} (below above : Option (Row m)) : ℕ :=
  ∏ x : Fin (m+1), factor (sectors below above x)

def beforeRow {m n : ℕ} (d : Pattern m n) (j : Fin (n+1)) : Option (Row m) :=
  if h : 0<j.val then some (d ⟨j.val-1,by omega⟩) else none

def afterRow {m n : ℕ} (d : Pattern m n) (j : Fin (n+1)) : Option (Row m) :=
  if h : j.val<n then some (d ⟨j.val,h⟩) else none

def boardMask {m n : ℕ} (d : Pattern m n) (v : Vertex m n) : Mask :=
  sectors (beforeRow d v.1) (afterRow d v.1) v.2

def Tiling (m n : ℕ) := Σ d : Pattern m n,
  {e : Vertex m n → Mask // ∀ v, legal (boardMask d v) (e v) = true}

instance (m n : ℕ) : Fintype (Tiling m n) := by unfold Tiling; infer_instance

end TriangleGrid

namespace TriangleTransfer
open TriangleGrid Finset
open scoped Matrix

def matrix (m : ℕ) : Matrix (Row m) (Row m) ℕ :=
  Matrix.of fun a b => interface (some a) (some b)

def bottom (m : ℕ) (r : Row m) := interface none (some r)

def top (m : ℕ) (r : Row m) := interface (some r) none

end TriangleTransfer

namespace TriangleWeighted
open TriangleGrid Finset

def joins (e : Mask) : ℕ := e.1.toNat+e.2.1.toNat+e.2.2.1.toNat+e.2.2.2.toNat

def factorAt (t : ℕ) (q : Mask) : ℕ :=
  let a := q.1.toNat
  let b := q.2.1.toNat
  let c := q.2.2.1.toNat
  let d := q.2.2.2.toNat
  1+t*(a*b+b*c+c*d+d*a)+2*t^2*a*b*c*d

def partitionSum (m n t : ℕ) := ∑ d : Pattern m n,
  ∏ v : Vertex m n, factorAt t (boardMask d v)

end TriangleWeighted

namespace TriangleRigidity
noncomputable section
open Finset

abbrev Point := ℝ × ℝ

inductive Dir | horiz | vert | rising | falling deriving DecidableEq

abbrev Line := Dir × ℝ

def atPoint (l : Line) (t : ℝ) : Point :=
  match l.1 with
  | .horiz => (t, -l.2)
  | .vert => (l.2, t)
  | .rising => (t, t-l.2)
  | .falling => (t, -t-l.2)

def through (p : Point) (d : Dir) : Line :=
  (d, match d with
      | .horiz => -p.2
      | .vert => p.1
      | .rising => p.1-p.2
      | .falling => -p.1-p.2)

def param (p : Point) (d : Dir) : ℝ := if d = .vert then p.2 else p.1

structure Edge where
  line : Line
  first : ℝ
  last : ℝ

def Edge.finish (e : Edge) : Point := atPoint e.line e.last

def edgeAt (p : Point) (d : Dir) (length : ℝ) : Edge :=
  ⟨through p d, param p d, param p d + length⟩

inductive Kind | east | north | west | south | ne | nw | sw | se deriving DecidableEq

def Kind.tilted : Kind → Bool
  | .east | .north | .west | .south => false
  | .ne | .nw | .sw | .se => true

def Kind.scale (k : Kind) : ℝ := if k.tilted then Real.sqrt 2 / 2 else 1

def Kind.code : Kind → Fin 3 → Dir × ℤ
  | .east => ![(.horiz,1), (.falling,-1), (.vert,-1)]
  | .north => ![(.vert,1), (.rising,-1), (.horiz,1)]
  | .west => ![(.horiz,-1), (.falling,1), (.vert,1)]
  | .south => ![(.vert,-1), (.rising,1), (.horiz,-1)]
  | .ne => ![(.rising,1), (.horiz,-2), (.falling,1)]
  | .nw => ![(.falling,-1), (.vert,-2), (.rising,1)]
  | .sw => ![(.rising,-1), (.horiz,2), (.falling,-1)]
  | .se => ![(.falling,1), (.vert,2), (.rising,-1)]

structure Tile where
  rightAngle : Point
  kind : Kind

def Tile.advance (t : Tile) (p : Point) (i : Fin 3) : Edge :=
  edgeAt p (t.kind.code i).1 ((t.kind.code i).2 * t.kind.scale)

def Tile.side (t : Tile) : Fin 3 → Edge :=
  let a := t.advance t.rightAngle 0
  let b := t.advance a.finish 1
  ![a,b,t.advance b.finish 2]

def rectCode (m n : ℕ) : Fin 4 → Point × Dir × ℤ :=
  ![((0,0), .horiz, m), (((m:ℝ),0), .vert, n),
    (((m:ℝ),(n:ℝ)), .horiz, -(m:ℤ)), ((0,(n:ℝ)), .vert, -(n:ℤ))]

def rectEdge (m n : ℕ) (i : Fin 4) : Edge :=
  let c := rectCode m n i
  edgeAt c.1 c.2.1 c.2.2

def Edge.reverse (e : Edge) : Edge := ⟨e.line,e.last,e.first⟩

inductive Subdivides : Edge → Multiset Edge → Prop
  | keep (e : Edge) : Subdivides e {e}
  | split (l : Line) (a b c : ℝ) {s t : Multiset Edge} :
      Subdivides ⟨l,a,b⟩ s → Subdivides ⟨l,b,c⟩ t → Subdivides ⟨l,a,c⟩ (s+t)

end
end TriangleRigidity

open TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset
open scoped Matrix

theorem main :
    (∀ m n : ℕ, Fintype.card (Tiling m (n+1)) =
      (bottom m) ⬝ᵥ ((matrix m)^n *ᵥ top m)) ∧
    (∀ (m n t : ℕ) (d : Pattern m n),
      (∑ e ∈ Fintype.piFinset (fun v : Vertex m n => univ.filter (fun e => legal (boardMask d v) e)),
        t^(∑ v, joins (e v))) = ∏ v, factorAt t (boardMask d v)) ∧
    (∀ m n : ℕ, partitionSum m n 0 = 2^(m*n)) ∧
    (∀ n : ℕ, Fintype.card (Tiling 1 (n+1))=2*3^n) ∧
    (Fintype.card (Tiling 2 1)=6 ∧ Fintype.card (Tiling 2 2)=69 ∧ Fintype.card (Tiling 2 3)=764) ∧
    (∀ n : ℕ, Fintype.card (Tiling 2 (n+4))+40*Fintype.card (Tiling 2 (n+1)) =
      9*Fintype.card (Tiling 2 (n+3))+28*Fintype.card (Tiling 2 (n+2))) ∧
    (∀ (I : Type) [Fintype I] (t : I → Tile) (m n : ℕ)
      (pieces : I → Fin 3 → Multiset Edge) (boundary : Fin 4 → Multiset Edge),
      (∀ i j, Subdivides ((t i).side j) (pieces i j)) →
      (∀ j, Subdivides (rectEdge m n j) (boundary j)) →
      (∃ inside : Multiset Edge, (∑ i, ∑ j, pieces i j) =
        (∑ j, boundary j) + inside + inside.map Edge.reverse) →
      ∀ i, (t i).kind.tilted=false) := by
  sorry

end OMA.S_mo_446645
