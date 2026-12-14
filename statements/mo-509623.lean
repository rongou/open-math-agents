import Mathlib

/-!
# Equal-diameter partitions of a convex polygon

Source: https://mathoverflow.net/questions/509623
Credit: @betaww

Given the vertices of a convex polygon and a positive integer n, compute n convex
pieces with nonempty interior and the same Euclidean diameter. The triangle
subquestion is the case of three input vertices.

The source does not fix a computational model. We use exact real arithmetic and
require a polynomial number of steps in the number of sides plus the number of
pieces. A fixed program has rational constants, comparisons, field operations
and real roots of fixed-degree polynomials. It reads and writes individual real
coordinates on a tape. These conventions allow arbitrary real input coordinates
and make the running-time bound apply to the program that produces the pieces.

Each polygon is encoded by a finite vertex list and denotes its convex hull.
The input contains each extreme vertex once. Their order is immaterial.
-/

namespace OMA.S_mo_509623

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def hull (v : List Plane) : Set Plane := convexHull ℝ {p | p ∈ v}

def IsInputPolygon (v : List Plane) : Prop :=
  v.Nodup ∧ (interior (hull v)).Nonempty ∧ ∀ p ∈ v, p ∈ (hull v).extremePoints ℝ

def EqualDiameterPartition (v : List Plane) (n : ℕ) (pieces : Fin n → List Plane) : Prop :=
  (⋃ i, hull (pieces i)) = hull v ∧
  (∀ i, (interior (hull (pieces i))).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (interior (hull (pieces i))) (interior (hull (pieces j)))) ∧
  ∀ i j, Metric.diam (hull (pieces i)) = Metric.diam (hull (pieces j))

def vertices (v : List Plane) : List ℝ :=
  (v.length : ℝ) :: v.flatMap (fun p => [p 0, p 1])

inductive Arithmetic where
  | add | sub | mul | div

/-- Register offsets, jump targets and the number of coefficients of each root
instruction are constants in the finite program. Coefficients are in ascending
order. Root indices count distinct real roots, starting at zero. -/
inductive Instruction where
  | constant (dst : ℤ) (value : ℚ)
  | arithmetic (op : Arithmetic) (dst a b : ℤ)
  | root (dst : ℤ) (coefficients : List ℤ) (index : ℕ)
  | negative (a : ℤ) (yes no : ℕ)
  | left | right
  | emit (a : ℤ)
  | halt

structure State where
  pc : ℕ
  head : ℤ
  tape : ℤ → ℝ
  outputRev : List ℝ

def initial (input : List ℝ) : State :=
  ⟨0, 0, fun i => if 0 ≤ i then input[i.toNat]?.getD 0 else 0, []⟩

def readCell (s : State) (offset : ℤ) : ℝ := s.tape (s.head + offset)

def writeCell (s : State) (offset : ℤ) (value : ℝ) : State :=
  { s with tape := Function.update s.tape (s.head + offset) value }

noncomputable def scalarOp (op : Arithmetic) (a b : ℝ) : Option ℝ :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .div => if b = 0 then none else some (a / b)

noncomputable def indexedRoot (coefficients : List ℝ) (index : ℕ) : Option ℝ :=
  let p := coefficients.foldr (fun a q => Polynomial.C a + Polynomial.X * q) (0 : Polynomial ℝ)
  if p = 0 then none else (p.roots.toFinset.sort (· ≤ ·))[index]?

noncomputable def step (program : List Instruction) (s : State) : Option State := do
  let instruction ← program[s.pc]?
  let next := { s with pc := s.pc + 1 }
  match instruction with
  | .constant dst q => return writeCell next dst (q : ℝ)
  | .arithmetic op dst a b =>
      let result ← scalarOp op (readCell s a) (readCell s b)
      return writeCell next dst result
  | .root dst coefficients index =>
      let result ← indexedRoot (coefficients.map (readCell s)) index
      return writeCell next dst result
  | .negative a yes no => return { s with pc := if readCell s a < 0 then yes else no }
  | .left => return { next with head := s.head - 1 }
  | .right => return { next with head := s.head + 1 }
  | .emit a => return { next with outputRev := readCell s a :: s.outputRev }
  | .halt => none

noncomputable def run (program : List Instruction) : ℕ → State → Option State
  | 0, s => some s
  | k + 1, s => (step program s).bind (run program k)

/-- The input is n followed by the length-prefixed vertex list. The output
contains one length-prefixed vertex list for each of the n pieces. -/
def ComputesWithin (program : List Instruction) (input output : List ℝ) (budget : ℕ) : Prop :=
  ∃ t ≤ budget, ∃ s, run program t (initial input) = some s ∧
    program[s.pc]? = some .halt ∧ s.outputRev.reverse = output

theorem main :
    ∃ (program : List Instruction) (C k : ℕ), ∀ (v : List Plane) (n : ℕ),
      IsInputPolygon v → 0 < n → ∃ pieces : Fin n → List Plane,
        EqualDiameterPartition v n pieces ∧
        ComputesWithin program ((n : ℝ) :: vertices v)
          ((List.ofFn pieces).flatMap vertices) (C * (v.length + n + 1) ^ k) := by
  sorry

end OMA.S_mo_509623
