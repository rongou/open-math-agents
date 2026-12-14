import Mathlib

/-!
# A determinantal formula for skew Macdonald P
Source: https://mathoverflow.net/questions/256434

We use the tableau definition of P (Macdonald, Symmetric Functions and Hall
Polynomials, Chapter VI, section 7). A tableau is read one letter at a time.
Its successive shapes differ by horizontal strips, including empty strips.
The sum below groups tableaux by the shape after the first letter. Working
over an arbitrary field allows in particular independent indeterminates q,t
and letters. Numerical evaluations are intended away from poles.

This is a larger determinant than Jacobi-Trudi. It has one block per letter,
indexed by subdiagrams of the outer diagram, and one extra row and column.
Its entries use only single-strip weights and constants. The family for all
finite alphabets gives the symmetric function by its finite restrictions.
-/

namespace OMA.S_mo_256434

open Matrix
open scoped Classical
noncomputable section

abbrev Shape (d : YoungDiagram) := {s : YoungDiagram // s ≤ d}

instance shapes (d : YoungDiagram) : Fintype (Shape d) :=
  Fintype.ofInjective
    (fun s : Shape d => (⟨s.val.cells, Finset.mem_powerset.mpr s.property⟩ : ↥d.cells.powerset))
    (by
      intro a b h
      exact Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h)))

variable {K : Type} [Field K] {d : YoungDiagram}

/-- The local Macdonald factor, with zero-based cell coordinates. -/
def hookB (q t : K) (s : YoungDiagram) (c : ℕ × ℕ) : K :=
  let a := s.rowLen c.1 - (c.2 + 1)
  let l := s.colLen c.2 - (c.1 + 1)
  (1 - q^a * t^(l+1)) / (1 - q^(a+1) * t^l)

/-- The one-letter P weight uses b_inner / b_outer on affected rows
outside affected columns. -/
def strip (q t x : K) (u v : Shape d) : K :=
  let added := v.val.cells \ u.val.cells
  if u.val ≤ v.val ∧ Set.InjOn Prod.snd (↑added : Set (ℕ × ℕ)) then
    x^added.card * ∏ c ∈ u.val.cells.filter (fun c =>
      c.1 ∈ added.image Prod.fst ∧ c.2 ∉ added.image Prod.snd),
      hookB q t u.val c / hookB q t v.val c
  else 0

/-- Weighted tableau sum from u to the full outer diagram. -/
def skewP (q t : K) : List K → Shape d → K
  | [], u => if u = ⟨d, le_rfl⟩ then 1 else 0
  | x :: xs, u => ∑ v : Shape d, strip q t x u v * skewP q t xs v

/-- A square array with two rectangular matrices specifying its border. -/
structure Border (ι K : Type) where
  idx : Type
  ft : Fintype idx
  de : DecidableEq idx
  A : Matrix idx idx K
  L : Matrix idx ι K
  R : Matrix Unit idx K

def Border.value {ι : Type} [Fintype ι] (B : Border ι K) (b : Matrix ι Unit K) : K :=
  letI := B.ft
  letI := B.de
  (B.A + B.L * b * B.R).det

/-- Prepend an identity block with the negative transition below it. -/
abbrev extend {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι K)
    (B : Border ι K) : Border ι K :=
  letI := B.ft
  letI := B.de
  { idx := ι ⊕ B.idx
    ft := inferInstance
    de := inferInstance
    A := fromBlocks 1 0 (-(B.L * T)) B.A
    L := of fun i j => Sum.elim (fun a => (1 : Matrix ι ι K) a j) (fun _ => 0) i
    R := of fun _ j => Sum.elim (fun _ => 0) (B.R ()) j }

def blocks (d : YoungDiagram) (q t : K) : List K → Border (Shape d) K
  | [] => { idx := Unit
            ft := inferInstance
            de := inferInstance
            A := 0
            L := of fun _ u => if u = ⟨d, le_rfl⟩ then 1 else 0
            R := 1 }
  | x :: xs => extend (of fun v u => strip q t x u v) (blocks d q t xs)

def formula (q t : K) (xs : List K) (u : Shape d) : K :=
  (blocks d q t xs).value (of fun i _ => if i = u then 1 else 0)

def principal (t : K) (n : ℕ) := (List.range n).map (fun i => t^i)

theorem main : ∀ (F : Type) [Field F] (q t : F) (outer : YoungDiagram)
    (inner : Shape outer),
    (∀ xs : List F, skewP q t xs inner = formula q t xs inner) ∧
    (∀ n : ℕ, skewP q t (principal t n) inner = formula q t (principal t n) inner) := by
  sorry

end
end OMA.S_mo_256434
