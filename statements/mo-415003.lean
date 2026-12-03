import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
# Count nonsingular sign and ternary matrices up to signed row and column permutations

Source: https://mathoverflow.net/questions/415003
Credit: @davidNbreslauer

The Boolean parameter chooses either all entries in {-1,1} or all entries in {-1,0,1}.
Nonsingularity means the integer determinant is nonzero. The quotient on matrices
allows independent permutations and sign changes of the rows and columns.

A row direction identifies a vector with its negative. For a candidate set of n directions,
choose one row in each direction, order the rows, and test the determinant once.
A signed column permutation fixes the set if its image is the same set. The finite sum
of the numbers of fixed passing sets, divided by the number of signed column permutations,
gives the requested exact count for every size, including the empty matrix.
-/

namespace OMA.S_mo_415003

def alphabet (zeroAllowed : Bool) : Finset ℤ :=
  if zeroAllowed then {-1, 0, 1} else {-1, 1}
abbrev Entry (z : Bool) := ↥(alphabet z)
abbrev Row (z : Bool) (n : ℕ) := Fin n → Entry z
abbrev Square (z : Bool) (n : ℕ) := Matrix (Fin n) (Fin n) (Entry z)

def intMatrix {z n} (A : Square z n) : Matrix (Fin n) (Fin n) ℤ :=
  A.map Subtype.val

abbrev Valid (z : Bool) (n : ℕ) := {A : Square z n // (intMatrix A).det ≠ 0}

instance {z} : MulAction ℤˣ (Entry z) where
  smul u x := ⟨(u : ℤ) * x.val, by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rcases x with ⟨x,h⟩; cases z <;> simp [alphabet] at h ⊢ <;> omega⟩
  one_smul _ := by apply Subtype.ext; exact one_mul _
  mul_smul _ _ _ := by apply Subtype.ext; exact mul_assoc _ _ _

structure Signed (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  sign : Fin n → ℤˣ
  deriving DecidableEq

def signedEquiv (n : ℕ) : Signed n ≃ Equiv.Perm (Fin n) × (Fin n → ℤˣ) where
  toFun g := (g.perm,g.sign)
  invFun g := ⟨g.1,g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance {n} : Fintype (Signed n) := Fintype.ofEquiv _ (signedEquiv n).symm

def col {z n} (g : Signed n) (v : Row z n) : Row z n :=
  fun i => g.sign i • v (g.perm.symm i)

def transform {z n} (r c : Signed n) (A : Square z n) : Square z n :=
  Matrix.of (fun i => r.sign i • col c (A (r.perm.symm i)))

abbrev Direction (z : Bool) (n : ℕ) := MulAction.orbitRel.Quotient ℤˣ (Row z n)
def direction {z n} (v : Row z n) : Direction z n := ⟦v⟧

def colDirection {z n} (c : Signed n) : Direction z n → Direction z n :=
  Quotient.map (col c) (by
    rintro v w ⟨u,h⟩
    refine ⟨u,?_⟩
    rw [← h]
    funext j
    change u • (c.sign j • w (c.perm.symm j)) = c.sign j • (u • w (c.perm.symm j))
    rw [← mul_smul, ← mul_smul, mul_comm])

/-- The order of a subset and sign of each representative can be chosen once. All such choices produce determinants with the same absolute value. -/
noncomputable def representativeMatrix {z n} (s : Finset (Direction z n))
    (h : s.card = n) : Square z n :=
  Matrix.of fun i => ((s.equivFinOfCardEq h).symm i).val.out

def basisTest {z n} (s : Finset (Direction z n)) : Prop :=
  ∃ h : s.card = n, (intMatrix (representativeMatrix s h)).det ≠ 0

abbrev Classes (z : Bool) (n : ℕ) :=
  Quot (fun A B : Valid z n => ∃ r c : Signed n, transform r c A.val = B.val)

open Classical in
noncomputable def fixedBasisCount (z : Bool) {n} (g : Signed n) : ℕ :=
  Nat.card {s : Finset (Direction z n) // basisTest s ∧ s.image (colDirection g) = s}

theorem main : ∀ (n : ℕ) (z : Bool), Nat.card (Classes z n) =
    (∑ g : Signed n, fixedBasisCount z g) / (2^n * n.factorial) := by
  sorry

end OMA.S_mo_415003
