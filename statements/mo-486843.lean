import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# MathOverflow 486843
Source: https://mathoverflow.net/questions/486843
Credit: @agi2029

Scope. The question asks for an updated list of the maximal commutative subalgebras of
sl(5) and suspects that transposes are missing from the older list. This statement is not
a full list. It is about the arrays N415 and N416 as printed in Theorem 5.8 (page 26) of
arXiv:2611.36183v1 (Leitner and Riestenberg, with an appendix by de Graaf), and about the
transpose of N415; `first` and `second` are their nilpotent parts. The theorem says: the two
printed families are conjugate (reorder the basis by `order5` and rename the parameters
a,b,c,d to a,d,b,c); the first family and its transpose are each a maximal commutative
subalgebra of sl(5) over every field of characteristic zero; and the first family is not
conjugate to its transpose.
Not in Lean, argued on paper: no other printed entry is conjugate to that transpose (by the
paper's own labels N415, N416 and N417 are the only entries of nilpotence class four, and the
transpose has a two-dimensional common kernel while those three have a one-dimensional one).
So, as printed, the list repeats one class and omits the transpose of N415.
-/

namespace OMA.S_mo_486843

abbrev Mat (K : Type*) := Matrix (Fin 5) (Fin 5) K

variable {K : Type*} [Field K]

/- Lie algebra arrays in Theorem 5.8, page 26, arXiv:2611.36183v1. -/
def first (a b c d : K) : Mat K :=
  !![0,a,b,c,d; 0,0,a,b,0; 0,0,0,a,0; 0,0,0,0,0; 0,0,0,0,0]

def second (a b c d : K) : Mat K :=
  !![0,b,a,c,d; 0,0,0,0,0; 0,0,0,a,c; 0,0,0,0,a; 0,0,0,0,0]

def order5 : Fin 5 → Fin 5 := ![0,4,1,2,3]

def Member (A : Mat K) : Prop := ∃ a b c d, A = first a b c d

def DualMember (A : Mat K) : Prop := Member A.transpose

def MaximalInSl (S : Mat K → Prop) : Prop :=
  ∀ A, S A ↔ A.trace = 0 ∧ ∀ B, S B → A * B = B * A

theorem main : ∀ (K : Type*) [Field K] [CharZero K],
    Function.Bijective order5 ∧
    (∀ a b c d : K, (first a b c d).submatrix order5 order5 = second a d b c) ∧
    MaximalInSl (@Member K _) ∧ MaximalInSl (@DualMember K _) ∧
    ¬ ∃ P Q : Mat K, Q * P = 1 ∧
      ∀ A, Member A → ∃ B, Member B ∧ P * B.transpose = A * P := by
  sorry

end OMA.S_mo_486843
