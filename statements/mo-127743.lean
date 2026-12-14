import Mathlib
/-! # Hypergeometric identities as differential-system morphisms
Source: https://mathoverflow.net/questions/127743

For a scalar equation w'' + p w' + q w = 0 the companion matrix is
!![0,1; -q,-p]. We package the class of linear differential identities
between its horizontal sections by matrices satisfying M' = BM - MA.
The result applies to arbitrary rank-two systems, hence in particular to
hypergeometric companion systems on any open subset avoiding the poles.
It asserts identity and composition closure and the induced transformation
of local solutions. No claim that all hypergeometric identities are of this
form is intended.
-/
namespace OMA.S_mo_127743
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def Horizontal (U : Set ℂ) (A : ℂ → Mat) (y : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ z ∈ U, ∀ i, HasDerivAt (fun t => y t i) ((A z).mulVec (y z) i) z
def Intertwines (U : Set ℂ) (A B M : ℂ → Mat) : Prop :=
  ∀ z ∈ U, ∀ i j, HasDerivAt (fun t => M t i j) ((B z * M z - M z * A z) i j) z
theorem main :
  ∀ (U : Set ℂ) (A B C M N : ℂ → Mat),
  Intertwines U A A (fun _ => 1) ∧
  (Intertwines U A B M → Intertwines U B C N →
    Intertwines U A C (fun z => N z * M z)) ∧
  (Intertwines U A B M → ∀ y, Horizontal U A y →
    Horizontal U B (fun z => (M z).mulVec (y z))) := by sorry
end OMA.S_mo_127743
