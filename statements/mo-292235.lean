import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.Computability.Halting

namespace OMA.S_mo_292235

open FirstOrder Language

def encodeRingTerm {n : ℕ} : Language.ring.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => Nat.pair 0 i.1 + 1
  | .func .zero _ => Nat.pair 1 0 + 1
  | .func .one _ => Nat.pair 2 0 + 1
  | .func .neg ts => Nat.pair 3 (encodeRingTerm (ts 0)) + 1
  | .func .add ts =>
    Nat.pair 4 (Nat.pair (encodeRingTerm (ts 0)) (encodeRingTerm (ts 1))) + 1
  | .func .mul ts =>
    Nat.pair 5 (Nat.pair (encodeRingTerm (ts 0)) (encodeRingTerm (ts 1))) + 1

def encodeRingFormula : {n : ℕ} → Language.ring.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => Nat.pair 0 (Nat.pair (encodeRingTerm t₁) (encodeRingTerm t₂)) + 1
  | _, .rel r _ => Empty.elim r
  | _, .imp f₁ f₂ => Nat.pair 1 (Nat.pair (encodeRingFormula f₁) (encodeRingFormula f₂)) + 1
  | _, .all f => Nat.pair 2 (encodeRingFormula f) + 1

def finCommRingTheory : Set Language.ring.Sentence :=
  { φ | ∀ (R : Type) [CommRing R] [Finite R],
      letI := FirstOrder.Ring.compatibleRingOfRing R
      R ⊨ φ }

theorem main :
    ¬ ComputablePred (fun n : ℕ => ∃ φ ∈ finCommRingTheory, encodeRingFormula φ = n) := by
  sorry

end OMA.S_mo_292235
