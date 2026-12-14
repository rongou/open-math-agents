import Mathlib

/-! # Theories and indiscernible propositions
Source: https://mathoverflow.net/questions/90860 -/

namespace OMA.S_mo_90860

open FirstOrder

abbrev L : Language := ⟨fun n => (PLift (n = 0)) ⊕ (PLift (n = 2)), fun _ => Empty⟩

def zero {α : Type} : L.Term α := .func (.inl ⟨rfl⟩) Fin.elim0

def add {α : Type} (s t : L.Term α) : L.Term α := .func (.inr ⟨rfl⟩) ![s,t]

def multiple {α : Type} (n : ℕ) (x : L.Term α) : L.Term α :=
  match n with
  | 0 => zero
  | k + 1 => add (multiple k x) x

def close (s t : L.Term (Empty ⊕ Fin 1)) : L.Sentence :=
  .all (.equal s t)

def exponent (n : ℕ) : L.Sentence := close (multiple n (.var (.inr 0))) zero

def identity : L.Sentence := close (add zero (.var (.inr 0))) (.var (.inr 0))

def triviality : L.Sentence := close (.var (.inr 0)) zero

def A₁ : L.Theory := {identity, exponent 3}
def A₂ : L.Theory := {identity, exponent 6}

def Entails (A : L.Theory) (φ : L.Sentence) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M] [A.Model M], M ⊨ φ

theorem main :
    A₁ ≠ A₂ ∧ (A₁ ∪ A₂).IsSatisfiable ∧
    Entails A₁ (triviality.iff (exponent 2)) ∧
    Entails A₂ (triviality.imp (exponent 2)) ∧
    ¬ Entails A₂ ((exponent 2).imp triviality) := by sorry

end OMA.S_mo_90860
