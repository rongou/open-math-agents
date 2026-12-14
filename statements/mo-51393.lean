import Mathlib

/-! # Existence of homotopy inverses for co-H spaces
https://mathoverflow.net/questions/51393

We answer the general existence question negatively on bouquets of circles, and resolve the circle test case positively. We use the word model of the based homotopy category of bouquets: a map out of a bouquet is specified by the loop word on each petal, composition being substitution. `Bool × A` indexes the petals of the wedge of two copies. -/
namespace OMA.S_mo_51393
abbrev Word (A : Type) := FreeGroup A
abbrev Comult (A : Type) := A → Word (Bool × A)
def sub {A : Type} (f g : A → Word A) : Word (Bool × A) →* Word A :=
  FreeGroup.lift (fun p => if p.1 then g p.2 else f p.2)
def CoH {A : Type} (c : Comult A) : Prop := ∀ i,
  sub FreeGroup.of (fun _ => 1) (c i) = FreeGroup.of i ∧
  sub (fun _ => 1) FreeGroup.of (c i) = FreeGroup.of i
def LeftInv {A : Type} (c : Comult A) := ∃ f : A → Word A, ∀ i, sub f FreeGroup.of (c i) = 1
def RightInv {A : Type} (c : Comult A) := ∃ f : A → Word A, ∀ i, sub FreeGroup.of f (c i) = 1

theorem main : (∀ c : Comult Unit, CoH c → LeftInv c ∧ RightInv c) ∧
  (∃ c : Comult Bool, CoH c ∧ ¬LeftInv c ∧ ¬RightInv c) := by sorry
end OMA.S_mo_51393
