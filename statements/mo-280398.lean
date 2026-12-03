import Mathlib

/-! # Can an acyclic set construction scheme be proved in Ackermann set theory?
https://mathoverflow.net/questions/280398 -/
namespace OMA.S_mo_280398

def Sub {C : Type} (m : C → C → Prop) (x y : C) := ∀ t, m t x → m t y
def Tr {C : Type} (m : C → C → Prop) (x : C) := ∀ t, m t x → Sub m t x
def OrdLike {C : Type} (m : C → C → Prop) (x : C) := Tr m x ∧ ∀ t, m t x → Tr m t
def Phi {C : Type} (m : C → C → Prop) (a y : C) := OrdLike m y ∨ y = a
def Transpassing {C : Type} (m : C → C → Prop) (V : C) (tc : C → C) (p : C → Prop) :=
  ∃ x z, (∀ y, m y x ↔ m y V ∧ p y) ∧ p z ∧ Sub m x (tc z)
def Reflective {C : Type} (m : C → C → Prop) (V : C) (p : C → Prop) := ∀ y, p y → m y V

theorem main : ∀ (C : Type) (m : C → C → Prop) (V : C) (tc : C → C),
  Tr m V → (∃ e, m e V ∧ ∀ t, ¬ m t e) →
  (∀ x, m x V → ∃ s, m s V ∧ ∀ t, m t s ↔ t = x) →
  (∃ O, ∀ t, m t O ↔ m t V ∧ OrdLike m t) →
  (∀ x, m x V → ¬ m x (tc x)) →
  (∀ x, Sub m x (tc x) ∧ Tr m (tc x) ∧ ∀ y, Sub m x y → Tr m y → Sub m (tc x) y) →
  ∃ a, m a V ∧ ¬ Transpassing m V tc (Phi m a) ∧ ¬ Reflective m V (Phi m a) := by sorry
end OMA.S_mo_280398
