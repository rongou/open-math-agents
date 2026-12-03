import Mathlib

/-! # Data abstraction in set theory via Urelements
https://mathoverflow.net/questions/366014

A well-founded, set-extensional universe with atoms in which the sets realize exactly the small extensions (so arbitrary small families, including images under higher-order functions, form sets).
-/
namespace OMA.S_mo_366014
universe u

def IsSet {V : Type*} (m : V → V → Prop) (e x : V) := x = e ∨ ∃ y, m y x

theorem main : ∃ (V : Type (u+1)) (m : V → V → Prop) (e : V) (box : V → V),
    WellFounded m ∧ (∀ x, ¬ m x e) ∧
    (∀ x y, IsSet m e x → IsSet m e y → (∀ z, m z x ↔ m z y) → x = y) ∧
    (∀ x, Small.{u} {z // m z x}) ∧
    (∀ (I : Type u) (f : I → V), ∃ x, IsSet m e x ∧ ∀ z, m z x ↔ ∃ i, f i = z) ∧
    (∀ x, IsSet m e x → ¬ IsSet m e (box x)) ∧
    (∀ x y, IsSet m e x → IsSet m e y → box x = box y → x = y) := by sorry
end OMA.S_mo_366014
