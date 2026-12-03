import Mathlib

/-!
# Left approximations by summands and by their quotients

Aslak B. Buan, Eric J. Hanson, and Bethany R. Marsh, *Lifting τ-exceptional
sequences*, Lemma 3.1.
https://arxiv.org/abs/2610.34398

For a finite-dimensional algebra Λ and a finite-dimensional module T,
a left add T approximation of the regular module Λ is a left Gen T
approximation. Here add T consists of direct summands of finite sums of T,
and Gen T consists of quotients of objects of add T.
-/

namespace OMA.S_arxiv_2610_34398

open CategoryTheory

universe u

variable {R : Type u} [Ring R]

def Add (T X : ModuleCat.{u} R) : Prop :=
  ∃ n : ℕ, Nonempty (Retract X (ModuleCat.of R (Fin n → T)))

def Gen (T X : ModuleCat.{u} R) : Prop :=
  ∃ Y : ModuleCat.{u} R, Add T Y ∧ ∃ p : Y ⟶ X, Epi p

def IsLeftApprox (P : ModuleCat.{u} R → Prop) {A B : ModuleCat.{u} R}
    (g : A ⟶ B) : Prop :=
  P B ∧ ∀ (X : ModuleCat.{u} R), P X → ∀ h : A ⟶ X, ∃ v : B ⟶ X, g ≫ v = h

theorem main :
    ∀ (k R : Type u) [Field k] [Ring R] [Algebra k R] [Module.Finite k R]
    (T T₀ : ModuleCat.{u} R)
    (_ : Module.Finite k ((ModuleCat.restrictScalars (algebraMap k R)).obj T))
    (g : ModuleCat.of R R ⟶ T₀) (hg : IsLeftApprox (Add T) g),
    IsLeftApprox (Gen T) g := by
  sorry

end OMA.S_arxiv_2610_34398
