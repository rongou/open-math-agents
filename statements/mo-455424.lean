import Mathlib

/-!
# Symmetric monoidal functors from powers of the natural numbers to Set

Source: https://mathoverflow.net/questions/455424
Credit: @marcusbuffett
-/

namespace OMA.S_mo_455424

open scoped BigOperators

/-- A skeleton of the full subcategory of sets in the question. -/
inductive Obj
  | unit
  | nat

abbrev source : Obj → Type
  | .unit => Unit
  | .nat => ℕ

abbrev target (X : Type) : Obj → Type
  | .unit => Unit
  | .nat => X

def fstCode (n : ℕ) : ℕ := (Nat.pairEquiv.symm n).1
def sndCode (n : ℕ) : ℕ := (Nat.pairEquiv.symm n).2

abbrev Maps (X : Type) :=
  ∀ {A B : Obj}, (source A → source B) → target X A → target X B

/-- A functor on the two-object skeleton, normalized at the singleton,
which preserves the two projections out of the chosen product of ℕ with itself.
The binary products involving the singleton are then preserved automatically. -/
def ProductFunctor {X : Type} (F : Maps X) : Prop :=
  (∀ A, F (A := A) (B := A) id = id) ∧
  (∀ A B C (f : source A → source B) (g : source B → source C),
    F (A := A) (B := C) (g ∘ f) = F (A := B) (B := C) g ∘ F (A := A) (B := B) f) ∧
  Function.Bijective (fun x => (F (A := .nat) (B := .nat) fstCode x,
    F (A := .nat) (B := .nat) sndCode x))

/-- For the Cartesian tensor structures, strong symmetric monoidal functors
are finite-product-preserving functors. In the normalized two-object model,
their data consist exactly of actions of the full transformation monoid of ℕ
on nonempty sets for which the two decoding operations give a bijection. -/
theorem main :
    ∀ (X : Type) (act : (ℕ → ℕ) → X → X),
      (∃! F : Maps X, ProductFunctor F ∧ F (A := .nat) (B := .nat) = act) ↔
      Nonempty X ∧ act id = id ∧
        (∀ f g, act (g ∘ f) = act g ∘ act f) ∧
        Function.Bijective (fun x => (act fstCode x, act sndCode x)) := by sorry

end OMA.S_mo_455424
