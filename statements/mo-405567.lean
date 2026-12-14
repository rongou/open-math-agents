import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Sym2

/-! # Non-existence of an internal bijection between a set and its powerset, and induced bijections
Source: https://mathoverflow.net/questions/405567
Credit: @yhay81

From the background and comments of MO 405567 on internalizing a bijection
between a set and its powerset:
1. (Cantor's theorem) For any type `α` and any map `f : α → Set α`, the
   diagonal set `D = {a : α | a ∉ f a}` is not in `Set.range f`; hence there
   is no surjective map `α → Set α` and no bijection `α ≃ Set α`.
2. For any bijection `j : α ≃ β`, the induced forward-image map
   `S ↦ j '' S : Set α → Set β` is a bijection with inverse `T ↦ j.symm '' T`,
   and the induced unordered-pair map `Sym2.map j : Sym2 α → Sym2 β` is a
   bijection with inverse `Sym2.map j.symm` (and hence also induces a bijection
   on sets of unordered pairs `Set (Sym2 α) → Set (Sym2 β)`).
-/
namespace OMA.S_mo_405567

theorem main :
    (∀ (α : Type) (f : α → Set α),
      {a : α | a ∉ f a} ∉ Set.range f) ∧
    (∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f) ∧
    (∀ (α : Type), IsEmpty (α ≃ Set α)) ∧
    (∀ (α β : Type) (j : α ≃ β),
      (Function.LeftInverse (fun T : Set β => j.symm '' T) (fun S : Set α => j '' S) ∧
       Function.RightInverse (fun T : Set β => j.symm '' T) (fun S : Set α => j '' S)) ∧
      (Function.LeftInverse (Sym2.map j.symm) (Sym2.map j) ∧
       Function.RightInverse (Sym2.map j.symm) (Sym2.map j))) := by
  sorry

end OMA.S_mo_405567
