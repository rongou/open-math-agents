import Mathlib
/-! # Self homomorphisms of hyperreals fixing the reals
https://mathoverflow.net/questions/299830

A relative universality condition: it suffices that the field accommodate its iterated ultrapower over the diagonal reals. Two coordinate copies in that field separate every nonstandard element.
-/
namespace OMA.S_mo_299830
open Filter
abbrev Hyper {I : Type*} (U : Ultrafilter I) := Germ (U : Filter I) ℝ
abbrev Twice {I : Type*} (U : Ultrafilter I) := Germ (U : Filter I) (Hyper U)

theorem main : ∀ (I : Type*) [Infinite I] (U : Ultrafilter I),
    (∀ i : I, ({i} : Set I) ∉ U) →
    (∃ j : Twice U →+* Hyper U, Function.Injective j ∧
      ∀ r : ℝ, j (Germ.const (Germ.const r : Hyper U)) = Germ.const r) →
    ∃ f g : Hyper U →+* Hyper U, Function.Injective f ∧ Function.Injective g ∧
      (∀ r : ℝ, f (Germ.const r) = Germ.const r ∧ g (Germ.const r) = Germ.const r) ∧
      ∀ x : Hyper U, (∀ r : ℝ, x ≠ Germ.const r) → f x ≠ x ∨ g x ≠ x := by sorry
end OMA.S_mo_299830
