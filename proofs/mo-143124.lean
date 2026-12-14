import OMAStatements.S_mo_143124
import Mathlib

/-!
# mo-143124: acyclic relations map strictly into a linear order locally isomorphic to the integers

AI-assisted (Claude). Credit: @timlantin.

Proof: the reflexive-transitive closure of an acyclic relation is a partial order.
Take a linear extension (Szpilrajn, Mathlib `LinearExtension`) and form the lexicographic
product with the integers. Every element `(a, k)` is covered by `(a, k + 1)` and covers
`(a, k - 1)`, and `x ↦ (x, 0)` is strictly monotone along the relation.
The local finiteness hypothesis is not used.
-/

namespace OMA.P143124

open Relation

theorem key (S : Type) (r : S → S → Prop) (h : ∀ x, ¬ TransGen r x x) :
    ∃ (L : Type) (_ : LinearOrder L),
      (∀ a : L, (∃ p, p ⋖ a) ∧ (∃ s, a ⋖ s)) ∧
      ∃ f : S → L, ∀ x y, r x y → f x < f y := by
  let po : PartialOrder S :=
    { le := ReflTransGen r
      le_refl := fun _ => ReflTransGen.refl
      le_trans := fun _ _ _ => ReflTransGen.trans
      le_antisymm := by
        intro a b hab hba
        by_contra hne
        rcases reflTransGen_iff_eq_or_transGen.mp hab with h1 | h1
        · exact hne h1.symm
        · exact h a (TransGen.trans_left h1 hba) }
  refine ⟨LinearExtension S ×ₗ ℤ, inferInstance, ?_,
    fun x => toLex (toLinearExtension x, (0 : ℤ)), ?_⟩
  · intro a
    obtain ⟨⟨a, k⟩, rfl⟩ := toLex.surjective a
    refine ⟨⟨toLex (a, k - 1), ?_⟩, ⟨toLex (a, k + 1), ?_⟩⟩
    all_goals exact Prod.Lex.toLex_covBy_toLex_iff.mpr (Or.inl ⟨rfl, ⟨by omega, fun c h1 h2 => by omega⟩⟩)
  · intro x y hxy
    have hne : x ≠ y := by
      rintro rfl
      exact h x (TransGen.single hxy)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl
      (lt_of_le_of_ne (toLinearExtension.monotone (ReflTransGen.single hxy)) hne))

end OMA.P143124

theorem OMA.solution : type_of% @OMA.S_mo_143124.main :=
  fun S r h _ => OMA.P143124.key S r h

