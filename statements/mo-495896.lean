import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Induced map on kernels of a commutative square of groups

Source: https://mathoverflow.net/questions/495896 (comment on the question:
"for every square with both rows surjective there is a unique vertical arrow
on the left forming a commutative diagram with exact sequences ... if the right
and center vertical arrows are isomorphisms, the left vertical arrow is an
isomorphism").

Given group homomorphisms `f : A →* B`, `g : A' →* B'`, `α : A →* A'`,
`β : B →* B'` forming a commutative square `β.comp f = g.comp α`, we prove:
1. there is a unique group homomorphism `γ : f.ker →* g.ker` making the
   inclusion square commute (`∀ x : f.ker, (γ x : A') = α x`);
2. if `α` is injective then `γ` is injective, if `α` is surjective and `β` is
   injective then `γ` is surjective, and in particular if `α` and `β` are
   bijective then `γ` is bijective.

Credit: @yhay81

Not stated: Weil groups of global function fields, idele class groups, or
profinite completions in global class field theory.
-/

namespace OMA.S_mo_495896

/-- A commutative square `β ∘ f = g ∘ α` of group homomorphisms induces a
unique homomorphism `γ : f.ker →* g.ker` compatible with `α`, which is
bijective whenever `α` and `β` are bijective. -/
theorem main :
    ∀ (A B A' B' : Type) [Group A] [Group B] [Group A'] [Group B']
      (f : A →* B) (g : A' →* B') (α : A →* A') (β : B →* B'),
      β.comp f = g.comp α →
      ∃! γ : f.ker →* g.ker,
        (∀ x : f.ker, (γ x : A') = α x.1) ∧
        (Function.Injective α → Function.Injective γ) ∧
        (Function.Surjective α → Function.Injective β → Function.Surjective γ) ∧
        (Function.Bijective α → Function.Bijective β → Function.Bijective γ) := by
  sorry

end OMA.S_mo_495896
