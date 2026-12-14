import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Uniqueness of injective hulls up to isomorphism

Source: https://mathoverflow.net/questions/427128, question body and eighth comment
("Say that an embedding `f : X → Y` is essential if for any morphism `g : Y → Z`, `g` is an
embedding if and only if `g ∘ f` is an embedding"; "the reason the embedding should be
essential is that that's the usual definition of an injective hull. It picks out an injective
thing into which `X` embeds which is minimal, and as such, unique up to isomorphism.").

We formalize this in any small category `C`: defining `IsEssentialMono f` to mean `Mono f`
and `∀ {Z : C} (g : Y ⟶ Z), Mono (f ≫ g) → Mono g`, if `f₁ : X ⟶ I₁` and `f₂ : X ⟶ I₂` are
essential monomorphisms into injective objects `I₁` and `I₂`, then there exists an isomorphism
`e : I₁ ≅ I₂` such that `f₁ ≫ e.hom = f₂`.

Credit: @yhay81

Not stated here: existence of injective hulls for Grothendieck topoi or `∞`-topoi and the
characterization of essential geometric embeddings.
-/

namespace OMA.S_mo_427128

open CategoryTheory

/-- A morphism `f : X ⟶ Y` is an essential monomorphism if it is a monomorphism and any
morphism `g : Y ⟶ Z` with `f ≫ g` a monomorphism is itself a monomorphism. -/
def IsEssentialMono {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Mono f ∧ ∀ {Z : C} (g : Y ⟶ Z), Mono (f ≫ g) → Mono g

/-- In any category, any two injective hulls of an object `X` are isomorphic via an
isomorphism commuting with the embeddings from `X`. -/
theorem main :
    ∀ {C : Type} [SmallCategory C] {X I₁ I₂ : C} (f₁ : X ⟶ I₁) (f₂ : X ⟶ I₂),
      IsEssentialMono f₁ → IsEssentialMono f₂ → Injective I₁ → Injective I₂ →
      ∃ e : I₁ ≅ I₂, f₁ ≫ e.hom = f₂ := by
  sorry

end OMA.S_mo_427128
