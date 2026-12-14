import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The hierarchy split ⇒ regular ⇒ strong ⇒ plain monomorphisms in a category

Source: https://mathoverflow.net/questions/471923 (question body: "In the
classical theory of (1, 1) categories, the chain of classes of mono/epi
morphisms is well known: plain ← strong ← effective ← split ... Strong ones
are defined as right orthogonal [to] epimorphisms, and effective ones as those
that arise as equalizers").

For any small category `C`, we prove the complete hierarchy for monomorphisms:
1. Every split monomorphism `i : X ⟶ Y` (`[IsSplitMono i]`) is a regular
   monomorphism: it is the equalizer of `𝟙 Y` and `retraction i ≫ i`;
2. Every regular monomorphism `i : X ⟶ Y` (an equalizer of some parallel pair
   `f, g : Y ⟶ Z`) is a monomorphism (`Mono i`) and is a strong monomorphism
   (right orthogonal to every epimorphism `e : A ⟶ B`: every commutative square
   `e ≫ v = u ≫ i` admits a unique diagonal lift `d : B ⟶ X` with `e ≫ d = u`
   and `d ≫ i = v`).

Credit: @yhay81

Not stated: `(∞, 1)`-categorical generalizations, `n`-truncated morphisms, or
factorization systems in well-powered complete categories.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_471923

/-- Every split monomorphism is an equalizer (`𝟙 Y` and `retraction i ≫ i`),
and every equalizer is both a monomorphism and a strong monomorphism (right
orthogonal to all epimorphisms). -/
theorem main :
    ∀ (C : Type) [SmallCategory C],
      (∀ {X Y : C} (i : X ⟶ Y) [IsSplitMono i],
        ∃ h : i ≫ 𝟙 Y = i ≫ (retraction i ≫ i),
          Nonempty (IsLimit (Fork.ofι i h))) ∧
      (∀ {X Y Z : C} (i : X ⟶ Y) (f g : Y ⟶ Z) (h : i ≫ f = i ≫ g),
        Nonempty (IsLimit (Fork.ofι i h)) →
        Mono i ∧
        ∀ {A B : C} (e : A ⟶ B) [Epi e] (u : A ⟶ X) (v : B ⟶ Y),
          e ≫ v = u ≫ i →
          ∃! d : B ⟶ X, e ≫ d = u ∧ d ≫ i = v) := by
  sorry

end OMA.S_mo_471923
