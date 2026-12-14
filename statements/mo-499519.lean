import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Splittings of idempotents are absolute equalizers and coequalizers

Source: https://mathoverflow.net/questions/499519 (comment 2 on the question).
Credit: @yhay81

The comment notes that splittings of idempotents are absolute (preserved by every functor).
Specifically, if $e : X \to X$ is an idempotent in a category $C$ with a splitting
$i : Y \to X$, $p : X \to Y$ satisfying $i \gg p = \mathrm{id}_Y$ and $p \gg i = e$, then
for every functor $F : C \to D$, the image under $F$ of the fork $(Y, i)$ is a limit cone
(equalizer of $F(e)$ and $\mathrm{id}_{F(X)}$) and the image under $F$ of the cofork $(Y, p)$
is a colimit cocone (coequalizer of $F(e)$ and $\mathrm{id}_{F(X)}$).

Not stated here: the 2-categorical PIE / flexible / semiflexible limit commutation question.
-/

namespace OMA.S_mo_499519

open CategoryTheory

theorem main :
    ∀ (C D : Type) [SmallCategory C] [SmallCategory D]
      {X Y : C} (e : X ⟶ X) (i : Y ⟶ X) (p : X ⟶ Y)
      (hi : i ≫ p = 𝟙 Y) (hp : p ≫ i = e) (F : C ⥤ D),
      Nonempty (Limits.IsLimit (F.mapCone (Limits.Fork.ofι i
        (show i ≫ e = i ≫ 𝟙 X by rw [← hp, ← Category.assoc, hi, Category.id_comp, Category.comp_id])))) ∧
      Nonempty (Limits.IsColimit (F.mapCocone (Limits.Cofork.ofπ p
        (show e ≫ p = 𝟙 X ≫ p by rw [← hp, Category.assoc, hi, Category.comp_id, Category.id_comp])))) := by
  sorry

end OMA.S_mo_499519
