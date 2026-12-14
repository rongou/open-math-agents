import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # On the nilpotence of the attaching maps for CP^∞
Source: https://mathoverflow.net/questions/471802
Credit: @yhay81

Question 1 asks whether the attaching maps `S^{2n+1} → CP^n` (which are known
to be stably smash-nilpotent) are unstably smash-nilpotent.
As noted in the top comment, in any pointed monoidal category `C` (modeling
the homotopy category of pointed spaces with smash product `⊗` and circle `S`)
where zero morphisms are absorbed by `⊗`, any morphism `f : S^{⊗ k} ⟶ X` with
`k > 0` that is stably smash-nilpotent (`∃ m N, 𝟙 (S^{⊗ N}) ⊗ₘ f^{⊗ m} = 0`)
is automatically unstably smash-nilpotent (`∃ r, f^{⊗ r} = 0`), by choosing `n`
with `n * k ≥ N` and factoring
`f^{⊗ (n + m)} = (𝟙 (S^{⊗ (n*k)}) ⊗ₘ f^{⊗ m}) ≫ (f^{⊗ n} ⊗ₘ 𝟙 (X^{⊗ m}))`.
In particular, since `2n + 1 > 0`, every attaching map `S^{2n+1} → CP^n` is
unstably smash-nilpotent.
-/
namespace OMA.S_mo_471802

open CategoryTheory MonoidalCategory Limits

def tensorPow {C : Type} [Category C] [MonoidalCategory C] (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ tensorPow X n

def tensorPowMap {C : Type} [Category C] [MonoidalCategory C] {A B : C} (f : A ⟶ B) :
    ∀ n : ℕ, tensorPow A n ⟶ tensorPow B n
  | 0 => 𝟙 (𝟙_ C)
  | n + 1 => f ⊗ₘ tensorPowMap f n

theorem main :
    ∀ (C : Type) [Category C] [MonoidalCategory C] [HasZeroMorphisms C],
      (∀ (X Y Z W : C) (g : X ⟶ Y), g ⊗ₘ (0 : Z ⟶ W) = 0) →
      ∀ (S X : C) (k : ℕ), 0 < k →
      ∀ (f : tensorPow S k ⟶ X),
        (∃ m N : ℕ, 𝟙 (tensorPow S N) ⊗ₘ tensorPowMap f m = 0) →
        ∃ r : ℕ, tensorPowMap f r = 0 := by
  sorry

end OMA.S_mo_471802
