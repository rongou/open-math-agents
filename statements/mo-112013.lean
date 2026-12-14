import Mathlib

/-! # Morita semi-equivalences
Source: https://mathoverflow.net/questions/112013

We state the answer at the level of module-category functors, so it applies
also to linear categories and to the starred special case. Take C to be
B-modules, D to be A-modules, F = M tensor_B -, and G = N tensor_A -.
The bimodule isomorphism N tensor_A M ≅ B gives e : F ⋙ G ≅ 𝟭 C.
The endofunctor G ⋙ F is tensoring with the A-bimodule M tensor_B N.
The answer is: precisely the objects not isomorphic to their image under
this endofunctor fail to come from B. No adjunction or zig-zag compatibility
is needed; in particular we do not assert fullness of F.
-/
namespace OMA.S_mo_112013
open CategoryTheory
universe u v u' v'
 theorem main :
    ∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D]
      (F : C ⥤ D) (G : D ⥤ C),
      (F ⋙ G ≅ 𝟭 C) →
      (∀ X Y : C, Nonempty (F.obj X ≅ F.obj Y) → Nonempty (X ≅ Y)) ∧
      (∀ Z : D, (∃ X : C, Nonempty (F.obj X ≅ Z)) ↔
        Nonempty ((G ⋙ F).obj Z ≅ Z)) ∧
      (∀ Z : D, (¬ ∃ X : C, Nonempty (F.obj X ≅ Z)) ↔
        ¬ Nonempty ((G ⋙ F).obj Z ≅ Z)) := by sorry
end OMA.S_mo_112013
