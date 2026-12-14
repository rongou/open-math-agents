import Mathlib

/-! # Is there a more general obstruction to the existence of moduli spaces than the existence of automorphisms?
https://mathoverflow.net/questions/202983
-/

open CategoryTheory Opposite
namespace OMA.S_mo_202983

/-- Failure of local uniqueness obstructs a fine moduli space. -/
theorem main : ∀ (F : TopCat.{0}ᵒᵖ ⥤ Type) (X : TopCat.{0})
    (a b : F.obj (op X)) (U : X → TopologicalSpace.Opens X),
    (∀ x, x ∈ U x) →
    (∀ x, F.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (U x) ⟶ X).op a =
      F.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (U x) ⟶ X).op b) →
    a ≠ b → ¬ ∃ M : TopCat.{0}, Nonempty (F ≅ yoneda.obj M) := by sorry

end OMA.S_mo_202983
