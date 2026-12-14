import Mathlib

/-! # Is higher topos theory valid for non-Hausdorff spaces?
https://mathoverflow.net/questions/498023

The two underlying claims: point stalks are conservative for ordinary sheaves
without separation assumptions, whereas paracompactness alone does not give
continuous separation of disjoint closed sets.
-/
namespace OMA.S_mo_498023

open CategoryTheory TopCat Set

theorem main :
    (∀ (X : TopCat.{0}) (F G : TopCat.Sheaf (Type 0) X) (f : F ⟶ G),
      (∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor (Type 0) x).map f.hom)) → IsIso f) ∧
    (∃ (X : Type) (_t : TopologicalSpace X), ParacompactSpace X ∧ T1Space X ∧ ¬ T2Space X ∧
      ∃ G K : Set X, G.Nonempty ∧ K.Nonempty ∧ IsClosed G ∧ IsClosed K ∧ Disjoint G K ∧
        ¬ ∃ f : X → ℝ, Continuous f ∧ (∀ x ∈ G, f x = 0) ∧ (∀ x ∈ K, f x = 1)) := by
  sorry

end OMA.S_mo_498023
