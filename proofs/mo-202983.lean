import OMAStatements.S_mo_202983

open OMA.S_mo_202983
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_202983.main := by
  intro F X a b U hU hab hne ⟨M, ⟨e⟩⟩
  apply hne
  have key : @Eq (X ⟶ M) (e.hom.app (op X) a) (e.hom.app (op X) b) := by
    refine TopCat.ext (fun y => ?_)
    have h1 := NatTrans.naturality_apply e.hom
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (U y) ⟶ X).op a
    have h2 := NatTrans.naturality_apply e.hom
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (U y) ⟶ X).op b
    rw [hab y] at h1
    rw [h1] at h2
    have h3 := ConcreteCategory.congr_hom h2 ⟨y, hU y⟩
    simpa using h3
  have := congrArg (e.inv.app (op X)) key
  simpa using this
