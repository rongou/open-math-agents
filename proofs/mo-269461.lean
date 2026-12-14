import OMAStatements.S_mo_269461

open OMA.S_mo_269461 CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_269461.main := by
  intro k _ X _ p
  obtain ⟨Y, f, hf, -, hY⟩ :=
    Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource (P := (⊤ : MorphismProperty Scheme)) X
  exact ⟨Y, hY, f ≫ p, f, rfl, hf⟩
