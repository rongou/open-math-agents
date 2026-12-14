import OMAStatements.S_mo_400910
import Mathlib

open CategoryTheory CategoryTheory.Limits Simplicial Opposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro hmain
  let A := ModuleCat.{0} ℤ
  let Z : A := ModuleCat.of ℤ ℤ
  let P : SimplicialObject A := (evaluationLeftAdjoint A (op (SimplexCategory.mk 0))).obj Z
  have hZ : Projective Z := inferInstance
  have hproj : Projective P :=
    (evaluationAdjunctionRight A (op (SimplexCategory.mk 0))).map_projective Z hZ
  have hsub : ∀ a b : (op (SimplexCategory.mk 0) : SimplexCategoryᵒᵖ) ⟶ op (SimplexCategory.mk 0),
      a = b := by
    intro a b
    apply Quiver.Hom.unop_inj
    ext x
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  have hd : P.δ (0 : Fin 2) = P.δ (1 : Fin 2) := by
    show Limits.Sigma.desc _ = Limits.Sigma.desc _
    congr 1
    funext g
    congr 1
    apply hsub
  have key : ∀ (u : P _⦋0⦌ ⟶ P _⦋1⦌), (u ≫ P.δ 0 = 0 ∧ u ≫ P.δ 1 = 𝟙 _) ∨
      (u ≫ P.δ 0 = 𝟙 _ ∧ u ≫ P.δ 1 = 0) → False := by
    intro u hu
    have h0 : (𝟙 (P _⦋0⦌)) = 0 := by
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2, ← hd, h1]
      · rw [← h1, hd, h2]
    let i : Z ⟶ P _⦋0⦌ := Sigma.ι (fun _ => Z) (𝟙 (op (SimplexCategory.mk 0)))
    let d : P _⦋0⦌ ⟶ Z := Sigma.desc (fun _ => 𝟙 Z)
    have e : i ≫ d = 𝟙 Z := by
      simp only [i, d]
      exact Limits.Sigma.ι_desc _ _
    have e2 : i ≫ 𝟙 (P _⦋0⦌) ≫ d = 𝟙 Z := by rw [Category.id_comp]; exact e
    rw [h0, Limits.zero_comp, Limits.comp_zero] at e2
    have := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) e2
    simp [Z] at this
  have hn := ((hmain A P).mp hproj).2
  rcases hn with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · apply key (H.h (0 : Fin 1))
    left
    refine ⟨?_, ?_⟩
    · simp
    · simpa using! H.h_last_comp_δ_last 0
  · apply key (H.h (0 : Fin 1))
    right
    refine ⟨?_, ?_⟩
    · simp
    · simpa using! H.h_last_comp_δ_last 0

