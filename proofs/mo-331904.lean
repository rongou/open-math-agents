import OMAStatements.S_mo_331904

/-
Crux. For arbitrary universes u, v, w the following holds.
∀ (C : Type v) [Category.{u} C] [Preadditive C]
  (D : Type w) [Category.{u} D] (F : C ⥤ D) [F.Faithful]
  [HasCoproducts.{u} C] (I : Type u) (r : I → D),
  (∀ Y : C, ∃ i : I, Nonempty (r i ≅ F.obj Y)) →
    ∀ X : C, IsZero X.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w

universe j k


private theorem all_isZero_of_small_representatives
    {C : Type v} [Category.{u} C] [Preadditive C]
    {D : Type w} [Category.{u} D] (F : C ⥤ D) [F.Faithful]
    [HasCoproducts.{u} C] {I : Type u} (r : I → D)
    (hrep : ∀ X : C, ∃ i : I, Nonempty (r i ≅ F.obj X)) :
    ∀ X : C, IsZero X := by
  classical
  intro X
  apply (IsZero.iff_id_eq_zero X).2
  by_contra hne
  -- Each index can store a morphism from any chosen representative.
  let J := (k : I) → Option (r k ⟶ F.obj X)
  let A : J → C := fun _ => X
  let Y := ∐ A
  obtain ⟨i, ⟨e⟩⟩ := hrep Y
  let value : J → Option (F.obj X ⟶ F.obj X) := fun j =>
    (j i).map (fun h => F.map (Sigma.ι A j) ≫ e.inv ≫ h)
  let f : J → (X ⟶ X) := fun j =>
    if value j = some (F.map (𝟙 X))
    then 0 else 𝟙 X
  let g : Y ⟶ X := Limits.Sigma.desc (f := A) f
  -- The descended morphism gives an index where the two choices disagree.
  let j : J := Function.update (fun _ => none) i (some (e.hom ≫ F.map g))
  have hdiag : value j = some (F.map (f j)) := by
    simp only [value, j, Function.update_self, Option.map_some, e.inv_hom_id_assoc,
      ← F.map_comp, g, Sigma.ι_desc]
  by_cases hj : value j = some (F.map (𝟙 X))
  · have hf : f j = 0 := if_pos hj
    exact hne (F.map_injective (Option.some.inj (hj.symm.trans hdiag)) |>.trans hf)
  · have hf : f j = 𝟙 X := if_neg hj
    exact hj (hdiag.trans (congrArg (fun h => some (F.map h)) hf))

private def isColimit_of_all_isZero
    {C : Type v} [Category.{u} C] [Preadditive C] (hz : ∀ X : C, IsZero X)
    {J : Type j} [Category.{k} J] {K : J ⥤ C} (s : Cocone K) : IsColimit s where
  desc _ := 0
  fac _ a := (hz (K.obj a)).eq_of_src _ _
  uniq _ _ _ := (hz s.pt).eq_of_src _ _

private theorem classification_of_small_representatives
    {C : Type v} [Category.{u} C] [Preadditive C]
    {D : Type w} [Category.{u} D] (F : C ⥤ D) [F.Faithful]
    {I : Type u} (r : I → D)
    (hrep : ∀ X : C, ∃ i : I, Nonempty (r i ≅ F.obj X)) :
    OMA.S_mo_331904.Classification C := by
  let emptyFamily : PEmpty.{u + 1} → C := PEmpty.elim
  constructor
  · constructor
    · intro hc
      letI := hc
      exact ⟨⟨∐ emptyFamily⟩, all_isZero_of_small_representatives F r hrep⟩
    · rintro ⟨⟨Z⟩, hz⟩
      intro J
      constructor
      intro K
      let s : Cocone K :=
        { pt := Z
          ι :=
            { app := fun _ => 0
              naturality := fun a _ _ => (hz (K.obj a)).eq_of_src _ _ } }
      exact HasColimit.mk ⟨s, isColimit_of_all_isZero hz s⟩
  · intro hc
    letI := hc
    have hz := all_isZero_of_small_representatives F r hrep
    constructor
    · intro X J A s _
      constructor
      · intro p q _
        exact DFinsupp.ext (fun i => (hz (A i)).eq_of_tgt _ _)
      · intro g
        exact ⟨0, (hz X).eq_of_src _ _⟩
    · intro G P _ hclosed
      apply Set.eq_univ_of_forall
      intro X
      let s := Cofan.mk X (f := emptyFamily) (fun i => i.elim)
      exact hclosed _ emptyFamily s (isColimit_of_all_isZero hz s) (fun i => i.elim)

theorem OMA.solution : type_of% @OMA.S_mo_331904.main := by
  intro C _ _ D _ F _
  constructor
  · intro I r hrep
    exact classification_of_small_representatives F r hrep
  · intro R _ Q hmod
    let I := Σ n : ℕ, Submodule R (Fin n → R)
    let r : I → D := fun i => Q.obj (ModuleCat.of R ((Fin i.1 → R) ⧸ i.2))
    apply classification_of_small_representatives F r
    intro X
    obtain ⟨M, hfinite, ⟨e⟩⟩ := hmod X
    letI := hfinite
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
    let q : ModuleCat.of R ((Fin n → R) ⧸ p.ker) ≅ M :=
      (p.quotKerEquivOfSurjective hp).toModuleIso
    exact ⟨⟨n, p.ker⟩, ⟨Q.mapIso q ≪≫ e⟩⟩
