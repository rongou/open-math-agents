import OMAStatements.S_mo_282714
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_282714.main := by
  intro C _ T ε δ hc hd hf
  let F := T.toFunctor
  let u : 𝟭 C ⟶ F ⋙ F := T.η ≫ δ
  let c : F ⋙ F ⟶ 𝟭 C := T.μ ≫ ε
  have mn {X Y : C} (f : X ⟶ Y) : F.map f ≫ δ.app Y = δ.app X ≫ F.map (F.map f) := δ.naturality f
  have un {X Y : C} (f : X ⟶ Y) : f ≫ T.η.app Y = T.η.app X ≫ F.map f := T.η.naturality f
  change ∀ X, F.map (δ.app X) ≫ T.μ.app (F.obj X) = δ.app (F.obj X) ≫ F.map (T.μ.app X) at hf
  have tri (X : C) : F.map (u.app X) ≫ c.app (F.obj X) = 𝟙 (F.obj X) := by
    change F.map (T.η.app X ≫ δ.app X) ≫ (T.μ.app (F.obj X) ≫ ε.app (F.obj X)) = _
    have hu : F.map (T.η.app X) ≫ T.μ.app X = 𝟙 (F.obj X) := T.right_unit X
    have hm : F.map (F.map (T.η.app X)) ≫ F.map (T.μ.app X) = 𝟙 (F.obj (F.obj X)) := by
      rw [← F.map_comp, hu]
      exact F.map_id _
    rw [F.map_comp, Category.assoc, ← Category.assoc (F.map (δ.app X)), hf X,
      ← Category.assoc (F.map (T.η.app X)), ← Category.assoc (F.map (T.η.app X)), mn]
    change ((δ.app X ≫ F.map (F.map (T.η.app X))) ≫ F.map (T.μ.app X)) ≫ ε.app (F.obj X) = _
    rw [Category.assoc (δ.app X), hm]
    exact (congrArg (fun f => f ≫ ε.app (F.obj X)) (Category.comp_id (δ.app X))).trans (hc X)
  have tri' (X : C) : u.app (F.obj X) ≫ F.map (c.app X) = 𝟙 (F.obj X) := by
    change (T.η.app (F.obj X) ≫ δ.app (F.obj X)) ≫ F.map (T.μ.app X ≫ ε.app X) = _
    rw [F.map_comp, Category.assoc, ← Category.assoc (δ.app (F.obj X)), ← hf X,
      ← Category.assoc (T.η.app (F.obj X)), ← Category.assoc (T.η.app (F.obj X)), ← un (δ.app X),
      Category.assoc (δ.app X)]
    have hu : T.η.app (F.obj (F.obj X)) ≫ T.μ.app (F.obj X) = 𝟙 (F.obj (F.obj X)) := T.left_unit (F.obj X)
    change (δ.app X ≫ (T.η.app (F.obj (F.obj X)) ≫ T.μ.app (F.obj X))) ≫ F.map (ε.app X) = _
    rw [hu]
    exact (congrArg (fun f => f ≫ F.map (ε.app X)) (Category.comp_id (δ.app X))).trans (hd X)
  let adj : F ⊣ F := Adjunction.mkOfUnitCounit
    { unit := u
      counit := c
      left_triangle := by
        ext X
        simpa using tri X
      right_triangle := by
        ext X
        simpa using tri' X }
  letI : F.IsRightAdjoint := ⟨_, ⟨adj⟩⟩
  haveI : PreservesLimits F := inferInstance
  exact ⟨inferInstance, inferInstance⟩
