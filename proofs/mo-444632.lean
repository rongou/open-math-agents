import OMAStatements.S_mo_444632

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_444632.main := by
  intro J _ C _ _ D _ T F G adj compat M φ diag hobj hmap X
  refine ⟨{
    toFun := fun ⟨α, hα⟩ =>
      limit.lift diag
        { pt := X
          π :=
            { app := fun i => (adj i).homEquiv X (M i) (α i) ≫ eqToHom (hobj i).symm
              naturality := fun {i j} f => by
                dsimp
                rw [Category.id_comp]
                have h1 :
                    (adj i).homEquiv X (M i) (α i) ≫
                      (eqToHom (hobj i).symm ≫ diag.map f ≫ eqToHom (hobj j)) =
                    (adj j).homEquiv X (M j) (α j) := by
                  rw [hmap f]
                  apply ((adj j).homEquiv X (M j)).symm.injective
                  rw [Equiv.symm_apply_apply]
                  rw [Adjunction.homEquiv_naturality_left_symm]
                  rw [Equiv.symm_apply_apply]
                  have hnat := (compat f).inv.naturality ((adj i).homEquiv X (M i) (α i))
                  dsimp at hnat
                  rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc ((T f).map _), ← Functor.map_comp]
                  have hcounit :
                      (F i).map ((adj i).homEquiv X (M i) (α i)) ≫ (adj i).counit.app (M i) = α i :=
                    ((adj i).homEquiv X (M i)).symm_apply_apply (α i)
                  rw [hcounit, hα f, ← Category.assoc]
                  have hinv : (compat f).inv.app X ≫ (compat f).hom.app X = 𝟙 ((F j).obj X) := by
                    simpa using congrArg (fun η => η.app X) (compat f).inv_hom_id
                  rw [hinv, Category.id_comp]
                have h2 := congrArg (fun g => g ≫ eqToHom (hobj j).symm) h1
                simpa [Category.assoc] using h2.symm } }
    invFun := fun k =>
      ⟨fun i => ((adj i).homEquiv X (M i)).symm (k ≫ limit.π diag i ≫ eqToHom (hobj i)),
       fun {i j} f => by
        have hw : k ≫ limit.π diag i ≫ diag.map f = k ≫ limit.π diag j := by
          rw [limit.w]
        have h1 :
            (k ≫ limit.π diag i ≫ eqToHom (hobj i)) ≫
              (eqToHom (hobj i).symm ≫ diag.map f ≫ eqToHom (hobj j)) =
            k ≫ limit.π diag j ≫ eqToHom (hobj j) := by
          simpa [Category.assoc] using congrArg (fun g => g ≫ eqToHom (hobj j)) hw
        rw [hmap f] at h1
        have h2 := congrArg ((adj j).homEquiv X (M j)).symm h1
        rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply] at h2
        have hnat := (compat f).inv.naturality (k ≫ limit.π diag i ≫ eqToHom (hobj i))
        dsimp at hnat
        rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc ((T f).map _), ← Functor.map_comp] at h2
        have hcounit :
            (F i).map (k ≫ limit.π diag i ≫ eqToHom (hobj i)) ≫ (adj i).counit.app (M i) =
              ((adj i).homEquiv X (M i)).symm (k ≫ limit.π diag i ≫ eqToHom (hobj i)) := by
          rfl
        rw [hcounit] at h2
        have h3 := congrArg (fun g => (compat f).hom.app X ≫ g) h2
        have hhom : (compat f).hom.app X ≫ (compat f).inv.app X = 𝟙 ((T f).obj ((F i).obj X)) := by
          simpa using congrArg (fun η => η.app X) (compat f).hom_inv_id
        simpa [Category.assoc, hhom] using h3⟩
    left_inv := fun ⟨α, hα⟩ => by
      apply Subtype.ext
      funext i
      simp
    right_inv := fun k => by
      apply limit.hom_ext
      intro i
      simp }⟩
