import OMAStatements.S_mo_332717

namespace OMA.P_mo_332717

open OMA.S_mo_332717

/-! ## Auxiliary Lemmas for `hom2Cast`, `NatTrans2`, and `Modification` -/

private theorem hom2Cast_rfl {A : Type} {H : A → A → Type} {f g : A} (α : H f g) :
    hom2Cast (H := H) rfl rfl α = α := rfl

private theorem hom2Cast_trans {A : Type} {H : A → A → Type}
    {f₁ f₂ f₃ g₁ g₂ g₃ : A} (hf₁ : f₁ = f₂) (hf₂ : f₂ = f₃)
    (hg₁ : g₁ = g₂) (hg₂ : g₂ = g₃) (α : H f₁ g₁) :
    hom2Cast (H := H) hf₂ hg₂ (hom2Cast (H := H) hf₁ hg₁ α) =
    hom2Cast (H := H) (hf₁.trans hf₂) (hg₁.trans hg₂) α := by
  cases hf₁; cases hg₁; rfl

private theorem hom2Cast_symm_cancel {A : Type} {H : A → A → Type}
    {f₁ f₂ g₁ g₂ : A} (hf : f₁ = f₂) (hg : g₁ = g₂) (α : H f₁ g₁) :
    hom2Cast (H := H) hf.symm hg.symm (hom2Cast (H := H) hf hg α) = α := by
  cases hf; cases hg; rfl

private theorem hom2Cast_eq_iff {A : Type} {H : A → A → Type}
    {f₁ f₂ g₁ g₂ : A} (hf : f₁ = f₂) (hg : g₁ = g₂) (α : H f₁ g₁) (β : H f₂ g₂) :
    hom2Cast (H := H) hf hg α = β ↔ α = hom2Cast (H := H) hf.symm hg.symm β := by
  cases hf; cases hg; rfl

private theorem hom2Cast_appHom {C : Strict2Cat} {F G : Presheaf2 C}
    (η : NatTrans2 F G) {c : C.Obj} {a₁ a₂ b₁ b₂ : F.obj c}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (φ : F.hom a₁ b₁) :
    η.appHom (hom2Cast ha hb φ) =
    hom2Cast (congrArg (η.app c) ha) (congrArg (η.app c) hb) (η.appHom φ) := by
  cases ha; cases hb; rfl

private theorem hom2Cast_map1Hom {C : Strict2Cat} (F : Presheaf2 C)
    {x y : C.Obj} (f : C.Hom1 x y) {a₁ a₂ b₁ b₂ : F.obj y}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (φ : F.hom a₁ b₁) :
    F.map1Hom f (hom2Cast ha hb φ) =
    hom2Cast (congrArg (F.map1 f) ha) (congrArg (F.map1 f) hb) (F.map1Hom f φ) := by
  cases ha; cases hb; rfl

private theorem hom2Cast_fcomp {C : Strict2Cat} (F : Presheaf2 C) {c : C.Obj}
    {a₁ a₂ b₁ b₂ d₁ d₂ : F.obj c}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hd : d₁ = d₂)
    (ψ : F.hom b₁ d₁) (φ : F.hom a₁ b₁) :
    hom2Cast ha hd (F.fcomp ψ φ) =
    F.fcomp (hom2Cast hb hd ψ) (hom2Cast ha hb φ) := by
  cases ha; cases hb; cases hd; rfl

private theorem natTrans2_ext {C : Strict2Cat} {F G : Presheaf2 C}
    {η θ : NatTrans2 F G}
    (happ : ∀ (c : C.Obj) (a : F.obj c), η.app c a = θ.app c a)
    (hhom : ∀ (c : C.Obj) (a b : F.obj c) (φ : F.hom a b),
      hom2Cast (happ c a) (happ c b) (η.appHom φ) = θ.appHom φ) :
    η = θ := by
  rcases η with ⟨a₁, h₁, _, _, _, _, _⟩
  rcases θ with ⟨a₂, h₂, _, _, _, _, _⟩
  have ha : a₁ = a₂ := funext fun c => funext fun x => happ c x
  cases ha
  have hh : @h₁ = @h₂ := by
    funext c a b φ
    exact hhom c a b φ
  cases hh
  rfl

private theorem modification_ext {C : Strict2Cat} {F G : Presheaf2 C}
    {η θ : NatTrans2 F G} {m₁ m₂ : Modification η θ}
    (h : ∀ (c : C.Obj) (a : F.obj c), m₁.mod c a = m₂.mod c a) :
    m₁ = m₂ := by
  rcases m₁ with ⟨f₁, _, _⟩
  rcases m₂ with ⟨f₂, _, _⟩
  have hf : f₁ = f₂ := funext fun c => funext fun a => h c a
  cases hf
  rfl

private theorem hom2Cast_mod_eq {C : Strict2Cat} {F G : Presheaf2 C}
    {η₁ η₂ θ₁ θ₂ : NatTrans2 F G} (hη : η₁ = η₂) (hθ : θ₁ = θ₂)
    (m : Modification η₁ θ₁) (c : C.Obj) (a : F.obj c) :
    (hom2Cast (H := Modification) hη hθ m).mod c a =
    hom2Cast (congrFun (congrArg (fun t => t.app c) hη) a)
             (congrFun (congrArg (fun t => t.app c) hθ) a) (m.mod c a) := by
  cases hη; cases hθ; rfl

private theorem natTrans2_eq_appHom {C : Strict2Cat} {F G : Presheaf2 C}
    {η₁ η₂ : NatTrans2 F G} (heq : η₁ = η₂) {c : C.Obj} {a b : F.obj c} (φ : F.hom a b) :
    hom2Cast (congrFun (congrArg (fun η => η.app c) heq) a)
             (congrFun (congrArg (fun η => η.app c) heq) b)
             (η₁.appHom φ) = η₂.appHom φ := by
  cases heq; rfl

private theorem psh2Cone1_appHom_comm {C : Strict2Cat} {Q : Quiver} {D : PSh2Diagram Q C}
    {L : Presheaf2 C} (P : PSh2Cone1 D L) {c : C.Obj} {a b : L.obj c} (φ : L.hom a b)
    {i j : Q.V} (e : Q.E i j) :
    hom2Cast (congrFun (congrArg (fun η => η.app c) (P.comm e)) a)
             (congrFun (congrArg (fun η => η.app c) (P.comm e)) b)
             ((D.map e).appHom ((P.leg i).appHom φ)) = (P.leg j).appHom φ :=
  natTrans2_eq_appHom (P.comm e) φ

/-! ## Part 1: 2-Categorical Yoneda Lemma and 2-Full-Faithfulness -/

private def yoneda2FromObj (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C)
    (a : F.obj X) : NatTrans2 (yoneda2Obj C X) F where
  app _ f := F.map1 f a
  appHom {_ _ _} α := F.map2 α a
  appHom_fid {_} f := F.map2_id2 f a
  appHom_fcomp {_ _ _ _} β α := F.map2_vcomp β α a
  nat1 {_ _} f g := F.map1_comp g f a
  nat1Hom {_ _} f {_ _} α := F.map2_rwhisker α f a
  nat2 {_ _ _ _} α g := F.map2_lwhisker g α a

private theorem yoneda2_app_eq {C : Strict2Cat} {X : C.Obj} {F : Presheaf2 C}
    (η : NatTrans2 (yoneda2Obj C X) F) (c : C.Obj) (f : C.Hom1 c X) :
    η.app c f = F.map1 f (η.app X (C.id1 X)) := by
  have h1 := η.nat1 f (C.id1 X)
  have h2 : (yoneda2Obj C X).map1 f (C.id1 X) = f := C.id1_comp1 f
  rw [h2] at h1
  exact h1

private theorem yoneda2_appHom_eq {C : Strict2Cat} {X : C.Obj} {F : Presheaf2 C}
    (η : NatTrans2 (yoneda2Obj C X) F) {c : C.Obj} {f g : C.Hom1 c X} (α : C.Hom2 f g) :
    hom2Cast (yoneda2_app_eq η c f) (yoneda2_app_eq η c g) (η.appHom α) =
    F.map2 α (η.app X (C.id1 X)) := by
  have h1 := η.nat2 α (C.id1 X)
  have h2 : hom2Cast (H := (yoneda2Obj C X).hom) (C.id1_comp1 f) (C.id1_comp1 g)
      (C.lwhisker (C.id1 X) α) = α := C.lwhisker_id1 α
  have h3 : η.appHom α =
      hom2Cast (congrArg (η.app c) (C.id1_comp1 f)) (congrArg (η.app c) (C.id1_comp1 g))
        (η.appHom (C.lwhisker (C.id1 X) α)) := by
    rw [← hom2Cast_appHom η (C.id1_comp1 f) (C.id1_comp1 g) (C.lwhisker (C.id1 X) α), h2]
  rw [h3, hom2Cast_trans]
  exact h1

private def yoneda2ObjEquiv (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C) :
    Equiv (NatTrans2 (yoneda2Obj C X) F) (F.obj X) where
  toFun η := η.app X (C.id1 X)
  invFun a := yoneda2FromObj C X F a
  left_inv η := by
    refine natTrans2_ext (fun c f => (yoneda2_app_eq η c f).symm) ?_
    intro c f g α
    dsimp [yoneda2FromObj]
    rw [hom2Cast_eq_iff]
    exact (yoneda2_appHom_eq η α).symm
  right_inv a := F.map1_id a

private def yoneda2FromHom (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C)
    (η θ : NatTrans2 (yoneda2Obj C X) F)
    (φ : F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X))) : Modification η θ where
  mod c f :=
    hom2Cast (yoneda2_app_eq η c f).symm (yoneda2_app_eq θ c f).symm (F.map1Hom f φ)
  natHom {c f g} α := by
    have hL : hom2Cast (yoneda2_app_eq η c f) (yoneda2_app_eq θ c g)
        (F.fcomp (hom2Cast (yoneda2_app_eq η c g).symm (yoneda2_app_eq θ c g).symm (F.map1Hom g φ))
          (η.appHom α)) =
        F.fcomp (F.map1Hom g φ) (F.map2 α (η.app X (C.id1 X))) := by
      rw [hom2Cast_fcomp F (yoneda2_app_eq η c f) (yoneda2_app_eq η c g) (yoneda2_app_eq θ c g)]
      rw [hom2Cast_symm_cancel, yoneda2_appHom_eq η α]
    have hR : hom2Cast (yoneda2_app_eq η c f) (yoneda2_app_eq θ c g)
        (F.fcomp (θ.appHom α)
          (hom2Cast (yoneda2_app_eq η c f).symm (yoneda2_app_eq θ c f).symm (F.map1Hom f φ))) =
        F.fcomp (F.map2 α (θ.app X (C.id1 X))) (F.map1Hom f φ) := by
      rw [hom2Cast_fcomp F (yoneda2_app_eq η c f) (yoneda2_app_eq θ c f) (yoneda2_app_eq θ c g)]
      rw [hom2Cast_symm_cancel, yoneda2_appHom_eq θ α]
    have hEq : hom2Cast (yoneda2_app_eq η c f) (yoneda2_app_eq θ c g)
        (F.fcomp (hom2Cast (yoneda2_app_eq η c g).symm (yoneda2_app_eq θ c g).symm (F.map1Hom g φ))
          (η.appHom α)) =
        hom2Cast (yoneda2_app_eq η c f) (yoneda2_app_eq θ c g)
        (F.fcomp (θ.appHom α)
          (hom2Cast (yoneda2_app_eq η c f).symm (yoneda2_app_eq θ c f).symm (F.map1Hom f φ))) := by
      rw [hL, hR]
      exact (F.map2_nat α φ).symm
    have hfin := congrArg (hom2Cast (yoneda2_app_eq η c f).symm (yoneda2_app_eq θ c g).symm) hEq
    rw [hom2Cast_symm_cancel, hom2Cast_symm_cancel] at hfin
    exact hfin
  nat1 {x y} f g := by
    rw [hom2Cast_trans]
    rw [hom2Cast_map1Hom F f (yoneda2_app_eq η y g).symm (yoneda2_app_eq θ y g).symm (F.map1Hom g φ)]
    rw [← F.map1Hom_comp1 g f φ, hom2Cast_trans]
    rfl

private def yoneda2HomEquiv (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C)
    (η θ : NatTrans2 (yoneda2Obj C X) F) :
    Equiv (Modification η θ) (F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X))) where
  toFun m := m.mod X (C.id1 X)
  invFun φ := yoneda2FromHom C X F η θ φ
  left_inv m := by
    apply modification_ext
    intro c f
    dsimp [yoneda2FromHom]
    have h1 := m.nat1 f (C.id1 X)
    have hmod_congr : ∀ {a b : (yoneda2Obj C X).obj c} (h : a = b),
        hom2Cast (congrArg (η.app c) h) (congrArg (θ.app c) h) (m.mod c a) = m.mod c b := by
      intro a b h; cases h; rfl
    have h2 := hmod_congr (C.id1_comp1 f)
    have h3 : hom2Cast (yoneda2_app_eq η c f) (yoneda2_app_eq θ c f) (m.mod c f) =
        F.map1Hom f (m.mod X (C.id1 X)) := by
      erw [← h2, hom2Cast_trans]
      exact h1
    rw [← h3, hom2Cast_symm_cancel]
  right_inv φ := by
    dsimp [yoneda2FromHom]
    have h1 := F.map1Hom_id1 φ
    exact h1

private theorem yoneda2_lemma (C : Strict2Cat) (X : C.Obj) (F : Presheaf2 C) :
    Nonempty (Equiv (NatTrans2 (yoneda2Obj C X) F) (F.obj X)) ∧
    ∀ (η θ : NatTrans2 (yoneda2Obj C X) F),
      Nonempty (Equiv (Modification η θ)
        (F.hom (η.app X (C.id1 X)) (θ.app X (C.id1 X)))) :=
  ⟨⟨yoneda2ObjEquiv C X F⟩, fun η θ => ⟨yoneda2HomEquiv C X F η θ⟩⟩

private theorem yoneda2_fullFaithful (C : Strict2Cat) (X Y : C.Obj) :
    Nonempty (Equiv (NatTrans2 (yoneda2Obj C X) (yoneda2Obj C Y)) (C.Hom1 X Y)) ∧
    ∀ (u v : C.Hom1 X Y),
      Nonempty (Equiv (Modification (yoneda2Hom1 C u) (yoneda2Hom1 C v)) (C.Hom2 u v)) := by
  refine ⟨⟨yoneda2ObjEquiv C X (yoneda2Obj C Y)⟩, fun u v => ?_⟩
  let e1 := yoneda2HomEquiv C X (yoneda2Obj C Y) (yoneda2Hom1 C u) (yoneda2Hom1 C v)
  let e2 : Equiv (C.Hom2 (C.comp1 u (C.id1 X)) (C.comp1 v (C.id1 X))) (C.Hom2 u v) :=
    { toFun := hom2Cast (C.comp1_id1 u) (C.comp1_id1 v)
      invFun := hom2Cast (C.comp1_id1 u).symm (C.comp1_id1 v).symm
      left_inv := fun α => hom2Cast_symm_cancel (C.comp1_id1 u) (C.comp1_id1 v) α
      right_inv := fun β => hom2Cast_symm_cancel (C.comp1_id1 u).symm (C.comp1_id1 v).symm β }
  exact ⟨e1.trans e2⟩

/-! ## Part 2: Global 2-Limits ↔ Pointwise 2-Limits in `PSh₂(C)` -/

private theorem yoneda2FromObj_comp {C : Strict2Cat} {X : C.Obj} {F G : Presheaf2 C}
    (η : NatTrans2 F G) (a : F.obj X) :
    η.comp (yoneda2FromObj C X F a) = yoneda2FromObj C X G (η.app X a) := by
  refine natTrans2_ext (fun c f => η.nat1 f a) ?_
  intro c f g α
  exact η.nat2 α a

private theorem psh2Limit_to_pointwise {C : Strict2Cat} {Q : Quiver}
    {D : PSh2Diagram Q C} {L : Presheaf2 C} {P : PSh2Cone1 D L}
    (hlim : IsPSh2Limit C D L P) : IsPointwise2Limit C D L P := by
  rcases hlim with ⟨h1, h2⟩
  intro c
  constructor
  · intro x hx
    let Λ : PSh2Cone1 D (yoneda2Obj C c) :=
      { leg := fun i => yoneda2FromObj C c (D.obj i) (x i)
        comm := fun e => by
          rw [yoneda2FromObj_comp, hx e] }
    rcases h1 (yoneda2Obj C c) Λ with ⟨U, hU, hUuniq⟩
    refine ⟨U.app c (C.id1 c), ?_, ?_⟩
    · intro i
      have hi := congrFun (congrArg (fun η => η.app c) (hU i)) (C.id1 c)
      dsimp [NatTrans2.comp, Λ, yoneda2FromObj] at hi
      rw [(D.obj i).map1_id] at hi
      exact hi
    · intro a ha
      let Ua : NatTrans2 (yoneda2Obj C c) L := yoneda2FromObj C c L a
      have hUa : Ua = U := hUuniq Ua (fun i => by
        rw [yoneda2FromObj_comp, ha i])
      have h0 := congrFun (congrArg (fun η => η.app c) hUa) (C.id1 c)
      dsimp [Ua, yoneda2FromObj] at h0
      rw [L.map1_id] at h0
      exact h0
  · intro a b m hm
    let U₁ := yoneda2FromObj C c L a
    let U₂ := yoneda2FromObj C c L b
    let cell_i : ∀ i, Modification ((P.leg i).comp U₁) ((P.leg i).comp U₂) := fun i =>
      yoneda2FromHom C c (D.obj i) ((P.leg i).comp U₁) ((P.leg i).comp U₂)
        (hom2Cast
          ((congrArg ((P.leg i).app c) (L.map1_id a)).symm)
          ((congrArg ((P.leg i).app c) (L.map1_id b)).symm)
          (m i))
    let M : PSh2Cone2 (P.precomp U₁) (P.precomp U₂) :=
      { cell := cell_i
        comm := fun {i j} e => by
          apply modification_ext
          intro d f
          change (hom2Cast (H := Modification) ((P.precomp U₁).comm e) ((P.precomp U₂).comm e)
            ((cell_i i).lwhisker (D.map e))).mod d f = (cell_i j).mod d f
          erw [hom2Cast_mod_eq ((P.precomp U₁).comm e) ((P.precomp U₂).comm e)]
          dsimp [Modification.lwhisker, cell_i, yoneda2FromHom]
          have hbase : hom2Cast
              (((congrArg ((D.map e).app c) (congrArg ((P.leg i).app c) (L.map1_id a))).trans
                (congrFun (congrArg (fun η => η.app c) (P.comm e)) a)).trans
                (congrArg ((P.leg j).app c) (L.map1_id a)).symm)
              (((congrArg ((D.map e).app c) (congrArg ((P.leg i).app c) (L.map1_id b))).trans
                (congrFun (congrArg (fun η => η.app c) (P.comm e)) b)).trans
                (congrArg ((P.leg j).app c) (L.map1_id b)).symm)
              ((D.map e).appHom (hom2Cast (congrArg ((P.leg i).app c) (L.map1_id a)).symm
                (congrArg ((P.leg i).app c) (L.map1_id b)).symm (m i))) =
              hom2Cast (congrArg ((P.leg j).app c) (L.map1_id a)).symm
                (congrArg ((P.leg j).app c) (L.map1_id b)).symm (m j) := by
            rw [hom2Cast_appHom (D.map e), hom2Cast_trans]
            have hsimp : hom2Cast
                ((congrArg ((D.map e).app c) (congrArg ((P.leg i).app c) (L.map1_id a)).symm).trans
                  (((congrArg ((D.map e).app c) (congrArg ((P.leg i).app c) (L.map1_id a))).trans
                    (congrFun (congrArg (fun η => η.app c) (P.comm e)) a)).trans
                    (congrArg ((P.leg j).app c) (L.map1_id a)).symm))
                ((congrArg ((D.map e).app c) (congrArg ((P.leg i).app c) (L.map1_id b)).symm).trans
                  (((congrArg ((D.map e).app c) (congrArg ((P.leg i).app c) (L.map1_id b))).trans
                    (congrFun (congrArg (fun η => η.app c) (P.comm e)) b)).trans
                    (congrArg ((P.leg j).app c) (L.map1_id b)).symm))
                ((D.map e).appHom (m i)) =
                hom2Cast (congrArg ((P.leg j).app c) (L.map1_id a)).symm
                  (congrArg ((P.leg j).app c) (L.map1_id b)).symm
                  (hom2Cast (congrFun (congrArg (fun η => η.app c) (P.comm e)) a)
                    (congrFun (congrArg (fun η => η.app c) (P.comm e)) b)
                    ((D.map e).appHom (m i))) := by
              erw [hom2Cast_trans]
            erw [hsimp, hm e]
          have h1 : (D.map e).appHom
              (hom2Cast (yoneda2_app_eq ((P.leg i).comp U₁) d f).symm
                (yoneda2_app_eq ((P.leg i).comp U₂) d f).symm
                ((D.obj i).map1Hom f
                  (hom2Cast (congrArg ((P.leg i).app c) (L.map1_id a)).symm
                    (congrArg ((P.leg i).app c) (L.map1_id b)).symm (m i)))) =
              hom2Cast (congrArg ((D.map e).app d) (yoneda2_app_eq ((P.leg i).comp U₁) d f).symm)
                (congrArg ((D.map e).app d) (yoneda2_app_eq ((P.leg i).comp U₂) d f).symm)
                ((D.map e).appHom ((D.obj i).map1Hom f
                  (hom2Cast (congrArg ((P.leg i).app c) (L.map1_id a)).symm
                    (congrArg ((P.leg i).app c) (L.map1_id b)).symm (m i)))) :=
            hom2Cast_appHom (D.map e) _ _ _
          erw [h1, hom2Cast_trans]
          erw [← hbase, hom2Cast_map1Hom (D.obj j) f, ← (D.map e).nat1Hom f,
              hom2Cast_trans, hom2Cast_trans]
          rfl }
    rcases h2 (yoneda2Obj C c) U₁ U₂ M with ⟨Γ, hΓ, hΓuniq⟩
    refine ⟨hom2Cast (L.map1_id a) (L.map1_id b) (Γ.mod c (C.id1 c)), ?_, ?_⟩
    · intro i
      have hi := congrFun (congrFun (congrArg Modification.mod (hΓ i)) c) (C.id1 c)
      dsimp [Modification.lwhisker, M, cell_i, yoneda2FromHom] at hi
      have hpa : (P.leg i).appHom (hom2Cast (L.map1_id a) (L.map1_id b) (Γ.mod c (C.id1 c))) =
          hom2Cast (congrArg ((P.leg i).app c) (L.map1_id a))
                   (congrArg ((P.leg i).app c) (L.map1_id b))
                   ((P.leg i).appHom (Γ.mod c (C.id1 c))) :=
        hom2Cast_appHom (P.leg i) (L.map1_id a) (L.map1_id b) (Γ.mod c (C.id1 c))
      erw [hpa, hi, hom2Cast_trans]
      erw [hom2Cast_map1Hom (D.obj i) (C.id1 c), hom2Cast_trans]
      exact (D.obj i).map1Hom_id1 (m i)
    · intro φ hφ
      let Γφ : Modification U₁ U₂ :=
        yoneda2FromHom C c L U₁ U₂ (hom2Cast (L.map1_id a).symm (L.map1_id b).symm φ)
      have hΓφ : Γφ = Γ := hΓuniq Γφ (fun i => by
        apply modification_ext
        intro d f
        change (P.leg i).appHom (Γφ.mod d f) = (M.cell i).mod d f
        dsimp [Γφ, M, cell_i, yoneda2FromHom]
        have hpa := hom2Cast_appHom (P.leg i)
          (yoneda2_app_eq U₁ d f).symm (yoneda2_app_eq U₂ d f).symm
          (L.map1Hom f (hom2Cast (L.map1_id a).symm (L.map1_id b).symm φ))
        rw [hpa]
        have hnat := (P.leg i).nat1Hom f (hom2Cast (L.map1_id a).symm (L.map1_id b).symm φ)
        have hinner : (P.leg i).appHom (hom2Cast (L.map1_id a).symm (L.map1_id b).symm φ) =
            hom2Cast (congrArg ((P.leg i).app c) (L.map1_id a)).symm
              (congrArg ((P.leg i).app c) (L.map1_id b)).symm (m i) := by
          rw [hom2Cast_appHom (P.leg i), hφ i]
        erw [← hinner, ← hnat, hom2Cast_trans]
        rfl)
      have h0 : Γφ.mod c (C.id1 c) = Γ.mod c (C.id1 c) :=
        congrFun (congrFun (congrArg Modification.mod hΓφ) c) (C.id1 c)
      dsimp [Γφ, yoneda2FromHom] at h0
      erw [← h0, hom2Cast_trans, hom2Cast_map1Hom L (C.id1 c), hom2Cast_trans]
      exact (L.map1Hom_id1 φ).symm

private theorem pointwise_to_psh2Limit {C : Strict2Cat} {Q : Quiver}
    {D : PSh2Diagram Q C} {L : Presheaf2 C} {P : PSh2Cone1 D L}
    (hpw : IsPointwise2Limit C D L P) : IsPSh2Limit C D L P := by
  constructor
  · intro F Λ
    have hobj : ∀ (c : C.Obj) (a : F.obj c),
        ∃! y : L.obj c, ∀ i : Q.V, (P.leg i).app c y = (Λ.leg i).app c a := by
      intro c a
      exact (hpw c).1 (fun i => (Λ.leg i).app c a) (fun e =>
        congrFun (congrArg (fun η => η.app c) (Λ.comm e)) a)
    let Uapp : ∀ (c : C.Obj), F.obj c → L.obj c := fun c a => Classical.choose (hobj c a)
    have hUapp : ∀ (c : C.Obj) (a : F.obj c) (i : Q.V),
        (P.leg i).app c (Uapp c a) = (Λ.leg i).app c a :=
      fun c a => (Classical.choose_spec (hobj c a)).1
    have hUapp_uniq : ∀ (c : C.Obj) (a : F.obj c) (y : L.obj c),
        (∀ i : Q.V, (P.leg i).app c y = (Λ.leg i).app c a) → y = Uapp c a :=
      fun c a y hy => (Classical.choose_spec (hobj c a)).2 y hy
    have hhom : ∀ {c : C.Obj} {a b : F.obj c} (φ : F.hom a b),
        ∃! ψ : L.hom (Uapp c a) (Uapp c b),
          ∀ i : Q.V, (P.leg i).appHom ψ =
            hom2Cast (hUapp c a i).symm (hUapp c b i).symm ((Λ.leg i).appHom φ) := by
      intro c a b φ
      refine (hpw c).2 (Uapp c a) (Uapp c b)
        (fun i => hom2Cast (hUapp c a i).symm (hUapp c b i).symm ((Λ.leg i).appHom φ)) ?_
      intro i j e
      rw [hom2Cast_appHom (D.map e)]
      change hom2Cast (congrFun (congrArg (fun η => η.app c) (P.comm e)) (Uapp c a))
        (congrFun (congrArg (fun η => η.app c) (P.comm e)) (Uapp c b))
        (hom2Cast (congrArg ((D.map e).app c) (hUapp c a i).symm)
          (congrArg ((D.map e).app c) (hUapp c b i).symm)
          ((D.map e).appHom ((Λ.leg i).appHom φ))) = _
      erw [hom2Cast_trans]
      have hcomp := natTrans2_eq_appHom (Λ.comm e) φ
      erw [← hcomp, hom2Cast_trans]
      rfl
    let Uhom : ∀ {c : C.Obj} {a b : F.obj c}, F.hom a b → L.hom (Uapp c a) (Uapp c b) :=
      fun φ => Classical.choose (hhom φ)
    have hUhom : ∀ {c : C.Obj} {a b : F.obj c} (φ : F.hom a b) (i : Q.V),
        (P.leg i).appHom (Uhom φ) =
          hom2Cast (hUapp c a i).symm (hUapp c b i).symm ((Λ.leg i).appHom φ) :=
      fun φ => (Classical.choose_spec (hhom φ)).1
    have hUhom_uniq : ∀ {c : C.Obj} {a b : F.obj c} (φ : F.hom a b)
        (ψ : L.hom (Uapp c a) (Uapp c b)),
        (∀ i : Q.V, (P.leg i).appHom ψ =
          hom2Cast (hUapp c a i).symm (hUapp c b i).symm ((Λ.leg i).appHom φ)) →
        ψ = Uhom φ :=
      fun φ ψ hψ => (Classical.choose_spec (hhom φ)).2 ψ hψ
    have hnat1 : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : F.obj y),
        Uapp x (F.map1 f a) = L.map1 f (Uapp y a) := by
      intro x y f a
      symm
      apply hUapp_uniq x (F.map1 f a) (L.map1 f (Uapp y a))
      intro i
      rw [(P.leg i).nat1 f (Uapp y a), hUapp y a i, ← (Λ.leg i).nat1 f a]
    let U : NatTrans2 F L :=
      { app := Uapp
        appHom := @Uhom
        appHom_fid := fun {c} a => by
          symm
          apply hUhom_uniq (F.fid a) (L.fid (Uapp c a))
          intro i
          rw [(P.leg i).appHom_fid, (Λ.leg i).appHom_fid]
          have hfid : ∀ {u v : (D.obj i).obj c} (h : u = v),
              (D.obj i).fid v = hom2Cast h h ((D.obj i).fid u) := by
            intro u v h; cases h; rfl
          exact hfid (hUapp c a i).symm
        appHom_fcomp := fun {c a b d} ψ φ => by
          symm
          apply hUhom_uniq (F.fcomp ψ φ) (L.fcomp (Uhom ψ) (Uhom φ))
          intro i
          rw [(P.leg i).appHom_fcomp, hUhom ψ i, hUhom φ i, (Λ.leg i).appHom_fcomp]
          rw [hom2Cast_fcomp (D.obj i) (hUapp c a i).symm (hUapp c b i).symm (hUapp c d i).symm]
        nat1 := @hnat1
        nat1Hom := fun {x y} f {a b} φ => by
          have huniq := (hpw x).2 (L.map1 f (Uapp y a)) (L.map1 f (Uapp y b))
            (fun i => (P.leg i).appHom (L.map1Hom f (Uhom φ)))
            (fun {i j} e => psh2Cone1_appHom_comm P (L.map1Hom f (Uhom φ)) e)
          rcases huniq with ⟨ψ₀, _, hψ₀⟩
          have h1 := hψ₀ (hom2Cast (hnat1 f a) (hnat1 f b) (Uhom (F.map1Hom f φ))) (fun i => by
            rw [hom2Cast_appHom (P.leg i), hUhom (F.map1Hom f φ) i, hom2Cast_trans]
            have hL1 := (P.leg i).nat1Hom f (Uhom φ)
            rw [hom2Cast_eq_iff] at hL1
            rw [hL1, hUhom φ i, hom2Cast_map1Hom (D.obj i) f, hom2Cast_trans]
            rw [← (Λ.leg i).nat1Hom f φ, hom2Cast_trans])
          have h2 := hψ₀ (L.map1Hom f (Uhom φ)) (fun _ => rfl)
          exact h1.trans h2.symm
        nat2 := fun {x y f g} α a => by
          have huniq := (hpw x).2 (L.map1 f (Uapp y a)) (L.map1 g (Uapp y a))
            (fun i => (P.leg i).appHom (L.map2 α (Uapp y a)))
            (fun {i j} e => psh2Cone1_appHom_comm P (L.map2 α (Uapp y a)) e)
          rcases huniq with ⟨ψ₀, _, hψ₀⟩
          have h1 := hψ₀ (hom2Cast (hnat1 f a) (hnat1 g a) (Uhom (F.map2 α a))) (fun i => by
            rw [hom2Cast_appHom (P.leg i), hUhom (F.map2 α a) i, hom2Cast_trans]
            have hL1 := (P.leg i).nat2 α (Uapp y a)
            rw [hom2Cast_eq_iff] at hL1
            rw [hL1]
            have hL2 := (Λ.leg i).nat2 α a
            rw [hom2Cast_eq_iff] at hL2
            rw [hL2, hom2Cast_trans]
            have hdep : ∀ {u v : (D.obj i).obj y} (h : u = v),
                hom2Cast (congrArg ((D.obj i).map1 f) h) (congrArg ((D.obj i).map1 g) h)
                  ((D.obj i).map2 α u) = (D.obj i).map2 α v := by
              intro u v h; cases h; rfl
            rw [← hdep (hUapp y a i), hom2Cast_trans])
          have h2 := hψ₀ (L.map2 α (Uapp y a)) (fun _ => rfl)
          exact h1.trans h2.symm }
    refine ⟨U, ?_, ?_⟩
    · intro i
      refine natTrans2_ext (fun c a => hUapp c a i) ?_
      intro c a b φ
      dsimp [NatTrans2.comp, U]
      rw [hUhom φ i, hom2Cast_symm_cancel]
    · intro V hV
      refine natTrans2_ext
        (fun c a => hUapp_uniq c a (V.app c a) (fun i =>
          congrFun (congrArg (fun η => η.app c) (hV i)) a)) ?_
      intro c a b φ
      apply hUhom_uniq φ
      intro i
      rw [hom2Cast_appHom (P.leg i)]
      have hVi := hV i
      have hVapp : (P.leg i).appHom (V.appHom φ) =
          hom2Cast (congrFun (congrArg (fun η => η.app c) hVi) a).symm
                   (congrFun (congrArg (fun η => η.app c) hVi) b).symm
                   ((Λ.leg i).appHom φ) := by
        have h := natTrans2_eq_appHom hVi φ
        rw [hom2Cast_eq_iff] at h
        exact h
      erw [hVapp, hom2Cast_trans]
  · intro F U₁ U₂ M
    have hmod : ∀ (c : C.Obj) (a : F.obj c),
        ∃! φ : L.hom (U₁.app c a) (U₂.app c a),
          ∀ i : Q.V, (P.leg i).appHom φ = (M.cell i).mod c a := by
      intro c a
      refine (hpw c).2 (U₁.app c a) (U₂.app c a) (fun i => (M.cell i).mod c a) ?_
      intro i j e
      have hcomm := M.comm e
      have h0 := congrFun (congrFun (congrArg Modification.mod hcomm) c) a
      rw [hom2Cast_mod_eq ((P.precomp U₁).comm e) ((P.precomp U₂).comm e)] at h0
      exact h0
    let Γmod : ∀ (c : C.Obj) (a : F.obj c), L.hom (U₁.app c a) (U₂.app c a) :=
      fun c a => Classical.choose (hmod c a)
    have hΓmod : ∀ (c : C.Obj) (a : F.obj c) (i : Q.V),
        (P.leg i).appHom (Γmod c a) = (M.cell i).mod c a :=
      fun c a => (Classical.choose_spec (hmod c a)).1
    have hΓmod_uniq : ∀ (c : C.Obj) (a : F.obj c) (φ : L.hom (U₁.app c a) (U₂.app c a)),
        (∀ i : Q.V, (P.leg i).appHom φ = (M.cell i).mod c a) → φ = Γmod c a :=
      fun c a φ hφ => (Classical.choose_spec (hmod c a)).2 φ hφ
    let Γ : Modification U₁ U₂ :=
      { mod := Γmod
        natHom := fun {c a b} φ => by
          have huniq := (hpw c).2 (U₁.app c a) (U₂.app c b)
            (fun i => (P.leg i).appHom (L.fcomp (U₂.appHom φ) (Γmod c a)))
            (fun {i j} e => psh2Cone1_appHom_comm P (L.fcomp (U₂.appHom φ) (Γmod c a)) e)
          rcases huniq with ⟨ψ₀, _, hψ₀⟩
          have h1 := hψ₀ (L.fcomp (Γmod c b) (U₁.appHom φ)) (fun i => by
            rw [(P.leg i).appHom_fcomp, (P.leg i).appHom_fcomp, hΓmod c b i, hΓmod c a i]
            exact (M.cell i).natHom φ)
          have h2 := hψ₀ (L.fcomp (U₂.appHom φ) (Γmod c a)) (fun _ => rfl)
          exact h1.trans h2.symm
        nat1 := fun {x y} f a => by
          have huniq := (hpw x).2 (L.map1 f (U₁.app y a)) (L.map1 f (U₂.app y a))
            (fun i => (P.leg i).appHom (L.map1Hom f (Γmod y a)))
            (fun {i j} e => psh2Cone1_appHom_comm P (L.map1Hom f (Γmod y a)) e)
          rcases huniq with ⟨ψ₀, _, hψ₀⟩
          have h1 := hψ₀ (hom2Cast (U₁.nat1 f a) (U₂.nat1 f a) (Γmod x (F.map1 f a))) (fun i => by
            rw [hom2Cast_appHom (P.leg i), hΓmod x (F.map1 f a) i]
            have hL1 := (P.leg i).nat1Hom f (Γmod y a)
            rw [hom2Cast_eq_iff] at hL1
            rw [hL1, hΓmod y a i]
            have hM := (M.cell i).nat1 f a
            change hom2Cast _ _ ((M.cell i).mod x (F.map1 f a)) =
              hom2Cast _ _ ((D.obj i).map1Hom f ((M.cell i).mod y a))
            erw [← hM, hom2Cast_trans])
          have h2 := hψ₀ (L.map1Hom f (Γmod y a)) (fun _ => rfl)
          exact h1.trans h2.symm }
    refine ⟨Γ, ?_, ?_⟩
    · intro i
      apply modification_ext
      intro c a
      exact hΓmod c a i
    · intro Δ hΔ
      apply modification_ext
      intro c a
      apply hΓmod_uniq c a (Δ.mod c a)
      intro i
      exact congrFun (congrFun (congrArg Modification.mod (hΔ i)) c) a

private theorem psh2Limit_iff_pointwise (C : Strict2Cat) (Q : Quiver) (D : PSh2Diagram Q C)
    (L : Presheaf2 C) (P : PSh2Cone1 D L) :
    IsPSh2Limit C D L P ↔ IsPointwise2Limit C D L P :=
  ⟨psh2Limit_to_pointwise, pointwise_to_psh2Limit⟩

/-! ## Part 3: Preservation and Reflection of All Small 2-Limits by 2-Yoneda -/

private theorem yoneda2_preserves_reflects_2limits (C : Strict2Cat) (Q : Quiver)
    (D : Diagram2 Q C) (L : C.Obj) (π : Cone1 D L) :
    Is2LimitCone C D L π ↔
    IsPSh2Limit C (yoneda2Diagram C D) (yoneda2Obj C L) (yoneda2Cone1 C π) := by
  rw [psh2Limit_iff_pointwise]
  constructor
  · rintro ⟨h1, h2⟩ c
    constructor
    · intro x hx
      exact h1 c ⟨x, hx⟩
    · intro u₁ u₂ m hm
      exact h2 c u₁ u₂ ⟨m, hm⟩
  · intro hpw
    constructor
    · intro c lc
      exact (hpw c).1 lc.leg lc.comm
    · intro c u₁ u₂ α
      exact (hpw c).2 u₁ u₂ α.cell α.comm

/-! ## Part 4: Non-Degenerate Positive Witness (`finSetBool2CatOp`) -/

private theorem finSetBool2CatOp_nonDiscrete :
    ∃ (x : finSetBool2CatOp.Obj) (f : finSetBool2CatOp.Hom1 x x)
      (α β : finSetBool2CatOp.Hom2 f f), α ≠ β := by
  refine ⟨(1 : Nat), finSetBool2CatOp.id1 (1 : Nat),
    ⟨PLift.up rfl, fun _ => true⟩, ⟨PLift.up rfl, fun _ => false⟩, ?_⟩
  intro h
  have h0 := congrFun (congrArg Prod.snd h) ⟨0, Nat.zero_lt_one⟩
  exact Bool.noConfusion h0

private theorem finSetBool2CatOp_prod_is2Limit :
    Is2LimitCone finSetBool2CatOp finSetBool2CatOp_prodDiag (2 : Nat) finSetBool2CatOp_prodCone := by
  constructor
  · intro X c
    refine ⟨fun i => if i.1 = 0 then c.leg false ⟨0, Nat.zero_lt_one⟩
                      else c.leg true ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
    · intro b
      cases b
      · funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
        rw [hj]; rfl
      · funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
        rw [hj]; rfl
    · intro u hu
      funext i
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact congrFun (hu false) ⟨0, Nat.zero_lt_one⟩
      | 1, _ => exact congrFun (hu true) ⟨0, Nat.zero_lt_one⟩
  · intro X u₁ u₂ α
    have heq : u₁ = u₂ := by
      funext i
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact congrFun (α.cell false).1.down ⟨0, Nat.zero_lt_one⟩
      | 1, _ => exact congrFun (α.cell true).1.down ⟨0, Nat.zero_lt_one⟩
    refine ⟨⟨PLift.up heq, fun i => if i.1 = 0 then (α.cell false).2 ⟨0, Nat.zero_lt_one⟩
                                   else (α.cell true).2 ⟨0, Nat.zero_lt_one⟩⟩, ?_, ?_⟩
    · intro b
      cases b
      · apply Prod.ext
        · rfl
        · funext j
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
          rw [hj]; rfl
      · apply Prod.ext
        · rfl
        · funext j
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
          rw [hj]; rfl
    · intro γ hγ
      rcases γ with ⟨⟨h1⟩, b⟩
      have hb : b = fun i => if i.1 = 0 then (α.cell false).2 ⟨0, Nat.zero_lt_one⟩
                             else (α.cell true).2 ⟨0, Nat.zero_lt_one⟩ := by
        funext i
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact congrFun (congrArg Prod.snd (hγ false)) ⟨0, Nat.zero_lt_one⟩
        | 1, _ => exact congrFun (congrArg Prod.snd (hγ true)) ⟨0, Nat.zero_lt_one⟩
      exact congrArg (Prod.mk _) hb

/-! ## Part 5: Non-Degenerate Negative Witness (`finSetBool2Cat` 2-Coproduct Not Preserved) -/

private theorem finSetBool2Cat_coprod_is2Colimit :
    Is2ColimitCone finSetBool2Cat finSetBool2Cat_coprodDiag (2 : Nat) finSetBool2Cat_coprodCocone := by
  constructor
  · intro X k
    refine ⟨fun i => if i.1 = 0 then k.leg false ⟨0, Nat.zero_lt_one⟩
                      else k.leg true ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
    · intro b
      cases b
      · funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
        rw [hj]; rfl
      · funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
        rw [hj]; rfl
    · intro u hu
      funext i
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact congrFun (hu false) ⟨0, Nat.zero_lt_one⟩
      | 1, _ => exact congrFun (hu true) ⟨0, Nat.zero_lt_one⟩
  · intro X u₁ u₂ α
    have heq : u₁ = u₂ := by
      funext i
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact congrFun (α.cell false).1.down ⟨0, Nat.zero_lt_one⟩
      | 1, _ => exact congrFun (α.cell true).1.down ⟨0, Nat.zero_lt_one⟩
    refine ⟨⟨PLift.up heq, fun i => if i.1 = 0 then (α.cell false).2 ⟨0, Nat.zero_lt_one⟩
                                   else (α.cell true).2 ⟨0, Nat.zero_lt_one⟩⟩, ?_, ?_⟩
    · intro b
      cases b
      · apply Prod.ext
        · rfl
        · funext j
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
          rw [hj]; rfl
      · apply Prod.ext
        · rfl
        · funext j
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
          rw [hj]; rfl
    · intro γ hγ
      rcases γ with ⟨⟨h1⟩, b⟩
      have hb : b = fun i => if i.1 = 0 then (α.cell false).2 ⟨0, Nat.zero_lt_one⟩
                             else (α.cell true).2 ⟨0, Nat.zero_lt_one⟩ := by
        funext i
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact congrFun (congrArg Prod.snd (hγ false)) ⟨0, Nat.zero_lt_one⟩
        | 1, _ => exact congrFun (congrArg Prod.snd (hγ true)) ⟨0, Nat.zero_lt_one⟩
      exact congrArg (Prod.mk _) hb

/-- Constant discrete 2-presheaf valued in `Bool`. -/
private def constBoolPSh (C : Strict2Cat) : Presheaf2 C where
  obj _ := Bool
  hom {_} a b := PLift (a = b)
  fid {_} _ := PLift.up rfl
  fcomp {_ _ _ _} ψ φ := PLift.up (φ.down.trans ψ.down)
  fid_fcomp {_ _ _} _ := rfl
  fcomp_fid {_ _ _} _ := rfl
  fcomp_assoc {_ _ _ _ _} _ _ _ := rfl
  map1 {_ _} _ a := a
  map1_id {_} _ := rfl
  map1_comp {_ _ _} _ _ _ := rfl
  map1Hom {_ _} _ {_ _} φ := φ
  map1Hom_fid {_ _} _ _ := rfl
  map1Hom_fcomp {_ _} _ {_ _ _} _ _ := rfl
  map1Hom_id1 {_ _ _} _ := rfl
  map1Hom_comp1 {_ _ _} _ _ {_ _} _ := rfl
  map2 {_ _ _ _} _ _ := PLift.up rfl
  map2_nat {_ _ _ _} _ {_ _} _ := rfl
  map2_id2 {_ _} _ _ := rfl
  map2_vcomp {_ _ _ _ _} _ _ _ := rfl
  map2_rwhisker {_ _ _ _ _} _ _ _ := rfl
  map2_lwhisker {_ _ _} _ {_ _} _ _ := rfl

private theorem finSetBool2Cat_coprod_not_psh2Colimit :
    ¬ IsPSh2Colimit finSetBool2Cat (yoneda2Diagram finSetBool2Cat finSetBool2Cat_coprodDiag)
      (yoneda2Obj finSetBool2Cat (2 : Nat))
      (yoneda2Cocone1 finSetBool2Cat finSetBool2Cat_coprodCocone) := by
  intro ⟨h1, _⟩
  let F := constBoolPSh finSetBool2Cat
  let Kc : PSh2Cocone1 (yoneda2Diagram finSetBool2Cat finSetBool2Cat_coprodDiag) F :=
    { leg := fun b =>
        { app := fun _ _ => (b : Bool)
          appHom := fun {_ _ _} _ => PLift.up rfl
          appHom_fid := fun {_} _ => rfl
          appHom_fcomp := fun {_ _ _ _} _ _ => rfl
          nat1 := fun {_ _} _ _ => rfl
          nat1Hom := fun {_ _} _ {_ _} _ => rfl
          nat2 := fun {_ _ _ _} _ _ => rfl }
      comm := fun {_ _} e => Empty.elim e }
  rcases h1 F Kc with ⟨U, hU, _⟩
  have hf : U.app (2 : Nat) (finSetBool2Cat.id1 (2 : Nat)) = false := by
    have h0 := congrFun (congrArg (fun η => η.app (1 : Nat)) (hU false))
      (finSetBool2Cat.id1 (1 : Nat))
    have hnat := U.nat1 (finSetBool2Cat_coprodCocone.leg false) (finSetBool2Cat.id1 (2 : Nat))
    exact hnat.symm.trans h0
  have ht : U.app (2 : Nat) (finSetBool2Cat.id1 (2 : Nat)) = true := by
    have h0 := congrFun (congrArg (fun η => η.app (1 : Nat)) (hU true))
      (finSetBool2Cat.id1 (1 : Nat))
    have hnat := U.nat1 (finSetBool2Cat_coprodCocone.leg true) (finSetBool2Cat.id1 (2 : Nat))
    exact hnat.symm.trans h0
  exact Bool.noConfusion (hf.symm.trans ht)

end OMA.P_mo_332717

theorem OMA.solution : type_of% @OMA.S_mo_332717.main :=
  ⟨OMA.P_mo_332717.yoneda2_lemma,
   OMA.P_mo_332717.yoneda2_fullFaithful,
   OMA.P_mo_332717.psh2Limit_iff_pointwise,
   OMA.P_mo_332717.yoneda2_preserves_reflects_2limits,
   ⟨OMA.P_mo_332717.finSetBool2CatOp_nonDiscrete,
    OMA.P_mo_332717.finSetBool2CatOp_prod_is2Limit,
    (OMA.P_mo_332717.yoneda2_preserves_reflects_2limits _ _ _ _ _).mp
      OMA.P_mo_332717.finSetBool2CatOp_prod_is2Limit⟩,
   ⟨OMA.P_mo_332717.finSetBool2Cat_coprod_is2Colimit,
    OMA.P_mo_332717.finSetBool2Cat_coprod_not_psh2Colimit⟩⟩
