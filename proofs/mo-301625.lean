import OMAStatements.S_mo_301625

-- Problem: The Yoneda embedding induces a monad-like structure?
-- Upstream: statements/mo-301625.lean
-- Credit: @TeranUpchurch

namespace MO301625

open CategoryTheory Opposite

noncomputable section

def alpha {G H : Type} [Category.{0} G] [Category.{0} H] (f : G ⥤ H) :
    (coyoneda : Gᵒᵖ ⥤ (G ⥤ Type 0)) ⟶
      (f.op ⋙ (coyoneda : Hᵒᵖ ⥤ (H ⥤ Type 0))) ⋙
        (Functor.whiskeringLeft G H (Type 0)).obj f where
  app a :=
    { app := fun _ => TypeCat.ofHom (fun g => f.map g)
      naturality := fun _ _ u => by
        ext g
        exact f.map_comp g u }
  naturality _ _ v := by
    ext b g
    exact f.map_comp v.unop g

lemma coyonedaEquiv_symm_map {H : Type} [Category.{0} H] {h₁ h₂ : H}
    {P : H ⥤ Type 0} (u : h₁ ⟶ h₂) (x : P.obj h₁) :
    (coyonedaEquiv.symm (P.map u x) : coyoneda.obj (op h₂) ⟶ P) =
      coyoneda.map u.op ≫ coyonedaEquiv.symm x := by
  ext k g
  change P.map g (P.map u x) = P.map (u ≫ g) x
  rw [P.map_comp]
  rfl

lemma coyonedaEquiv_symm_comp {H : Type} [Category.{0} H] {h : H}
    {P Q : H ⥤ Type 0} (η : P ⟶ Q) (x : P.obj h) :
    (coyonedaEquiv.symm (η.app h x) : coyoneda.obj (op h) ⟶ Q) =
      coyonedaEquiv.symm x ≫ η := by
  ext k g
  change Q.map g (η.app h x) = η.app k (P.map g x)
  exact (ConcreteCategory.congr_hom (η.naturality g) x).symm

lemma alpha_isLeftKanExtension {G H : Type} [Category.{0} G] [Category.{0} H] (f : G ⥤ H) :
    ((Functor.whiskeringLeft G H (Type 0)).obj f).IsLeftKanExtension (alpha f) := by
  refine ⟨⟨Limits.IsInitial.ofUniqueHom ?_ ?_⟩⟩
  · intro s
    let K := s.right
    let β := s.hom
    refine StructuredArrow.homMk
      { app := fun P =>
          { app := fun g => TypeCat.ofHom (fun x =>
              ((K.map (coyonedaEquiv.symm x)).app g) (((β.app (op g)).app g) (𝟙 g)))
            naturality := fun g₁ g₂ u => by
              ext x
              change ((K.map (coyonedaEquiv.symm (P.map (f.map u) x))).app g₂)
                  (((β.app (op g₂)).app g₂) (𝟙 g₂)) =
                (K.obj P).map u (((K.map (coyonedaEquiv.symm x)).app g₁)
                  (((β.app (op g₁)).app g₁) (𝟙 g₁)))
              rw [coyonedaEquiv_symm_map (f.map u) x, K.map_comp]
              have hβ := ConcreteCategory.congr_hom
                (NatTrans.congr_app (β.naturality u.op) g₂) (𝟙 g₂)
              change ((β.app (op g₁)).app g₂) (u ≫ 𝟙 g₂) =
                ((K.map (coyoneda.map (f.map u).op)).app g₂) (((β.app (op g₂)).app g₂) (𝟙 g₂)) at hβ
              rw [Category.comp_id] at hβ
              change ((K.map (coyonedaEquiv.symm x)).app g₂)
                  (((K.map (coyoneda.map (f.map u).op)).app g₂) (((β.app (op g₂)).app g₂) (𝟙 g₂))) = _
              rw [← hβ]
              have hnat1 := ConcreteCategory.congr_hom ((β.app (op g₁)).naturality u) (𝟙 g₁)
              change ((β.app (op g₁)).app g₂) (𝟙 g₁ ≫ u) =
                ((K.obj (coyoneda.obj (op (f.obj g₁)))).map u) (((β.app (op g₁)).app g₁) (𝟙 g₁)) at hnat1
              rw [Category.id_comp] at hnat1
              rw [hnat1]
              have hnat2 := ConcreteCategory.congr_hom
                ((K.map (coyonedaEquiv.symm x)).naturality u) (((β.app (op g₁)).app g₁) (𝟙 g₁))
              simp }
        naturality := fun P Q η => by
          ext g x
          let x' : P.obj (f.obj g) := x
          change ((K.map (coyonedaEquiv.symm (η.app (f.obj g) x'))).app g)
              (((β.app (op g)).app g) (𝟙 g)) =
            ((K.map η).app g) (((K.map (coyonedaEquiv.symm x')).app g)
              (((β.app (op g)).app g) (𝟙 g)))
          rw [coyonedaEquiv_symm_comp η x', K.map_comp]
          rfl } ?_
    ext a b u
    change ((K.map (coyonedaEquiv.symm (f.map u))).app b) (((β.app (op b)).app b) (𝟙 b)) =
      ((β.app a).app b) u
    have hsymm : (coyonedaEquiv.symm (f.map u) :
        coyoneda.obj (op (f.obj b)) ⟶ coyoneda.obj (op (f.obj a.unop))) =
        coyoneda.map (f.map u).op := by
      ext k g
      change f.map u ≫ g = f.map u ≫ g
      rfl
    rw [hsymm]
    have hβ := ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality u.op) b) (𝟙 b)
    change ((β.app a).app b) (u ≫ 𝟙 b) =
      ((K.map (coyoneda.map (f.map u).op)).app b) (((β.app (op b)).app b) (𝟙 b)) at hβ
    rw [Category.comp_id] at hβ
    exact hβ.symm
  · intro s m
    ext P g x
    let K := s.right
    let φ : coyoneda.obj (op (f.obj g)) ⟶ P := coyonedaEquiv.symm x
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (m.right.naturality φ) g) (𝟙 (f.obj g))
    have hφx : (φ.app (f.obj g)) (𝟙 (f.obj g)) = x := by
      change P.map (𝟙 (f.obj g)) x = x
      simp
      rfl
    change ((m.right.app P).app g) ((φ.app (f.obj g)) (𝟙 (f.obj g))) =
      ((K.map φ).app g) (((m.right.app (coyoneda.obj (op (f.obj g)))).app g) (𝟙 (f.obj g))) at hnat
    rw [hφx] at hnat
    have hw : ((m.right.app (coyoneda.obj (op (f.obj g)))).app g) (f.map (𝟙 g)) =
        ((s.hom.app (op g)).app g) (𝟙 g) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (StructuredArrow.w m) (op g)) g) (𝟙 g)
    rw [f.map_id] at hw
    exact hnat.trans (congr_arg ((K.map φ).app g) hw)

def muLax {G H : Type} [Category.{0} G] [Category.{0} H] (f : G ⥤ H) :
    (Functor.whiskeringLeft Gᵒᵖ (G ⥤ Type 0) (Type 0)).obj coyoneda ⟶
      ((Functor.whiskeringLeft (H ⥤ Type 0) (G ⥤ Type 0) (Type 0)).obj
          ((Functor.whiskeringLeft G H (Type 0)).obj f) ⋙
        (Functor.whiskeringLeft Hᵒᵖ (H ⥤ Type 0) (Type 0)).obj coyoneda ⋙
        (Functor.whiskeringLeft Gᵒᵖ Hᵒᵖ (Type 0)).obj f.op) where
  app Φ := Functor.whiskerRight (alpha f) Φ
  naturality _ _ η := by
    ext a x
    exact ConcreteCategory.congr_hom (η.naturality ((alpha f).app a)).symm x

end

end MO301625

theorem OMA.solution : type_of% @OMA.S_mo_301625.main := by
  open CategoryTheory Opposite in
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ f
    exact ⟨MO301625.alpha f, MO301625.alpha_isLeftKanExtension f, ⟨MO301625.muLax f⟩⟩
  · refine ⟨Discrete Bool, Discrete Unit, inferInstance, inferInstance,
      Discrete.functor (fun _ => (⟨()⟩ : Discrete Unit)), ⟨fun iso => ?_⟩⟩
    have h := (iso.inv.app (op ⟨true⟩)).app ⟨false⟩ (𝟙 (⟨()⟩ : Discrete Unit))
    exact Bool.noConfusion (Discrete.eq_of_hom h)
  · intro A B f a b hb
    simp only [Set.mem_singleton_iff, Set.mem_preimage] at hb ⊢
    rw [hb]
