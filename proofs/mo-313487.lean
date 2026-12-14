import OMAStatements.S_mo_313487

open OMA.S_mo_313487

private theorem natTrans_ext {A : SmallCat} {P Q : Presheaf A}
    {α β : NatTrans P Q} (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  cases α with
  | mk app₁ nat₁ =>
    cases β with
    | mk app₂ nat₂ =>
      have happ : app₁ = app₂ := by
        funext a x
        exact h a x
      subst happ
      rfl

private theorem coNatTrans_ext {A : SmallCat} {F G : CoPresheaf A}
    {α β : CoNatTrans F G} (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  cases α with
  | mk app₁ nat₁ =>
    cases β with
    | mk app₂ nat₂ =>
      have happ : app₁ = app₂ := by
        funext a x
        exact h a x
      subst happ
      rfl

private theorem yoneda_nat {A : SmallCat} {a x : A.Obj} {P : Presheaf A}
    (α : NatTrans (yoneda A a) P) (g : A.Hom x a) :
    α.app x g = P.map g (α.app a (A.id a)) :=
  (congrArg (α.app x) (A.comp_id g)).symm.trans (α.natural g (A.id a))

private theorem coyoneda_nat {A : SmallCat} {a x : A.Obj} {G : CoPresheaf A}
    (β : CoNatTrans (coyoneda A a) G) (g : A.Hom a x) :
    β.app x g = G.map g (β.app a (A.id a)) :=
  (congrArg (β.app x) (A.id_comp g)).symm.trans (β.natural g (A.id a))

private def isbellAdj (A : SmallCat) : IsbellAdjunction A where
  homEquiv F G :=
    { toFun := fun φ =>
        { app := fun a x =>
            { app := fun b g => (φ.app b g).app a x
              natural := fun {b₁ b₂} f g => by
                have hnat := φ.natural f g
                exact congrFun (congrFun (congrArg NatTrans.app hnat) a) x }
          natural := fun {a₁ a₂} f x => by
            apply coNatTrans_ext
            intro b g
            exact (φ.app b g).natural f x }
      invFun := fun ψ =>
        { app := fun b g =>
            { app := fun a x => (ψ.app a x).app b g
              natural := fun {a₁ a₂} f x => by
                have hnat := ψ.natural f x
                exact congrFun (congrFun (congrArg CoNatTrans.app hnat) b) g }
          natural := fun {b₁ b₂} f g => by
            apply natTrans_ext
            intro a x
            exact (ψ.app a x).natural f g }
      left_inv := fun φ => by
        apply coNatTrans_ext
        intro b g
        apply natTrans_ext
        intro a x
        rfl
      right_inv := fun ψ => by
        apply natTrans_ext
        intro a x
        apply coNatTrans_ext
        intro b g
        rfl }
  natural_left α φ := by
    apply natTrans_ext
    intro a x
    apply coNatTrans_ext
    intro b g
    rfl
  natural_right β φ := by
    apply natTrans_ext
    intro a x
    apply coNatTrans_ext
    intro b g
    rfl

private def isbellOYonedaIso (A : SmallCat) (a : A.Obj) :
    CoPshIso (isbellO A (yoneda A a)) (coyoneda A a) where
  hom :=
    { app := fun _ α => α.app a (A.id a)
      natural := fun _ _ => rfl }
  inv :=
    { app := fun _ f => yonedaHom A f
      natural := fun {b₁ b₂} f g => by
        apply natTrans_ext
        intro x h
        exact (A.comp_assoc h g f).symm }
  hom_inv := by
    apply coNatTrans_ext
    intro b α
    apply natTrans_ext
    intro x g
    exact (yoneda_nat α g).symm
  inv_hom := by
    apply coNatTrans_ext
    intro b f
    exact A.id_comp f

private def isbellSpecCoyonedaIso (A : SmallCat) (a : A.Obj) :
    PshIso (isbellSpec A (coyoneda A a)) (yoneda A a) where
  hom :=
    { app := fun _ β => β.app a (A.id a)
      natural := fun _ _ => rfl }
  inv :=
    { app := fun _ f => coyonedaHom A f
      natural := fun {b₁ b₂} f g => by
        apply coNatTrans_ext
        intro x h
        exact A.comp_assoc f g h }
  hom_inv := by
    apply natTrans_ext
    intro b β
    apply coNatTrans_ext
    intro x g
    exact (coyoneda_nat β g).symm
  inv_hom := by
    apply natTrans_ext
    intro b f
    exact A.comp_id f

private theorem isbellUnit_yoneda_iso (A : SmallCat) (a : A.Obj) :
    IsPshIso (isbellUnit A (yoneda A a)) := by
  let β : NatTrans (isbellSpec A (isbellO A (yoneda A a))) (yoneda A a) :=
    { app := fun _ γ => γ.app a (NatTrans.id (yoneda A a))
      natural := fun _ _ => rfl }
  refine ⟨β, ?_, ?_⟩
  · apply natTrans_ext
    intro b f
    rfl
  · apply natTrans_ext
    intro b γ
    apply coNatTrans_ext
    intro c α
    dsimp [NatTrans.comp, isbellUnit, β]
    have hα : α = (isbellO A (yoneda A a)).map (α.app a (A.id a)) (NatTrans.id (yoneda A a)) := by
      apply natTrans_ext
      intro x g
      exact yoneda_nat α g
    have hγ := γ.natural (α.app a (A.id a)) (NatTrans.id (yoneda A a))
    rw [← hα] at hγ
    exact (yoneda_nat α (γ.app a (NatTrans.id (yoneda A a)))).trans hγ.symm

private def restrictCoCorepIso (A : SmallCat) (F : Presheaf A) :
    CoPshIso (restrictCoAlongYoneda A (corepOnPsh A F)) (isbellO A F) where
  hom := { app := fun _ x => x, natural := fun _ _ => rfl }
  inv := { app := fun _ x => x, natural := fun _ _ => rfl }
  hom_inv := rfl
  inv_hom := rfl

private def restrictContraRepIso (A : SmallCat) (G : Presheaf A) :
    PshIso (restrictContraAlongYoneda A (repOnPsh A G)) G where
  hom :=
    { app := fun a α => α.app a (A.id a)
      natural := fun {a b} f α => by
        dsimp [restrictContraAlongYoneda, repOnPsh, NatTrans.comp, yonedaHom]
        rw [A.id_comp]
        exact yoneda_nat α f }
  inv :=
    { app := fun _ x =>
        { app := fun _ f => G.map f x
          natural := fun g f => G.map_comp g f x }
      natural := fun {a b} f x => by
        apply natTrans_ext
        intro c h
        dsimp [restrictContraAlongYoneda, repOnPsh, NatTrans.comp, yonedaHom]
        exact (G.map_comp h f x).symm }
  hom_inv := by
    apply natTrans_ext
    intro a α
    apply natTrans_ext
    intro c g
    exact (yoneda_nat α g).symm
  inv_hom := by
    apply natTrans_ext
    intro a x
    exact G.map_id x

private theorem unidetermined_lax_idem_laws (K : PosetCat) (M : UnideterminedLaxIdemMonad K)
    (A : K.Obj) (a a' : K.Hom (M.T A) A) (ha : M.IsAlg a) (ha' : M.IsAlg a') :
    K.Adj (M.Tmap a) (M.μ A) ∧ K.le a a' ∧ K.le a' a := by
  rcases M.lax_idem a ha with ⟨hunit, hcounit⟩
  rcases M.lax_idem a' ha' with ⟨hunit', hcounit'⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h := M.Tmap_anti hcounit
    rw [M.Tmap_id, M.Tmap_comp] at h
    exact h
  · have h := M.Tmap_anti hunit
    rw [M.Tmap_id, M.Tmap_comp] at h
    exact h
  · have h1 : K.le (K.comp a (K.id (M.T A))) (K.comp a (K.comp (M.η A) a')) :=
      K.comp_mono (K.le_refl a) hunit'
    rw [K.comp_id, ← K.comp_assoc] at h1
    have h2 : K.le (K.comp (K.comp a (M.η A)) a') (K.comp (K.id A) a') :=
      K.comp_mono hcounit (K.le_refl a')
    rw [K.id_comp] at h2
    exact K.le_trans h1 h2
  · have h1 : K.le (K.comp a' (K.id (M.T A))) (K.comp a' (K.comp (M.η A) a)) :=
      K.comp_mono (K.le_refl a') hunit
    rw [K.comp_id, ← K.comp_assoc] at h1
    have h2 : K.le (K.comp (K.comp a' (M.η A)) a) (K.comp (K.id A) a) :=
      K.comp_mono hcounit' (K.le_refl a)
    rw [K.id_comp] at h2
    exact K.le_trans h1 h2

private theorem boolPsh_not_isbell_selfDual :
    ¬ IsPshIso (isbellUnit OneCat boolPsh) := by
  rintro ⟨β, h1, _⟩
  have heq : (isbellUnit OneCat boolPsh).app () true =
      (isbellUnit OneCat boolPsh).app () false := by
    apply coNatTrans_ext
    intro u α
    rfl
  have htrue : β.app () ((isbellUnit OneCat boolPsh).app () true) = true :=
    congrFun (congrFun (congrArg NatTrans.app h1) ()) true
  have hfalse : β.app () ((isbellUnit OneCat boolPsh).app () false) = false :=
    congrFun (congrFun (congrArg NatTrans.app h1) ()) false
  have htf : true = false := htrue.symm.trans ((congrArg (β.app ()) heq).trans hfalse)
  exact Bool.noConfusion htf

theorem OMA.solution : type_of% @OMA.S_mo_313487.main :=
  ⟨fun A => ⟨isbellAdj A⟩,
   fun A a => ⟨⟨isbellOYonedaIso A a⟩, ⟨isbellSpecCoyonedaIso A a⟩, isbellUnit_yoneda_iso A a⟩,
   fun A F => ⟨restrictCoCorepIso A F⟩,
   fun A G => ⟨restrictContraRepIso A G⟩,
   fun K M A a a' ha ha' => unidetermined_lax_idem_laws K M A a a' ha ha',
   ⟨isbellUnit_yoneda_iso OneCat (),
    ⟨IntPosetCat.id (), rfl,
     intUnideterminedMonad.lax_idem (IntPosetCat.id ()) rfl,
     (unidetermined_lax_idem_laws IntPosetCat intUnideterminedMonad ()
       (IntPosetCat.id ()) (IntPosetCat.id ()) rfl rfl).1⟩⟩,
   boolPsh_not_isbell_selfDual⟩
