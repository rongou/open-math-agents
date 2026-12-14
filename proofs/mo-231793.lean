import OMAStatements.S_mo_231793

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace OMA.MO231793Proof

universe u

open Scheme.Modules
open scoped TensorProduct

variable {X Y : Scheme.{u}}

noncomputable abbrev q0 (f : Y ⟶ X) : X.Modules :=
  (pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)

noncomputable abbrev q1 (M N : X.Modules) : X.PresheafOfModules :=
  PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val

noncomputable abbrev q2 (f : Y ⟶ X) (M : X.Modules) : X.Modules :=
  (pushforward f).obj ((pullback f).obj M)

noncomputable abbrev q3 (f : Y ⟶ X) (M : X.Modules) :
    M ⟶ q2 f M :=
  (pullbackPushforwardAdjunction f).unit.app M

noncomputable abbrev q4 (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) :
    (ModuleCat.extendScalars (f.app U).hom).obj (M.val.obj (op U)) ⟶
      ((pullback f).obj M).val.obj (op (f ⁻¹ᵁ U)) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (f.app U).hom ((q3 f M).val.app (op U))

/- On simple tensors the q6 sends a section and a scalar to the scalar
   times the image of the section under the adjunction unit. -/
noncomputable def q5 (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) :
    (q1 M (q0 f)).obj (op U) ⟶ (q2 f M).val.obj (op U) :=
  (BraidedCategory.braiding (C := ModuleCat Γ(X, U))
    (M.val.obj (op U)) ((q0 f).val.obj (op U))).hom ≫
    (ModuleCat.restrictScalars (f.app U).hom).map (q4 f M U)

noncomputable def q6 (f : Y ⟶ X) (M : X.Modules) :
    q1 M (q0 f) ⟶ (q2 f M).val where
  app U := q5 f M U.unop
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m a
    have hm := PresheafOfModules.naturality_apply (q3 f M).val i m
    let N := (pullback f).obj M
    let j := ((Opens.map f.base).op.map i)
    let ra : Γ(Y, f ⁻¹ᵁ V.unop) := Y.presheaf.map j a
    exact (congrArg (fun b : Γ(N, f ⁻¹ᵁ V.unop) => ra • b) hm).trans
      (N.val.map_smul j a _).symm

noncomputable abbrev q7 (U : X.Opens) : X.Modules ⥤ ModuleCat Γ(X, U) :=
  toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)

/- Transport affine global sections to the sections on the chart in the ambient scheme. -/
noncomputable def q8 {U : X.Opens} (hU : IsAffineOpen U) :
    (moduleSpecΓFunctor (R := Γ(X, U))) ≅ pushforward hU.fromSpec ⋙ q7 U := by
  let j := hU.fromSpec
  refine NatIso.ofComponents (fun P ↦ ?_) (fun {P Q} α ↦ ?_)
  · refine ModuleCat.isoMk (P.presheaf.mapIso (eqToIso hU.fromSpec_preimage_self).op) ?_
    intro r
    ext (m : Γ(P, ⊤))
    symm
    change P.presheaf.map (eqToHom hU.fromSpec_preimage_self).op
      ((Scheme.ΓSpecIso Γ(X, U)).inv r • m) =
      j.app U r • P.presheaf.map (eqToHom hU.fromSpec_preimage_self).op m
    rw [P.map_smul, hU.fromSpec_app_self]
    rfl
  · ext m
    exact ConcreteCategory.congr_hom
      ((α.mapPresheaf.naturality (eqToHom hU.fromSpec_preimage_self).op).symm) m

theorem q9 {U : X.Opens} (hU : IsAffineOpen U) (M : X.Modules) :
    IsIso ((q7 U).map ((restrictAdjunction hU.fromSpec).unit.app M)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  let j := hU.fromSpec
  have h : j ''ᵁ (j ⁻¹ᵁ U) = U := by
    rw [j.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_idem]
  change Function.Bijective (M.presheaf.map (homOfLE (j.image_preimage_le U)).op)
  have hh : homOfLE (j.image_preimage_le U) = eqToHom h := Subsingleton.elim _ _
  rw [hh]
  exact ConcreteCategory.bijective_of_isIso _

/- The open immersion adjunction and the affine tilde–sections adjunction make
   evaluation fully determine maps from a quasi-coherent source to a chart pushforward. -/
theorem q10 {U : X.Opens} (hU : IsAffineOpen U)
    (M : X.Modules) [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M]
    (P : (Spec Γ(X, U)).Modules) :
    Function.Bijective (fun a : M ⟶ (pushforward hU.fromSpec).obj P => (q7 U).map a) := by
  let j := hU.fromSpec
  let F := moduleSpecΓFunctor (R := Γ(X, U))
  let M' := M.restrict j
  let a := restrictAdjunction j
  let e := q8 hU
  have h₁ : Function.Bijective (fun q : M' ⟶ P => F.map q) := by
    let b := tilde.adjunction (R := Γ(X, U))
    have : IsIso (b.counit.app M') := inferInstanceAs (IsIso M'.fromTildeΓ)
    let eqv := (Iso.homCongr (asIso (b.counit.app M')).symm (Iso.refl P)).trans
      (b.homEquiv (F.obj M') P)
    have heq (q : M' ⟶ P) : eqv q = F.map q := by
      change b.homEquiv _ _ ((b.counit.app M') ≫ q ≫ 𝟙 P) = _
      rw [Category.comp_id, Adjunction.homEquiv_naturality_right]
      have hc : b.homEquiv (F.obj M') M' (b.counit.app M') = 𝟙 (F.obj M') := by
        rw [← Adjunction.homEquiv_symm_id]
        exact Equiv.apply_symm_apply _ _
      change b.homEquiv (F.obj M') M' (b.counit.app M') ≫ F.map q = F.map q
      rw [hc, Category.id_comp]
    rw [show (fun q : M' ⟶ P => F.map q) = eqv from funext fun q ↦ (heq q).symm]
    exact eqv.bijective
  have := q9 hU M
  let t := asIso ((q7 U).map (a.unit.app M))
  let eqv := Iso.homCongr ((e.app M') ≪≫ t.symm) (e.app P)
  have h₂ : Function.Bijective (fun q : M' ⟶ P =>
      (q7 U).map (a.homEquiv M P q)) := by
    have heq (q : M' ⟶ P) : eqv (F.map q) = (q7 U).map (a.homEquiv M P q) := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp]
      change (t.hom ≫ (e.app M').inv) ≫ F.map q ≫ (e.app P).hom =
        t.hom ≫ (pushforward j ⋙ q7 U).map q
      change t.hom ≫ (e.app M').inv ≫ F.map q ≫ (e.app P).hom = _
      have hn : F.map q ≫ (e.app P).hom = (e.app M').hom ≫
          (pushforward j ⋙ q7 U).map q := e.hom.naturality q
      rw [hn, Iso.inv_hom_id_assoc]
    rw [show (fun q : M' ⟶ P => (q7 U).map (a.homEquiv M P q)) =
      (eqv ∘ fun q : M' ⟶ P => F.map q) from funext fun q ↦ (heq q).symm]
    exact eqv.bijective.comp h₁
  exact (Function.Bijective.of_comp_iff _ (a.homEquiv M P).bijective).1 h₂

theorem q11 [Subsingleton X] {U : X.Opens} {x : X} (hx : x ∈ U) :
    U = ⊤ :=
  top_le_iff.mp (fun y _ ↦ Subsingleton.elim x y ▸ hx)

theorem q12 [Subsingleton X] (U : X.Opens) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : (U : Set X).Nonempty
  · exact Or.inr (q11 h.choose_spec)
  · exact Or.inl (Opens.ext (Set.not_nonempty_iff_eq_empty.mp h))

theorem q13 (P : X.Modules) :
    Subsingleton (P.val.obj (op (⊥ : X.Opens))) := by
  change Subsingleton Γ(P, (⊥ : X.Opens))
  have h : (0 : Γ(X, (⊥ : X.Opens))) = 1 := Subsingleton.elim _ _
  have vanish (p : Γ(P, (⊥ : X.Opens))) : p = 0 := by
    rw [← one_smul Γ(X, (⊥ : X.Opens)) p, ← h, zero_smul]
  exact ⟨fun p q ↦ (vanish p).trans (vanish q).symm⟩

/- On a one-point scheme, a map of sheaves of modules is determined by its
   action on global sections, and any linear map on those sections extends. -/
theorem q14 [Subsingleton Y] {V : Y.Opens} (hV : V = ⊤)
    (P Q : Y.Modules) :
    Function.Bijective (fun a : P ⟶ Q => (q7 V).map a) := by
  classical
  subst V
  constructor
  · intro a b hab
    apply SheafOfModules.hom_ext
    ext W x
    rcases q12 W.unop with h | h
    · have hw : W = op ⊥ := by rw [← op_unop W, h]
      subst W
      exact (q13 Q).elim _ _
    · have hw : W = op ⊤ := by rw [← op_unop W, h]
      subst W
      exact ConcreteCategory.congr_hom hab x
  · intro a
    let app (W : Y.Opensᵒᵖ) : P.val.obj W ⟶ Q.val.obj W :=
      if h : W = op ⊤ then by subst W; exact a else 0
    let b : P ⟶ Q := ⟨{
      app := app
      naturality {W W'} i := by
        ext x
        rcases q12 W'.unop with h | h
        · have hw : W' = op ⊥ := by rw [← op_unop W', h]
          subst W'
          exact (q13 Q).elim _ _
        · have hw : W' = op ⊤ := by rw [← op_unop W', h]
          subst W'
          have hW : W = op ⊤ := by
            have htop : W.unop = ⊤ := top_le_iff.mp (leOfHom i.unop)
            rw [← op_unop W, htop]
          subst W
          have hi : i = 𝟙 _ := Subsingleton.elim _ _
          subst i
          simp
          rfl }⟩
    refine ⟨b, ?_⟩
    change app (op ⊤) = a
    simp [app]; rfl

theorem q15 [IsAffine Y] {V : Y.Opens} (hV : V = ⊤)
    (L : ModuleCat.{u} Γ(Y, V)) :
    ∃ P : Y.Modules, Nonempty ((q7 V).obj P ≅ L) := by
  subst V
  let h := isAffineOpen_top Y
  refine ⟨(pushforward h.fromSpec).obj (tilde L), ⟨?_⟩⟩
  exact ((q8 h).app (tilde L)).symm ≪≫ (tilde.isoTop L).symm

theorem q16 (X : Scheme.{u}) [IsIntegral X] {U : X.Opens}
    (hx : genericPoint X ∈ U) : OMA.S_mo_231793.genericInclusion X ⁻¹ᵁ U = ⊤ := by
  let Y := Spec X.functionField
  let : Subsingleton Y := inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  exact q11
    (x := IsLocalRing.closedPoint X.functionField)
    (by change X.fromSpecStalk (genericPoint X) _ ∈ U; simpa using hx)

theorem q17 (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) (hx : genericPoint X ∈ U)
    (M : X.Modules) [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M]
    (P : (Spec X.functionField).Modules) :
    Function.Bijective (fun a : M ⟶ (pushforward (OMA.S_mo_231793.genericInclusion X)).obj P =>
      (q7 U).map a) := by
  let f := OMA.S_mo_231793.genericInclusion X
  let j := hU.fromSpec
  let g := Spec.map (X.presheaf.germ U (genericPoint X) hx)
  have hcomp : g ≫ j = f := hU.fromSpecStalk_eq_fromSpecStalk hx
  let e := ((pushforwardComp g j) ≪≫ pushforwardCongr hcomp).app P
  let eqv := Iso.homCongr (Iso.refl M) e
  let eqv' := Iso.homCongr (Iso.refl ((q7 U).obj M)) ((q7 U).mapIso e)
  have heq (a : M ⟶ (pushforward j).obj ((pushforward g).obj P)) :
      eqv' ((q7 U).map a) = (q7 U).map (eqv a) := by
    change 𝟙 _ ≫ (q7 U).map a ≫ (q7 U).map e.hom =
      (q7 U).map (𝟙 _ ≫ a ≫ e.hom)
    simp
  have h := eqv'.bijective.comp (q10 hU M ((pushforward g).obj P))
  apply (Function.Bijective.of_comp_iff _ eqv.bijective).1
  have eqfun : (fun a ↦ (q7 U).map (eqv a)) =
      (eqv' ∘ fun a : M ⟶ (pushforward j).obj ((pushforward g).obj P) ↦ (q7 U).map a) :=
    funext fun a ↦ (heq a).symm
  exact eqfun.symm ▸ h

/- On an affine chart containing the generic point, the pullback and scalar
   extension adjunctions identify the same maps into any module on the point. -/
theorem q18 (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) (hx : genericPoint X ∈ U)
    (M : X.Modules) [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M] :
    IsIso (q4 (OMA.S_mo_231793.genericInclusion X) M U) := by
  let Y := Spec X.functionField
  have : Subsingleton Y := inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  let f := OMA.S_mo_231793.genericInclusion X
  let V := f ⁻¹ᵁ U
  have hV : V = ⊤ := q16 X hx
  let r := (f.app U).hom
  let N := (pullback f).obj M
  let F := q7 V
  let M₀ := (q7 U).obj M
  let b : (ModuleCat.extendScalars r).obj M₀ ⟶ F.obj N := q4 f M U
  change IsIso b
  apply (isIso_iff_coyoneda_map_bijective b).2
  have hb (P : Y.Modules) :
      Function.Bijective (fun t : F.obj N ⟶ F.obj P => b ≫ t) := by
    let a := pullbackPushforwardAdjunction f
    let e := (ModuleCat.extendRestrictScalarsAdj r).homEquiv M₀ (F.obj P)
    have heq (t : N ⟶ P) :
        e (b ≫ F.map t) = (q7 U).map (a.homEquiv M P t) := by
      let eN := (ModuleCat.extendRestrictScalarsAdj r).homEquiv M₀ (F.obj N)
      let s : M₀ ⟶ (ModuleCat.restrictScalars r).obj (F.obj N) :=
        (q3 f M).val.app (op U)
      let t₀ := (ModuleCat.restrictScalars r).map (F.map t)
      have hs : eN b = s := by
        change (ModuleCat.ExtendRestrictScalarsAdj.homEquiv r)
          ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv r).symm _) = _
        exact Equiv.apply_symm_apply _ _
      have hn : e (b ≫ F.map t) = eN b ≫ t₀ :=
        (ModuleCat.extendRestrictScalarsAdj r).homEquiv_naturality_right b (F.map t)
      have hu : s ≫ t₀ = (q7 U).map (a.homEquiv M P t) := by
        rw [Adjunction.homEquiv_unit a]
        exact ((q7 U).map_comp (a.unit.app M) ((pushforward f).map t)).symm
      exact hn.trans ((congrArg (fun g ↦ g ≫ t₀) hs).trans hu)
    apply (Function.Bijective.of_comp_iff _ (q14 hV N P)).1
    apply (e.bijective.of_comp_iff' _).1
    have h := (q17 X hU hx M P).comp (a.homEquiv M P).bijective
    change Function.Bijective (fun t : N ⟶ P ↦ e (b ≫ F.map t))
    rw [funext heq]
    exact h
  intro L
  obtain ⟨P, ⟨e⟩⟩ := q15 hV L
  let e₁ := Iso.homCongr (Iso.refl (F.obj N)) e
  let e₂ := Iso.homCongr (Iso.refl ((ModuleCat.extendScalars r).obj M₀)) e
  apply (Function.Bijective.of_comp_iff _ e₁.bijective).1
  have h := e₂.bijective.comp (hb P)
  have heq (t : F.obj N ⟶ F.obj P) : b ≫ e₁ t = e₂ (b ≫ t) := by
    change b ≫ (𝟙 _ ≫ t ≫ e.hom) = 𝟙 _ ≫ (b ≫ t) ≫ e.hom
    calc
      b ≫ 𝟙 (F.obj N) ≫ t ≫ e.hom = b ≫ t ≫ e.hom :=
        congrArg (fun w : F.obj N ⟶ L ↦ b ≫ w) (Category.id_comp (t ≫ e.hom))
      _ = 𝟙 ((ModuleCat.extendScalars r).obj M₀) ≫ (b ≫ t) ≫ e.hom :=
        (Category.assoc b t e.hom).symm.trans (Category.id_comp _).symm
  change Function.Bijective (fun t : F.obj N ⟶ F.obj P ↦ b ≫ e₁ t)
  rw [funext heq]
  exact h

/- Local bijectivity on the affine basis becomes an isomorphism after sheafification. -/
theorem q19 {f : Y ⟶ X} {M : X.Modules}
    (h : ∀ (U : X.Opens), IsAffineOpen U → Nonempty U → IsIso (q5 f M U)) :
    Nonempty (OMA.S_mo_231793.moduleTensor M (q0 f) ≅ q2 f M) := by
  let R := X.ringCatSheaf
  let J := Opens.grothendieckTopology X
  let D := q2 f M
  let α := q6 f M
  let β := (PresheafOfModules.toPresheaf R.obj).map α
  have section_bijective (U : X.Opens) (hU : IsAffineOpen U) (hne : Nonempty U) :
      Function.Bijective (β.app (op U)) :=
    letI := h U hU hne
    ConcreteCategory.bijective_of_isIso (q5 f M U)
  have hsurj : Presheaf.IsLocallySurjective J β := by
    constructor
    intro U s x hx
    obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    obtain ⟨t, ht⟩ := (section_bijective W hW ⟨⟨x, hxW⟩⟩).surjective
      (D.presheaf.map (homOfLE hWU).op s)
    exact ⟨W, homOfLE hWU, ⟨t, ht⟩, hxW⟩
  have hinj : Presheaf.IsLocallyInjective J β := by
    constructor
    intro U s t hst x hx
    obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    let i := (homOfLE hWU).op
    refine ⟨W, homOfLE hWU, (section_bijective W hW ⟨⟨x, hxW⟩⟩).injective ?_, hxW⟩
    rw [NatTrans.naturality_apply β i s, NatTrans.naturality_apply β i t, hst]
  have hW := (J.W_iff_isLocallyBijective β).2 ⟨hinj, hsurj⟩
  let S := PresheafOfModules.sheafification (𝟙 R.obj)
  have : IsIso ((SheafOfModules.toSheaf R).map (S.map α)) := by
    change IsIso ((presheafToSheaf J AddCommGrpCat).map β)
    exact (GrothendieckTopology.W_iff _ _).1 hW
  have hS : IsIso (S.map α) := isIso_of_reflects_iso _ (SheafOfModules.toSheaf R)
  let e := asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit
  exact ⟨(@asIso _ _ _ _ (S.map α) hS) ≪≫ e.app D⟩

end OMA.MO231793Proof

open OMA.S_mo_231793 OMA.MO231793Proof Scheme.Modules in
theorem OMA.solution : type_of% @OMA.S_mo_231793.main := by
  intro X _ M _
  obtain ⟨e⟩ := q19 (f := genericInclusion X) (M := M)
    (fun U hU hne ↦ by
      have hη : genericPoint X ∈ U :=
        ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using hne)
      let f := genericInclusion X
      have hb : IsIso (q4 f M U) := q18 X hU hη M
      exact (BraidedCategory.braiding (C := ModuleCat Γ(X, U))
        (M.val.obj (op U)) ((q0 f).val.obj (op U)) ≪≫
        (ModuleCat.restrictScalars (f.app U).hom).mapIso (@asIso _ _ _ _ (q4 f M U) hb)).isIso_hom)
  exact ⟨e.symm⟩
