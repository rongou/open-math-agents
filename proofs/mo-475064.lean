import OMAStatements.S_mo_475064

/- Crux. For every universe u, every X Y : SSet.{u}, and every p : X ⟶ Y,
   assume that for every n : ℕ and k : Fin (n + 2) with k ≠ 0, the horn
   inclusion Λ[n + 1, k].ι has the left lifting property against p. Assume
   also that for every b : Δ[0] ⟶ Y and m : ℕ, the boundary inclusion
   ∂Δ[m].ι has the left lifting property against pullback.snd p b.
   Then for every m : ℕ, ∂Δ[m].ι has the left lifting property against p. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
open OMA.S_mo_475064 AugmentedSimplexCategory
open MonoidalClosed MorphismProperty

universe u

namespace OMA.RelativeLimit

def rightHorns : MorphismProperty SSet.{u} :=
  ⨆ n : ℕ, .ofHoms (fun i : {i : Fin (n + 2) // i ≠ 0} => Λ[n + 1, i.val].ι)

abbrev RightFibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop := rightHorns.rlp p

abbrev rightAnodyne : MorphismProperty SSet.{u} := rightHorns.rlp.llp

theorem rightHorns_mem {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) :
    rightHorns Λ[n + 1, i].ι := by
  simp only [rightHorns, MorphismProperty.iSup_iff]
  refine ⟨n, ?_⟩
  exact MorphismProperty.ofHoms.mk (f := fun i : {i : Fin (n + 2) // i ≠ 0} =>
    Λ[n + 1, i.val].ι) ⟨i, hi⟩

theorem pairing_rightAnodyne {X : SSet.{u}} {A : X.Subcomplex}
    (P : A.Pairing) [P.IsRegular]
    (h : ∀ s : P.II, (P.isUniquelyCodimOneFace s).index rfl ≠ 0) : rightAnodyne A.ι := by
  refine transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj => ?_⟩
  refine (?_ : (_ : MorphismProperty _) ≤ _) _
    (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
  simp only [pushouts_le_iff, coproducts_le_iff]
  rintro _ _ _ ⟨c⟩
  exact le_llp_rlp _ _ (rightHorns_mem (h c.s))

theorem core_ne_last {X : SSet.{u}} {A : X.Subcomplex} (P : A.PairingCore) [P.IsProper]
    (hP : ∀ s, P.index s ≠ Fin.last _) :
    ∀ s : P.pairing.II, (P.pairing.isUniquelyCodimOneFace s).index rfl ≠ Fin.last _ := by
  intro s
  obtain ⟨s, rfl⟩ := P.equivII.surjective s
  have index_congr {x y z : X.S} (e : y = z)
      (hy : x.IsUniquelyCodimOneFace y) (hz : x.IsUniquelyCodimOneFace z) :
      hy.index rfl = hz.index rfl := by
    subst z
    rfl
  have e := congrArg (fun w : A.N => w.toS) (P.type₁_pairing s).symm
  have ei := index_congr e (P.pairing.isUniquelyCodimOneFace (P.equivII s))
    (P.isUniquelyCodimOneFace s)
  have hj := P.isUniquelyCodimOneFace_index s
  exact fun he => hP s (hj.symm.trans (ei.symm.trans he))

theorem op_unique_index {X : SSet.{u}} {x y : X.S}
    (h : x.IsUniquelyCodimOneFace y) :
    (h.op.index rfl).val = ((h.index rfl).rev).val := by
  obtain ⟨d, x, rfl⟩ := x.mk_surjective
  obtain ⟨d', y, rfl⟩ := y.mk_surjective
  obtain rfl : d' = d + 1 := h.dim_eq
  apply congrArg Fin.val
  symm
  apply (h.op.δ_eq_iff rfl _).mp
  change X.op.δ (h.index rfl).rev (SSet.opObjEquiv.symm y) = SSet.opObjEquiv.symm x
  have hd := h.δ_index rfl
  change X.δ (h.index rfl) y = x at hd
  rw [SSet.op_δ, Fin.rev_rev, Equiv.apply_symm_apply, hd]

theorem op_ne_zero {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing) [P.IsProper]
    (hP : ∀ s : P.II, (P.isUniquelyCodimOneFace s).index rfl ≠ Fin.last _) :
    ∀ s : P.op.II, (P.op.isUniquelyCodimOneFace s).index rfl ≠ 0 := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := SSet.Subcomplex.N.opEquiv.symm.surjective b
  let t : P.II := ⟨a, by simpa [P.op_II] using hb⟩
  let s : P.op.II := ⟨SSet.Subcomplex.N.opEquiv.symm t.val, hb⟩
  have e : ((P.op.isUniquelyCodimOneFace s).index rfl).val =
      ((P.isUniquelyCodimOneFace t).index rfl).rev.val :=
    op_unique_index (P.isUniquelyCodimOneFace t)
  change (P.op.isUniquelyCodimOneFace s).index rfl ≠ 0
  intro h
  have hv := congrArg Fin.val h
  rw [e] at hv
  have hz : ((P.isUniquelyCodimOneFace t).index rfl).rev = 0 := Fin.ext hv
  apply hP t
  simpa only [Fin.rev_rev, Fin.rev_zero] using congrArg Fin.rev hz

theorem ofIso_ne_zero {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}
    (P : A.Pairing) [P.IsProper] (e : Y ≅ X) (hA : A.preimage e.hom = B)
    (hP : ∀ s : P.II, (P.isUniquelyCodimOneFace s).index rfl ≠ 0) :
    ∀ s : (P.ofIso e hA).II, ((P.ofIso e hA).isUniquelyCodimOneFace s).index rfl ≠ 0 := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := (SSet.Subcomplex.N.orderIsoOfIso e hA).symm.surjective b
  simp only [SSet.Subcomplex.Pairing.ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hb
  erw [P.ofIso_index e hA ⟨a, hb⟩ rfl]
  exact hP ⟨a, hb⟩

theorem rightAnodyne_unionProd {m : ℕ} (k : Fin (m + 2)) (hk : k ≠ 0) (n : ℕ) :
    rightAnodyne (SSet.Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).ι := by
  by_cases hl : k = Fin.last (m + 1)
  · subst k
    let P := (SSet.prodStdSimplex.pairingCore.{u} (0 : Fin (m + 1)) n).pairing.op
    let e := (((SSet.stdSimplex.opIso ⦋m + 1⦌).symm ⊗ᵢ (SSet.stdSimplex.opIso ⦋n⦌).symm) ≪≫
        Functor.Monoidal.μIso SSet.opFunctor _ _)
    have he : ((SSet.Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]).op).preimage
        e.hom = SSet.Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n] := by
      dsimp [e]
      rw [SSet.Subcomplex.preimage_comp]
      change ((SSet.Subcomplex.unionProd.{u} Λ[m + 1, 0] ∂Δ[n]).op.preimage
        (Functor.LaxMonoidal.μ SSet.opFunctor _ _)).preimage
        ((SSet.stdSimplex.opIso ⦋m + 1⦌).symm.hom ⊗ₘ
          (SSet.stdSimplex.opIso ⦋n⦌).symm.hom) = _
      rw [SSet.Subcomplex.preimage_op_unionProd, SSet.Subcomplex.preimage_unionProd]
      change ((Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex).op.preimage
        (SSet.stdSimplex.opIso ⦋m + 1⦌).inv).unionProd
        ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).op.preimage (SSet.stdSimplex.opIso ⦋n⦌).inv) = _
      erw [SSet.op_boundary, SSet.op_horn, Fin.rev_zero]
    apply pairing_rightAnodyne (P.ofIso e he)
    apply ofIso_ne_zero
    apply op_ne_zero
    apply core_ne_last
    intro s
    simp [SSet.prodStdSimplex.pairingCore]
  · have hi : 0 < k := Fin.pos_iff_ne_zero.mpr hk
    have hlt : k < Fin.last (m + 1) := Fin.lt_last_iff_ne_last.mpr hl
    have hind := SSet.prodStdSimplex.innerAnodyneExtensions_unionProd_ι k hi hlt n
    intro X Y p hp
    apply hind
    rintro _ _ _ ⟨i, h0, _⟩
    exact hp _ (rightHorns_mem (ne_of_gt h0))

theorem rightFibration_pullbackObjObjπ {A B X Y : SSet.{u}}
    {i : A ⟶ B} {p : X ⟶ Y} [Mono i] (hp : RightFibration p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) : RightFibration sq₁₃.π := by
  intro _ _ _ h
  rcases (MorphismProperty.iSup_iff _ _).mp h with ⟨m, hm⟩
  obtain ⟨k⟩ := hm
  let horn := Λ[m + 1, k.val].ι
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i horn
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show CategoryTheory.Arrow.mk sq₁₂.ι ≅ CategoryTheory.Arrow.mk sq₁₂.flipTensor.ι from
      CategoryTheory.Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom horn p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (MorphismProperty.monomorphisms _).rlp sq₁₃'.π from this _ inferInstance
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (SSet.Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    SSet.Subcomplex.unionProd.pushoutObjObj_ι]
  exact rightAnodyne_unionProd k.val k.prop n _ hp

theorem rightAnodyne_pushoutObjObjι {A B X Y : SSet.{u}}
    {i : A ⟶ B} {j : X ⟶ Y} [Mono i]
    (sq₁₂ : (curriedTensor _).PushoutObjObj i j) (hj : rightAnodyne j) :
    rightAnodyne sq₁₂.ι := by
  intro E B p hp
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃]
  exact hj _ (rightFibration_pullbackObjObjπ hp sq₁₃)

theorem rightAnodyne_δ₀ : rightAnodyne (SSet.stdSimplex.δ.{u} (0 : Fin 2)) := by
  let j := SSet.stdSimplex.δ.{u} (0 : Fin 2)
  have he : SSet.Subcomplex.range j = Λ[1, (1 : Fin 2)] := by
    have h := SSet.yonedaEquiv_map.{u} (SimplexCategory.δ (0 : Fin 2))
    change SSet.yonedaEquiv j = _ at h
    rw [SSet.Subcomplex.range_eq_ofSimplex, h, ← SSet.stdSimplex.face_singleton_compl,
      SSet.horn_eq_iSup]
    apply le_antisymm
    · let i : ({(1 : Fin 2)}ᶜ : Set (Fin 2)) := ⟨0, by decide⟩
      exact le_iSup (fun j : ({(1 : Fin 2)}ᶜ : Set (Fin 2)) =>
        SSet.stdSimplex.face {j.val}ᶜ) i
    · apply iSup_le
      rintro ⟨i, hi⟩
      have h : i = 0 := by fin_cases i <;> simp_all
      subst i
      rfl
  let iso : Δ[0] ≅ (Λ[1, (1 : Fin 2)].toSSet : SSet.{u}) :=
    asIso (SSet.Subcomplex.toRange j) ≪≫ SSet.Subcomplex.eqToIso he
  have h : CategoryTheory.Arrow.mk j ≅ CategoryTheory.Arrow.mk (Λ[1, (1 : Fin 2)].ι :
      (Λ[1, (1 : Fin 2)].toSSet : SSet.{u}) ⟶ Δ[1]) :=
    CategoryTheory.Arrow.isoMk iso (Iso.refl _) (by
      dsimp [iso]
      simp [SSet.Subcomplex.toRange_ι])
  exact (rightAnodyne.arrow_mk_iso_iff h).2
    (le_llp_rlp _ _ (rightHorns_mem (n := 0) (i := (1 : Fin 2)) (by decide)))


def liftAugment (F : Augᵒᵖ ⥤ Type u) (C : SSet.{u})
    (f : simplexInclusion ⋙ F ⟶ C) : F ⟶ augment C where
  app a := by
    obtain ⟨a⟩ := a
    cases a with
    | star => exact Types.isTerminalPUnit.from _
    | of d => exact f.app (op d)
  naturality := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases a with
    | star =>
      cases b with
      | star => exact Types.isTerminalPUnit.hom_ext _ _
      | of b => exact (WithInitial.false_of_to_star h.unop).elim
    | of a =>
      cases b with
      | star => exact Types.isTerminalPUnit.hom_ext _ _
      | of b => exact f.naturality (WithInitial.down h.unop).op

theorem liftAugment_unique (F : Augᵒᵖ ⥤ Type u) (C : SSet.{u})
    (f : F ⟶ augment C) :
    liftAugment F C (Functor.whiskerLeft simplexInclusion f) = f := by
  ext ⟨a⟩
  cases a with
  | star => exact ConcreteCategory.congr_hom (Types.isTerminalPUnit.hom_ext _ _) _
  | of d => rfl

noncomputable def joinHomEquiv (X Y C : SSet.{u}) :
    (join X Y ⟶ C) ≃ (external X Y ⟶ ordinalSum ⋙ augment C) :=
  (show (join X Y ⟶ C) ≃ (ordinalSum.lan.obj (external X Y) ⟶ augment C) from
    { toFun := liftAugment _ _
      invFun := Functor.whiskerLeft simplexInclusion
      left_inv := fun _ => rfl
      right_inv := liftAugment_unique _ _ }).trans
      ((ordinalSum.lanAdjunction (Type u)).homEquiv _ _)

theorem joinHomEquiv_natural_left {X X' Y Y' C : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : join X' Y' ⟶ C) :
    joinHomEquiv X Y C (joinMap f g ≫ h) =
      externalMap f g ≫ joinHomEquiv X' Y' C h := by
  change ((ordinalSum.lanAdjunction (Type u)).homEquiv _ _)
    (liftAugment _ _ (joinMap f g ≫ h)) =
    externalMap f g ≫ ((ordinalSum.lanAdjunction (Type u)).homEquiv _ _)
      (liftAugment _ _ h)
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  apply NatTrans.ext
  funext ⟨d⟩
  cases d with
  | star => exact Types.isTerminalPUnit.hom_ext _ _
  | of d => rfl

theorem joinHomEquiv_inr {X Y C : SSet.{u}} (h : join X Y ⟶ C)
    (d : SimplexCategory) (y : Y.obj (op d)) :
    (joinHomEquiv X Y C h).app (op .star, op (.of d)) (PUnit.unit, y) =
      (joinInr X Y ≫ h).app (op d) y := by
  rfl

theorem joinHomEquiv_inl {X Y C : SSet.{u}} (h : join X Y ⟶ C)
    (d : SimplexCategory) (x : X.obj (op d)) :
    (joinHomEquiv X Y C h).app (op (.of d), op .star) (x, PUnit.unit) =
      (joinInl X Y ≫ h).app (op d) x := by
  rfl

theorem joinHomEquiv_natural_right {X Y C D : SSet.{u}}
    (h : join X Y ⟶ C) (p : C ⟶ D) :
    joinHomEquiv X Y D (h ≫ p) =
      joinHomEquiv X Y C h ≫ Functor.whiskerLeft ordinalSum (augmentMap p) := by
  change ((ordinalSum.lanAdjunction (Type u)).homEquiv _ _)
    (liftAugment _ _ (h ≫ p)) = _
  have he : liftAugment _ _ (h ≫ p) = liftAugment _ _ h ≫ augmentMap p := by
    apply NatTrans.ext
    funext ⟨d⟩
    cases d with
    | star => exact Types.isTerminalPUnit.hom_ext _ _
    | of d => rfl
  rw [he]
  exact (ordinalSum.lanAdjunction (Type u)).homEquiv_naturality_right _ _

noncomputable def toSlice {A K C : SSet.{u}} {f : K ⟶ C}
    (h : join A K ⟶ C) (hh : joinInr A K ≫ h = f) : A ⟶ slice f where
  app d := ↾fun a => ⟨joinMap (SSet.yonedaEquiv.symm a) (𝟙 K) ≫ h, by
    rw [← Category.assoc, joinInr_natural, Category.id_comp, hh]⟩
  naturality := by
    intro d e φ
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change joinMap (SSet.yonedaEquiv.symm (A.map φ a)) (𝟙 K) ≫ h =
      joinMap (SSet.stdSimplex.map φ.unop) (𝟙 K) ≫
        joinMap (SSet.yonedaEquiv.symm a) (𝟙 K) ≫ h
    have e := SSet.yonedaEquiv_symm_naturality_left φ.unop a
    change SSet.stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm a =
      SSet.yonedaEquiv.symm (A.map φ a) at e
    rw [← e, ← Category.assoc, ← joinMap_comp, Category.id_comp]

theorem toSlice_injective {A K C : SSet.{u}} {f : K ⟶ C}
    {h₁ h₂ : join A K ⟶ C} (hh₁ : joinInr A K ≫ h₁ = f)
    (hh₂ : joinInr A K ≫ h₂ = f) (e : toSlice h₁ hh₁ = toSlice h₂ hh₂) : h₁ = h₂ := by
  apply (joinHomEquiv A K C).injective
  apply NatTrans.ext
  funext z
  revert z
  rintro ⟨⟨a⟩, b⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  cases a with
  | star =>
    cases x
    obtain ⟨b⟩ := b
    cases b with
    | star => exact PUnit.ext _ _
    | of b =>
      have a₁ := (joinHomEquiv_inr h₁ b y).trans
        (congrArg (fun g => g.app (op b) y) hh₁)
      have a₂ := (joinHomEquiv_inr h₂ b y).trans
        (congrArg (fun g => g.app (op b) y) hh₂)
      exact a₁.trans a₂.symm
  | of d =>
    have hx := congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app e (op d)) x)
    change joinMap (SSet.yonedaEquiv.symm x) (𝟙 K) ≫ h₁ =
      joinMap (SSet.yonedaEquiv.symm x) (𝟙 K) ≫ h₂ at hx
    let z : (external (SSet.stdSimplex.obj d) K).obj (op (.of d), b) :=
      (SSet.yonedaEquiv (𝟙 _), y)
    have he := ConcreteCategory.congr_hom (congr_app
      (congrArg (joinHomEquiv (SSet.stdSimplex.obj d) K C) hx) (op (.of d), b)) z
    rw [joinHomEquiv_natural_left, joinHomEquiv_natural_left] at he
    have hz : (externalMap (SSet.yonedaEquiv.symm x) (𝟙 K)).app (op (.of d), b) z =
        (x, y) := by
      apply Prod.ext
      · exact SSet.yonedaEquiv.apply_symm_apply x
      · obtain ⟨b⟩ := b
        cases b with
        | star => rfl
        | of b =>
          change (𝟙 K : K ⟶ K).app (op b) y = y
          rfl
    change (joinHomEquiv A K C h₁).app (op (.of d), b)
      ((externalMap _ _).app _ z) = (joinHomEquiv A K C h₂).app (op (.of d), b)
        ((externalMap _ _).app _ z) at he
    rwa [hz] at he

noncomputable def sliceApp {A K C : SSet.{u}} {f : K ⟶ C}
    (q : A ⟶ slice f) (a b : Aug) :
    (external A K).obj (op a, op b) ⟶ (ordinalSum ⋙ augment C).obj (op a, op b) :=
  match a with
  | .star => ↾fun z => (augmentMap f).app (op b) z.2
  | .of d => ↾fun z =>
      (joinHomEquiv (SSet.stdSimplex.obj d) K C ((q.app (op d) z.1).val)).app
        (op (.of d), op b) (SSet.yonedaEquiv (𝟙 _), z.2)

theorem sliceApp_natural {A K C : SSet.{u}} {f : K ⟶ C} (q : A ⟶ slice f)
    {a₁ a₂ b₁ b₂ : Aug} (h : a₂ ⟶ a₁) (k : b₂ ⟶ b₁) :
    (external A K).map (h.op, k.op) ≫ sliceApp q a₂ b₂ =
      sliceApp q a₁ b₁ ≫ (ordinalSum ⋙ augment C).map (h.op, k.op) := by
  cases a₁ with
  | star =>
    cases a₂ with
    | star =>
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨⟩, y⟩
      have hm : ordinalSum.map
          ((h.op, k.op) : (op (.star : Aug), op b₁) ⟶ (op (.star : Aug), op b₂)) = k.op := by
        cases b₁ with
        | star =>
          cases b₂ with
          | star => exact Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
          | of b₂ => exact (WithInitial.false_of_to_star k).elim
        | of b₁ =>
          cases b₂ with
          | star => exact Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
          | of b₂ => rfl
      change (augmentMap f).app (op b₂) ((augment K).map k.op y) =
        (augment C).map (ordinalSum.map
          ((h.op, k.op) : (op (.star : Aug), op b₁) ⟶ (op (.star : Aug), op b₂)))
          ((augmentMap f).app (op b₁) y)
      rw [hm]
      exact ConcreteCategory.congr_hom ((augmentMap f).naturality k.op) y
    | of d => exact (WithInitial.false_of_to_star h).elim
  | of d =>
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    let v := joinHomEquiv (SSet.stdSimplex.obj d) K C (q.app (op d) x).val
    let t : (external (SSet.stdSimplex.obj d) K).obj (op (.of d), op b₁) :=
      (SSet.yonedaEquiv (𝟙 _), y)
    let h' : (op (.of d : Aug), op b₁) ⟶ (op a₂, op b₂) := (h.op, k.op)
    have e := ConcreteCategory.congr_hom (v.naturality h') t
    cases a₂ with
    | star =>
      have ez := (q.app (op d) x).property
      cases b₂ with
      | star => exact PUnit.ext _ _
      | of b₂ =>
        change v.app (op WithInitial.star, op (.of b₂))
          (PUnit.unit, (augment K).map k.op y) = _ at e
        dsimp only [v] at e
        have ee := joinHomEquiv_inr (q.app (op d) x).val b₂ ((augment K).map k.op y)
        rw [ez] at ee
        exact ee.symm.trans e
    | of d' =>
      have eq := congrArg Subtype.val
        (ConcreteCategory.congr_hom (q.naturality (WithInitial.down h).op) x)
      change (q.app (op d') (A.map (WithInitial.down h).op x)).val =
        joinMap (SSet.stdSimplex.map (WithInitial.down h)) (𝟙 K) ≫
          (q.app (op d) x).val at eq
      change (joinHomEquiv (SSet.stdSimplex.obj d') K C
        (q.app (op d') (A.map (WithInitial.down h).op x)).val).app
        (op (.of d'), op b₂) (SSet.yonedaEquiv (𝟙 _), (augment K).map k.op y) = _
      rw [eq, joinHomEquiv_natural_left]
      have hw : (externalMap (SSet.stdSimplex.map (WithInitial.down h)) (𝟙 K)).app
          (op (.of d'), op b₂) (SSet.yonedaEquiv (𝟙 _), (augment K).map k.op y) =
          (external (SSet.stdSimplex.obj d) K).map (h.op, k.op) t := by
        apply Prod.ext
        · rfl
        · cases b₂ with
          | star => rfl
          | of b₂ => rfl
      change v.app _ ((externalMap _ _).app _ _) = _
      rw [hw]
      exact e

noncomputable def fromSliceAux {A K C : SSet.{u}} {f : K ⟶ C}
    (q : A ⟶ slice f) : external A K ⟶ ordinalSum ⋙ augment C where
  app a := sliceApp q a.1.unop a.2.unop
  naturality := by
    rintro ⟨⟨a₁⟩, ⟨b₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩⟩ ⟨h, k⟩
    exact sliceApp_natural q h.unop k.unop

noncomputable def fromSlice {A K C : SSet.{u}} {f : K ⟶ C}
    (q : A ⟶ slice f) : join A K ⟶ C :=
  (joinHomEquiv A K C).symm (fromSliceAux q)

theorem fromSlice_inr {A K C : SSet.{u}} {f : K ⟶ C}
    (q : A ⟶ slice f) : joinInr A K ≫ fromSlice q = f := by
  apply NatTrans.ext
  funext d
  revert d
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro y
  rw [← joinHomEquiv_inr, fromSlice, Equiv.apply_symm_apply]
  rfl

theorem toSlice_fromSlice {A K C : SSet.{u}} {f : K ⟶ C}
    (q : A ⟶ slice f) : toSlice (fromSlice q) (fromSlice_inr q) = q := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change joinMap (SSet.yonedaEquiv.symm x) (𝟙 K) ≫ fromSlice q = (q.app d x).val
  apply (joinHomEquiv _ _ _).injective
  rw [joinHomEquiv_natural_left, fromSlice, Equiv.apply_symm_apply]
  apply NatTrans.ext
  funext z
  revert d z
  rintro ⟨d⟩ x ⟨⟨a⟩, ⟨b⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨v, y⟩
  cases a with
  | star =>
    cases v
    cases b with
    | star => exact PUnit.ext _ _
    | of b =>
      change f.app (op b) y =
        (joinHomEquiv _ _ _ (q.app (op d) x).val).app
          (op WithInitial.star, op (.of b)) (PUnit.unit, y)
      symm
      exact (joinHomEquiv_inr (q.app (op d) x).val b y).trans
        (congrArg (fun e => e.app (op b) y) (q.app (op d) x).property)
  | of a =>
    change (SSet.stdSimplex.{u}.obj d).obj (op a) at v
    let η : a ⟶ d := SSet.stdSimplex.objEquiv v
    have hv₀ : (SSet.stdSimplex.{u}.map η).app (op a)
        (SSet.yonedaEquiv (𝟙 _)) = v := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_map]
      exact SSet.stdSimplex.objEquiv.symm_apply_apply v
    have hx : (SSet.yonedaEquiv.symm x).app (op a) v = A.map η.op x := by
      conv_lhs => rw [← hv₀]
      rw [← NatTrans.comp_app_apply, SSet.yonedaEquiv_symm_naturality_left]
      exact SSet.yonedaEquiv_symm_app_id _
    have hq := congrArg Subtype.val (ConcreteCategory.congr_hom (q.naturality η.op) x)
    change (q.app (op a) (A.map η.op x)).val =
      joinMap (SSet.stdSimplex.map η) (𝟙 K) ≫ (q.app (op d) x).val at hq
    change (joinHomEquiv _ _ _ (q.app (op a)
      ((SSet.yonedaEquiv.symm x).app (op a) v)).val).app
      (op (.of a), op b) (SSet.yonedaEquiv (𝟙 _),
        (augmentMap (𝟙 K : K ⟶ K)).app (op b) y) = _
    rw [hx, hq, joinHomEquiv_natural_left]
    have hv : (externalMap (SSet.stdSimplex.map η) (𝟙 K)).app
        (op (.of a), op b) (SSet.yonedaEquiv (𝟙 _),
          (augmentMap (𝟙 K : K ⟶ K)).app (op b) y) = (v, y) := by
      apply Prod.ext
      · exact hv₀
      · cases b <;> rfl
    change (joinHomEquiv _ _ _ (q.app (op d) x).val).app _ ((externalMap _ _).app _ _) = _
    rw [hv]
    rfl


abbrev AugPresheaf := Augᵒᵖ ⥤ Type u

def starArrow (d : SimplexCategoryᵒᵖ) : simplexInclusion.obj d ⟶ op (.star : Aug) :=
  (WithInitial.starInitial.to (.of d.unop)).op

theorem starArrow_comp {d e : SimplexCategoryᵒᵖ} (φ : d ⟶ e) :
    simplexInclusion.map φ ≫ starArrow e = starArrow d :=
  Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)

def starFiber (F : AugPresheaf.{u}) (x : F.obj (op .star)) : SSet.{u} where
  obj d := {y : F.obj (simplexInclusion.obj d) // F.map (starArrow d) y = x}
  map φ := ↾fun y => ⟨F.map (simplexInclusion.map φ) y.val, by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, starArrow_comp]
    exact y.property⟩
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    change (F.map (simplexInclusion.map (𝟙 a))) y.val = y.val
    rw [simplexInclusion.map_id, F.map_id]
    rfl
  map_comp φ ψ := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    change F.map (simplexInclusion.map (φ ≫ ψ)) y.val =
      F.map (simplexInclusion.map ψ) (F.map (simplexInclusion.map φ) y.val)
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]

def starFiberMap {F G : AugPresheaf.{u}} (r : F ⟶ G) (x : F.obj (op .star)) :
    starFiber F x ⟶ starFiber G (r.app (op .star) x) where
  app a := ↾fun y => ⟨r.app _ y.val, by
    change G.map (starArrow a) (r.app _ y.val) = _
    rw [← ConcreteCategory.comp_apply, ← r.naturality, ConcreteCategory.comp_apply, y.property]⟩
  naturality a b h := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (r.naturality (simplexInclusion.map h)) y.val

def toStarFiber {X : SSet.{u}} {F : AugPresheaf.{u}} (h : augment X ⟶ F)
    (x : F.obj (op .star)) (hx : h.app (op .star) PUnit.unit = x) : X ⟶ starFiber F x where
  app d := ↾fun y => ⟨h.app (simplexInclusion.obj d) y, by
    have e := ConcreteCategory.congr_hom (h.naturality (starArrow d))
      (show (augment X).obj (simplexInclusion.obj d) from y)
    exact e.symm.trans hx⟩
  naturality a b k := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (h.naturality (simplexInclusion.map k)) y

def fromStarFiber {X : SSet.{u}} {F : AugPresheaf.{u}} {x : F.obj (op .star)}
    (h : X ⟶ starFiber F x) : augment X ⟶ F where
  app d := by
    obtain ⟨d⟩ := d
    cases d with
    | star => exact ↾fun _ => x
    | of d => exact ↾fun y => (h.app (op d) y).val
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ k
    cases d with
    | star =>
      cases e with
      | star =>
        rw [show k = 𝟙 _ from Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)]
        simp
      | of e => exact (WithInitial.false_of_to_star k.unop).elim
    | of d =>
      cases e with
      | star =>
        have hk : k = starArrow (op d) :=
          Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
        subst k
        apply ConcreteCategory.hom_ext
        intro y
        exact (h.app (op d) y).property.symm
      | of e =>
        apply ConcreteCategory.hom_ext
        intro y
        exact congrArg Subtype.val
          (ConcreteCategory.congr_hom (h.naturality (WithInitial.down k.unop).op) y)

theorem from_toStarFiber {X : SSet.{u}} {F : AugPresheaf.{u}} (h : augment X ⟶ F)
    (x : F.obj (op .star)) (hx : h.app (op .star) PUnit.unit = x) :
    fromStarFiber (toStarFiber h x hx) = h := by
  apply NatTrans.ext
  funext ⟨d⟩
  cases d with
  | star =>
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact hx.symm
  | of d => rfl

theorem to_fromStarFiber {X : SSet.{u}} {F : AugPresheaf.{u}} {x : F.obj (op .star)}
    (h : X ⟶ starFiber F x) : toStarFiber (fromStarFiber h) x rfl = h := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro y
  exact Subtype.ext rfl

theorem augment_lift_iff {X Y : SSet.{u}} (i : X ⟶ Y) {F G : AugPresheaf.{u}}
    (r : F ⟶ G) : HasLiftingProperty (augmentMap i) r ↔
      ∀ x, HasLiftingProperty i (starFiberMap r x) := by
  constructor
  · intro h x
    letI := h
    constructor
    intro a b sq
    have augSq : CommSq (fromStarFiber a) (augmentMap i) r (fromStarFiber b) := by
      constructor
      apply NatTrans.ext
      funext ⟨d⟩
      cases d with
      | star => rfl
      | of d =>
        apply ConcreteCategory.hom_ext
        intro y
        exact congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app sq.w (op d)) y)
    have hx : augSq.lift.app (op .star) PUnit.unit = x :=
      ConcreteCategory.congr_hom (congr_app augSq.fac_left (op .star)) PUnit.unit
    constructor
    refine ⟨⟨toStarFiber augSq.lift x hx, ?_, ?_⟩⟩
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro y
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (congr_app augSq.fac_left (simplexInclusion.obj d)) y
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro y
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (congr_app augSq.fac_right (simplexInclusion.obj d)) y
  · intro h
    constructor
    intro a b sq
    let x := a.app (op .star) PUnit.unit
    have hx : b.app (op .star) PUnit.unit = r.app (op .star) x :=
      (ConcreteCategory.congr_hom (congr_app sq.w (op .star)) PUnit.unit).symm
    letI := h x
    have fibSq : CommSq (toStarFiber a x rfl) i (starFiberMap r x)
        (toStarFiber b (r.app (op .star) x) hx) := by
      constructor
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro y
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (congr_app sq.w (simplexInclusion.obj d)) y
    constructor
    refine ⟨⟨fromStarFiber fibSq.lift, ?_, ?_⟩⟩
    · apply NatTrans.ext
      funext ⟨d⟩
      cases d with
      | star => exact ConcreteCategory.hom_ext _ _ (fun ⟨⟩ => rfl)
      | of d =>
        apply ConcreteCategory.hom_ext
        intro y
        exact congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app fibSq.fac_left (op d)) y)
    · apply NatTrans.ext
      funext ⟨d⟩
      cases d with
      | star => exact ConcreteCategory.hom_ext _ _ (fun ⟨⟩ => hx.symm)
      | of d =>
        apply ConcreteCategory.hom_ext
        intro y
        exact congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app fibSq.fac_right (op d)) y)

theorem augment_lift_mono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    {F G : AugPresheaf.{u}} (r : F ⟶ G)
    (hr : ∀ n, HasLiftingProperty (augmentMap (∂Δ[n] : SSet.Subcomplex Δ[n]).ι) r) :
    HasLiftingProperty (augmentMap i) r := by
  rw [augment_lift_iff]
  intro x
  suffices (MorphismProperty.monomorphisms _).rlp (starFiberMap r x) by
    exact this _ inferInstance
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (augment_lift_iff _ _).mp (hr n) x

abbrev AugPairPresheaf := (Augᵒᵖ × Augᵒᵖ) ⥤ Type u

abbrev column (T : AugPairPresheaf.{u}) (b : Augᵒᵖ) : AugPresheaf.{u} :=
  (𝟭 Augᵒᵖ).prod' ((Functor.const _).obj b) ⋙ T

abbrev augPairMap {a a' b b' : Augᵒᵖ} (h : a ⟶ a') (k : b ⟶ b') :
    (a, b) ⟶ (a', b') := (h, k)

abbrev augPairVal {X Y : SSet.{u}} {a b : Augᵒᵖ}
    (x : (augment X).obj a) (y : (augment Y).obj b) : (external X Y).obj (a, b) :=
  (x, y)

def columnMap (T : AugPairPresheaf.{u}) {b b' : Augᵒᵖ} (k : b ⟶ b') :
    column T b ⟶ column T b' where
  app a := T.map (augPairMap (𝟙 a) k)
  naturality a a' h := by
    change T.map (augPairMap h (𝟙 b)) ≫ T.map (augPairMap (𝟙 a') k) =
      T.map (augPairMap (𝟙 a) k) ≫ T.map (augPairMap h (𝟙 b'))
    rw [← T.map_comp, ← T.map_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)

def columnHom {T U : AugPairPresheaf.{u}} (p : T ⟶ U) (b : Augᵒᵖ) :
    column T b ⟶ column U b :=
  Functor.whiskerLeft _ p

abbrev externalRight (X : SSet.{u}) (T : AugPairPresheaf.{u}) : AugPresheaf.{u} where
  obj b := augment X ⟶ column T b
  map k := ↾fun h => h ≫ columnMap T k
  map_id b := by
    apply ConcreteCategory.hom_ext
    intro h
    change h ≫ columnMap T (𝟙 b) = h
    rw [show columnMap T (𝟙 b) = 𝟙 _ by
      apply NatTrans.ext
      funext a
      exact T.map_id (a, b), Category.comp_id]
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    intro h
    change h ≫ columnMap T (k ≫ l) = (h ≫ columnMap T k) ≫ columnMap T l
    rw [Category.assoc]
    congr 1
    apply NatTrans.ext
    funext a
    have e := T.map_comp (augPairMap (𝟙 a) k) (augPairMap (𝟙 a) l)
    change T.map (augPairMap (𝟙 a) (k ≫ l)) =
      T.map (augPairMap (𝟙 a) k) ≫ T.map (augPairMap (𝟙 a) l)
    rw [← e]
    congr 1
    exact Prod.ext (by simp) rfl

def externalRestrict {A B : SSet.{u}} (j : A ⟶ B) (T : AugPairPresheaf.{u}) :
    externalRight B T ⟶ externalRight A T where
  app b := ↾fun h => augmentMap j ≫ h
  naturality b b' k := by
    apply ConcreteCategory.hom_ext
    intro h
    exact (Category.assoc (augmentMap j) h (columnMap T k)).symm

def externalPostcomp (X : SSet.{u}) {T U : AugPairPresheaf.{u}} (p : T ⟶ U) :
    externalRight X T ⟶ externalRight X U where
  app b := ↾fun h => h ≫ columnHom p b
  naturality b b' k := by
    apply ConcreteCategory.hom_ext
    intro h
    change (h ≫ columnMap T k) ≫ columnHom p b' =
      (h ≫ columnHom p b) ≫ columnMap U k
    rw [Category.assoc, Category.assoc]
    congr 1
    apply NatTrans.ext
    funext a
    exact p.naturality (augPairMap (𝟙 a) k)

def externalCurry {X Y : SSet.{u}} {T : AugPairPresheaf.{u}} (f : external X Y ⟶ T) :
    augment Y ⟶ externalRight X T where
  app b := ↾fun y =>
    { app := fun a => ↾fun x => f.app (a,b) (augPairVal x y)
      naturality := by
        intro a a' h
        apply ConcreteCategory.hom_ext
        intro x
        have e := ConcreteCategory.congr_hom (f.naturality (augPairMap h (𝟙 b)))
          (augPairVal (X := X) (Y := Y) x y)
        change f.app (a',b) (augPairVal ((augment X).map h x) ((augment Y).map (𝟙 b) y)) = _ at e
        have ey : (augment Y).map (𝟙 b) y = y :=
          ConcreteCategory.congr_hom ((augment Y).map_id b) y
        rw [ey] at e
        exact e }
  naturality b b' k := by
    apply ConcreteCategory.hom_ext
    intro y
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro x
    have e := ConcreteCategory.congr_hom (f.naturality (augPairMap (𝟙 a) k))
      (augPairVal (X := X) (Y := Y) x y)
    change f.app (a,b') (augPairVal ((augment X).map (𝟙 a) x) ((augment Y).map k y)) = _ at e
    have ex : (augment X).map (𝟙 a) x = x :=
      ConcreteCategory.congr_hom ((augment X).map_id a) x
    rw [ex] at e
    exact e

def externalUncurry {X Y : SSet.{u}} {T : AugPairPresheaf.{u}}
    (f : augment Y ⟶ externalRight X T) : external X Y ⟶ T where
  app b := ↾fun z => (f.app b.2 z.2).app b.1 z.1
  naturality := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ ⟨h,k⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x,y⟩
    have e := ConcreteCategory.congr_hom (congr_app
      (ConcreteCategory.congr_hom (f.naturality k) y) a') ((augment X).map h x)
    have e' := ConcreteCategory.congr_hom ((f.app b y).naturality h) x
    change (f.app b' ((augment Y).map k y)).app a' ((augment X).map h x) =
      T.map (augPairMap (𝟙 a') k) ((f.app b y).app a' ((augment X).map h x)) at e
    change (f.app b y).app a' ((augment X).map h x) =
      T.map (augPairMap h (𝟙 b)) ((f.app b y).app a x) at e'
    change (f.app b' ((augment Y).map k y)).app a' ((augment X).map h x) =
      T.map (augPairMap h k) ((f.app b y).app a x)
    rw [e, e', ← ConcreteCategory.comp_apply, ← T.map_comp]
    have ee : augPairMap h (𝟙 b) ≫ augPairMap (𝟙 a') k = augPairMap h k :=
      Prod.ext (Category.comp_id h) (Category.id_comp k)
    rw [ee]

def externalCurryEquiv (X Y : SSet.{u}) (T : AugPairPresheaf.{u}) :
    (external X Y ⟶ T) ≃ (augment Y ⟶ externalRight X T) where
  toFun := externalCurry
  invFun := externalUncurry
  left_inv f := NatTrans.ext (by rfl)
  right_inv f := by
    apply NatTrans.ext
    funext b
    apply ConcreteCategory.hom_ext
    intro y
    apply NatTrans.ext
    rfl

theorem externalCurry_natural {A B X Y : SSet.{u}} {T : AugPairPresheaf.{u}}
    (j : A ⟶ B) (i : X ⟶ Y) (f : external B Y ⟶ T) :
    externalCurry (externalMap j i ≫ f) =
      augmentMap i ≫ externalCurry f ≫ externalRestrict j T := by
  apply NatTrans.ext
  funext b
  apply ConcreteCategory.hom_ext
  intro y
  apply NatTrans.ext
  rfl

theorem externalCurry_post {X Y : SSet.{u}} {T U : AugPairPresheaf.{u}}
    (f : external X Y ⟶ T) (p : T ⟶ U) :
    externalCurry (f ≫ p) = externalCurry f ≫ externalPostcomp X p := by
  apply NatTrans.ext
  funext b
  apply ConcreteCategory.hom_ext
  intro y
  apply NatTrans.ext
  rfl


def ordinalSize (a : Aug) : ℕ := match a with
  | .star => 0
  | .of a => a.len + 1

def ordinalOfSize (n : ℕ) : Aug := match n with
  | 0 => .star
  | n + 1 => .of ⦋n⦌

@[simp] theorem ordinalSize_ofSize (n : ℕ) : ordinalSize (ordinalOfSize n) = n := by
  cases n <;> rfl

@[simp] theorem ordinalOfSize_size (a : Aug) : ordinalOfSize (ordinalSize a) = a := by
  cases a with
  | star => rfl
  | of a => cases a; rfl

theorem ordinalSize_injective : Function.Injective ordinalSize :=
  Function.LeftInverse.injective ordinalOfSize_size

@[simp] theorem ordinalSize_tensor (a b : Aug) :
    ordinalSize (a ⊗ b) = ordinalSize a + ordinalSize b := by
  change ordinalSize (AugmentedSimplexCategory.tensorObj a b) = _
  cases a <;> cases b <;> simp [ordinalSize, AugmentedSimplexCategory.tensorObj] <;> omega

def ordinalHom {a b : Aug} (f : a ⟶ b) : Fin (ordinalSize a) →o Fin (ordinalSize b) :=
  match a, b, f with
  | .star, _, _ => ⟨Fin.elim0, fun i => i.elim0⟩
  | .of _, .of _, f => (WithInitial.down f).toOrderHom

def ofOrdinalHom {a b : Aug} (f : Fin (ordinalSize a) →o Fin (ordinalSize b)) : a ⟶ b :=
  match a, b, f with
  | .star, _, _ => WithInitial.starInitial.to _
  | .of _, .of _, f => SimplexCategory.mkHom f
  | .of _, .star, f => (f ⟨0, Nat.zero_lt_succ _⟩).elim0

@[simp] theorem ordinalHom_ofOrdinalHom {a b : Aug}
    (f : Fin (ordinalSize a) →o Fin (ordinalSize b)) :
    ordinalHom (ofOrdinalHom (a := a) (b := b) f) = f := by
  cases a with
  | star => ext i; exact i.elim0
  | of a =>
    cases b with
    | star => exact (f ⟨0, Nat.zero_lt_succ _⟩).elim0
    | of b => rfl

@[simp] theorem ofOrdinalHom_ordinalHom {a b : Aug} (f : a ⟶ b) :
    ofOrdinalHom (ordinalHom f) = f := by
  cases a with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of a =>
    cases b with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of b => rfl

theorem ordinalHom_injective {a b : Aug} : Function.Injective (@ordinalHom a b) :=
  Function.LeftInverse.injective ofOrdinalHom_ordinalHom

@[simp] theorem ordinalHom_comp {a b c : Aug} (f : a ⟶ b) (g : b ⟶ c)
    (j : Fin (ordinalSize a)) :
    ordinalHom (f ≫ g) j = ordinalHom g (ordinalHom f j) := by
  cases a with
  | star => exact j.elim0
  | of a =>
    cases b with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of b =>
      cases c with
      | star => exact (WithInitial.false_of_to_star g).elim
      | of c => rfl

@[simp] theorem ordinalHom_eqToHom {a b : Aug} (h : a = b) (i : Fin (ordinalSize a)) :
    (ordinalHom (eqToHom h) i).val = i.val := by
  subst b
  cases a with
  | star => exact i.elim0
  | of a => rfl

@[simp] theorem ordinalHom_inl (a b : Aug) (i : Fin (ordinalSize a)) :
    (ordinalHom (inl a b) i).val = i.val := by
  cases a with
  | star => exact i.elim0
  | of a =>
    cases b with
    | star => rfl
    | of b => exact congrArg Fin.val (inl'_eval a b i)

@[simp] theorem ordinalHom_inr (a b : Aug) (i : Fin (ordinalSize b)) :
    (ordinalHom (inr a b) i).val = ordinalSize a + i.val := by
  cases b with
  | star => exact i.elim0
  | of b =>
    cases a with
    | star => simp [ordinalSize]; rfl
    | of a => exact congrArg Fin.val (inr'_eval a b i)

theorem ordinalHom_tensor_left {a b c d : Aug} (f : a ⟶ c) (g : b ⟶ d)
    (i : Fin (ordinalSize a)) :
    (ordinalHom (f ⊗ₘ g) (ordinalHom (inl a b) i)).val = (ordinalHom f i).val := by
  simpa only [ordinalHom_comp, ordinalHom_inl] using
    congrArg (fun h => (ordinalHom h i).val) (inl_comp_tensorHom f g)

theorem ordinalHom_tensor_right {a b c d : Aug} (f : a ⟶ c) (g : b ⟶ d)
    (i : Fin (ordinalSize b)) :
    (ordinalHom (f ⊗ₘ g) (ordinalHom (inr a b) i)).val =
      ordinalSize c + (ordinalHom g i).val := by
  simpa only [ordinalHom_comp, ordinalHom_inr] using
    congrArg (fun h => (ordinalHom h i).val) (inr_comp_tensorHom f g)

theorem exists_cut {n : ℕ} (P : Fin n → Prop)
    (hP : ∀ ⦃i j⦄, i ≤ j → P j → P i) :
    ∃ l : Fin (n + 1), ∀ i : Fin n, P i ↔ i.val < l.val := by
  classical
  let Q (k : ℕ) : Prop := k = n ∨ ∃ i : Fin n, i.val = k ∧ ¬ P i
  have hQ : ∃ k, Q k := ⟨n, Or.inl rfl⟩
  let k := Nat.find hQ
  have hk : k ≤ n := Nat.find_min' hQ (Or.inl rfl)
  refine ⟨⟨k, by omega⟩, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    change i.val < k
    by_contra! hki
    have hspec : Q k := Nat.find_spec hQ
    rcases hspec with h | ⟨j, hj, hnj⟩
    · exact (Nat.not_lt_of_ge hki) (i.isLt.trans_eq h.symm)
    · exact hnj (hP (show j ≤ i by exact hj.trans_le hki) hi)
  · intro hi
    by_contra hn
    exact Nat.find_min hQ hi (Or.inr ⟨i, rfl, hn⟩)

theorem cut_unique {n : ℕ} {l r : Fin (n + 1)}
    (h : ∀ i : Fin n, i.val < l.val ↔ i.val < r.val) : l = r := by
  apply Fin.ext
  apply le_antisymm
  · by_contra! hl
    have hr := r.isLt
    exact (Nat.lt_irrefl r.val) ((h ⟨r.val, by omega⟩).mp hl)
  · by_contra! hr
    have hl := l.isLt
    exact (Nat.lt_irrefl l.val) ((h ⟨l.val, by omega⟩).mpr hr)

theorem ordinalHom_tensor_cover (a b : Aug) (i : Fin (ordinalSize (a ⊗ b))) :
    (∃ j, ordinalHom (inl a b) j = i) ∨ (∃ j, ordinalHom (inr a b) j = i) := by
  have hi : i.val < ordinalSize a + ordinalSize b := by
    simpa only [ordinalSize_tensor] using i.isLt
  by_cases h : i.val < ordinalSize a
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext (ordinalHom_inl ..)⟩
  · refine Or.inr ⟨⟨i.val - ordinalSize a, by omega⟩, Fin.ext ?_⟩
    rw [ordinalHom_inr]
    change ordinalSize a + (i.val - ordinalSize a) = i.val
    omega

def startOrdinal {s : Aug} (l : Fin (ordinalSize s + 1)) : Aug := ordinalOfSize l.val

def endOrdinal {s : Aug} (l : Fin (ordinalSize s + 1)) : Aug :=
  ordinalOfSize (ordinalSize s - l.val)

theorem tensor_start_end {s : Aug} (l : Fin (ordinalSize s + 1)) :
    startOrdinal l ⊗ endOrdinal l = s := by
  apply ordinalSize_injective
  simp only [ordinalSize_tensor, startOrdinal, endOrdinal, ordinalSize_ofSize]
  have := l.isLt
  omega

theorem ordinal_split {s a b : Aug} (f : s ⟶ a ⊗ b) :
    ∃ (l : Fin (ordinalSize s + 1)) (g₁ : startOrdinal l ⟶ a) (g₂ : endOrdinal l ⟶ b),
      f = eqToHom (tensor_start_end l).symm ≫ (g₁ ⊗ₘ g₂) := by
  have hcut := exists_cut (fun i => (ordinalHom f i).val < ordinalSize a)
    (fun i j hij hj => Nat.lt_of_le_of_lt ((ordinalHom f).monotone hij) hj)
  obtain ⟨l, hl⟩ := hcut
  let e : startOrdinal l ⊗ endOrdinal l ⟶ s := eqToHom (tensor_start_end l)
  let m₁ := ordinalHom (inl (startOrdinal l) (endOrdinal l) ≫ e ≫ f)
  let m₂ := ordinalHom (inr (startOrdinal l) (endOrdinal l) ≫ e ≫ f)
  have h₁ (j : Fin (ordinalSize (startOrdinal l))) : (m₁ j).val < ordinalSize a := by
    have hj : j.val < l.val := by simpa only [startOrdinal, ordinalSize_ofSize] using j.isLt
    simpa only [m₁, ordinalHom_comp] using
      (hl (ordinalHom e (ordinalHom (inl _ _) j))).mpr (by
        simpa only [e, ordinalHom_eqToHom, ordinalHom_inl] using hj)
  have h₂ (j : Fin (ordinalSize (endOrdinal l))) : ordinalSize a ≤ (m₂ j).val := by
    apply Nat.le_of_not_gt
    intro hj
    have h := (hl (ordinalHom e (ordinalHom (inr _ _) j))).mp
      (by simpa only [m₂, ordinalHom_comp] using hj)
    have hle : l.val ≤ (ordinalHom e (ordinalHom (inr _ _) j)).val := by
      calc
        l.val ≤ ordinalSize (startOrdinal l) + j.val := by simp [startOrdinal]
        _ = (ordinalHom (inr (startOrdinal l) (endOrdinal l)) j).val :=
          (ordinalHom_inr _ _ _).symm
        _ = _ := (ordinalHom_eqToHom _ _).symm
    exact (Nat.not_lt_of_ge hle) h
  let g₁ : startOrdinal l ⟶ a := ofOrdinalHom
    ⟨fun j => ⟨(m₁ j).val, h₁ j⟩, fun _ _ h => m₁.monotone h⟩
  let g₂ : endOrdinal l ⟶ b := ofOrdinalHom
    ⟨fun j => ⟨(m₂ j).val - ordinalSize a, by
      have : (m₂ j).val < ordinalSize a + ordinalSize b := by
        simpa only [ordinalSize_tensor] using (m₂ j).isLt
      have := h₂ j
      omega⟩, fun _ _ h => Nat.sub_le_sub_right (m₂.monotone h) _⟩
  refine ⟨l, g₁, g₂, ?_⟩
  apply (cancel_epi e).mp
  simp only [e, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  apply tensorObj_hom_ext
  · apply ordinalHom_injective
    apply DFunLike.ext
    intro j
    apply Fin.ext
    change (m₁ j).val = _
    rw [ordinalHom_comp (inl _ _) (g₁ ⊗ₘ g₂), ordinalHom_tensor_left]
    change _ = (ordinalHom g₁ j).val
    simp only [g₁, ordinalHom_ofOrdinalHom]
    rfl
  · apply ordinalHom_injective
    apply DFunLike.ext
    intro j
    apply Fin.ext
    change (m₂ j).val = _
    rw [ordinalHom_comp (inr _ _) (g₁ ⊗ₘ g₂), ordinalHom_tensor_right]
    simp only [g₂, ordinalHom_ofOrdinalHom]
    exact (Nat.add_sub_of_le (h₂ j)).symm

theorem cut_of_factor {s a b : Aug} (l : Fin (ordinalSize s + 1))
    (g₁ : startOrdinal l ⟶ a) (g₂ : endOrdinal l ⟶ b) (i : Fin (ordinalSize s)) :
    (ordinalHom (eqToHom (tensor_start_end l).symm ≫ (g₁ ⊗ₘ g₂)) i).val <
      ordinalSize a ↔ i.val < l.val := by
  let e : s ⟶ startOrdinal l ⊗ endOrdinal l := eqToHom (tensor_start_end l).symm
  change (ordinalHom (e ≫ (g₁ ⊗ₘ g₂)) i).val < _ ↔ _
  rw [ordinalHom_comp]
  rcases ordinalHom_tensor_cover _ _ (ordinalHom e i) with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [← hj, ordinalHom_tensor_left]
    have hv : i.val = j.val := by
      rw [← ordinalHom_eqToHom (tensor_start_end l).symm i, ← hj, ordinalHom_inl]
    rw [hv]
    exact iff_of_true (ordinalHom g₁ j).isLt (by
      simpa only [startOrdinal, ordinalSize_ofSize] using j.isLt)
  · rw [← hj, ordinalHom_tensor_right]
    have hv : i.val = ordinalSize (startOrdinal l) + j.val := by
      rw [← ordinalHom_eqToHom (tensor_start_end l).symm i, ← hj, ordinalHom_inr]
    simp [hv, startOrdinal]

theorem tensorHom_injective {a b c d : Aug} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (h : f ⊗ₘ g = f' ⊗ₘ g') : f = f' ∧ g = g' := by
  constructor <;> apply ordinalHom_injective <;> apply DFunLike.ext <;> intro j <;> apply Fin.ext
  · rw [← ordinalHom_tensor_left f g, h, ordinalHom_tensor_left]
  · apply Nat.add_left_cancel (n := ordinalSize c)
    rw [← ordinalHom_tensor_right f g, h, ordinalHom_tensor_right]

theorem cut_factor_unique {s a b : Aug} {l r : Fin (ordinalSize s + 1)}
    {f₁ : startOrdinal l ⟶ a} {f₂ : endOrdinal l ⟶ b}
    {g₁ : startOrdinal r ⟶ a} {g₂ : endOrdinal r ⟶ b}
    (h : eqToHom (tensor_start_end l).symm ≫ (f₁ ⊗ₘ f₂) =
      eqToHom (tensor_start_end r).symm ≫ (g₁ ⊗ₘ g₂)) :
    ∃ e : l = r, f₁ = eqToHom (congrArg startOrdinal e) ≫ g₁ ∧
      f₂ = eqToHom (congrArg endOrdinal e) ≫ g₂ := by
  have e : l = r := cut_unique (fun i =>
    (cut_of_factor l f₁ f₂ i).symm.trans (by rw [h]; exact cut_of_factor r g₁ g₂ i))
  subst r
  exact ⟨rfl, by simpa using tensorHom_injective ((cancel_epi _).mp h)⟩

abbrev Cuts (s : Augᵒᵖ) := Fin (ordinalSize s.unop + 1)

abbrev cutPair {s : Augᵒᵖ} (l : Cuts s) : Augᵒᵖ × Augᵒᵖ :=
  (op (startOrdinal l), op (endOrdinal l))

abbrev cutArrow {s : Augᵒᵖ} (l : Cuts s) : CostructuredArrow ordinalSum s :=
  CostructuredArrow.mk (Y := cutPair l) ((eqToHom (tensor_start_end l).symm).op :
    ordinalSum.obj (cutPair l) ⟶ s)

theorem cutArrow_exists {s : Augᵒᵖ} (z : CostructuredArrow ordinalSum s) :
    Nonempty (Σ l : Cuts s, z ⟶ cutArrow l) := by
  obtain ⟨l, f, g, h⟩ := ordinal_split z.hom.unop
  refine ⟨⟨l, CostructuredArrow.homMk (f.op, g.op) ?_⟩⟩
  apply Quiver.Hom.unop_inj
  exact h.symm

theorem cutArrow_subsingleton {s : Augᵒᵖ} (z : CostructuredArrow ordinalSum s) :
    Subsingleton (Σ l : Cuts s, z ⟶ cutArrow l) := by
  constructor
  rintro ⟨l, f⟩ ⟨r, g⟩
  have hf := congrArg Quiver.Hom.unop (CostructuredArrow.w f)
  have hg := congrArg Quiver.Hom.unop (CostructuredArrow.w g)
  change eqToHom (tensor_start_end l).symm ≫ (f.left.1.unop ⊗ₘ f.left.2.unop) =
    z.hom.unop at hf
  change eqToHom (tensor_start_end r).symm ≫ (g.left.1.unop ⊗ₘ g.left.2.unop) =
    z.hom.unop at hg
  obtain ⟨h, h₁, h₂⟩ := cut_factor_unique (hf.trans hg.symm)
  subst r
  congr 1
  apply CostructuredArrow.hom_ext
  exact Prod.ext (Quiver.Hom.unop_inj (by simpa using h₁))
    (Quiver.Hom.unop_inj (by simpa using h₂))

noncomputable def chosenCut {s : Augᵒᵖ} (z : CostructuredArrow ordinalSum s) :
    Σ l : Cuts s, z ⟶ cutArrow l := (cutArrow_exists z).some

noncomputable def cutCocone {s : Augᵒᵖ} (F : (Augᵒᵖ × Augᵒᵖ) ⥤ Type u) :
    Cocone (CostructuredArrow.proj ordinalSum s ⋙ F) where
  pt := Σ l : Cuts s, F.obj (cutPair l)
  ι :=
    { app := fun z => ↾fun x => ⟨(chosenCut z).1, F.map (chosenCut z).2.left x⟩
      naturality := by
        intro a b h
        apply ConcreteCategory.hom_ext
        intro x
        have eq := (cutArrow_subsingleton a).elim
          (⟨(chosenCut b).1, h ≫ (chosenCut b).2⟩ : Σ l : Cuts s, a ⟶ cutArrow l)
          (chosenCut a)
        change (⟨(chosenCut b).1, F.map (chosenCut b).2.left (F.map h.left x)⟩ : Σ l : Cuts s,
          F.obj (cutPair l)) = ⟨(chosenCut a).1, F.map (chosenCut a).2.left x⟩
        have h' := congrArg (fun c : Σ l : Cuts s, a ⟶ cutArrow l =>
          (⟨c.1, F.map c.2.left x⟩ : Σ l : Cuts s, F.obj (cutPair l))) eq
        simp only [CostructuredArrow.comp_left, Functor.map_comp] at h'
        exact h' }

theorem cutCocone_inclusion {s : Augᵒᵖ} (F : (Augᵒᵖ × Augᵒᵖ) ⥤ Type u)
    (l : Cuts s) (x : F.obj (cutPair l)) :
    (cutCocone F).ι.app (cutArrow l) x = ⟨l, x⟩ := by
  have eq := (cutArrow_subsingleton (cutArrow l)).elim (chosenCut (cutArrow l)) ⟨l, 𝟙 _⟩
  change (⟨(chosenCut (cutArrow l)).1, F.map (chosenCut (cutArrow l)).2.left x⟩ :
    Σ l : Cuts s, F.obj (cutPair l)) = ⟨l, x⟩
  simpa using congrArg (fun c : Σ k : Cuts s, cutArrow l ⟶ cutArrow k =>
    (⟨c.1, F.map c.2.left x⟩ : Σ l : Cuts s, F.obj (cutPair l))) eq

noncomputable def cutCocone_isColimit {s : Augᵒᵖ} (F : (Augᵒᵖ × Augᵒᵖ) ⥤ Type u) :
    IsColimit (cutCocone (s := s) F) where
  desc c := ↾fun z => c.ι.app (cutArrow z.1) z.2
  fac c z := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (c.w (chosenCut z).2) x
  uniq c m hm := by
    apply ConcreteCategory.hom_ext
    rintro ⟨l, x⟩
    change m ⟨l, x⟩ = c.ι.app (cutArrow l) x
    rw [← cutCocone_inclusion F l x]
    exact ConcreteCategory.congr_hom (hm (cutArrow l)) x

noncomputable def joinColimit (X Y : SSet.{u}) (s : Augᵒᵖ) :
    (Functor.LeftExtension.mk (ordinalSum.lan.obj (external X Y))
      (joinUnit X Y)).IsPointwiseLeftKanExtensionAt s :=
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ (joinUnit X Y) s

noncomputable def joinObjIso (X Y : SSet.{u}) (s : Augᵒᵖ) :
    (ordinalSum.lan.obj (external X Y)).obj s ≅ Σ l : Cuts s, (external X Y).obj (cutPair l) :=
  (joinColimit X Y s).coconePointUniqueUpToIso (cutCocone_isColimit _)

theorem joinObjIso_hom_apply (X Y : SSet.{u}) {s : Augᵒᵖ} (l : Cuts s)
    (x : (external X Y).obj (cutPair l)) :
    (joinObjIso X Y s).hom (((joinUnit X Y).app (cutPair l) ≫
      (ordinalSum.lan.obj (external X Y)).map (cutArrow l).hom) x) = ⟨l, x⟩ := by
  have e := (joinColimit X Y s).comp_coconePointUniqueUpToIso_hom
    (cutCocone_isColimit _) (cutArrow l)
  rw [← cutCocone_inclusion (external X Y) l x]
  exact ConcreteCategory.congr_hom e x

noncomputable def joinCut (X Y : SSet.{u}) {s : Augᵒᵖ} (l : Cuts s) :
    (external X Y).obj (cutPair l) ⟶ (ordinalSum.lan.obj (external X Y)).obj s :=
  (joinUnit X Y).app (cutPair l) ≫ (ordinalSum.lan.obj (external X Y)).map (cutArrow l).hom

theorem joinCut_natural {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    {s : Augᵒᵖ} (l : Cuts s) :
    joinCut X Y l ≫ (ordinalSum.lan.map (externalMap f g)).app s =
      (externalMap f g).app (cutPair l) ≫ joinCut X' Y' l := by
  unfold joinCut
  rw [Category.assoc, NatTrans.naturality, ← Category.assoc]
  have e := congr_app (ordinalSum.lanUnit.naturality (externalMap f g)) (cutPair l)
  rw [NatTrans.comp_app, NatTrans.comp_app] at e
  change (externalMap f g).app (cutPair l) ≫ (joinUnit X' Y').app (cutPair l) =
    (joinUnit X Y).app (cutPair l) ≫ (ordinalSum.lan.map (externalMap f g)).app
      (ordinalSum.obj (cutPair l)) at e
  rw [← e, Category.assoc]

theorem joinCut_eq_inv (X Y : SSet.{u}) {s : Augᵒᵖ} (l : Cuts s)
    (x : (external X Y).obj (cutPair l)) :
    joinCut X Y l x = (joinObjIso X Y s).inv ⟨l, x⟩ := by
  have h := joinObjIso_hom_apply X Y l x
  exact (Iso.toEquiv (joinObjIso X Y s)).eq_symm_apply.mpr h

theorem joinObjIso_map {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    {s : Augᵒᵖ} (l : Cuts s) (x : (external X Y).obj (cutPair l)) :
    (joinObjIso X' Y' s).hom ((ordinalSum.lan.map (externalMap f g)).app s
        ((joinObjIso X Y s).inv ⟨l, x⟩)) =
      ⟨l, (externalMap f g).app (cutPair l) x⟩ := by
  rw [← joinCut_eq_inv]
  have h := ConcreteCategory.congr_hom (joinCut_natural f g l) x
  change (ordinalSum.lan.map (externalMap f g)).app s (joinCut X Y l x) =
    joinCut X' Y' l ((externalMap f g).app (cutPair l) x) at h
  rw [h]
  exact joinObjIso_hom_apply _ _ _ _

theorem augmentMap_injective {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (a : Augᵒᵖ) :
    Function.Injective ((augmentMap f).app a) := by
  rintro x y h
  obtain ⟨a⟩ := a
  cases a with
  | star => exact PUnit.ext _ _
  | of a =>
    exact (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).mp inferInstance (op a)) h

theorem joinMap_mono {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    [Mono f] [Mono g] : Mono (joinMap f g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  let s := simplexInclusion.obj d
  let e := Iso.toEquiv (joinObjIso X Y s)
  intro x y h
  obtain ⟨⟨l, a⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨r, b⟩, rfl⟩ := e.symm.surjective y
  have he := congrArg ((joinObjIso X' Y' s).hom) h
  change (joinObjIso X' Y' s).hom ((ordinalSum.lan.map (externalMap f g)).app s
    ((joinObjIso X Y s).inv ⟨l, a⟩)) =
      (joinObjIso X' Y' s).hom ((ordinalSum.lan.map (externalMap f g)).app s
        ((joinObjIso X Y s).inv ⟨r, b⟩)) at he
  rw [joinObjIso_map, joinObjIso_map] at he
  obtain rfl : l = r := congrArg Sigma.fst he
  have hab := (Sigma.mk.inj_iff.mp he).2.eq
  have e₁ := augmentMap_injective f (cutPair l).1 (congrArg Prod.fst hab)
  have e₂ := augmentMap_injective g (cutPair l).2 (congrArg Prod.snd hab)
  obtain rfl : a = b := Prod.ext e₁ e₂
  rfl

theorem joinInr_mono (X Y : SSet.{u}) : Mono (joinInr X Y) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  rw [mono_iff_injective]
  intro x y h
  obtain ⟨d⟩ := d
  let l : Cuts (op (.of ⦋d⦌ : Aug)) := 0
  have hx (z : Y.obj (op ⦋d⦌)) :
      (joinInr X Y).app (op ⦋d⦌) z = joinCut X Y l (PUnit.unit, z) := by
    have he : (cutArrow l).hom = 𝟙 (op (.of ⦋d⦌ : Aug)) := by
      have eq : (tensor_start_end l).symm = (rfl : (.of ⦋d⦌ : Aug) = .of ⦋d⦌) :=
        Subsingleton.elim _ _
      exact congrArg (fun p : (.of ⦋d⦌ : Aug) = .of ⦋d⦌ => (eqToHom p).op) eq
    have hmap := (ordinalSum.lan.obj (external X Y)).map_id (op (.of ⦋d⦌ : Aug))
    have em := congrArg (fun k : op (.of ⦋d⦌ : Aug) ⟶ op (.of ⦋d⦌ : Aug) =>
      (ordinalSum.lan.obj (external X Y)).map k) he
    exact (congrArg (fun k => k ((joinUnit X Y).app (cutPair l) (PUnit.unit, z)))
      (em.trans hmap)).symm
  have hx' : (joinInr X Y).app (op ⦋d⦌) x =
      (joinObjIso X Y (op (.of ⦋d⦌ : Aug))).inv ⟨l, PUnit.unit, x⟩ :=
    (hx x).trans (joinCut_eq_inv X Y l _)
  have hy' : (joinInr X Y).app (op ⦋d⦌) y =
      (joinObjIso X Y (op (.of ⦋d⦌ : Aug))).inv ⟨l, PUnit.unit, y⟩ :=
    (hx y).trans (joinCut_eq_inv X Y l _)
  have ee := (Iso.toEquiv (joinObjIso X Y (op (.of ⦋d⦌ : Aug))).symm).injective
    (hx'.symm.trans (h.trans hy'))
  exact congrArg Prod.snd (Sigma.mk.inj_iff.mp ee).2.eq

def augmentStdEquiv (a : Aug) (n : SimplexCategory) :
    (augment (SSet.stdSimplex.{u}.obj n)).obj (op a) ≃ (a ⟶ .of n) := by
  cases a with
  | star =>
    exact
      { toFun := fun _ => WithInitial.starInitial.to _
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => PUnit.ext _ _
        right_inv := fun f => WithInitial.starInitial.hom_ext _ f }
  | of a => exact SSet.stdSimplex.objEquiv

def joinStdFactor {s : Augᵒᵖ} (m n : SimplexCategory)
    (z : Σ l : Cuts s, (external (SSet.stdSimplex.{u}.obj m) (SSet.stdSimplex.{u}.obj n)).obj
      (cutPair l)) : s.unop ⟶ (.of m : Aug) ⊗ (.of n : Aug) :=
  eqToHom (tensor_start_end z.1).symm ≫
    (augmentStdEquiv _ _ z.2.1 ⊗ₘ augmentStdEquiv _ _ z.2.2)

theorem joinStdFactor_bijective (s : Augᵒᵖ) (m n : SimplexCategory) :
    Function.Bijective (joinStdFactor.{u} (s := s) m n) := by
  constructor
  · rintro ⟨l, x, y⟩ ⟨r, x', y'⟩ h
    obtain ⟨e, h₁, h₂⟩ := cut_factor_unique h
    change l = r at e
    subst r
    dsimp only at h₁ h₂
    simp only [eqToHom_refl, Category.id_comp] at h₁ h₂
    rw [(augmentStdEquiv _ _).injective h₁, (augmentStdEquiv _ _).injective h₂]
  · intro f
    obtain ⟨l, g₁, g₂, h⟩ := ordinal_split f
    refine ⟨⟨l, (augmentStdEquiv _ _).symm g₁, (augmentStdEquiv _ _).symm g₂⟩, ?_⟩
    simpa only [joinStdFactor, Equiv.apply_symm_apply] using h.symm

noncomputable def joinStdObjEquiv (d m n : ℕ) :
    (join Δ[m] Δ[n]).obj (op ⦋d⦌) ≃ (Δ[m + n + 1] : SSet.{u}).obj (op ⦋d⦌) :=
  (Iso.toEquiv (joinObjIso Δ[m] Δ[n] (op (.of ⦋d⦌ : Aug)))).trans
    ((Equiv.ofBijective _ (joinStdFactor_bijective (op (.of ⦋d⦌ : Aug)) ⦋m⦌ ⦋n⦌)).trans
      SSet.stdSimplex.objEquiv.symm)

theorem augmentStdEquiv_map {a b : Aug} (n : SimplexCategory) (h : b ⟶ a)
    (x : (augment (SSet.stdSimplex.{u}.obj n)).obj (op a)) :
    augmentStdEquiv b n ((augment (SSet.stdSimplex.obj n)).map h.op x) =
      h ≫ augmentStdEquiv a n x := by
  cases b with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of b =>
    cases a with
    | star => exact (WithInitial.false_of_to_star h).elim
    | of a => rfl

def joinStdAux (m n : ℕ) :
    external (Δ[m] : SSet.{u}) Δ[n] ⟶ ordinalSum ⋙ augment Δ[m + n + 1] where
  app a := ↾fun z => (augmentStdEquiv (ordinalSum.obj a).unop ⦋m + n + 1⦌).symm
    (augmentStdEquiv a.1.unop ⦋m⦌ z.1 ⊗ₘ augmentStdEquiv a.2.unop ⦋n⦌ z.2)
  naturality := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h, k⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    apply (augmentStdEquiv _ _).injective
    change (augmentStdEquiv _ _)
      ((augmentStdEquiv _ _).symm
        (augmentStdEquiv _ _ ((augment Δ[m]).map h x) ⊗ₘ
         augmentStdEquiv _ _ ((augment Δ[n]).map k y))) =
      augmentStdEquiv _ _ ((augment Δ[m + n + 1]).map
        ((h.unop ⊗ₘ k.unop).op) ((augmentStdEquiv _ _).symm
          (augmentStdEquiv _ _ x ⊗ₘ augmentStdEquiv _ _ y)))
    change a ⟶ a' at h
    change b ⟶ b' at k
    change (augment (Δ[m] : SSet.{u})).obj a at x
    change (augment (Δ[n] : SSet.{u})).obj b at y
    erw [Equiv.apply_symm_apply,
      augmentStdEquiv_map ⦋m + n + 1⦌ (h.unop ⊗ₘ k.unop),
      Equiv.apply_symm_apply, augmentStdEquiv_map ⦋m⦌ h.unop,
      augmentStdEquiv_map ⦋n⦌ k.unop]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

noncomputable def joinStdMap (m n : ℕ) : join Δ[m] Δ[n] ⟶ (Δ[m + n + 1] : SSet.{u}) :=
  Functor.whiskerLeft simplexInclusion
    (((ordinalSum.lanAdjunction (Type u)).homEquiv _ _).symm (joinStdAux m n))
open MorphismProperty

theorem range_joinMap_cut {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    {d : SimplexCategoryᵒᵖ} (l : Cuts (simplexInclusion.obj d))
    (x : (augment X').obj (cutPair l).1) (y : (augment Y').obj (cutPair l).2) :
    joinCut X' Y' l (x, y) ∈ (SSet.Subcomplex.range (joinMap f g)).obj d ↔
      x ∈ Set.range ((augmentMap f).app (cutPair l).1) ∧
      y ∈ Set.range ((augmentMap g).app (cutPair l).2) := by
  let s := simplexInclusion.obj d
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨r, a, b⟩, rfl⟩ := (Iso.toEquiv (joinObjIso X Y s)).symm.surjective z
    have hz' := congrArg (fun t => (joinObjIso X' Y' s).hom t) hz
    change (joinObjIso X' Y' s).hom ((ordinalSum.lan.map (externalMap f g)).app s
      ((joinObjIso X Y s).inv ⟨r, a, b⟩)) =
        (joinObjIso X' Y' s).hom (joinCut X' Y' l (x, y)) at hz'
    erw [joinObjIso_map f g r (a, b), joinObjIso_hom_apply] at hz'
    obtain rfl : r = l := congrArg Sigma.fst hz'
    have ee := (Sigma.mk.inj_iff.mp hz').2.eq
    exact ⟨⟨a, congrArg Prod.fst ee⟩, ⟨b, congrArg Prod.snd ee⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    let z : (external X Y).obj (cutPair l) := (a, b)
    refine ⟨joinCut X Y l z, ?_⟩
    exact ConcreteCategory.congr_hom (joinCut_natural f g l) z

theorem augmentMap_id_range (X : SSet.{u}) (a : Augᵒᵖ) :
    Set.range ((augmentMap (𝟙 X)).app a) = Set.univ := by
  obtain ⟨a⟩ := a
  cases a <;> exact Set.range_id

theorem joinRange_inf {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    SSet.Subcomplex.range (joinMap A.ι (𝟙 Y)) ⊓ SSet.Subcomplex.range (joinMap (𝟙 X) B.ι) =
      SSet.Subcomplex.range (joinMap A.ι B.ι) := by
  ext d z
  let s := simplexInclusion.obj d
  obtain ⟨⟨l, x, y⟩, rfl⟩ := (Iso.toEquiv (joinObjIso X Y s)).symm.surjective z
  change _ ∈ _ ↔ _ ∈ _
  erw [← joinCut_eq_inv X Y l (x, y)]
  change (_ ∈ (SSet.Subcomplex.range (joinMap A.ι (𝟙 Y))).obj d ∧
    _ ∈ (SSet.Subcomplex.range (joinMap (𝟙 X) B.ι)).obj d) ↔
    _ ∈ (SSet.Subcomplex.range (joinMap A.ι B.ι)).obj d
  erw [range_joinMap_cut A.ι (𝟙 Y) l x y, range_joinMap_cut (𝟙 X) B.ι l x y,
    range_joinMap_cut A.ι B.ι l x y, augmentMap_id_range, augmentMap_id_range]
  simp

theorem joinStd_cut (m n : ℕ) {d : SimplexCategoryᵒᵖ}
    (l : Cuts (simplexInclusion.obj d))
    (z : (external (Δ[m] : SSet.{u}) Δ[n]).obj (cutPair l)) :
    (joinStdMap.{u} m n).app d (joinCut Δ[m] Δ[n] l z) =
      (augmentStdEquiv (.of d.unop) ⦋m + n + 1⦌).symm
        (joinStdFactor (s := simplexInclusion.obj d) ⦋m⦌ ⦋n⦌ ⟨l, z⟩) := by
  let F := ((ordinalSum.lanAdjunction (Type u)).homEquiv _ _).symm (joinStdAux.{u} m n)
  have he : joinUnit (Δ[m] : SSet.{u}) Δ[n] ≫ Functor.whiskerLeft ordinalSum F =
      joinStdAux m n := ((ordinalSum.lanAdjunction (Type u)).homEquiv _ _).apply_symm_apply _
  have hn := ConcreteCategory.congr_hom (F.naturality (cutArrow l).hom)
    ((joinUnit (Δ[m] : SSet.{u}) Δ[n]).app (cutPair l) z)
  have h := ConcreteCategory.congr_hom (congr_app he (cutPair l)) z
  change F.app _ ((ordinalSum.lan.obj (external (Δ[m] : SSet.{u}) Δ[n])).map
    (cutArrow l).hom ((joinUnit Δ[m] Δ[n]).app (cutPair l) z)) = _ at hn
  change F.app _ ((ordinalSum.lan.obj (external (Δ[m] : SSet.{u}) Δ[n])).map
    (cutArrow l).hom ((joinUnit Δ[m] Δ[n]).app (cutPair l) z)) = _
  erw [hn]
  change (augment _).map (eqToHom (tensor_start_end l).symm).op
    (F.app _ ((joinUnit Δ[m] Δ[n]).app (cutPair l) z)) = _
  change F.app _ ((joinUnit Δ[m] Δ[n]).app (cutPair l) z) = _ at h
  erw [h]
  apply (augmentStdEquiv (.of d.unop) ⦋m + n + 1⦌).injective
  erw [augmentStdEquiv_map, Equiv.apply_symm_apply]
  rfl

theorem joinStd_isIso (m n : ℕ) : IsIso (joinStdMap.{u} m n) := by
  suffices ∀ d, IsIso ((joinStdMap.{u} m n).app d) by exact NatIso.isIso_of_isIso_app _
  rintro ⟨⟨d⟩⟩
  rw [isIso_iff_bijective]
  let e := joinStdObjEquiv.{u} d m n
  convert e.bijective using 1
  funext x
  obtain ⟨⟨l, z⟩, rfl⟩ :=
    (Iso.toEquiv (joinObjIso (Δ[m] : SSet.{u}) Δ[n] (op (.of ⦋d⦌ : Aug)))).symm.surjective x
  change (joinStdMap m n).app (op ⦋d⦌) ((joinObjIso _ _ _).inv ⟨l, z⟩) = _
  erw [← joinCut_eq_inv (Δ[m] : SSet.{u}) Δ[n] l z, joinStd_cut m n l z]
  change _ = SSet.stdSimplex.objEquiv.symm (joinStdFactor _ _
    ((joinObjIso _ _ _).hom ((joinObjIso _ _ _).inv ⟨l, z⟩)))
  rw [show (joinObjIso (Δ[m] : SSet.{u}) Δ[n] _).hom
      ((joinObjIso (Δ[m] : SSet.{u}) Δ[n] _).inv ⟨l, z⟩) = ⟨l, z⟩ from
    (Iso.toEquiv (joinObjIso (Δ[m] : SSet.{u}) Δ[n] _)).apply_symm_apply ⟨l, z⟩]
  rfl

abbrev misses {a b : Aug} (f : a ⟶ b) (i : Fin (ordinalSize b)) : Prop :=
  i ∉ Set.range (ordinalHom f)

theorem misses_eqToHom {a b c : Aug} (h : a = b) (f : b ⟶ c) (i : Fin (ordinalSize c)) :
    misses (eqToHom h ≫ f) i ↔ misses f i := by subst b; simp

theorem misses_tensor_left {a b c d : Aug} (f : a ⟶ c) (g : b ⟶ d)
    (i : Fin (ordinalSize c)) :
    misses (f ⊗ₘ g) (ordinalHom (inl c d) i) ↔ misses f i := by
  constructor
  · intro h ⟨j, hj⟩
    apply h
    refine ⟨ordinalHom (inl a b) j, Fin.ext ?_⟩
    rw [ordinalHom_tensor_left, ordinalHom_inl, hj]
  · intro h ⟨j, hj⟩
    rcases ordinalHom_tensor_cover a b j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · apply h
      refine ⟨j, Fin.ext ?_⟩
      simpa only [ordinalHom_tensor_left, ordinalHom_inl] using congrArg Fin.val hj
    · have e := congrArg Fin.val hj
      rw [ordinalHom_tensor_right, ordinalHom_inl] at e
      omega

theorem misses_tensor_right {a b c d : Aug} (f : a ⟶ c) (g : b ⟶ d)
    (i : Fin (ordinalSize d)) :
    misses (f ⊗ₘ g) (ordinalHom (inr c d) i) ↔ misses g i := by
  constructor
  · intro h ⟨j, hj⟩
    apply h
    refine ⟨ordinalHom (inr a b) j, Fin.ext ?_⟩
    rw [ordinalHom_tensor_right, ordinalHom_inr, hj]
  · intro h ⟨j, hj⟩
    rcases ordinalHom_tensor_cover a b j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have e := congrArg Fin.val hj
      rw [ordinalHom_tensor_left, ordinalHom_inr] at e
      have := (ordinalHom f j).isLt
      omega
    · apply h
      refine ⟨j, Fin.ext ?_⟩
      have e := congrArg Fin.val hj
      rw [ordinalHom_tensor_right, ordinalHom_inr] at e
      omega

theorem augmentHorn_range (m : ℕ) (k : Fin (m + 1)) (hk : 0 < k) (a : Aug)
    (x : (augment (Δ[m] : SSet.{u})).obj (op a)) :
    x ∈ Set.range ((augmentMap Λ[m, k].ι).app (op a)) ↔
      ∃ i : Fin (m + 1), i ≠ k ∧ misses (augmentStdEquiv a ⦋m⦌ x) i := by
  cases a with
  | star =>
    cases x
    constructor
    · intro _
      exact ⟨0, ne_of_lt hk, fun ⟨j, _⟩ => j.elim0⟩
    · intro _
      exact ⟨PUnit.unit, rfl⟩
  | of a =>
    obtain ⟨d⟩ := a
    change (∃ y : (Λ[m, k] : SSet).obj (op ⦋d⦌), y.val = x) ↔ _
    have h := SSet.mem_horn_iff_notMem_range x k
    simp only [exists_prop] at h
    exact ⟨fun ⟨y, hy⟩ => h.mp (hy ▸ y.property), fun hy => ⟨⟨x, h.mpr hy⟩, rfl⟩⟩

theorem augmentBoundary_range (n : ℕ) (b : Aug)
    (y : (augment (Δ[n] : SSet.{u})).obj (op b)) :
    y ∈ Set.range ((augmentMap (∂Δ[n] : SSet.Subcomplex Δ[n]).ι).app (op b)) ↔
      ∃ i : Fin (n + 1), misses (augmentStdEquiv b ⦋n⦌ y) i := by
  cases b with
  | star =>
    cases y
    exact ⟨fun _ => ⟨0, fun ⟨j, _⟩ => j.elim0⟩, fun _ => ⟨PUnit.unit, rfl⟩⟩
  | of b =>
    obtain ⟨d⟩ := b
    change (∃ z : (∂Δ[n] : SSet).obj (op ⦋d⦌), z.val = y) ↔ _
    exact ⟨fun ⟨z, hz⟩ => (SSet.mem_boundary_iff_notMem_range y).mp (hz ▸ z.property),
      fun h => ⟨⟨y, (SSet.mem_boundary_iff_notMem_range y).mpr h⟩, rfl⟩⟩

theorem leftIndex_ne_right (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ordinalHom (inl (.of ⦋m⦌) (.of ⦋n⦌)) i ≠
      ordinalHom (inr (.of ⦋m⦌) (.of ⦋n⦌)) j := by
  intro h
  have e := congrArg Fin.val h
  erw [ordinalHom_inl (.of ⦋m⦌) (.of ⦋n⦌) i,
    ordinalHom_inr (.of ⦋m⦌) (.of ⦋n⦌) j] at e
  have hi := i.isLt
  change i.val = m + 1 + j.val at e
  omega

theorem joinRange_sup (m n : ℕ) (k : Fin (m + 1)) (hk : 0 < k) :
    SSet.Subcomplex.range (joinMap Λ[m, k].ι (𝟙 (Δ[n] : SSet.{u}))) ⊔
      SSet.Subcomplex.range (joinMap (𝟙 (Δ[m] : SSet.{u})) (∂Δ[n] : SSet.Subcomplex Δ[n]).ι) =
    (Λ[m + n + 1, ordinalHom (inl (.of ⦋m⦌) (.of ⦋n⦌)) k]).preimage (joinStdMap m n) := by
  ext d z
  obtain ⟨⟨d⟩⟩ := d
  let s := simplexInclusion.obj (op ⦋d⦌)
  obtain ⟨⟨l, x, y⟩, rfl⟩ :=
    (Iso.toEquiv (joinObjIso (Δ[m] : SSet.{u}) Δ[n] s)).symm.surjective z
  change _ ∈ _ ↔ _ ∈ _
  erw [← joinCut_eq_inv (Δ[m] : SSet.{u}) Δ[n] l (x, y)]
  change (_ ∈ (SSet.Subcomplex.range (joinMap Λ[m, k].ι (𝟙 (Δ[n] : SSet.{u})))).obj _ ∨
    _ ∈ (SSet.Subcomplex.range (joinMap (𝟙 (Δ[m] : SSet.{u})) (∂Δ[n] : SSet.Subcomplex Δ[n]).ι)).obj _) ↔
    (joinStdMap m n).app _ _ ∈ (Λ[_, _]).obj _
  erw [range_joinMap_cut Λ[m, k].ι (𝟙 (Δ[n] : SSet.{u})) l x y,
    range_joinMap_cut (𝟙 (Δ[m] : SSet.{u})) (∂Δ[n] : SSet.Subcomplex Δ[n]).ι l x y,
    augmentMap_id_range, augmentMap_id_range, joinStd_cut m n l (x, y),
    SSet.mem_horn_iff_notMem_range, augmentHorn_range m k hk, augmentBoundary_range]
  simp only [Set.mem_univ, and_true, true_and, exists_prop]
  let L := inl (.of ⦋m⦌) (.of ⦋n⦌)
  let R := inr (.of ⦋m⦌) (.of ⦋n⦌)
  let f := augmentStdEquiv (cutPair l).1.unop ⦋m⦌ x
  let g := augmentStdEquiv (cutPair l).2.unop ⦋n⦌ y
  change ((∃ i, i ≠ k ∧ misses f i) ∨ ∃ i, misses g i) ↔
    ∃ i, i ≠ ordinalHom L k ∧ misses (eqToHom (tensor_start_end l).symm ≫ (f ⊗ₘ g)) i
  simp only [misses_eqToHom]
  have hL : Function.Injective (ordinalHom L) := by
    intro j j' h
    apply Fin.ext
    have e := congrArg Fin.val h
    change (ordinalHom (inl (.of ⦋m⦌) (.of ⦋n⦌)) j).val =
      (ordinalHom (inl (.of ⦋m⦌) (.of ⦋n⦌)) j').val at e
    erw [ordinalHom_inl, ordinalHom_inl] at e
    exact e
  constructor
  · rintro (⟨i, hi, hm⟩ | ⟨i, hm⟩)
    · exact ⟨ordinalHom L i, fun e => hi (hL e), (misses_tensor_left f g i).2 hm⟩
    · exact ⟨ordinalHom R i, Ne.symm (leftIndex_ne_right m n k i), (misses_tensor_right f g i).2 hm⟩
  · rintro ⟨i, hi, hm⟩
    rcases ordinalHom_tensor_cover (.of ⦋m⦌) (.of ⦋n⦌) i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, fun e => hi (congrArg (ordinalHom L) e), (misses_tensor_left f g i).1 hm⟩
    · exact Or.inr ⟨i, (misses_tensor_right f g i).1 hm⟩

def JoinExtension {A B X Y C D : SSet.{u}} (j : A ⟶ B) (i : X ⟶ Y) (p : C ⟶ D) :
    Prop :=
  ∀ (a : join A Y ⟶ C) (b : join B X ⟶ C) (d : join B Y ⟶ D),
    joinMap (𝟙 A) i ≫ a = joinMap j (𝟙 X) ≫ b →
    a ≫ p = joinMap j (𝟙 Y) ≫ d →
    b ≫ p = joinMap (𝟙 B) i ≫ d →
    ∃ l : join B Y ⟶ C,
      joinMap j (𝟙 Y) ≫ l = a ∧ joinMap (𝟙 B) i ≫ l = b ∧ l ≫ p = d

noncomputable def subcomplexPreimageIso {X Y : SSet.{u}} (S : Y.Subcomplex)
    (f : X ⟶ Y) [IsIso f] : ((S.preimage f : X.Subcomplex) : SSet) ≅ (S : SSet) where
  hom := SSet.Subcomplex.lift ((S.preimage f).ι ≫ f) (by
    rintro a y ⟨z, rfl⟩
    exact z.property)
  inv := SSet.Subcomplex.lift (S.ι ≫ inv f) (by
    rintro a y ⟨z, rfl⟩
    change f.app a ((S.ι ≫ inv f).app a z) ∈ S.obj a
    have e := ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id_assoc f (𝟙 Y)) a) z.val
    change f.app a ((inv f).app a z.val) = z.val at e
    change f.app a ((inv f).app a z.val) ∈ S.obj a
    rw [e]
    exact z.property)
  hom_inv_id := by
    rw [← cancel_mono (S.preimage f).ι]
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro z
    change (inv f).app a (f.app a z.val) = z.val
    exact ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id f) a) z.val
  inv_hom_id := by
    rw [← cancel_mono S.ι]
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro z
    change f.app a ((inv f).app a z.val) = z.val
    exact ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id f) a) z.val

theorem joinUnion_pushout {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    let l := joinMap A.ι (𝟙 Y)
    let r := joinMap (𝟙 X) B.ι
    let L := SSet.Subcomplex.range l
    let R := SSet.Subcomplex.range r
    IsPushout (joinMap (𝟙 (A : SSet)) B.ι) (joinMap A.ι (𝟙 (B : SSet)))
      (SSet.Subcomplex.lift l le_sup_left : join A Y ⟶ (L ⊔ R : (join X Y).Subcomplex))
      (SSet.Subcomplex.lift r le_sup_right) := by
  dsimp only
  let l := joinMap A.ι (𝟙 Y)
  let r := joinMap (𝟙 X) B.ι
  let t := joinMap A.ι B.ι
  let L := SSet.Subcomplex.range l
  let R := SSet.Subcomplex.range r
  let T := SSet.Subcomplex.range t
  haveI : Mono l := joinMap_mono _ _
  haveI : Mono r := joinMap_mono _ _
  haveI : Mono t := joinMap_mono _ _
  have sq : SSet.Subcomplex.BicartSq T L R (L ⊔ R) :=
    ⟨rfl, joinRange_inf A B⟩
  refine sq.isPushout.of_iso' (asIso (SSet.Subcomplex.toRange t))
    (asIso (SSet.Subcomplex.toRange l)) (asIso (SSet.Subcomplex.toRange r)) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono L.ι]
    change t = joinMap (𝟙 (A : SSet)) B.ι ≫ l
    rw [← joinMap_comp, Category.id_comp, Category.comp_id]
  · rw [← cancel_mono R.ι]
    change t = joinMap A.ι (𝟙 (B : SSet)) ≫ r
    rw [← joinMap_comp, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl

theorem joinExtension_boundary {C D : SSet.{u}} (p : C ⟶ D) [SSet.InnerFibration p]
    (m n : ℕ) (k : Fin (m + 1)) (hk : 0 < k) :
    JoinExtension Λ[m, k].ι (∂Δ[n] : SSet.Subcomplex Δ[n]).ι p := by
  intro a b d h₁ h₂ h₃
  let j := Λ[m, k].ι
  let i := (∂Δ[n] : SSet.Subcomplex (Δ[n] : SSet.{u})).ι
  let l := joinMap j (𝟙 (Δ[n] : SSet.{u}))
  let r := joinMap (𝟙 (Δ[m] : SSet.{u})) i
  let U := SSet.Subcomplex.range l ⊔ SSet.Subcomplex.range r
  let sl : join _ _ ⟶ (U : SSet) := SSet.Subcomplex.lift l le_sup_left
  let sr : join _ _ ⟶ (U : SSet) := SSet.Subcomplex.lift r le_sup_right
  have po : IsPushout _ _ sl sr := joinUnion_pushout Λ[m, k] (∂Δ[n])
  let t := po.desc a b h₁
  let v : Fin (m + n + 2) := ordinalHom (inl (.of ⦋m⦌) (.of ⦋n⦌)) k
  letI : IsIso (joinStdMap.{u} m n) := joinStd_isIso m n
  let iso : (U : SSet) ≅ (Λ[m + n + 1, v] : SSet) :=
    SSet.Subcomplex.eqToIso (joinRange_sup m n k hk) ≪≫
      subcomplexPreimageIso Λ[m + n + 1, v] (joinStdMap m n)
  have hv : v.val = k.val := ordinalHom_inl (.of ⦋m⦌) (.of ⦋n⦌) k
  have h₀ : 0 < v := by
    change 0 < v.val
    have : 0 < k.val := hk
    omega
  have hlast : v < Fin.last _ := by
    change v.val < m + n + 1
    have := k.isLt
    omega
  have harrow : CategoryTheory.Arrow.mk U.ι ≅ CategoryTheory.Arrow.mk
      (Λ[m + n + 1, v].ι : (Λ[m + n + 1, v] : SSet) ⟶ _) :=
    CategoryTheory.Arrow.isoMk iso (asIso (joinStdMap m n)) (by rfl)
  letI : HasLiftingProperty U.ι p := (HasLiftingProperty.iff_of_arrow_iso_left harrow p).2
    (SSet.mem_innerFibrations p _ (SSet.horn_ι_mem_innerHornInclusions h₀ hlast))
  have sq : CommSq t U.ι p d := by
    constructor
    apply po.hom_ext
    · simpa only [Category.assoc, t, IsPushout.inl_desc_assoc, sl, SSet.Subcomplex.lift_ι_assoc] using h₂
    · simpa only [Category.assoc, t, IsPushout.inr_desc_assoc, sr, SSet.Subcomplex.lift_ι_assoc] using h₃
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · change (sl ≫ U.ι) ≫ sq.lift = a
    rw [Category.assoc, sq.fac_left]
    exact po.inl_desc _ _ _
  · change (sr ≫ U.ι) ≫ sq.lift = b
    rw [Category.assoc, sq.fac_left]
    exact po.inr_desc _ _ _

noncomputable abbrev AugJoinTarget (C : SSet.{u}) := ordinalSum ⋙ augment C

noncomputable def joinCurry (A X C : SSet.{u}) :
    (join A X ⟶ C) ≃ (augment X ⟶ externalRight A (AugJoinTarget C)) :=
  (joinHomEquiv A X C).trans (externalCurryEquiv A X _)

theorem augmentMap_id (A : SSet.{u}) : augmentMap (𝟙 A) = 𝟙 (augment A) := by
  apply NatTrans.ext
  funext ⟨a⟩
  cases a <;> rfl

theorem externalRestrict_id (A : SSet.{u}) (T : AugPairPresheaf.{u}) :
    externalRestrict (𝟙 A) T = 𝟙 (externalRight A T) := by
  apply NatTrans.ext
  funext b
  apply ConcreteCategory.hom_ext
  intro x
  change augmentMap (𝟙 A) ≫ x = x
  rw [augmentMap_id, Category.id_comp]

theorem joinCurry_natural {A B X Y C : SSet.{u}} (j : A ⟶ B) (i : X ⟶ Y)
    (f : join B Y ⟶ C) :
    joinCurry A X C (joinMap j i ≫ f) =
      augmentMap i ≫ joinCurry B Y C f ≫ externalRestrict j (AugJoinTarget C) := by
  change externalCurry (joinHomEquiv A X C _) = _
  rw [joinHomEquiv_natural_left, externalCurry_natural]
  rfl

theorem joinCurry_preLeft {A B X C : SSet.{u}} (j : A ⟶ B) (f : join B X ⟶ C) :
    joinCurry A X C (joinMap j (𝟙 X) ≫ f) =
      joinCurry B X C f ≫ externalRestrict j (AugJoinTarget C) := by
  rw [joinCurry_natural, augmentMap_id, Category.id_comp]

theorem joinCurry_preRight {A X Y C : SSet.{u}} (i : X ⟶ Y) (f : join A Y ⟶ C) :
    joinCurry A X C (joinMap (𝟙 A) i ≫ f) = augmentMap i ≫ joinCurry A Y C f := by
  rw [joinCurry_natural, externalRestrict_id, Category.comp_id]

noncomputable abbrev augPost (A : SSet.{u}) {C D : SSet.{u}} (p : C ⟶ D) :=
  externalPostcomp A (Functor.whiskerLeft ordinalSum (augmentMap p))

theorem joinCurry_post {A X C D : SSet.{u}} (p : C ⟶ D) (f : join A X ⟶ C) :
    joinCurry A X D (f ≫ p) = joinCurry A X C f ≫ augPost A p := by
  change externalCurry (joinHomEquiv A X D _) = _
  rw [joinHomEquiv_natural_right, externalCurry_post]
  rfl

theorem externalRestrict_post {A B C D : SSet.{u}} (j : A ⟶ B) (p : C ⟶ D) :
    externalRestrict j (AugJoinTarget C) ≫ augPost A p =
      augPost B p ≫ externalRestrict j (AugJoinTarget D) := by
  apply NatTrans.ext
  funext b
  apply ConcreteCategory.hom_ext
  intro x
  exact Category.assoc (augmentMap j) x
    (columnHom (Functor.whiskerLeft ordinalSum (augmentMap p)) b)

noncomputable def augCompare {A B C D : SSet.{u}} (j : A ⟶ B) (p : C ⟶ D) :
    externalRight B (AugJoinTarget C) ⟶
      pullback (augPost A p) (externalRestrict j (AugJoinTarget D)) :=
  pullback.lift _ _ (externalRestrict_post j p)

theorem joinExtension_iff {A B X Y C D : SSet.{u}} (j : A ⟶ B) (i : X ⟶ Y) (p : C ⟶ D) :
    JoinExtension j i p ↔ HasLiftingProperty (augmentMap i) (augCompare j p) := by
  constructor
  · intro h
    constructor
    intro b t sq
    let a := (joinCurry A Y C).symm (t ≫ pullback.fst _ _)
    let b0 := (joinCurry B X C).symm b
    let d := (joinCurry B Y D).symm (t ≫ pullback.snd _ _)
    have ha : joinCurry A Y C a = t ≫ pullback.fst _ _ := Equiv.apply_symm_apply _ _
    have hb : joinCurry B X C b0 = b := Equiv.apply_symm_apply _ _
    have hd : joinCurry B Y D d = t ≫ pullback.snd _ _ := Equiv.apply_symm_apply _ _
    have ec := congrArg (fun r => r ≫ pullback.fst (augPost A p) (externalRestrict j (AugJoinTarget D))) sq.w
    have ed := congrArg (fun r => r ≫ pullback.snd (augPost A p) (externalRestrict j (AugJoinTarget D))) sq.w
    simp only [augCompare, Category.assoc, pullback.lift_fst, pullback.lift_snd] at ec ed
    have h₁ : joinMap (𝟙 A) i ≫ a = joinMap j (𝟙 X) ≫ b0 := by
      apply (joinCurry A X C).injective
      rw [joinCurry_preLeft, joinCurry_preRight, ha, hb]
      exact ec.symm
    have h₂ : a ≫ p = joinMap j (𝟙 Y) ≫ d := by
      apply (joinCurry A Y D).injective
      rw [joinCurry_post, joinCurry_preLeft, ha, hd, Category.assoc, Category.assoc, pullback.condition]
    have h₃ : b0 ≫ p = joinMap (𝟙 B) i ≫ d := by
      apply (joinCurry B X D).injective
      rw [joinCurry_post, joinCurry_preRight, hb, hd]
      exact ed
    obtain ⟨l, el, ei, ep⟩ := h a b0 d h₁ h₂ h₃
    have e₁ := congrArg (joinCurry A Y C) el
    have e₂ := congrArg (joinCurry B X C) ei
    have e₃ := congrArg (joinCurry B Y D) ep
    rw [joinCurry_preLeft, ha] at e₁
    rw [joinCurry_preRight, hb] at e₂
    rw [joinCurry_post, hd] at e₃
    refine ⟨⟨{ l := joinCurry B Y C l, fac_left := e₂, fac_right := ?_ }⟩⟩
    apply pullback.hom_ext
    · simpa only [augCompare, Category.assoc, pullback.lift_fst] using e₁
    · simpa only [augCompare, Category.assoc, pullback.lift_snd] using e₃
  · intro h a b d h₁ h₂ h₃
    letI := h
    have e₁ := congrArg (joinCurry A X C) h₁
    have e₂ := congrArg (joinCurry A Y D) h₂
    have e₃ := congrArg (joinCurry B X D) h₃
    rw [joinCurry_preRight, joinCurry_preLeft] at e₁
    rw [joinCurry_post, joinCurry_preLeft] at e₂
    rw [joinCurry_post, joinCurry_preRight] at e₃
    let t := pullback.lift (joinCurry A Y C a) (joinCurry B Y D d) e₂
    have sq : CommSq (joinCurry B X C b) (augmentMap i) (augCompare j p) t := by
      constructor
      apply pullback.hom_ext
      · simpa only [t, augCompare, Category.assoc, pullback.lift_fst] using e₁.symm
      · simpa only [t, augCompare, Category.assoc, pullback.lift_snd] using e₃
    let l := (joinCurry B Y C).symm sq.lift
    have hl : joinCurry B Y C l = sq.lift := Equiv.apply_symm_apply _ _
    refine ⟨l, ?_, ?_, ?_⟩
    · apply (joinCurry A Y C).injective
      rw [joinCurry_preLeft, hl]
      simpa only [t, augCompare, Category.assoc, pullback.lift_fst] using congrArg
        (fun r => r ≫ pullback.fst (augPost A p) (externalRestrict j (AugJoinTarget D))) sq.fac_right
    · apply (joinCurry B X C).injective
      rw [joinCurry_preRight, hl]
      exact sq.fac_left
    · apply (joinCurry B Y D).injective
      rw [joinCurry_post, hl]
      simpa only [t, augCompare, Category.assoc, pullback.lift_snd] using congrArg
        (fun r => r ≫ pullback.snd (augPost A p) (externalRestrict j (AugJoinTarget D))) sq.fac_right

theorem joinExtension_mono {X Y C D : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (p : C ⟶ D) [SSet.InnerFibration p] (m : ℕ) (k : Fin (m + 1)) (hk : 0 < k) :
    JoinExtension Λ[m, k].ι i p :=
  (joinExtension_iff _ _ _).2 (augment_lift_mono i _ (fun n =>
    (joinExtension_iff _ _ _).1 (joinExtension_boundary p m n k hk)))
theorem fromSlice_congr {A K C : SSet.{u}} {f : K ⟶ C}
    (q : A ⟶ slice f) (h : join A K ⟶ C) (hh : joinInr A K ≫ h = f)
    (e : toSlice h hh = q) : h = fromSlice q := by
  apply toSlice_injective hh (fromSlice_inr q)
  rw [e, toSlice_fromSlice]

theorem toSlice_pre {A B K C : SSet.{u}} {f : K ⟶ C}
    (j : A ⟶ B) (h : join B K ⟶ C) (hh : joinInr B K ≫ h = f) :
    toSlice (joinMap j (𝟙 K) ≫ h)
      (by rw [← Category.assoc, joinInr_natural, Category.id_comp, hh]) = j ≫ toSlice h hh := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change joinMap (SSet.yonedaEquiv.symm x) (𝟙 K) ≫ joinMap j (𝟙 K) ≫ h =
    joinMap (SSet.yonedaEquiv.symm (j.app d x)) (𝟙 K) ≫ h
  rw [← Category.assoc, ← joinMap_comp, Category.id_comp, SSet.yonedaEquiv_symm_comp]

theorem toSlice_restrict {A J K C : SSet.{u}} {f : K ⟶ C} {g : J ⟶ C}
    (i : J ⟶ K) (w : i ≫ f = g) (h : join A K ⟶ C) (hh : joinInr A K ≫ h = f) :
    toSlice (joinMap (𝟙 A) i ≫ h)
      (by rw [← Category.assoc, joinInr_natural, Category.assoc, hh, w]) =
      toSlice h hh ≫ sliceRestrict i f w := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change joinMap (SSet.yonedaEquiv.symm x) (𝟙 J) ≫ joinMap (𝟙 A) i ≫ h =
    joinMap (𝟙 _) i ≫ joinMap (SSet.yonedaEquiv.symm x) (𝟙 K) ≫ h
  simp only [← Category.assoc, ← joinMap_comp, Category.id_comp, Category.comp_id]

theorem toSlice_post {A K C D : SSet.{u}} {f : K ⟶ C}
    (p : C ⟶ D) (h : join A K ⟶ C) (hh : joinInr A K ≫ h = f) :
    toSlice (h ≫ p) (by rw [← Category.assoc, hh]) =
      toSlice h hh ≫ slicePostcomp f p := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

theorem fromSlice_pre {A B K C : SSet.{u}} {f : K ⟶ C} (j : A ⟶ B)
    (q : B ⟶ slice f) : joinMap j (𝟙 K) ≫ fromSlice q = fromSlice (j ≫ q) :=
  fromSlice_congr _ _ _ (by rw [toSlice_pre _ _ (fromSlice_inr q), toSlice_fromSlice])

theorem fromSlice_restrict {A J K C : SSet.{u}} {f : K ⟶ C} {g : J ⟶ C}
    (i : J ⟶ K) (w : i ≫ f = g) (q : A ⟶ slice f) :
    joinMap (𝟙 A) i ≫ fromSlice q = fromSlice (q ≫ sliceRestrict i f w) :=
  fromSlice_congr _ _ _ (by rw [toSlice_restrict _ _ _ (fromSlice_inr q), toSlice_fromSlice])

theorem fromSlice_post {A K C D : SSet.{u}} {f : K ⟶ C}
    (p : C ⟶ D) (q : A ⟶ slice f) : fromSlice q ≫ p = fromSlice (q ≫ slicePostcomp f p) :=
  fromSlice_congr _ _ _ (by rw [toSlice_post _ _ (fromSlice_inr q), toSlice_fromSlice])

theorem relativeSlice_lift {A B J K C D : SSet.{u}} {i : J ⟶ K} {j : A ⟶ B}
    {p : C ⟶ D} {f : K ⟶ C} (h : JoinExtension j i p) :
    HasLiftingProperty j (relativeSliceComparison i f p) := by
  constructor
  intro a t sq
  let b := t ≫ pullback.fst _ _
  let d := t ≫ pullback.snd _ _
  have hb : a ≫ sliceRestrict i f rfl = j ≫ b := by
    simpa only [b, relativeSliceComparison, Category.assoc, pullback.lift_fst] using
      congrArg (fun r => r ≫ pullback.fst (slicePostcomp (i ≫ f) p)
        (sliceRestrict i (f ≫ p) (Category.assoc i f p).symm)) sq.w
  have hd : a ≫ slicePostcomp f p = j ≫ d := by
    simpa only [d, relativeSliceComparison, Category.assoc, pullback.lift_snd] using
      congrArg (fun r => r ≫ pullback.snd (slicePostcomp (i ≫ f) p)
        (sliceRestrict i (f ≫ p) (Category.assoc i f p).symm)) sq.w
  have hc : b ≫ slicePostcomp (i ≫ f) p =
      d ≫ sliceRestrict i (f ≫ p) (Category.assoc i f p).symm := by
    simp only [b, d, Category.assoc, pullback.condition]
  obtain ⟨l, ea, eb, ed⟩ := h (fromSlice a) (fromSlice b) (fromSlice d)
    (by rw [fromSlice_restrict i rfl, fromSlice_pre, hb])
    (by rw [fromSlice_post, fromSlice_pre, hd])
    (by rw [fromSlice_post, hc, fromSlice_restrict i (Category.assoc i f p).symm])
  have hl : joinInr B K ≫ l = f := by
    simpa only [← Category.assoc, joinInr_natural, Category.id_comp, fromSlice_inr] using
      congrArg (fun r => joinInr A K ≫ r) ea
  apply CommSq.HasLift.mk'
  refine ⟨toSlice l hl, ?_, ?_⟩
  · rw [← toSlice_pre]
    simp only [ea, toSlice_fromSlice]
  · apply pullback.hom_ext
    · simp only [relativeSliceComparison, Category.assoc, pullback.lift_fst, ← toSlice_restrict, eb]
      exact toSlice_fromSlice b
    · simp only [relativeSliceComparison, Category.assoc, pullback.lift_snd, ← toSlice_post, ed]
      exact toSlice_fromSlice d

theorem relativeSlice_rightFibration {J K C D : SSet.{u}} (i : J ⟶ K) [Mono i]
    (f : K ⟶ C) (p : C ⟶ D) [SSet.InnerFibration p] :
    RightFibration (relativeSliceComparison i f p) := by
  intro A B j hj
  simp only [rightHorns, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, hj⟩ := hj
  cases hj with
  | mk k =>
    exact relativeSlice_lift (joinExtension_mono i p (n + 1) k.val (Fin.pos_iff_ne_zero.mpr k.property))
abbrev emptySet : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)

def emptyJoinAux (A C : SSet.{u}) (v : A ⟶ C) :
    external A emptySet ⟶ ordinalSum ⋙ augment C where
  app a := ↾fun z => by
    obtain ⟨a, ⟨b⟩⟩ := a
    cases b with
    | star =>
      obtain ⟨a⟩ := a
      cases a <;> exact (augmentMap v).app _ z.1
    | of b => exact z.2.property.elim
  naturality := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨a'⟩, ⟨b'⟩⟩ ⟨h, k⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    cases b with
    | of b => exact y.property.elim
    | star =>
      cases b' with
      | of b' => exact (WithInitial.false_of_to_star k.unop).elim
      | star =>
        cases a <;> cases a'
        · exact ConcreteCategory.congr_hom ((augmentMap v).naturality h) x
        · exact ConcreteCategory.congr_hom ((augmentMap v).naturality h) x
        · exact (WithInitial.false_of_to_star h.unop).elim
        · exact ConcreteCategory.congr_hom ((augmentMap v).naturality h) x

noncomputable def emptyJoinTo {A C : SSet.{u}} (v : A ⟶ C) : join A emptySet ⟶ C :=
  (joinHomEquiv A emptySet C).symm (emptyJoinAux A C v)

theorem emptyJoinTo_inl {A C : SSet.{u}} (v : A ⟶ C) :
    joinInl A emptySet ≫ emptyJoinTo v = v := by
  apply NatTrans.ext
  funext ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  rw [← joinHomEquiv_inl (emptyJoinTo v) d x]
  change (joinHomEquiv A emptySet C ((joinHomEquiv A emptySet C).symm
    (emptyJoinAux A C v))).app _ _ = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem emptyJoin_ext {A C : SSet.{u}} {a b : join A emptySet ⟶ C}
    (h : joinInl A emptySet ≫ a = joinInl A emptySet ≫ b) : a = b := by
  apply (joinHomEquiv A emptySet C).injective
  apply NatTrans.ext
  funext ⟨⟨d⟩, ⟨e⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  cases e with
  | of e => exact y.property.elim
  | star =>
    cases d with
    | star => exact Subsingleton.elim (α := PUnit) _ _
    | of d =>
      obtain ⟨⟩ := y
      exact (joinHomEquiv_inl a d x).trans
        ((ConcreteCategory.congr_hom (congr_app h (op d)) x).trans
          (joinHomEquiv_inl b d x).symm)

theorem toSlice_forget {A K C : SSet.{u}} {f : K ⟶ C}
    (a : join A K ⟶ C) (ha : joinInr A K ≫ a = f) :
    toSlice a ha ≫ forgetSlice f = joinInl A K ≫ a := by
  apply NatTrans.ext
  funext ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv (joinInl _ K ≫ joinMap (SSet.yonedaEquiv.symm x) (𝟙 K) ≫ a) = _
  rw [← Category.assoc, joinInl_natural, Category.assoc]
  exact (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_comp x (joinInl A K ≫ a))).trans
    (Equiv.apply_symm_apply _ _)

theorem fromSlice_forget {A K C : SSet.{u}} {f : K ⟶ C} (a : A ⟶ slice f) :
    joinInl A K ≫ fromSlice a = a ≫ forgetSlice f := by
  rw [← toSlice_forget (fromSlice a) (fromSlice_inr a), toSlice_fromSlice]

theorem forgetSlice_rightFibration {K C : SSet.{u}} [SSet.Quasicategory C] (f : K ⟶ C) :
    RightFibration (forgetSlice f) := by
  intro A B j hj
  simp only [rightHorns, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, hj⟩ := hj
  cases hj with
  | mk k =>
    constructor
    intro a b sq
    let i : emptySet ⟶ K := SSet.Subcomplex.isInitialBot.to K
    haveI : Mono i := by
      rw [NatTrans.mono_iff_mono_app]
      intro d
      rw [mono_iff_injective]
      intro x y h
      exact x.property.elim
    have h := joinExtension_mono i (terminal.from C) (n + 1) k.val
      (Fin.pos_iff_ne_zero.mpr k.property)
    obtain ⟨l, ea, eb, _⟩ := h (fromSlice a) (emptyJoinTo b) (terminal.from _)
      (by
        apply emptyJoin_ext
        change joinInl _ emptySet ≫ (joinMap _ _ ≫ fromSlice a) =
          joinInl _ emptySet ≫ (joinMap _ _ ≫ emptyJoinTo b)
        rw [← Category.assoc, ← Category.assoc, joinInl_natural, joinInl_natural,
          Category.id_comp, Category.assoc, fromSlice_forget, emptyJoinTo_inl]
        exact sq.w)
      (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
    have hl : joinInr _ K ≫ l = f := by
      simpa only [← Category.assoc, joinInr_natural, Category.id_comp, fromSlice_inr] using
        congrArg (fun r => joinInr _ K ≫ r) ea
    apply CommSq.HasLift.mk'
    refine ⟨toSlice l hl, ?_, ?_⟩
    · rw [← toSlice_pre]
      simp only [ea, toSlice_fromSlice]
    · rw [toSlice_forget]
      simpa only [← Category.assoc, joinInl_natural, Category.id_comp, emptyJoinTo_inl] using
        congrArg (fun r => joinInl _ emptySet ≫ r) eb

theorem sliceRestrict_rightFibration {J K C : SSet.{u}} [SSet.Quasicategory C]
    (i : J ⟶ K) [Mono i] (f : K ⟶ C) {g : J ⟶ C} (w : i ≫ f = g) :
    RightFibration (sliceRestrict i f w) := by
  subst g
  have ht {A : SSet.{u}} (v : A ⟶ (⊤_ SSet.{u})) (T : SSet.{u}) :
      Subsingleton (T ⟶ slice v) := ⟨fun a b => by
    rw [← toSlice_fromSlice a, ← toSlice_fromSlice b]
    congr 1
    exact terminalIsTerminal.hom_ext _ _⟩
  intro A B j hj
  let p := terminal.from C
  haveI : HasLiftingProperty j (relativeSliceComparison i f p) :=
    relativeSlice_rightFibration i f p j hj
  constructor
  intro a b sq
  let t : B ⟶ pullback (slicePostcomp (i ≫ f) p)
      (sliceRestrict i (f ≫ p) (Category.assoc i f p).symm) :=
    pullback.lift b (show B ⟶ slice (f ≫ p) from
      toSlice (terminal.from _) (terminalIsTerminal.hom_ext _ _))
    ((ht ((i ≫ f) ≫ p) B).elim _ _)
  have sq' : CommSq a j (relativeSliceComparison i f p) t := by
    constructor
    apply pullback.hom_ext
    · simpa only [t, relativeSliceComparison, Category.assoc, pullback.lift_fst] using sq.w
    · exact (ht (f ≫ p) A).elim _ _
  apply CommSq.HasLift.mk'
  refine ⟨sq'.lift, sq'.fac_left, ?_⟩
  simpa only [relativeSliceComparison, t, Category.assoc, pullback.lift_fst] using
    congrArg (fun r => r ≫ pullback.fst (slicePostcomp (i ≫ f) p)
      (sliceRestrict i (f ≫ p) (Category.assoc i f p).symm)) sq'.fac_right

private theorem homotopyEquivalence_of_trivial {X Y : SSet.{u}} {q : X ⟶ Y}
    (hq : SSet.modelCategoryQuillen.I.rlp q) : IsSimplicialHomotopyEquivalence q := by
  have liftMono := hq
  rw [← SSet.rlp_monomorphisms] at liftMono
  letI : HasLiftingProperty ((⊥ : Y.Subcomplex).ι) q := liftMono _ inferInstance
  let a : (↑(⊥ : Y.Subcomplex) : SSet) ⟶ X := SSet.Subcomplex.isInitialBot.to _
  have sectionSquare : CommSq a (⊥ : Y.Subcomplex).ι q (𝟙 Y) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sectionSquare.lift
  have hs : s ≫ q = 𝟙 Y := sectionSquare.fac_right
  let ends : X ⨿ X ⟶ X ⊗ Δ[1] := coprod.desc SSet.ι₀ SSet.ι₁
  haveI : Mono ends := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    let e := FunctorToTypes.binaryCoproductIso X X
    intro x y h
    obtain ⟨x, rfl⟩ := (epi_iff_surjective _).mp (inferInstance : Epi (e.inv.app d)) x
    obtain ⟨y, rfl⟩ := (epi_iff_surjective _).mp (inferInstance : Epi (e.inv.app d)) y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hxy : SSet.ι₀.app d x = SSet.ι₀.app d y := by
          simpa only [e, ends, FunctorToTypes.inl_comp_binaryCoproductIso_inv_apply,
            ← NatTrans.comp_app_apply, coprod.inl_desc] using h
        have : x = y := congrArg Prod.fst hxy
        subst y
        rfl
      | inr y =>
        have hxy : SSet.ι₀.app d x = SSet.ι₁.app d y := by
          simpa only [e, ends, FunctorToTypes.inl_comp_binaryCoproductIso_inv_apply,
            FunctorToTypes.inr_comp_binaryCoproductIso_inv_apply, ← NatTrans.comp_app_apply,
            coprod.inl_desc, coprod.inr_desc] using h
        have h01 : (0 : Fin 2) = 1 :=
          congrArg (fun z : (X ⊗ Δ[1]).obj d => SSet.stdSimplex.asOrderHom z.2 0) hxy
        exact (Fin.zero_ne_one h01).elim
    | inr x =>
      cases y with
      | inl y =>
        have hxy : SSet.ι₁.app d x = SSet.ι₀.app d y := by
          simpa only [e, ends, FunctorToTypes.inl_comp_binaryCoproductIso_inv_apply,
            FunctorToTypes.inr_comp_binaryCoproductIso_inv_apply, ← NatTrans.comp_app_apply,
            coprod.inl_desc, coprod.inr_desc] using h
        have h10 : (1 : Fin 2) = 0 :=
          congrArg (fun z : (X ⊗ Δ[1]).obj d => SSet.stdSimplex.asOrderHom z.2 0) hxy
        exact (Fin.zero_ne_one h10.symm).elim
      | inr y =>
        have hxy : SSet.ι₁.app d x = SSet.ι₁.app d y := by
          simpa only [e, ends, FunctorToTypes.inr_comp_binaryCoproductIso_inv_apply,
            ← NatTrans.comp_app_apply, coprod.inr_desc] using h
        have : x = y := congrArg Prod.fst hxy
        subst y
        rfl
  letI : HasLiftingProperty ends q := liftMono _ (MorphismProperty.monomorphisms.infer_property _)
  have square : CommSq (coprod.desc (q ≫ s) (𝟙 X)) ends q (fst X Δ[1] ≫ q) := by
    constructor
    apply coprod.hom_ext <;> simp [ends, hs]
  refine ⟨s, ⟨{ h := square.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩, ?_⟩
  · change SSet.ι₀ ≫ square.lift = q ≫ s
    simpa only [ends, ← Category.assoc, coprod.inl_desc] using
      congrArg (fun h => coprod.inl ≫ h) square.fac_left
  · change SSet.ι₁ ≫ square.lift = 𝟙 X
    simpa only [ends, ← Category.assoc, coprod.inr_desc] using
      congrArg (fun h => coprod.inr ≫ h) square.fac_left
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨a, ha⟩, t⟩
    exact ha.elim
  · exact ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg _ hs)⟩

private noncomputable abbrev totalTarget {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) :=
  pullback (slicePostcomp (i ≫ f) p)
    (sliceRestrict i (f ≫ p) (Category.assoc i f p).symm)

private noncomputable abbrev fiberTarget {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) (x : Δ[0] ⟶ C) :=
  pullback (conePostcomp (i ≫ f) p x)
    (coneRestrict i (f ≫ p) (Category.assoc i f p).symm (x ≫ p))

private noncomputable def targetForget {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) : totalTarget i f p ⟶ C :=
  pullback.fst _ _ ≫ forgetSlice (i ≫ f)

private theorem coneRestrict_fst {J K C : SSet.{u}} (i : J ⟶ K) (f : K ⟶ C)
    {f' : J ⟶ C} (w : i ≫ f = f') (x : Δ[0] ⟶ C) :
    coneRestrict i f w x ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ sliceRestrict i f w := by
  simp only [coneRestrict, pullback.map, pullback.lift_fst]

private theorem conePostcomp_fst {K C D : SSet.{u}} (f : K ⟶ C)
    (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    conePostcomp f p x ≫ pullback.fst _ _ = pullback.fst _ _ ≫ slicePostcomp f p := by
  simp only [conePostcomp, pullback.map, pullback.lift_fst]

private noncomputable def fiberInclusion {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    fiberTarget i f p x ⟶ totalTarget i f p :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (by
      simp only [Category.assoc]
      have h := congrArg
        (fun h => h ≫ pullback.fst (forgetSlice ((i ≫ f) ≫ p)) (x ≫ p))
        (pullback.condition (f := conePostcomp (i ≫ f) p x)
          (g := coneRestrict i (f ≫ p) (Category.assoc i f p).symm (x ≫ p)))
      simpa only [Category.assoc, coneRestrict_fst, conePostcomp_fst] using h)

private theorem fiberInclusion_fst {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    fiberInclusion i f p x ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

private theorem fiberInclusion_snd {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    fiberInclusion i f p x ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.fst _ _ :=
  pullback.lift_snd _ _ _

private theorem fiberTarget_isPullback {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    IsPullback (fiberInclusion i f p x) (pullback.fst _ _ ≫ pullback.snd _ _)
      (targetForget i f p) x := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [targetForget, ← Category.assoc, fiberInclusion_fst, Category.assoc,
      pullback.condition]
    exact (Category.assoc _ _ _).symm
  · intro T a b hab _
    have h₁ := congrArg (fun h => h ≫ pullback.fst _ _) hab
    have h₂ := congrArg (fun h => h ≫ pullback.snd _ _) hab
    apply pullback.hom_ext <;> apply pullback.hom_ext
    · simpa only [Category.assoc, fiberInclusion_fst] using h₁
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simpa only [Category.assoc, fiberInclusion_snd] using h₂
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro T a b hab
    let a₁ : T ⟶ coneSpace (i ≫ f) x :=
      pullback.lift (a ≫ pullback.fst _ _) b (by simpa [targetForget, Category.assoc] using hab)
    let a₂ : T ⟶ coneSpace (f ≫ p) (x ≫ p) := pullback.lift (a ≫ pullback.snd _ _) b (by
      have h := congrArg (fun v => a ≫ v ≫ forgetSlice ((i ≫ f) ≫ p))
        (pullback.condition (f := slicePostcomp (i ≫ f) p)
          (g := sliceRestrict i (f ≫ p) (Category.assoc i f p).symm))
      have hb := congrArg (fun v => v ≫ p) hab
      simp only [Category.assoc, forgetSlice_restrict, forgetSlice_postcomp] at h
      simpa only [targetForget, Category.assoc, ← h] using hb)
    have h₁₂ : a₁ ≫ conePostcomp (i ≫ f) p x =
        a₂ ≫ coneRestrict i (f ≫ p) (Category.assoc i f p).symm (x ≫ p) := by
      apply pullback.hom_ext
      · simpa only [Category.assoc, conePostcomp_fst, coneRestrict_fst, a₁, a₂,
          pullback.lift_fst_assoc] using
          congrArg (fun v => a ≫ v) (pullback.condition (f := slicePostcomp (i ≫ f) p)
            (g := sliceRestrict i (f ≫ p) (Category.assoc i f p).symm))
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    refine ⟨pullback.lift a₁ a₂ h₁₂, ?_, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply pullback.hom_ext
    · simp only [Category.assoc, fiberInclusion_fst, a₁, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [Category.assoc, fiberInclusion_snd, a₂, pullback.lift_snd_assoc,
        pullback.lift_fst]

private theorem cone_isPullback {J K C D : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ C) (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    IsPullback (pullback.fst (forgetSlice f) x) (coneComparison i f p x)
      (relativeSliceComparison i f p) (fiberInclusion i f p x) := by
  have fiberBase :
      fiberInclusion i f p x ≫ targetForget i f p =
        pullback.fst _ _ ≫ pullback.snd _ _ ≫ x := by
    rw [targetForget, ← Category.assoc, fiberInclusion_fst, Category.assoc, pullback.condition]
  have totalBase : relativeSliceComparison i f p ≫ targetForget i f p = forgetSlice f := by
    rw [targetForget, ← Category.assoc, relativeSliceComparison, pullback.lift_fst,
      forgetSlice_restrict]
  refine IsPullback.mk' (pullback.hom_ext ?_ ?_) ?_ ?_
  · simp only [Category.assoc, fiberInclusion_fst, relativeSliceComparison, coneComparison,
      pullback.lift_fst, pullback.lift_fst_assoc, coneRestrict_fst]
  · simp only [Category.assoc, fiberInclusion_snd, relativeSliceComparison, coneComparison,
      pullback.lift_snd, pullback.lift_snd_assoc, conePostcomp_fst]
  · intro T a b ha _
    exact pullback.hom_ext ha (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · intro T a b hab
    let v : T ⟶ Δ[0] := b ≫ pullback.fst _ _ ≫ pullback.snd _ _
    have hv : a ≫ forgetSlice f = v ≫ x := by
      simpa [Category.assoc, totalBase, fiberBase, v] using
        congrArg (fun h => h ≫ targetForget i f p) hab
    refine ⟨pullback.lift a v hv, pullback.lift_fst _ _ _, ?_⟩
    have left := congrArg (fun h => h ≫ pullback.fst _ _) hab
    have right := congrArg (fun h => h ≫ pullback.snd _ _) hab
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc, relativeSliceComparison, coneComparison, fiberInclusion_fst,
          pullback.lift_fst, pullback.lift_fst_assoc, coneRestrict_fst] using left
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · simpa only [Category.assoc, relativeSliceComparison, coneComparison, fiberInclusion_snd,
          pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_fst_assoc, conePostcomp_fst]
          using right
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem targetForget_rightFibration {J K C D : SSet.{u}}
    [SSet.Quasicategory C] [SSet.Quasicategory D]
    (i : J ⟶ K) [Mono i] (f : K ⟶ C) (p : C ⟶ D) :
    RightFibration (targetForget i f p) := by
  unfold targetForget
  apply rightHorns.rlp.comp_mem
  · exact rightHorns.rlp.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (sliceRestrict_rightFibration i (f ≫ p) (Category.assoc i f p).symm)
  · exact forgetSlice_rightFibration (i ≫ f)

private theorem fiberTarget_rightFibrant {J K C D : SSet.{u}}
    [SSet.Quasicategory C] [SSet.Quasicategory D]
    (i : J ⟶ K) [Mono i] (f : K ⟶ C) (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    RightFibration (terminal.from (fiberTarget i f p x)) := by
  let b : fiberTarget i f p x ⟶ Δ[0] := pullback.fst _ _ ≫ pullback.snd _ _
  have hb : RightFibration b :=
    rightHorns.rlp.of_isPullback (fiberTarget_isPullback i f p x)
      (targetForget_rightFibration i f p)
  let t : (Δ[0] : SSet.{u}) ⟶ ⊤_ SSet.{u} := terminal.from _
  haveI : IsIso t := isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀.{u} terminalIsTerminal t
  rw [terminalIsTerminal.hom_ext (terminal.from _) (b ≫ t)]
  exact rightHorns.rlp.comp_mem _ _ hb (fun _ _ _ _ => inferInstance)

private theorem coneComparison_rightFibration {J K C D : SSet.{u}}
    (i : J ⟶ K) [Mono i] (f : K ⟶ C) (p : C ⟶ D) [SSet.InnerFibration p]
    (x : Δ[0] ⟶ C) : RightFibration (coneComparison i f p x) :=
  rightHorns.rlp.of_isPullback (cone_isPullback i f p x)
    (relativeSlice_rightFibration i f p)


theorem rightAnodyne_whiskerLeft {X Y : SSet.{u}} {j : X ⟶ Y}
    (hj : rightAnodyne j) (A : SSet.{u}) : rightAnodyne (A ◁ j) :=
  rightAnodyne_pushoutObjObjι
    (.ofIsInitialLeft (curriedTensor _) (initial.to A) j initialIsInitial) hj

abbrev e0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
abbrev e1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
abbrev e01 : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (2 : Fin 3)
abbrev e02 : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
abbrev e12 : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)

noncomputable def cap (A : SSet.{u}) : A ⟶ A ⊗ Δ[0] :=
  CartesianMonoidalCategory.lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from _)

theorem cap_fst (A : SSet.{u}) : cap A ≫ fst A Δ[0] = 𝟙 A :=
  lift_fst _ _

theorem cap_e0 (A : SSet.{u}) : cap A ≫ A ◁ e0 = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, cap_fst, SSet.ι₀_fst]
  · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, SSet.ι₀_snd, e0, SSet.stdSimplex.δ_one_eq_const,
      SSet.comp_const]

theorem cap_e1 (A : SSet.{u}) : cap A ≫ A ◁ e1 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, cap_fst, SSet.ι₁_fst]
  · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, SSet.ι₁_snd, e1, SSet.stdSimplex.δ_zero_eq_const,
      SSet.comp_const]

theorem cap_cancel {A X : SSet.{u}} {a b : A ⊗ Δ[0] ⟶ X}
    (h : cap A ≫ a = cap A ≫ b) : a = b := by
  have hi : fst A Δ[0] ≫ cap A = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, cap_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have e := congrArg (fun m => fst A Δ[0] ≫ m) h
  rw [← Category.assoc, ← Category.assoc, hi, Category.id_comp, Category.id_comp] at e
  exact e

theorem hornTensor_fill {A X Y U : SSet.{u}} {p : X ⟶ Y}
    {i j : (Δ[0] : SSet.{u}) ⟶ Δ[1]} {il ir : (Δ[1] : SSet.{u}) ⟶ U}
    {v : U ⟶ Δ[2]} (po : IsPushout i j il ir) (hv : rightAnodyne v) (hp : RightFibration p)
    (a b : A ⊗ Δ[1] ⟶ X) (d : A ⊗ Δ[2] ⟶ Y)
    (h₀ : cap A ≫ A ◁ i ≫ a = cap A ≫ A ◁ j ≫ b)
    (h₁ : a ≫ p = A ◁ (il ≫ v) ≫ d)
    (h₂ : b ≫ p = A ◁ (ir ≫ v) ≫ d) :
    ∃ l : A ⊗ Δ[2] ⟶ X, A ◁ (il ≫ v) ≫ l = a ∧ A ◁ (ir ≫ v) ≫ l = b ∧ l ≫ p = d := by
  let P := (tensorLeft A).map_isPushout po
  let c := P.desc a b (cap_cancel h₀)
  have sq : CommSq c (A ◁ v) p d := by
    constructor
    apply P.hom_ext
    · simp only [Category.assoc, c, IsPushout.inl_desc_assoc]
      change a ≫ p = A ◁ il ≫ A ◁ v ≫ d
      rw [← Category.assoc, ← whiskerLeft_comp]
      exact h₁
    · simp only [Category.assoc, c, IsPushout.inr_desc_assoc]
      change b ≫ p = A ◁ ir ≫ A ◁ v ≫ d
      rw [← Category.assoc, ← whiskerLeft_comp]
      exact h₂
  letI := rightAnodyne_whiskerLeft hv A p hp
  exact ⟨sq.lift,
    by rw [whiskerLeft_comp, Category.assoc, sq.fac_left]; exact P.inl_desc _ _ _,
    by rw [whiskerLeft_comp, Category.assoc, sq.fac_left]; exact P.inr_desc _ _ _,
    sq.fac_right⟩

theorem fill₂₁ {A X Y : SSet.{u}} {p : X ⟶ Y} (hp : RightFibration p)
    (a b : A ⊗ Δ[1] ⟶ X) (d : A ⊗ Δ[2] ⟶ Y)
    (h₀ : SSet.ι₁ ≫ a = SSet.ι₀ ≫ b) (h₁ : a ≫ p = A ◁ e01 ≫ d)
    (h₂ : b ≫ p = A ◁ e12 ≫ d) :
    ∃ l : A ⊗ Δ[2] ⟶ X, A ◁ e01 ≫ l = a ∧ A ◁ e12 ≫ l = b ∧ l ≫ p = d := by
  apply hornTensor_fill SSet.horn₂₁.isPushout (le_llp_rlp _ _ (rightHorns_mem (by decide))) hp
  · simpa only [← Category.assoc, cap_e1, cap_e0] using h₀
  · simpa only [SSet.horn.ι_ι] using h₁
  · simpa only [SSet.horn.ι_ι] using h₂

theorem fill₂₂ {A X Y : SSet.{u}} {p : X ⟶ Y} (hp : RightFibration p)
    (a b : A ⊗ Δ[1] ⟶ X) (d : A ⊗ Δ[2] ⟶ Y)
    (h₀ : SSet.ι₁ ≫ a = SSet.ι₁ ≫ b) (h₁ : a ≫ p = A ◁ e02 ≫ d)
    (h₂ : b ≫ p = A ◁ e12 ≫ d) :
    ∃ l : A ⊗ Δ[2] ⟶ X, A ◁ e02 ≫ l = a ∧ A ◁ e12 ≫ l = b ∧ l ≫ p = d := by
  apply hornTensor_fill SSet.horn₂₂.isPushout (le_llp_rlp _ _ (rightHorns_mem (by decide))) hp
  · simpa only [← Category.assoc, cap_e1] using h₀
  · simpa only [SSet.horn.ι_ι] using h₁
  · simpa only [SSet.horn.ι_ι] using h₂

theorem endOf₂ {A : SSet.{u}} {i j : (Δ[0] : SSet.{u}) ⟶ Δ[1]}
    {e e' : (Δ[1] : SSet.{u}) ⟶ Δ[2]} (h : i ≫ e = j ≫ e') :
    cap A ≫ A ◁ i ≫ A ◁ e = cap A ≫ A ◁ j ≫ A ◁ e' := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, h]

theorem start_e01 {A : SSet.{u}} : (SSet.ι₀ : A ⟶ _) ≫ A ◁ e01 = SSet.ι₀ ≫ A ◁ e02 := by
  simp only [← cap_e0, Category.assoc]
  exact endOf₂ (by decide)

theorem end_e01 {A : SSet.{u}} : (SSet.ι₁ : A ⟶ _) ≫ A ◁ e01 = SSet.ι₀ ≫ A ◁ e12 := by
  simp only [← cap_e0, ← cap_e1, Category.assoc]
  exact endOf₂ (by decide)

theorem end_e02 {A : SSet.{u}} : (SSet.ι₁ : A ⟶ _) ≫ A ◁ e02 = SSet.ι₁ ≫ A ◁ e12 := by
  simp only [← cap_e1, Category.assoc]
  exact endOf₂ (by decide)

theorem lift_edge_end {A X Y : SSet.{u}} {p : X ⟶ Y} (hp : RightFibration p)
    (g : A ⟶ X) (b : A ⊗ Δ[1] ⟶ Y) (h : g ≫ p = SSet.ι₁ ≫ b) :
    ∃ l : A ⊗ Δ[1] ⟶ X, SSet.ι₁ ≫ l = g ∧ l ≫ p = b := by
  letI := rightAnodyne_whiskerLeft rightAnodyne_δ₀ A p hp
  have sq : CommSq (fst A Δ[0] ≫ g) (A ◁ e1) p b := by
    constructor
    apply cap_cancel
    simpa only [← Category.assoc, cap_fst, Category.id_comp, cap_e1] using h
  exact ⟨sq.lift, by
    rw [← cap_e1, Category.assoc, sq.fac_left, ← Category.assoc, cap_fst, Category.id_comp],
    sq.fac_right⟩

theorem rightFibration_vertical_retraction {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : RightFibration p) (hy : RightFibration (terminal.from Y))
    (h : IsSimplicialHomotopyEquivalence p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y ∧
      ∃ H : X ⊗ Δ[1] ⟶ X,
        SSet.ι₀ ≫ H = 𝟙 X ∧ SSet.ι₁ ≫ H = p ≫ s ∧ H ≫ p = fst X Δ[1] ≫ p := by
  obtain ⟨g, ⟨hX⟩, ⟨hY⟩⟩ := h
  obtain ⟨back, ba, bb, _⟩ := fill₂₂ hy (fst Y Δ[1]) hY.h (terminal.from _)
    (by rw [SSet.ι₁_fst, hY.h₁])
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  let b := Y ◁ e01 ≫ back
  have b0 : SSet.ι₀ ≫ b = 𝟙 Y := by
    dsimp only [b]
    rw [← Category.assoc, start_e01, Category.assoc, ba, SSet.ι₀_fst]
  have b1 : SSet.ι₁ ≫ b = g ≫ p := by
    dsimp only [b]
    rw [← Category.assoc, end_e01, Category.assoc, bb, hY.h₀]
  obtain ⟨l, l1, lp⟩ := lift_edge_end hp g b b1.symm
  let s := SSet.ι₀ ≫ l
  have sp : s ≫ p = 𝟙 Y := by
    dsimp only [s]
    rw [Category.assoc, lp, b0]
  let u := p ▷ Δ[1] ≫ l
  have u0 : SSet.ι₀ ≫ u = p ≫ s := by simp only [u, SSet.ι₀_comp_assoc, s]
  have u1 : SSet.ι₁ ≫ u = p ≫ g := by simp only [u, SSet.ι₁_comp_assoc, l1]
  obtain ⟨c, ca, cb, _⟩ := fill₂₁ (rightHorns.rlp.comp_mem _ _
      hp hy : RightFibration (p ≫ terminal.from Y)) u hX.h (terminal.from _)
    (by rw [u1, hX.h₀]) (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  let e := X ◁ e02 ≫ c
  have e0' : SSet.ι₀ ≫ e = p ≫ s := by
    dsimp only [e]
    rw [← Category.assoc, ← start_e01, Category.assoc, ca, u0]
  have e1' : SSet.ι₁ ≫ e = 𝟙 X := by
    dsimp only [e]
    rw [← Category.assoc, end_e02, Category.assoc, cb, hX.h₁]
  obtain ⟨d, da, db, _⟩ := fill₂₂ hy (fst X Δ[1] ≫ p) (e ≫ p) (terminal.from _)
    (by simp only [← Category.assoc, SSet.ι₁_fst, e1', Category.id_comp])
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  let v := (X ◁ e01 ≫ d) ≫ s
  have hd1 : SSet.ι₁ ≫ X ◁ e01 ≫ d = (p ≫ s) ≫ p := by
    rw [← Category.assoc, end_e01, Category.assoc, db, ← Category.assoc, e0']
  have v1 : SSet.ι₁ ≫ v = p ≫ s := by
    change SSet.ι₁ ≫ (X ◁ e01 ≫ d) ≫ s = p ≫ s
    rw [← Category.assoc SSet.ι₁ (X ◁ e01 ≫ d) s, hd1]
    simp only [Category.assoc, reassoc_of% sp, Category.id_comp]
  have vp : v ≫ p = X ◁ e01 ≫ d := by simp only [v, Category.assoc, sp, Category.comp_id]
  obtain ⟨r, ra, rb, rp⟩ := fill₂₁ hp v e d (v1.trans e0'.symm) vp db.symm
  let a := X ◁ e02 ≫ r
  have a0 : SSet.ι₀ ≫ a = p ≫ s := by
    dsimp only [a]
    rw [← Category.assoc, ← start_e01, Category.assoc, ra]
    have hd0 : SSet.ι₀ ≫ X ◁ e01 ≫ d = p := by
      rw [← Category.assoc, start_e01, Category.assoc, da, SSet.ι₀_fst_assoc]
    simp only [v, Category.assoc, reassoc_of% hd0]
  have a1 : SSet.ι₁ ≫ a = 𝟙 X := by
    dsimp only [a]
    rw [← Category.assoc, end_e02, Category.assoc, rb, e1']
  have ap : a ≫ p = fst X Δ[1] ≫ p := by
    dsimp only [a]
    rw [Category.assoc, rp, da]
  obtain ⟨t, ta, tb, tp⟩ := fill₂₂ hp (fst X Δ[1]) a (fst X Δ[2] ≫ p)
    (by rw [SSet.ι₁_fst, a1])
    (by rw [← Category.assoc (X ◁ e02), whiskerLeft_fst])
    (by rw [← Category.assoc (X ◁ e12), whiskerLeft_fst, ap])
  refine ⟨s, sp, X ◁ e01 ≫ t, ?_, ?_, ?_⟩
  · rw [← Category.assoc, start_e01, Category.assoc, ta, SSet.ι₀_fst]
  · rw [← Category.assoc, end_e01, Category.assoc, tb, a0]
  · rw [Category.assoc, tp, ← Category.assoc, whiskerLeft_fst]

theorem rlp_of_vertical_retraction {X Y : SSet.{u}} {p : X ⟶ Y} (hp : RightFibration p)
    (s : Y ⟶ X) (sp : s ≫ p = 𝟙 Y)
    (H : X ⊗ Δ[1] ⟶ X) (H0 : SSet.ι₀ ≫ H = 𝟙 X)
    (H1 : SSet.ι₁ ≫ H = p ≫ s) (Hp : H ≫ p = fst X Δ[1] ≫ p) :
    SSet.modelCategoryQuillen.I.rlp p := by
  rw [← SSet.rlp_monomorphisms]
  intro A B i hi
  haveI : Mono i := hi
  constructor
  intro a b sq
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i e1
  let t := a ▷ Δ[1] ≫ H
  let v := fst B Δ[0] ≫ b ≫ s
  let d := fst B Δ[1] ≫ b
  have ht : t ≫ p = fst A Δ[1] ≫ a ≫ p := by
    simp only [t, Category.assoc, Hp, whiskerRight_fst_assoc]
  have v1 : i ▷ Δ[0] ≫ v = A ◁ e1 ≫ t := by
    symm
    apply cap_cancel
    dsimp only [t, v]
    rw [← Category.assoc (cap A) (A ◁ e1) _, cap_e1, SSet.ι₁_comp_assoc, H1]
    simp only [whiskerRight_fst_assoc]
    simpa only [← Category.assoc, cap_fst, Category.id_comp] using congrArg (fun h => h ≫ s) sq.w
  let m := P.isPushout.desc v t v1
  letI := rightAnodyne_pushoutObjObjι P rightAnodyne_δ₀ p hp
  have sq' : CommSq m P.ι p d := by
    constructor
    apply P.isPushout.hom_ext
    · simp only [Category.assoc, IsPushout.inl_desc_assoc, P.inl_ι_assoc, m]
      change v ≫ p = B ◁ e1 ≫ d
      simp only [v, d, Category.assoc, sp, Category.comp_id, whiskerLeft_fst_assoc]
    · simp only [Category.assoc, IsPushout.inr_desc_assoc, P.inr_ι_assoc, m]
      change t ≫ p = i ▷ Δ[1] ≫ d
      simp only [d, ht, Category.assoc, whiskerRight_fst_assoc, sq.w]
  apply CommSq.HasLift.mk'
  refine ⟨SSet.ι₀ ≫ sq'.lift, ?_, ?_⟩
  · calc
      i ≫ SSet.ι₀ ≫ sq'.lift = SSet.ι₀ ≫ i ▷ Δ[1] ≫ sq'.lift :=
        (SSet.ι₀_comp_assoc i _).symm
      _ = SSet.ι₀ ≫ P.inr ≫ P.ι ≫ sq'.lift := (congrArg (fun h => (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ h) (P.inr_ι_assoc sq'.lift)).symm
      _ = a := by
        rw [sq'.fac_left]
        dsimp only [m]
        rw [IsPushout.inr_desc]
        simp only [t, SSet.ι₀_comp_assoc, H0, Category.comp_id]
  · rw [Category.assoc, sq'.fac_right]
    dsimp only [d]
    simp only [SSet.ι₀_fst_assoc, Category.id_comp]

theorem rightFibration_rlp_of_homotopyEquivalence {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : RightFibration p) (hy : RightFibration (terminal.from Y))
    (h : IsSimplicialHomotopyEquivalence p) :
    SSet.modelCategoryQuillen.I.rlp p := by
  obtain ⟨s, sp, H, H0, H1, Hp⟩ := rightFibration_vertical_retraction hp hy h
  exact rlp_of_vertical_retraction hp s sp H H0 H1 Hp


private theorem strictFibers_of_cones {J K C D : SSet.{u}}
    [SSet.Quasicategory C] [SSet.Quasicategory D]
    (i : J ⟶ K) [Mono i] (f : K ⟶ C) (p : C ⟶ D) [SSet.InnerFibration p]
    (h : ∀ x : Δ[0] ⟶ C, IsSimplicialHomotopyEquivalence (coneComparison i f p x))
    (v : Δ[0] ⟶ totalTarget i f p) :
    SSet.modelCategoryQuillen.I.rlp (pullback.snd (relativeSliceComparison i f p) v) := by
  let x := v ≫ targetForget i f p
  let pb := fiberTarget_isPullback i f p x
  have hv : v ≫ targetForget i f p = 𝟙 _ ≫ x := (Category.id_comp x).symm
  let w := pb.lift v (𝟙 _) hv
  have hw : w ≫ fiberInclusion i f p x = v := pb.lift_fst _ _ _
  have H := (IsPullback.of_hasPullback (coneComparison i f p x) w).paste_horiz
    (cone_isPullback i f p x)
  rw [hw] at H
  have q := rightFibration_rlp_of_homotopyEquivalence (coneComparison_rightFibration i f p x)
    (fiberTarget_rightFibrant i f p x) (h x)
  have r := SSet.modelCategoryQuillen.I.rlp.of_isPullback
    (IsPullback.of_hasPullback (coneComparison i f p x) w) q
  exact (SSet.modelCategoryQuillen.I.rlp.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk H.isoPullback (Iso.refl _) (by simp))).mp r

/- Lift over a fixed map from the simplex-shaped factor to the base, with
   prescribed values on its indicated subobject and on a parameter subobject. -/
def ParametricLift {X Y H T : SSet.{u}} (p : X ⟶ Y) (i : H ⟶ T) (b : T ⟶ Y) : Prop :=
  ∀ {A B : SSet.{u}} (j : A ⟶ B) [Mono j] (a : T ⊗ A ⟶ X) (c : H ⊗ B ⟶ X),
    i ▷ A ≫ a = H ◁ j ≫ c →
    a ≫ p = fst T A ≫ b →
    c ≫ p = fst H B ≫ i ≫ b →
    ∃ l : T ⊗ B ⟶ X, T ◁ j ≫ l = a ∧ i ▷ B ≫ l = c ∧ l ≫ p = fst T B ≫ b

theorem fill_pushoutProduct {X Y H T A B : SSet.{u}} {p : X ⟶ Y}
    {i : H ⟶ T} {j : A ⟶ B} (P : (curriedTensor SSet).PushoutObjObj i j)
    (hp : HasLiftingProperty P.ι p)
    (a : T ⊗ A ⟶ X) (c : H ⊗ B ⟶ X) (d : T ⊗ B ⟶ Y)
    (ac : i ▷ A ≫ a = H ◁ j ≫ c)
    (ap : a ≫ p = T ◁ j ≫ d) (cp : c ≫ p = i ▷ B ≫ d) :
    ∃ l : T ⊗ B ⟶ X, T ◁ j ≫ l = a ∧ i ▷ B ≫ l = c ∧ l ≫ p = d := by
  let t := P.isPushout.desc a c ac
  letI := hp
  have sq : CommSq t P.ι p d := by
    constructor
    apply P.isPushout.hom_ext
    · simp only [Category.assoc, t, IsPushout.inl_desc_assoc, P.inl_ι_assoc]
      exact ap
    · simp only [Category.assoc, t, IsPushout.inr_desc_assoc, P.inr_ι_assoc]
      exact cp
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · calc
      T ◁ j ≫ sq.lift = P.inl ≫ P.ι ≫ sq.lift := (P.inl_ι_assoc _).symm
      _ = a := by rw [sq.fac_left]; exact P.isPushout.inl_desc _ _ _
  · calc
      i ▷ B ≫ sq.lift = P.inr ≫ P.ι ≫ sq.lift := (P.inr_ι_assoc _).symm
      _ = c := by rw [sq.fac_left]; exact P.isPushout.inr_desc _ _ _

theorem ParametricLift.of_rightAnodyne {X Y H T : SSet.{u}} {p : X ⟶ Y}
    (hp : RightFibration p) {i : H ⟶ T} (hi : rightAnodyne i) (b : T ⟶ Y) :
    ParametricLift p i b := by
  intro A B j _ a c ac ap cp
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j i
  have hl : HasLiftingProperty P.flipTensor.ι p := by
    rw [← HasLiftingProperty.iff_of_arrow_iso_left
      (show CategoryTheory.Arrow.mk P.ι ≅ CategoryTheory.Arrow.mk P.flipTensor.ι from
        CategoryTheory.Arrow.isoMk (Iso.refl _) (β_ _ _))]
    exact rightAnodyne_pushoutObjObjι P hi p hp
  exact fill_pushoutProduct P.flipTensor hl a c (fst T B ≫ b) ac
    (by simpa only [whiskerLeft_fst_assoc] using ap)
    (by simpa only [whiskerRight_fst_assoc] using cp)

theorem ParametricLift.pushout {X Y F G H T : SSet.{u}} {p : X ⟶ Y}
    {i : F ⟶ G} {j : F ⟶ H} {k : G ⟶ T} {l : H ⟶ T}
    (po : IsPushout i j k l) {b : T ⟶ Y}
    (h : ParametricLift p i (k ≫ b)) : ParametricLift p l b := by
  intro A B m _ a c ac ap cp
  have e : i ▷ A ≫ k ▷ A ≫ a = F ◁ m ≫ j ▷ B ≫ c := by
    rw [← comp_whiskerRight_assoc, po.w, comp_whiskerRight_assoc, ac,
      ← whisker_exchange_assoc]
  obtain ⟨g, ga, gc, gp⟩ := h m (k ▷ A ≫ a) (j ▷ B ≫ c) e
    (by simp only [Category.assoc, ap, whiskerRight_fst_assoc])
    (by simpa only [Category.assoc, cp, whiskerRight_fst_assoc, po.w_assoc])
  let P := (tensorRight B).map_isPushout po
  let t := P.desc g c gc
  have tk : k ▷ B ≫ t = g := P.inl_desc _ _ _
  have tl : l ▷ B ≫ t = c := P.inr_desc _ _ _
  refine ⟨t, ?_, tl, ?_⟩
  · apply ((tensorRight A).map_isPushout po).hom_ext
    · change k ▷ A ≫ T ◁ m ≫ t = k ▷ A ≫ a
      rw [← whisker_exchange_assoc, tk, ga]
    · change l ▷ A ≫ T ◁ m ≫ t = l ▷ A ≫ a
      rw [← whisker_exchange_assoc, tl, ac]
  · apply P.hom_ext
    · change k ▷ B ≫ t ≫ p = k ▷ B ≫ fst T B ≫ b
      rw [← Category.assoc, tk, gp, whiskerRight_fst_assoc]
    · change l ▷ B ≫ t ≫ p = l ▷ B ≫ fst T B ≫ b
      rw [← Category.assoc, tl, cp, whiskerRight_fst_assoc]

theorem ParametricLift.zero {X Y : SSet.{u}} {p : X ⟶ Y} (b : Δ[0] ⟶ Y)
    (h : SSet.modelCategoryQuillen.I.rlp (pullback.snd p b)) :
    ParametricLift p (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι b := by
  intro A B j hj a c ac ap cp
  rw [← SSet.rlp_monomorphisms] at h
  letI : HasLiftingProperty j (pullback.snd p b) := h j hj
  let v := SSet.stdSimplex.isTerminalObj₀
  let uA : A ⟶ Δ[0] ⊗ A := CartesianMonoidalCategory.lift (v.from A) (𝟙 A)
  have eA : snd (Δ[0] : SSet.{u}) A ≫ uA = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact v.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  let a' := pullback.lift (uA ≫ a) (v.from A) (by
    rw [Category.assoc, ap, ← Category.assoc, lift_fst])
  have sq : CommSq a' j (pullback.snd p b) (v.from B) := by
    constructor
    exact v.hom_ext _ _
  let l := snd (Δ[0] : SSet.{u}) B ≫ sq.lift ≫ pullback.fst p b
  refine ⟨l, ?_, ?_, ?_⟩
  · dsimp only [l]
    rw [whiskerLeft_snd_assoc, ← Category.assoc j, sq.fac_left]
    change snd (Δ[0] : SSet.{u}) A ≫ (pullback.lift _ _ _) ≫ pullback.fst p b = a
    rw [pullback.lift_fst, ← Category.assoc, eA, Category.id_comp]
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, hx⟩, y⟩
    change x ∈ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).obj d at hx
    rw [SSet.boundary_zero] at hx
    exact hx.elim
  · dsimp only [l]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc sq.lift,
      sq.fac_right]
    simpa only [Category.assoc] using congrArg (fun f : (Δ[0] : SSet.{u}) ⊗ B ⟶ Δ[0] => f ≫ b)
      (v.hom_ext (snd (Δ[0] : SSet.{u}) B ≫ v.from B) (fst (Δ[0] : SSet.{u}) B))


theorem horn_sup_face_boundary (n : ℕ) (k : Fin (n + 2)) :
    Λ[n + 1, k] ⊔ SSet.stdSimplex.face {k}ᶜ = (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) := by
  apply le_antisymm
  · apply sup_le
    · rw [SSet.horn_eq_iSup]
      exact iSup_le (fun i => SSet.face_singleton_compl_le_boundary i.val)
    · exact SSet.face_singleton_compl_le_boundary k
  · rw [SSet.boundary_eq_iSup]
    apply iSup_le
    intro j
    by_cases h : j = k
    · subst j
      exact le_sup_right
    · exact (SSet.face_le_horn j k h).trans le_sup_left

theorem horn_preimage_facet_boundary (n : ℕ) (j : Fin (n + 2)) :
    Λ[n + 1, j].preimage (SSet.stdSimplex.δ j) = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) := by
  ext ⟨⟨d⟩⟩ x
  rw [SSet.Subcomplex.preimage_obj, Set.mem_preimage, SSet.mem_horn_iff_notMem_range,
    SSet.mem_boundary_iff_notMem_range]
  have hm : ∀ i : Fin (d + 1),
      ((SSet.stdSimplex.δ j).app (op ⦋d⦌) x) i = j.succAbove (x i) := fun _ => rfl
  constructor
  · rintro ⟨i, hij, hi⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    refine ⟨k, ?_⟩
    rintro ⟨z, hz⟩
    exact hi ⟨z, by rw [hm, hz, hk]⟩
  · rintro ⟨i, hi⟩
    refine ⟨j.succAbove i, Fin.succAbove_ne _ _, ?_⟩
    rintro ⟨z, hz⟩
    apply hi
    exact ⟨z, Fin.succAbove_right_injective (by simpa only [hm] using hz)⟩

def missingFacet {n : ℕ} (k : Fin (n + 2)) :
    (Δ[n] : SSet.{u}) ⟶ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).toSSet :=
  SSet.Subcomplex.lift (SSet.stdSimplex.δ k)
    (by rw [SSet.stdSimplex.range_δ]; exact SSet.face_singleton_compl_le_boundary k)

def boundaryHorn {n : ℕ} (k : Fin (n + 2)) :
    (Λ[n + 1, k].toSSet : SSet.{u}) ⟶ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).toSSet :=
  SSet.Subcomplex.homOfLE (by
    rw [SSet.horn_eq_iSup]
    exact iSup_le (fun i => SSet.face_singleton_compl_le_boundary i.val))

theorem facet_gluing (n : ℕ) (k : Fin (n + 2)) :
    ∃ j : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).toSSet ⟶ Λ[n + 1, k].toSSet,
      IsPushout ∂Δ[n].ι j (missingFacet k) (boundaryHorn k) := by
  let H : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let F : (Δ[n + 1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {k}ᶜ
  let d := SSet.stdSimplex.δ.{u} k
  let t := ∂Δ[n].ι ≫ d
  have hTF : SSet.Subcomplex.range t = F ⊓ H := by
    ext s z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨?_, ?_⟩
      · change _ ∈ (SSet.stdSimplex.face {k}ᶜ : (Δ[n + 1] : SSet.{u}).Subcomplex).obj s
        rw [← SSet.stdSimplex.range_δ.{u} k]
        exact ⟨x.val, rfl⟩
      · change x.val ∈ (H.preimage d).obj s
        rw [horn_preimage_facet_boundary]
        exact x.property
    · rintro ⟨hF, hH⟩
      change z ∈ (SSet.stdSimplex.face {k}ᶜ : (Δ[n + 1] : SSet.{u}).Subcomplex).obj s at hF
      rw [← SSet.stdSimplex.range_δ.{u} k] at hF
      obtain ⟨x, rfl⟩ := hF
      change x ∈ (H.preimage d).obj s at hH
      rw [horn_preimage_facet_boundary] at hH
      exact ⟨⟨x, hH⟩, rfl⟩
  let j : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).toSSet ⟶ H.toSSet :=
    SSet.Subcomplex.lift t (by rw [hTF]; exact inf_le_right)
  refine ⟨j, ?_⟩
  have bicart : SSet.Subcomplex.BicartSq (SSet.Subcomplex.range t) F H (∂Δ[n + 1]) :=
    ⟨by simpa only [sup_comm] using horn_sup_face_boundary.{u} n k, hTF.symm⟩
  let e := asIso (SSet.Subcomplex.toRange d) ≪≫
    SSet.Subcomplex.eqToIso (SSet.stdSimplex.range_δ k)
  have hr : SSet.Subcomplex.range d = F := SSet.stdSimplex.range_δ.{u} k
  have eh : e.hom ≫ F.ι = d := by
    change (SSet.Subcomplex.toRange d ≫ SSet.Subcomplex.homOfLE hr.le) ≫ F.ι = d
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]
  refine bicart.isPushout.of_iso' (asIso (SSet.Subcomplex.toRange t)) e
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono F.ι]
    simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι, asIso_hom,
      SSet.Subcomplex.toRange_ι, eh, t]
  · rw [← cancel_mono H.ι]
    simp only [Category.assoc, Iso.refl_hom, Category.id_comp, SSet.Subcomplex.homOfLE_ι,
      asIso_hom, SSet.Subcomplex.toRange_ι, j, SSet.Subcomplex.lift_ι]
  · rw [← cancel_mono (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι]
    simp only [Category.assoc, Iso.refl_hom, Category.comp_id, SSet.Subcomplex.homOfLE_ι,
      missingFacet, SSet.Subcomplex.lift_ι, eh, d]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl

noncomputable abbrev intervalEnds : SSet.{u} := (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})

noncomputable abbrev endsToInterval : intervalEnds.{u} ⟶ Δ[1] := coprod.desc e0 e1

theorem endsToInterval_mono : Mono endsToInterval.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  rw [mono_iff_injective]
  have sub (x y : (Δ[0] : SSet.{u}).obj (op d)) : x = y := by
    apply (SSet.yonedaEquiv : (SSet.stdSimplex.obj d ⟶ (Δ[0] : SSet.{u})) ≃ _).symm.injective
    exact SSet.stdSimplex.isTerminalObj₀.{u}.hom_ext _ _
  let e := FunctorToTypes.binaryCoproductIso (Δ[0] : SSet.{u}) Δ[0]
  intro x y h
  obtain ⟨x, rfl⟩ := (epi_iff_surjective _).mp (inferInstance : Epi (e.inv.app (op d))) x
  obtain ⟨y, rfl⟩ := (epi_iff_surjective _).mp (inferInstance : Epi (e.inv.app (op d))) y
  have hx₀ (x : (Δ[0] : SSet.{u}).obj (op d)) :
      endsToInterval.app (op d) (e.inv.app (op d) (Sum.inl x)) = e0.app (op d) x := by
    simp only [e, FunctorToTypes.inl_comp_binaryCoproductIso_inv_apply,
      ← NatTrans.comp_app_apply, endsToInterval, coprod.inl_desc]
  have hx₁ (x : (Δ[0] : SSet.{u}).obj (op d)) :
      endsToInterval.app (op d) (e.inv.app (op d) (Sum.inr x)) = e1.app (op d) x := by
    simp only [e, FunctorToTypes.inr_comp_binaryCoproductIso_inv_apply,
      ← NatTrans.comp_app_apply, endsToInterval, coprod.inr_desc]
  have hn (a b : (Δ[0] : SSet.{u}).obj (op d)) : e0.app (op d) a ≠ e1.app (op d) b := by
    intro eq
    have h01 := congrArg (fun z : (Δ[1] : SSet.{u}).obj (op d) => SSet.stdSimplex.asOrderHom z 0) eq
    change (1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom a 0) =
      (0 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom b 0) at h01
    have ha : SSet.stdSimplex.asOrderHom a 0 = 0 := by
      apply Fin.ext
      have h := (SSet.stdSimplex.asOrderHom a 0).isLt
      omega
    have hb : SSet.stdSimplex.asOrderHom b 0 = 0 := by
      apply Fin.ext
      have h := (SSet.stdSimplex.asOrderHom b 0).isLt
      omega
    rw [ha, hb] at h01
    exact Fin.zero_ne_one h01
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [hx₀, hx₀] at h
      have e : x = y := sub x y
      subst y
      rfl
    | inr y =>
      rw [hx₀, hx₁] at h
      exact (hn x y h).elim
  | inr x =>
    cases y with
    | inl y =>
      rw [hx₁, hx₀] at h
      exact (hn y x h.symm).elim
    | inr y =>
      rw [hx₁, hx₁] at h
      have e : x = y := sub x y
      subst y
      rfl

noncomputable def cylinderEndsCofan (T B : SSet.{u}) :
    IsColimit (BinaryCofan.mk
      (T ◁ (B ◁ (coprod.inl : (Δ[0] : SSet.{u}) ⟶ intervalEnds)))
      (T ◁ (B ◁ (coprod.inr : (Δ[0] : SSet.{u}) ⟶ intervalEnds)))) :=
  (isColimitMapCoconeBinaryCofanEquiv (tensorLeft B ⋙ tensorLeft T) _ _)
    (isColimitOfPreserves (tensorLeft B ⋙ tensorLeft T) (coprodIsCoprod _ _))

noncomputable def monoProductSquare {H T A B : SSet.{u}} (i : H ⟶ T) (j : A ⟶ B)
    [Mono i] [Mono j] : (curriedTensor SSet).PushoutObjObj i j := by
  let k := SSet.Subcomplex.range i
  let l := SSet.Subcomplex.range j
  let Q := SSet.Subcomplex.unionProd.pushoutObjObj k l
  let ek := asIso (SSet.Subcomplex.toRange i)
  let el := asIso (SSet.Subcomplex.toRange j)
  refine ⟨Q.pt, T ◁ el.hom ≫ Q.inl, ek.hom ▷ B ≫ Q.inr, ?_, Q.ι, ?_, ?_⟩
  · refine Q.isPushout.of_iso' (ek ⊗ᵢ el)
      ((Iso.refl T) ⊗ᵢ el) (ek ⊗ᵢ (Iso.refl B)) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (ek.hom ⊗ₘ el.hom) ≫ k.ι ▷ l.toSSet = i ▷ A ≫ (𝟙 T ⊗ₘ el.hom)
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, id_whiskerRight, Category.id_comp,
        Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc]
      simp [ek, k, SSet.Subcomplex.toRange_ι]
    · change (ek.hom ⊗ₘ el.hom) ≫ k.toSSet ◁ l.ι = H ◁ j ≫ (ek.hom ⊗ₘ 𝟙 B)
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, whiskerLeft_id, Category.comp_id,
        Category.assoc, ← whiskerLeft_comp]
      rw [show el.hom ≫ l.ι = j from SSet.Subcomplex.toRange_ι j, whisker_exchange]
    · change (𝟙 T ⊗ₘ el.hom) ≫ Q.inl = (T ◁ el.hom ≫ Q.inl) ≫ 𝟙 _
      simp [MonoidalCategory.tensorHom_def]
    · change (ek.hom ⊗ₘ 𝟙 B) ≫ Q.inr = (ek.hom ▷ B ≫ Q.inr) ≫ 𝟙 _
      simp [MonoidalCategory.tensorHom_def]
  · change (T ◁ el.hom ≫ Q.inl) ≫ Q.ι = T ◁ j
    rw [Category.assoc, Q.inl_ι]
    change T ◁ el.hom ≫ T ◁ l.ι = _
    rw [← whiskerLeft_comp, show el.hom ≫ l.ι = j from SSet.Subcomplex.toRange_ι j]
  · change (ek.hom ▷ B ≫ Q.inr) ≫ Q.ι = i ▷ B
    rw [Category.assoc, Q.inr_ι]
    change ek.hom ▷ B ≫ k.ι ▷ B = _
    rw [← comp_whiskerRight, show ek.hom ≫ k.ι = i from SSet.Subcomplex.toRange_ι i]

theorem monoProductSquare_mono {H T A B : SSet.{u}} (i : H ⟶ T) (j : A ⟶ B)
    [Mono i] [Mono j] : Mono (monoProductSquare i j).ι := by
  change Mono (SSet.Subcomplex.unionProd (SSet.Subcomplex.range i) (SSet.Subcomplex.range j)).ι
  infer_instance


set_option maxHeartbeats 1200000 in
theorem ParametricLift.cylinder {X Y H T A B : SSet.{u}} {p : X ⟶ Y}
    {i : H ⟶ T} {b : T ⟶ Y} {m : A ⟶ B} [Mono m]
    (h : ParametricLift p i b) (a : T ⊗ A ⟶ X) (c₀ c₁ : T ⊗ B ⟶ X)
    (w : H ⊗ B ⟶ X)
    (ha₀ : T ◁ m ≫ c₀ = a) (ha₁ : T ◁ m ≫ c₁ = a)
    (hw₀ : i ▷ B ≫ c₀ = w) (hw₁ : i ▷ B ≫ c₁ = w)
    (ap : a ≫ p = fst T A ≫ b) (c₀p : c₀ ≫ p = fst T B ≫ b)
    (c₁p : c₁ ≫ p = fst T B ≫ b) (wp : w ≫ p = fst H B ≫ i ≫ b) :
    ∃ L : T ⊗ (B ⊗ Δ[1]) ⟶ X,
      T ◁ (B ◁ e0) ≫ L = T ◁ fst B Δ[0] ≫ c₀ ∧
      T ◁ (B ◁ e1) ≫ L = T ◁ fst B Δ[0] ≫ c₁ ∧
      T ◁ (m ▷ Δ[1]) ≫ L = T ◁ fst A Δ[1] ≫ a ∧
      L ≫ p = fst T (B ⊗ Δ[1]) ≫ b := by
  letI := endsToInterval_mono.{u}
  let P := monoProductSquare m endsToInterval
  have Pi₀ : P.inl ≫ P.ι = B ◁ endsToInterval := P.inl_ι
  have Pi₁ : P.inr ≫ P.ι = m ▷ Δ[1] := P.inr_ι
  letI := monoProductSquare_mono m endsToInterval
  let E := cylinderEndsCofan T B
  let c := BinaryCofan.IsColimit.desc E (T ◁ fst B Δ[0] ≫ c₀) (T ◁ fst B Δ[0] ≫ c₁)
  have c0 : T ◁ (B ◁ coprod.inl) ≫ c = T ◁ fst B Δ[0] ≫ c₀ := BinaryCofan.IsColimit.inl_desc E _ _
  have c1 : T ◁ (B ◁ coprod.inr) ≫ c = T ◁ fst B Δ[0] ≫ c₁ := BinaryCofan.IsColimit.inr_desc E _ _
  let a' := T ◁ fst A Δ[1] ≫ a
  let w' := H ◁ fst B Δ[1] ≫ w
  let Q := (tensorLeft T).map_isPushout P.isPushout
  have qAt (j : (Δ[0] : SSet.{u}) ⟶ intervalEnds) (c' : T ⊗ B ⟶ X)
      (hc : T ◁ (B ◁ j) ≫ c = T ◁ fst B Δ[0] ≫ c')
      (ha : T ◁ m ≫ c' = a) :
      T ◁ (A ◁ j) ≫ T ◁ (m ▷ intervalEnds) ≫ c =
        T ◁ (A ◁ j) ≫ T ◁ (A ◁ endsToInterval) ≫ a' := by
    have move := congrArg (fun e => T ◁ e) (whisker_exchange m j)
    simp only [whiskerLeft_comp] at move
    calc
      _ = T ◁ (m ▷ Δ[0]) ≫ T ◁ (B ◁ j) ≫ c :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun e => e ≫ c) move).trans (Category.assoc _ _ _))
      _ = T ◁ fst A Δ[0] ≫ a := by
        rw [hc, ← whiskerLeft_comp_assoc T (m ▷ Δ[0]) (fst B Δ[0]),
          whiskerRight_fst, whiskerLeft_comp_assoc T (fst A Δ[0]) m, ha]
      _ = _ := by
        dsimp only [a']
        rw [← whiskerLeft_comp_assoc T (A ◁ endsToInterval) (fst A Δ[1]), whiskerLeft_fst,
          ← whiskerLeft_comp_assoc T (A ◁ j) (fst A intervalEnds), whiskerLeft_fst]
  have q : T ◁ (m ▷ intervalEnds) ≫ c = T ◁ (A ◁ endsToInterval) ≫ a' := by
    apply BinaryCofan.IsColimit.hom_ext (cylinderEndsCofan T A)
    · exact qAt coprod.inl c₀ c0 ha₀
    · exact qAt coprod.inr c₁ c1 ha₁
  let v := Q.desc c a' q
  have v0 : T ◁ P.inl ≫ v = c := Q.inl_desc _ _ _
  have v1 : T ◁ P.inr ≫ v = a' := Q.inr_desc _ _ _
  have vw : i ▷ P.pt ≫ v = H ◁ P.ι ≫ w' := by
    apply ((tensorLeft H).map_isPushout P.isPushout).hom_ext
    · change H ◁ P.inl ≫ i ▷ P.pt ≫ v = H ◁ P.inl ≫ H ◁ P.ι ≫ w'
      rw [whisker_exchange_assoc, v0, ← whiskerLeft_comp_assoc, Pi₀]
      have atEnd (j : (Δ[0] : SSet.{u}) ⟶ intervalEnds) (c' : T ⊗ B ⟶ X)
          (hc : T ◁ (B ◁ j) ≫ c = T ◁ fst B Δ[0] ≫ c')
          (hw : i ▷ B ≫ c' = w) :
          H ◁ (B ◁ j) ≫ i ▷ (B ⊗ intervalEnds) ≫ c =
            H ◁ (B ◁ j) ≫ H ◁ (B ◁ endsToInterval) ≫ w' := by
        rw [whisker_exchange_assoc i (B ◁ j) c, hc,
          ← whisker_exchange_assoc i (fst B Δ[0]) c', hw]
        dsimp only [w']
        rw [← whiskerLeft_comp_assoc H (B ◁ endsToInterval) (fst B Δ[1]),
          whiskerLeft_fst, ← whiskerLeft_comp_assoc H (B ◁ j) (fst B intervalEnds), whiskerLeft_fst]
      apply BinaryCofan.IsColimit.hom_ext (cylinderEndsCofan H B)
      · exact atEnd coprod.inl c₀ c0 hw₀
      · exact atEnd coprod.inr c₁ c1 hw₁
    · change H ◁ P.inr ≫ i ▷ P.pt ≫ v = H ◁ P.inr ≫ H ◁ P.ι ≫ w'
      rw [whisker_exchange_assoc, v1, ← whiskerLeft_comp_assoc, Pi₁]
      dsimp only [a', w']
      change i ▷ (A ⊗ Δ[1]) ≫ T ◁ fst A Δ[1] ≫ a =
        H ◁ (m ▷ Δ[1]) ≫ H ◁ fst B Δ[1] ≫ w
      rw [← whisker_exchange_assoc i (fst A Δ[1]) a,
        ← whiskerLeft_comp_assoc H (m ▷ Δ[1]) (fst B Δ[1]), whiskerRight_fst,
        whiskerLeft_comp_assoc H (fst A Δ[1]) m, ← hw₀,
        whisker_exchange_assoc i m c₀, ha₀]
  have vp : v ≫ p = fst T P.pt ≫ b := by
    apply Q.hom_ext
    · change T ◁ P.inl ≫ v ≫ p = T ◁ P.inl ≫ fst T P.pt ≫ b
      rw [← Category.assoc, v0, whiskerLeft_fst_assoc]
      have atEnd (j : (Δ[0] : SSet.{u}) ⟶ intervalEnds) (c' : T ⊗ B ⟶ X)
          (hc : T ◁ (B ◁ j) ≫ c = T ◁ fst B Δ[0] ≫ c')
          (hp' : c' ≫ p = fst T B ≫ b) :
          T ◁ (B ◁ j) ≫ c ≫ p = T ◁ (B ◁ j) ≫ fst T (B ⊗ intervalEnds) ≫ b := by
        calc
          _ = (T ◁ (B ◁ j) ≫ c) ≫ p := (Category.assoc _ _ _).symm
          _ = (T ◁ fst B Δ[0] ≫ c') ≫ p := congrArg (fun e => e ≫ p) hc
          _ = _ := by simp only [Category.assoc, hp', whiskerLeft_fst_assoc]
      apply BinaryCofan.IsColimit.hom_ext E
      · exact atEnd coprod.inl c₀ c0 c₀p
      · exact atEnd coprod.inr c₁ c1 c₁p
    · change T ◁ P.inr ≫ v ≫ p = T ◁ P.inr ≫ fst T P.pt ≫ b
      calc
        _ = a' ≫ p := by simpa only [Category.assoc] using congrArg (fun e => e ≫ p) v1
        _ = fst T (A ⊗ Δ[1]) ≫ b := by
          simp only [a', Category.assoc, ap, whiskerLeft_fst_assoc]
        _ = _ := (whiskerLeft_fst_assoc T P.inr b).symm
  have wp' : w' ≫ p = fst H (B ⊗ Δ[1]) ≫ i ≫ b := by
    change (H ◁ fst B Δ[1] ≫ w) ≫ p = _
    rw [Category.assoc, wp, whiskerLeft_fst_assoc]
  obtain ⟨L, Lp, _, Ly⟩ := h P.ι v w' vw vp wp'
  have Le : T ◁ (B ◁ endsToInterval) ≫ L = c := by
    rw [← Pi₀, whiskerLeft_comp_assoc, Lp, v0]
  have endLift (j : (Δ[0] : SSet.{u}) ⟶ intervalEnds) :
      T ◁ (B ◁ (j ≫ endsToInterval)) ≫ L = T ◁ (B ◁ j) ≫ c := by
    rw [whiskerLeft_comp B, whiskerLeft_comp_assoc T, Le]
  refine ⟨L, ?_, ?_, ?_, Ly⟩
  · refine Eq.trans ?_ c0
    simpa only [endsToInterval, coprod.inl_desc] using endLift coprod.inl
  · refine Eq.trans ?_ c1
    simpa only [endsToInterval, coprod.inr_desc] using endLift coprod.inr
  · rw [← Pi₁, whiskerLeft_comp_assoc, Lp, v1]

set_option maxHeartbeats 1200000 in
theorem ParametricLift.cancel {X Y H J T : SSet.{u}} {p : X ⟶ Y}
    {i : H ⟶ J} {k : J ⟶ T} [Mono k] {b : T ⟶ Y}
    (hp : RightFibration p) (hi : ParametricLift p i (k ≫ b))
    (hik : ParametricLift p (i ≫ k) b) : ParametricLift p k b := by
  intro A B m _ a c ac ap cp
  obtain ⟨l, la, lc, lp⟩ := hik m a (i ▷ B ≫ c)
    (by rw [comp_whiskerRight_assoc, ac, whisker_exchange_assoc])
    ap (by simp only [Category.assoc, cp, whiskerRight_fst_assoc])
  -- Join the prescribed facet to the facet of the preliminary lift.
  obtain ⟨L, L₀, L₁, LA, LY⟩ := hi.cylinder (k ▷ A ≫ a) c (k ▷ B ≫ l)
    (i ▷ B ≫ c) ac.symm (by rw [whisker_exchange_assoc, la]) rfl
    (by simpa only [comp_whiskerRight_assoc] using lc)
    (by simp only [Category.assoc, ap, whiskerRight_fst_assoc]) cp
    (by simp only [Category.assoc, lp, whiskerRight_fst_assoc])
    (by simp only [Category.assoc, cp, whiskerRight_fst_assoc])
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) m e1
  have Pi₀ : P.inl ≫ P.ι = B ◁ e1 := P.inl_ι
  have Pi₁ : P.inr ≫ P.ι = m ▷ Δ[1] := P.inr_ι
  let Q := (tensorLeft T).map_isPushout P.isPushout
  let v := T ◁ fst B Δ[0] ≫ l
  let a' := T ◁ fst A Δ[1] ≫ a
  have h : T ◁ (m ▷ Δ[0]) ≫ v = T ◁ (A ◁ e1) ≫ a' := by
    dsimp only [v, a']
    rw [← whiskerLeft_comp_assoc, whiskerRight_fst, whiskerLeft_comp_assoc, la]
    rw [← whiskerLeft_comp_assoc, whiskerLeft_fst]
  let z := Q.desc v a' h
  have z₀ : T ◁ P.inl ≫ z = v := Q.inl_desc _ _ _
  have z₁ : T ◁ P.inr ≫ z = a' := Q.inr_desc _ _ _
  -- Extend the cylinder from its terminal end, the facet, and the fixed parameters.
  let R := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) k P.ι
  have hl := rightAnodyne_pushoutObjObjι R (rightAnodyne_pushoutObjObjι P rightAnodyne_δ₀) p hp
  obtain ⟨W, Wz, WL, WY⟩ := fill_pushoutProduct R hl z L (fst T (B ⊗ Δ[1]) ≫ b)
    (by
      apply ((tensorLeft J).map_isPushout P.isPushout).hom_ext
      · change J ◁ P.inl ≫ k ▷ P.pt ≫ z = J ◁ P.inl ≫ J ◁ P.ι ≫ L
        rw [whisker_exchange_assoc, z₀, ← whiskerLeft_comp_assoc, Pi₀, L₁]
        exact (whisker_exchange_assoc k (fst B Δ[0]) l).symm
      · change J ◁ P.inr ≫ k ▷ P.pt ≫ z = J ◁ P.inr ≫ J ◁ P.ι ≫ L
        rw [whisker_exchange_assoc, z₁, ← whiskerLeft_comp_assoc, Pi₁, LA]
        exact (whisker_exchange_assoc k (fst A Δ[1]) a).symm)
    (by
      trans fst T P.pt ≫ b
      · apply Q.hom_ext
        · change T ◁ P.inl ≫ z ≫ p = T ◁ P.inl ≫ fst T P.pt ≫ b
          calc
            _ = v ≫ p := (Category.assoc _ _ _).symm.trans
              (congrArg (fun e => e ≫ p) z₀)
            _ = fst T (B ⊗ Δ[0]) ≫ b := by
              change (T ◁ fst B Δ[0] ≫ l) ≫ p = _
              rw [Category.assoc, lp, whiskerLeft_fst_assoc]
            _ = _ := (whiskerLeft_fst_assoc T P.inl b).symm
        · change T ◁ P.inr ≫ z ≫ p = T ◁ P.inr ≫ fst T P.pt ≫ b
          calc
            _ = a' ≫ p := (Category.assoc _ _ _).symm.trans
              (congrArg (fun e => e ≫ p) z₁)
            _ = fst T (A ⊗ Δ[1]) ≫ b := by
              change (T ◁ fst A Δ[1] ≫ a) ≫ p = _
              rw [Category.assoc, ap, whiskerLeft_fst_assoc]
            _ = _ := (whiskerLeft_fst_assoc T P.inr b).symm
      · exact (whiskerLeft_fst_assoc T P.ι b).symm)
    (LY.trans (whiskerRight_fst_assoc k (B ⊗ Δ[1]) b).symm)
  refine ⟨T ◁ SSet.ι₀ ≫ W, ?_, ?_, ?_⟩
  · have hA : T ◁ (m ▷ Δ[1]) ≫ W = a' := by
      rw [← Pi₁, whiskerLeft_comp_assoc, Wz, z₁]
    rw [← whiskerLeft_comp_assoc, ← SSet.ι₀_comp, whiskerLeft_comp_assoc, hA]
    change T ◁ (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ T ◁ fst A Δ[1] ≫ a = _
    rw [← whiskerLeft_comp_assoc, SSet.ι₀_fst, whiskerLeft_id, Category.id_comp]
  · have hL : J ◁ SSet.ι₀ ≫ L = c := by
      rw [← cap_e0, whiskerLeft_comp_assoc, L₀, ← whiskerLeft_comp_assoc,
        cap_fst, whiskerLeft_id, Category.id_comp]
    calc
      _ = J ◁ SSet.ι₀ ≫ k ▷ (B ⊗ Δ[1]) ≫ W :=
        (whisker_exchange_assoc k (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) W).symm
      _ = J ◁ SSet.ι₀ ≫ L := congrArg (fun e => J ◁ SSet.ι₀ ≫ e) WL
      _ = c := hL
  · simp only [Category.assoc, WY, whiskerLeft_fst_assoc]

theorem fiberwise_rightFibration_trivial {X₀ Y₀ : SSet.{u}} {p : X₀ ⟶ Y₀}
    (hp : RightFibration p)
    (h : ∀ b : Δ[0] ⟶ Y₀, SSet.modelCategoryQuillen.I.rlp (pullback.snd p b)) :
    SSet.modelCategoryQuillen.I.rlp p := by
  -- Universality in the parameter lets the facet induction extend a homotopy as well as a map.
  have ext : ∀ (n : ℕ) (b : Δ[n] ⟶ Y₀),
      ParametricLift p (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι b := by
    intro n
    induction n with
    | zero => exact fun b => ParametricLift.zero b (h b)
    | succ n ih =>
      intro b
      let k : Fin (n + 2) := Fin.last _
      let bnd : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
      haveI : Mono bnd.ι := inferInstance
      obtain ⟨j, P⟩ := facet_gluing.{u} n k
      have eq : missingFacet k ≫ bnd.ι ≫ b = SSet.stdSimplex.δ k ≫ b := by
        exact SSet.Subcomplex.lift_ι_assoc _ _ b
      have hf : ParametricLift p (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
          (missingFacet k ≫ bnd.ι ≫ b) := eq.symm ▸ ih _
      have h₁ : ParametricLift p (boundaryHorn k) (bnd.ι ≫ b) :=
        ParametricLift.pushout P hf
      have h₂ : ParametricLift p (boundaryHorn k ≫ bnd.ι) b := by
        have eh : boundaryHorn k ≫ bnd.ι = (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι := by
          change boundaryHorn k ≫ ∂Δ[n + 1].ι = _
          simp only [boundaryHorn, SSet.Subcomplex.homOfLE_ι]
        rw [eh]
        have hk : k ≠ 0 := by
          intro e
          have he : n + 1 = 0 := congrArg Fin.val e
          omega
        intro A B m _ a c ac ap cp
        exact ParametricLift.of_rightAnodyne hp
          (le_llp_rlp _ _ (rightHorns_mem hk)) b m a c ac ap cp
      intro A B m _ a c ac ap cp
      exact ParametricLift.cancel hp h₁ h₂ m a c ac ap cp
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  let i : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).toSSet ⟶ Δ[n] := ∂Δ[n].ι
  let z : ⊥_ SSet.{u} ⟶ (Δ[0] : SSet.{u}) := initial.to _
  let u : (Δ[n] : SSet.{u}) ⊗ (⊥_ SSet.{u}) ⟶ X₀ :=
    (IsInitial.isInitialObj (tensorLeft (Δ[n] : SSet.{u})) _ initialIsInitial).to _
  let v := fst (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).toSSet Δ[0] ≫ a
  obtain ⟨l, _, la, lb⟩ := ext n b z u v
    ((IsInitial.isInitialObj (tensorLeft (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).toSSet) _ initialIsInitial).hom_ext _ _)
    ((IsInitial.isInitialObj (tensorLeft (Δ[n] : SSet.{u})) _ initialIsInitial).hom_ext _ _)
    (by simpa only [v, Category.assoc] using congrArg (fun e => fst _ Δ[0] ≫ e) sq.w)
  apply CommSq.HasLift.mk'
  refine ⟨cap _ ≫ l, ?_, ?_⟩
  · have hc : i ≫ cap (Δ[n] : SSet.{u}) = cap _ ≫ i ▷ Δ[0] := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, cap_fst, Category.comp_id, whiskerRight_fst,
          reassoc_of% cap_fst _, Category.id_comp]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    calc
      _ = cap _ ≫ (i ▷ Δ[0]) ≫ l := by rw [← Category.assoc, hc, Category.assoc]
      _ = cap _ ≫ v := congrArg (fun e => cap _ ≫ e) la
      _ = a := by
        change cap _ ≫ fst _ Δ[0] ≫ a = a
        simp only [reassoc_of% cap_fst _, Category.id_comp]
  · calc
      _ = cap _ ≫ (l ≫ p) := Category.assoc _ _ _
      _ = cap _ ≫ fst _ Δ[0] ≫ b := congrArg (fun e => cap _ ≫ e) lb
      _ = b := by simp only [reassoc_of% cap_fst _, Category.id_comp]


end OMA.RelativeLimit

theorem OMA.solution : type_of% @OMA.S_mo_475064.main := by
  intro C D _ _ p _ K f
  constructor
  · intro hp x
    exact OMA.RelativeLimit.homotopyEquivalence_of_trivial
      (SSet.modelCategoryQuillen.I.rlp.of_isPullback
        (OMA.RelativeLimit.cone_isPullback (joinInr Δ[0] K) f p x) hp)
  · intro h
    letI : Mono (joinInr (Δ[0] : SSet) K) := OMA.RelativeLimit.joinInr_mono _ _
    have hq := OMA.RelativeLimit.relativeSlice_rightFibration (joinInr Δ[0] K) f p
    have hf := OMA.RelativeLimit.strictFibers_of_cones (joinInr Δ[0] K) f p h
    exact OMA.RelativeLimit.fiberwise_rightFibration_trivial hq hf
