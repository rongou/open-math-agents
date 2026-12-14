import OMAStatements.S_mo_492133

/-
Crux. For every universe u, every type C : Type u with a SmallCategory instance,
every GrothendieckTopology J on C, every sheaf R of RingCat.{u} on J,
all A I : CochainComplex (SheafOfModules.{u} R) ℤ, all a b : ℤ, every
instance A.IsStrictlyLE a, every instance I.IsStrictlyGE b, every
hI : ∀ i : ℤ, Injective (I.X i), and every n : ℤ, there is an isomorphism
in AddCommGrpCat.{u + 1} from
  hypercohomology (constantIntegers J) (DerivedCategory.Q.obj (localHomSheaf A I)) n
to
  AddCommGrpCat.of (ULift.{u+1} ((CochainComplex.HomComplex A I).homology n)).
The derived category of abelian sheaves uses HasDerivedCategory.standard.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.ComposableArrows Opposite
open OMA.S_mo_492133

universe u v w

noncomputable section

namespace OMA

private def abelianSpectralObject
    {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {B : Type*} [Category B] [Abelian B] {ι : Type*} [Category ι]
    (X : Triangulated.SpectralObject D ι) (F : D ⥤ B)
    [F.IsHomological] [F.ShiftSequence ℤ] : Abelian.SpectralObject B ι where
  H n := X.ω₁ ⋙ F.shift n
  δ' n m h :=
    { app T := F.homologySequenceδ (X.ω₂.obj T) n m h
      naturality _ _ f := F.homologySequenceδ_naturality _ _ (X.ω₂.map f) _ _ h }
  exact₁' n m h T :=
    (F.homologySequence_exact₁ _ (X.ω₂_obj_distinguished T) n m h).exact_toComposableArrows
  exact₂' n T :=
    (F.homologySequence_exact₂ _ (X.ω₂_obj_distinguished T) n).exact_toComposableArrows
  exact₃' n m h T :=
    (F.homologySequence_exact₃ _ (X.ω₂_obj_distinguished T) n m h).exact_toComposableArrows

private def rangeQuotientIso
    {A B C D : AddCommGrpCat.{w}} (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ D) (l : D ⟶ C)
    [Epi k] [Mono l] (h : k ≫ l = f ≫ g)
    (G : AddSubgroup B) (hG : G = g.hom.ker) :
    D ≅ AddCommGrpCat.of (f.hom.range ⧸ G.comap f.hom.range.subtype) := by
  let φ := g.hom.comp f.hom.range.subtype
  have hr : φ.range = l.hom.range := by
    ext x
    constructor
    · rintro ⟨⟨y, a, rfl⟩, rfl⟩
      exact ⟨k a, DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) a⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨a, rfl⟩ := (AddCommGrpCat.epi_iff_surjective k).1 inferInstance z
      exact ⟨⟨f a, a, rfl⟩, (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) a).symm⟩
  have hk : G.comap f.hom.range.subtype = φ.ker := by
    subst G
    rfl
  let el := AddEquiv.ofBijective l.hom.rangeRestrict
    ⟨fun a b h => (AddCommGrpCat.mono_iff_injective l).1 inferInstance (congrArg Subtype.val h),
      l.hom.rangeRestrict_surjective⟩
  let er : l.hom.range ≃+ φ.range := by rw [hr]
  exact (el.trans
    (er.trans
      ((QuotientAddGroup.quotientKerEquivRange φ).symm.trans
        (QuotientAddGroup.quotientAddEquivOfEq hk.symm)))).toAddCommGrpIso

private abbrev intervalMap (S : Abelian.SpectralObject AddCommGrpCat.{w} EInt)
    (n : ℤ) {a b c d : EInt} (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    (S.H n).obj (mk₁ (homOfLE hab)) ⟶ (S.H n).obj (mk₁ (homOfLE hcd)) :=
  (S.H n).map (homMk₁ (homOfLE hac) (homOfLE hbd) (Subsingleton.elim _ _))

private theorem intervalMap_comp (S : Abelian.SpectralObject AddCommGrpCat.{w} EInt)
    (n : ℤ) {a b c d e f : EInt} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hac : a ≤ c) (hbd : b ≤ d) (hce : c ≤ e) (hdf : d ≤ f) :
    intervalMap S n hab hcd hac hbd ≫ intervalMap S n hcd hef hce hdf =
      intervalMap S n hab hef (hac.trans hce) (hbd.trans hdf) := by
  rw [← Functor.map_comp]
  congr 1

private theorem spectralAbuts (S : Abelian.SpectralObject AddCommGrpCat.{w} EInt)
    (b : ℤ)
    (leftZero : ∀ (n : ℤ) {a c : EInt} (h : a ≤ c), c ≤ (b : EInt) →
      IsZero ((S.H n).obj (mk₁ (homOfLE h))))
    (rightZero : ∀ (n : ℤ) {a c : EInt} (h : a ≤ c), (n : EInt) < a →
      IsZero ((S.H n).obj (mk₁ (homOfLE h))))
    (H : ℤ → AddCommGrpCat.{w}) (e : ∀ n, (S.H n).obj (mk₁ (homOfLE bot_le : (⊥ : EInt) ⟶ ⊤)) ≅ H n) :
    Abuts S.E₂SpectralSequence H := by
  let topMap (n : ℤ) (c : EInt) := intervalMap S n (bot_le : (⊥ : EInt) ≤ c)
    (bot_le : (⊥ : EInt) ≤ ⊤) le_rfl le_top ≫ (e n).hom
  let F (n p : ℤ) : AddSubgroup (H n) := (topMap n ((n - p + 1 : ℤ) : EInt)).hom.range
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n p p' h x hx
    rcases hx with ⟨y, rfl⟩
    have h' : ((n - p' + 1 : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) := by simp; omega
    let φ := intervalMap S n (bot_le : (⊥ : EInt) ≤ ((n - p' + 1 : ℤ) : EInt))
      (bot_le : (⊥ : EInt) ≤ ((n - p + 1 : ℤ) : EInt)) le_rfl h'
    refine ⟨φ y, ?_⟩
    change ((φ ≫ topMap n _) y) = topMap n _ y
    have eq : φ ≫ topMap n _ = topMap n _ := by
      dsimp only [φ, topMap]
      rw [← Category.assoc, intervalMap_comp]
    exact congrArg (fun (g : _ ⟶ H n) => g y) eq
  · intro n
    refine ⟨0, n - b + 1, ?_, ?_⟩
    · have hz := rightZero n (le_top : (((n - 0 + 1 : ℤ) : EInt)) ≤ ⊤) (by simp)
      let f := twoδ₂Toδ₁' (⊥ : EInt) ((n - 0 + 1 : ℤ) : EInt) ⊤ bot_le le_top
      have hE : Epi ((S.H n).map f) :=
        (S.exact₂ (homOfLE bot_le) (homOfLE le_top) (homOfLE bot_le)
          (Subsingleton.elim _ _) n).epi_f (hz.eq_of_tgt _ _)
      change (topMap n _).hom.range = ⊤
      rw [AddMonoidHom.range_eq_top]
      exact (AddCommGrpCat.epi_iff_surjective _).1 (epi_comp ((S.H n).map f) (e n).hom)
    · have hz := leftZero n (bot_le : (⊥ : EInt) ≤ ((n - (n - b + 1) + 1 : ℤ) : EInt))
        (by simp; omega)
      change (topMap n _).hom.range = ⊥
      rw [hz.eq_of_src (topMap n _) 0]
      simp
  · intro p q
    let n := p + q
    let r₀ := max 2 (max (p + 2) (q + 2 - b))
    have h₀ : 2 ≤ r₀ := le_max_left _ _
    have hp₀ : p + 2 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hb₀ : q + 2 - b ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨r₀, h₀, ?_, ?_⟩
    · intro r hr
      have hleft := S.isZero_spectralSequence_page_X_of_isZero_H
        Abelian.SpectralObject.coreE₂Cohomological r (h₀.trans hr)
        (p - r, q + r - 1) (p - r + (q + r - 1)) rfl
        ((q + r - 1 : ℤ) : EInt) ((q + r - 1 + 1 : ℤ) : EInt) rfl rfl
        (rightZero _ _ (by simpa only [WithBotTop.coe_lt_coe] using (show _ < _ by omega)))
      have hright := S.isZero_spectralSequence_page_X_of_isZero_H
        Abelian.SpectralObject.coreE₂Cohomological r (h₀.trans hr)
        (p + r, q + 1 - r) (p + r + (q + 1 - r)) rfl
        ((q + 1 - r : ℤ) : EInt) ((q + 1 - r + 1 : ℤ) : EInt) rfl rfl
        (leftZero _ _ (by simp only [WithBotTop.coe_le_coe]; omega))
      exact ⟨hleft.eq_of_src _ _, hright.eq_of_tgt _ _⟩
    · let a := ((q - r₀ + 2 : ℤ) : EInt)
      let c := ((q + r₀ - 1 : ℤ) : EInt)
      let q₀ := (q : EInt)
      let q₁ := ((q + 1 : ℤ) : EInt)
      have ha : a ≤ q₀ := by simp [a, q₀]; omega
      have hq : q₀ ≤ q₁ := by simp [q₀, q₁]
      have hc : q₁ ≤ c := by simp [q₁, c]; omega
      let e₁ := S.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological
        r₀ h₀ (p, q) a q₀ q₁ c rfl rfl rfl rfl (n - 1) n (n + 1) rfl
      let e₂ := S.isoMapFourδ₁Toδ₀' ⊥ a q₀ q₁ c bot_le ha hq hc (n - 1) n (n + 1)
        (leftZero _ _ (by simp [a]; omega))
      let e₃ := S.isoMapFourδ₄Toδ₃' ⊥ q₀ q₁ c ⊤ bot_le hq hc le_top (n - 1) n (n + 1)
        (rightZero _ _ (by simp [n, c]; omega))
      let l₀ : (⊥ : EInt) ⟶ q₀ := homOfLE bot_le
      let l₁ : q₀ ⟶ q₁ := homOfLE hq
      let l₂ : q₁ ⟶ (⊤ : EInt) := homOfLE le_top
      let g₀ := intervalMap S n (bot_le : (⊥ : EInt) ≤ ⊤)
        (le_top : q₀ ≤ ⊤) bot_le le_rfl
      let k := S.toCycles l₀ l₁ (homOfLE bot_le) (Subsingleton.elim _ _) n ≫
        S.πE l₀ l₁ l₂ (n - 1) n (n + 1)
      let l := S.ιE l₀ l₁ l₂ (n - 1) n (n + 1) ≫
        S.fromOpcycles l₁ l₂ (homOfLE le_top) (Subsingleton.elim _ _) n
      have hn₁ : n - 1 + 1 = n := by omega
      have hn₂ : n + 1 = n + 1 := rfl
      have eq : k ≫ l = topMap n q₁ ≫ ((e n).inv ≫ g₀) := by
        simp only [k, l, Category.assoc, S.πE_ιE_assoc l₀ l₁ l₂ (n - 1) n (n + 1) hn₁ hn₂, S.toCycles_i_assoc, S.p_fromOpcycles,
          topMap, Iso.hom_inv_id_assoc]
        rw [intervalMap_comp]
        rw [← Functor.map_comp]
        congr 1
      have hk : F n (p + 1) = (((e n).inv ≫ g₀).hom).ker := by
        have hExact := ShortComplex.ab_exact_iff_range_eq_ker.1 (S.exact₂ l₀
          (homOfLE le_top : q₀ ⟶ ⊤) (homOfLE bot_le) (Subsingleton.elim _ _) n)
        let f₀ := intervalMap S n (bot_le : (⊥ : EInt) ≤ q₀)
          (bot_le : (⊥ : EInt) ≤ ⊤) le_rfl le_top
        have hh : f₀.hom.range = g₀.hom.ker := hExact
        have hidx : n - (p + 1) + 1 = q := by dsimp [n]; omega
        dsimp [F]
        rw [hidx]
        ext x
        change (∃ y, (e n).hom (f₀ y) = x) ↔ g₀ ((e n).inv x) = 0
        constructor
        · rintro ⟨y, rfl⟩
          have hm : f₀ y ∈ g₀.hom.ker := hh ▸ (show f₀ y ∈ f₀.hom.range from ⟨y, rfl⟩)
          change g₀ (f₀ y) = 0 at hm
          simpa only [← AddCommGrpCat.comp_apply, Category.assoc, Iso.hom_inv_id_assoc] using hm
        · intro hx
          obtain ⟨y, hy⟩ := hh.symm ▸ (show (e n).inv x ∈ g₀.hom.ker from hx)
          exact ⟨y, by rw [hy, ← AddCommGrpCat.comp_apply, Iso.inv_hom_id, AddCommGrpCat.id_apply]⟩
      have hidx : n - p + 1 = q + 1 := by dsimp [n]; omega
      have hF : F n p = (topMap n q₁).hom.range := by
        change (topMap n ((n - p + 1 : ℤ) : EInt)).hom.range = _
        rw [hidx]
      refine ⟨e₁ ≪≫ e₂.symm ≪≫ e₃ ≪≫ ?_⟩
      rw [hF]
      exact rangeQuotientIso _ _ k l eq _ hk

section Hypercohomology

variable {B : Type*} [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]

private abbrev hypercohomology (Z : B) (X : DerivedCategory B) (n : ℤ) :
    AddCommGrpCat.{w} :=
  AddCommGrpCat.of ((DerivedCategory.singleFunctor B 0).obj Z ⟶ X⟦n⟧)

private def truncationSpectralObject (Z : B) (X : DerivedCategory B) :
    Abelian.SpectralObject AddCommGrpCat.{w} EInt :=
  abelianSpectralObject (DerivedCategory.TStructure.t.spectralObject X)
    (preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor B 0).obj Z)))

private def truncationSliceIso (X : DerivedCategory B) (q : ℤ) :
    (DerivedCategory.TStructure.t.eTruncGE.obj (q : EInt)).obj
      ((DerivedCategory.TStructure.t.eTruncLT.obj ((q + 1 : ℤ) : EInt)).obj X) ≅
      (DerivedCategory.singleFunctor B q).obj ((DerivedCategory.homologyFunctor B q).obj X) := by
  let t := DerivedCategory.TStructure.t (C := B)
  let Y := (t.eTruncLT.obj ((q + 1 : ℤ) : EInt)).obj X
  let S := (t.eTruncGE.obj (q : EInt)).obj Y
  let F := DerivedCategory.homologyFunctor B q
  letI : Y.IsLE q := t.isLE_eTruncLT_obj_obj q _ (by rfl) X
  letI : S.IsGE q := t.isGE_eTruncGE_obj_obj q _ (by rfl) Y
  letI : S.IsLE q := by
    have e := (t.eTruncLTGEIsoGELT (q : EInt) ((q + 1 : ℤ) : EInt)).app X
    letI : t.IsLE ((t.eTruncGE.obj (q : EInt) ⋙ t.eTruncLT.obj ((q + 1 : ℤ) : EInt)).obj X) q :=
      t.isLE_eTruncLT_obj_obj q ((q + 1 : ℤ) : EInt) (by rfl)
        ((t.eTruncGE.obj (q : EInt)).obj X)
    exact t.isLE_of_iso e q
  let T := (t.eTriangleLTGE.obj ((q + 1 : ℤ) : EInt)).obj X
  let T' := (t.eTriangleLTGE.obj (q : EInt)).obj Y
  have hT := t.eTriangleLTGE_distinguished ((q + 1 : ℤ) : EInt) X
  have hT' := t.eTriangleLTGE_distinguished (q : EInt) Y
  have h₁ : T.obj₃.IsGE (q + 1) := t.isGE_eTruncGE_obj_obj (q + 1) ((q + 1 : ℤ) : EInt) (by rfl) X
  have h₂ : T'.obj₁.IsLE (q - 1) :=
    t.isLE_eTruncLT_obj_obj (q - 1) (q : EInt) (by simp) Y
  letI : Epi (F.map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT q).2
      (((DerivedCategory.isGE_iff _ _).1 h₁ q (by omega)).eq_of_tgt _ _)
  letI : Mono (F.map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (q - 1) q).2
      (((DerivedCategory.isGE_iff _ _).1 h₁ (q - 1) (by omega)).eq_of_src _ _)
  letI : Epi (F.map T'.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T' hT' q (q + 1)).2
      (((DerivedCategory.isLE_iff _ _).1 h₂ (q + 1) (by omega)).eq_of_tgt _ _)
  letI : Mono (F.map T'.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T' hT' q).2
      (((DerivedCategory.isLE_iff _ _).1 h₂ q (by omega)).eq_of_src _ _)
  letI : IsIso (F.map T.mor₁) := isIso_of_mono_of_epi _
  letI : IsIso (F.map T'.mor₂) := isIso_of_mono_of_epi _
  let e₁ := asIso (F.map T.mor₁)
  let e₂ := asIso (F.map T'.mor₂)
  let eH : F.obj S ≅ F.obj X := e₂.symm ≪≫ e₁
  let e := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE S q
  let V := e.choose
  let eS := e.choose_spec.some
  exact eS ≪≫ (DerivedCategory.singleFunctor B q).mapIso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso B q).app V).symm ≪≫
      (F.mapIso eS).symm ≪≫ eH)

private theorem truncationPageTwo (Z : B) (X : DerivedCategory B) (p q : ℤ) :
    Nonempty (((truncationSpectralObject Z X).E₂SpectralSequence.page 2).X (p, q) ≅
      hypercohomology Z
        ((DerivedCategory.singleFunctor B 0).obj ((DerivedCategory.homologyFunctor B q).obj X)) p) := by
  let T := truncationSpectralObject Z X
  let Y := (DerivedCategory.homologyFunctor B q).obj X
  let F := preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor B 0).obj Z))
  let e₁ := T.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
    (p, q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl (p + q) rfl
  exact ⟨e₁ ≪≫ (F.shift (p + q)).mapIso (truncationSliceIso X q) ≪≫
    F.mapIso (((DerivedCategory.singleFunctors B).shiftIso (p + q) (-p) q (by omega)).app Y) ≪≫
    F.mapIso (((DerivedCategory.singleFunctors B).shiftIso p (-p) 0 (by omega)).app Y).symm⟩

private theorem truncationAbuts (Z : B) (X : DerivedCategory B) (b : ℤ) (hX : X.IsGE b)
    (H : ℤ → AddCommGrpCat.{w}) (e : ∀ n, hypercohomology Z X n ≅ H n) :
    Abuts (truncationSpectralObject Z X).E₂SpectralSequence H := by
  let t := DerivedCategory.TStructure.t (C := B)
  let F := preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor B 0).obj Z))
  refine spectralAbuts (truncationSpectralObject Z X) b ?_ ?_ H ?_
  · intro n a c h hc
    change IsZero ((F.shift n).obj ((t.eTruncGE.obj a).obj ((t.eTruncLT.obj c).obj X)))
    letI : t.IsGE X b := hX
    exact (F.shift n).map_isZero ((t.eTruncGE.obj a).map_isZero
      (t.isZero_eTruncLT_obj_obj X b c hc))
  · intro n a c h ha
    change IsZero ((F.shift n).obj ((t.eTruncGE.obj a).obj ((t.eTruncLT.obj c).obj X)))
    induction a using WithBotTop.rec with
    | bot => simp at ha
    | top => exact (F.shift n).map_isZero (by simp)
    | coe a =>
      let Y := (t.eTruncGE.obj (a : EInt)).obj ((t.eTruncLT.obj c).obj X)
      have hna : n < a := by simpa using ha
      have hY := t.isGE_eTruncGE_obj_obj a (a : EInt) le_rfl ((t.eTruncLT.obj c).obj X)
      letI : t.IsGE Y a := hY
      letI : t.IsGE (Y⟦n⟧) (a - n) := t.isGE_shift Y a n (a - n) (by omega)
      have hs : Subsingleton (((DerivedCategory.singleFunctor B 0).obj Z) ⟶ Y⟦n⟧) :=
        subsingleton_of_forall_eq 0 fun f => t.zero f 0 (a - n) (by omega)
      exact AddCommGrpCat.isZero_of_subsingleton (hypercohomology Z Y n)
  · intro n
    exact e n

end Hypercohomology


section GlobalSections

open scoped TensorProduct
open CochainComplex.HomComplex

variable {C : Type u} [SmallCategory C]
variable {R : Cᵒᵖ ⥤ RingCat.{u}}
variable {J : GrothendieckTopology C}

private def weightedRestrict (M : PresheafOfModules.{u} R) (F : Cᵒᵖ ⥤ Type u)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (F.obj X →₀ M.obj X) →ₛₗ[(R.map f).hom] (F.obj Y →₀ M.obj Y) :=
  Finsupp.lsum ℤ fun x => (Finsupp.lsingle (R := R.obj Y) (F.map f x)).comp (M.restrictₛₗ f)

@[simp] private lemma weightedRestrict_single (M : PresheafOfModules.{u} R)
    (F : Cᵒᵖ ⥤ Type u) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : F.obj X) (m : M.obj X) :
    weightedRestrict M F f (Finsupp.single x m) = Finsupp.single (F.map f x) (M.map f m) := by
  rw [weightedRestrict, Finsupp.lsum_single]
  rfl

private def weightedObj (M : PresheafOfModules.{u} R) (F : Cᵒᵖ ⥤ Type u) :
    PresheafOfModules.{u} R where
  obj X := ModuleCat.of _ (F.obj X →₀ M.obj X)
  map {X Y} f := ModuleCat.semilinearMapAddEquiv (R.map f).hom
    (ModuleCat.of _ (F.obj X →₀ M.obj X)) (ModuleCat.of _ (F.obj Y →₀ M.obj Y))
    (weightedRestrict M F f)
  map_id X := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    change weightedRestrict M F (𝟙 X) (Finsupp.single x m) = Finsupp.single x m
    rw [weightedRestrict_single, F.map_id, M.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    change weightedRestrict M F (f ≫ g) (Finsupp.single x m) =
      weightedRestrict M F g (weightedRestrict M F f (Finsupp.single x m))
    erw [weightedRestrict_single, weightedRestrict_single, weightedRestrict_single]
    rw [F.map_comp, types_comp_apply, M.map_comp_apply]
    rfl

private def weightedMapApp (M : PresheafOfModules.{u} R) {F G : Cᵒᵖ ⥤ Type u}
    (a : F ⟶ G) (X : Cᵒᵖ) :
    (F.obj X →₀ M.obj X) →ₗ[R.obj X] (G.obj X →₀ M.obj X) :=
  Finsupp.lsum ℤ fun x => Finsupp.lsingle (a.app X x)

@[simp] private lemma weightedMapApp_single (M : PresheafOfModules.{u} R)
    {F G : Cᵒᵖ ⥤ Type u} (a : F ⟶ G) (X : Cᵒᵖ) (x : F.obj X) (m : M.obj X) :
    weightedMapApp M a X (Finsupp.single x m) = Finsupp.single (a.app X x) m := by
  simp [weightedMapApp, Finsupp.lsum_single]

private def weighted (M : PresheafOfModules.{u} R) :
    (Cᵒᵖ ⥤ Type u) ⥤ PresheafOfModules.{u} R where
  obj := weightedObj M
  map a := {
    app X := ModuleCat.ofHom (weightedMapApp M a X)
    naturality {X Y} f := by
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext
      intro x m
      change weightedMapApp M a Y (weightedRestrict M _ f (Finsupp.single x m)) =
        weightedRestrict M _ f (weightedMapApp M a X (Finsupp.single x m))
      erw [weightedRestrict_single, weightedMapApp_single, weightedMapApp_single, weightedRestrict_single]
      rw [NatTrans.naturality_apply]
      rfl }
  map_id F := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    exact weightedMapApp_single M (𝟙 F) X x m
  map_comp a b := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    change weightedMapApp M (a ≫ b) X (Finsupp.single x m) =
      weightedMapApp M b X (weightedMapApp M a X (Finsupp.single x m))
    simp only [weightedMapApp_single, NatTrans.comp_app, types_comp_apply]

private abbrev onOver (M : PresheafOfModules.{u} R) (U : C) :=
  (PresheafOfModules.pushforward₀ (Over.forget U) R).obj M

private def moduleLocalHom (M N : PresheafOfModules.{u} R) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (onOver M U.unop ⟶ onOver N U.unop)
  map f := AddCommGrpCat.ofHom {
    toFun := fun z => (PresheafOfModules.pushforward₀ (Over.map f.unop) _).map z
    map_zero' := rfl
    map_add' _ _ := rfl }
  map_id U := by
    apply AddCommGrpCat.ext
    intro z
    apply PresheafOfModules.hom_ext
    intro W
    change z.app (op ((Over.map (𝟙 U.unop)).obj W.unop)) = z.app W
    apply eq_of_heq
    congr 1
    simp [Over.mapId_eq]
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro z
    apply PresheafOfModules.hom_ext
    intro W
    change z.app (op ((Over.map (g.unop ≫ f.unop)).obj W.unop)) =
      z.app (op ((Over.map f.unop).obj ((Over.map g.unop).obj W.unop)))
    apply eq_of_heq
    congr 1
    rw [Over.mapComp_eq]
    rfl

private def weightedHomToLocal (M N : PresheafOfModules.{u} R) (F : Cᵒᵖ ⥤ Type u)
    (φ : (weighted M).obj F ⟶ N) :
    F ⟶ moduleLocalHom M N ⋙ forget AddCommGrpCat := {
  app U := ↾fun x => {
    app W := by
      change M.obj (op W.unop.left) ⟶ N.obj (op W.unop.left)
      exact ModuleCat.ofHom ((φ.app (op W.unop.left)).hom.comp
        (Finsupp.lsingle (F.map W.unop.hom.op x)))
    naturality {X Y} g := by
      apply ModuleCat.hom_ext
      ext m
      let f : Y.unop.left ⟶ X.unop.left := g.unop.left
      change φ.app (op Y.unop.left) (Finsupp.single (F.map Y.unop.hom.op x)
          (M.map f.op m)) =
        N.map f.op (φ.app (op X.unop.left) (Finsupp.single (F.map X.unop.hom.op x) m))
      have eq := PresheafOfModules.naturality_apply φ f.op
        (Finsupp.single (F.map X.unop.hom.op x) m)
      change φ.app (op Y.unop.left)
          (weightedRestrict M F f.op (Finsupp.single (F.map X.unop.hom.op x) m)) = _ at eq
      erw [weightedRestrict_single, ← types_comp_apply, ← F.map_comp, ← op_comp,
        show f ≫ X.unop.hom = Y.unop.hom from g.unop.w] at eq
      exact eq }
  naturality U V f := by
    ext x
    apply PresheafOfModules.hom_ext
    intro W
    change ModuleCat.ofHom ((φ.app (op W.unop.left)).hom.comp
        (Finsupp.lsingle (F.map W.unop.hom.op (F.map f x)))) =
      ModuleCat.ofHom ((φ.app (op W.unop.left)).hom.comp
        (Finsupp.lsingle (F.map (W.unop.hom ≫ f.unop).op x)))
    rw [op_comp, F.map_comp]
    rfl }

private theorem overMkId_eq {U V : C} (f : V ⟶ U) :
    (Over.map f).obj (Over.mk (𝟙 V)) = Over.mk f := by
  change Over.mk (𝟙 V ≫ f) = Over.mk f
  rw [Category.id_comp]

private theorem overMk_eta {U : C} (W : Over U) : Over.mk W.hom = W := by
  cases W with
  | mk L T f =>
    obtain ⟨⟨⟩⟩ := T
    rfl

private theorem onOverApp_heq {U : C} {M N : PresheafOfModules.{u} R}
    (z : onOver M U ⟶ onOver N U) {X Y : (Over U)ᵒᵖ} (h : X = Y) :
    HEq (z.app X) (z.app Y) := by
  cases h
  rfl

private abbrev localAt (M N : PresheafOfModules.{u} R) {F : Cᵒᵖ ⥤ Type u}
    (α : F ⟶ moduleLocalHom M N ⋙ forget AddCommGrpCat) (X : Cᵒᵖ) (x : F.obj X) :
    onOver M X.unop ⟶ onOver N X.unop := α.app X x

private lemma localAt_naturality (M N : PresheafOfModules.{u} R) {F : Cᵒᵖ ⥤ Type u}
    (α : F ⟶ moduleLocalHom M N ⋙ forget AddCommGrpCat) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj X) (W : (Over Y.unop)ᵒᵖ) :
    (localAt M N α Y (F.map f x)).app W =
      (localAt M N α X x).app (op ((Over.map f.unop).obj W.unop)) := by
  have e : localAt M N α Y (F.map f x) =
      (PresheafOfModules.pushforward₀ (Over.map f.unop) _).map (localAt M N α X x) :=
    NatTrans.naturality_apply α f x
  rw [e]
  rfl

private def weightedLocalToHom (M N : PresheafOfModules.{u} R) (F : Cᵒᵖ ⥤ Type u)
    (α : F ⟶ moduleLocalHom M N ⋙ forget AddCommGrpCat) :
    (weighted M).obj F ⟶ N where
  app X := ModuleCat.ofHom (Finsupp.lsum ℤ fun x =>
    ((localAt M N α X x).app (op (Over.mk (𝟙 X.unop)))).hom)
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    let appAt (T : Cᵒᵖ) (y : F.obj T) : M.obj T →ₗ[R.obj T] N.obj T :=
      ((localAt M N α T y).app (op (Over.mk (𝟙 T.unop)))).hom
    change Finsupp.lsum ℤ (appAt Y) (weightedRestrict M F f (Finsupp.single x m)) =
      N.map f (Finsupp.lsum ℤ (appAt X) (Finsupp.single x m))
    refine (congrArg (fun z => Finsupp.lsum ℤ (appAt Y) z)
      (weightedRestrict_single M F f x m)).trans ?_
    refine (Finsupp.lsum_single ..).trans (Eq.trans ?_
      (congrArg (fun z : N.obj X => N.map f z) (Finsupp.lsum_single ..)).symm)
    let g : Over.mk f.unop ⟶ Over.mk (𝟙 X.unop) := Over.homMk f.unop (by simp)
    have eq := PresheafOfModules.naturality_apply (localAt M N α X x) g.op m
    have h : ((localAt M N α X x).app
        (op ((Over.map f.unop).obj (Over.mk (𝟙 Y.unop))))) =
        (localAt M N α X x).app (op (Over.mk f.unop)) := by
      apply eq_of_heq
      apply onOverApp_heq
      exact congrArg (op : Over X.unop → _) (overMkId_eq f.unop)
    have h₂ : (localAt M N α Y (F.map f x)).app (op (Over.mk (𝟙 Y.unop))) =
        (localAt M N α X x).app (op (Over.mk f.unop)) :=
      (localAt_naturality M N α f x _).trans h
    change (((localAt M N α Y (F.map f x)).app (op (Over.mk (𝟙 Y.unop)))).hom)
       (M.map f m) = _
    rw [h₂]
    exact eq

private def weightedHomEquiv (M N : PresheafOfModules.{u} R) (F : Cᵒᵖ ⥤ Type u) :
    ((weighted M).obj F ⟶ N) ≃ (F ⟶ moduleLocalHom M N ⋙ forget AddCommGrpCat) where
  toFun := weightedHomToLocal M N F
  invFun := weightedLocalToHom M N F
  left_inv φ := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    let h (y : F.obj X) : M.obj X →ₗ[R.obj X] N.obj X :=
      (φ.app X).hom.comp (Finsupp.lsingle (F.map (𝟙 X.unop).op y))
    change Finsupp.lsum ℤ h (Finsupp.single x m) = φ.app X (Finsupp.single x m)
    rw [Finsupp.lsum_single]
    change φ.app X (Finsupp.single (F.map (𝟙 X.unop).op x) m) = _
    change φ.app X (Finsupp.single (F.map (𝟙 X) x) m) = _
    rw [F.map_id]
    rfl
  right_inv α := by
    ext X x
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    ext m
    let f := W.unop.hom.op
    let h (y : F.obj (op W.unop.left)) :
        M.obj (op W.unop.left) →ₗ[R.obj (op W.unop.left)] N.obj (op W.unop.left) :=
      ((localAt M N α (op W.unop.left) y).app (op (Over.mk (𝟙 W.unop.left)))).hom
    change Finsupp.lsum ℤ h (Finsupp.single (F.map f x) m) =
      ((localAt M N α X x).app W) m
    refine (Finsupp.lsum_single ..).trans ?_
    have e : (Over.map f.unop).obj (Over.mk (𝟙 W.unop.left)) = W.unop :=
      (overMkId_eq f.unop).trans (overMk_eta W.unop)
    have eq : (localAt M N α (op W.unop.left) (F.map f x)).app
        (op (Over.mk (𝟙 W.unop.left))) = (localAt M N α X x).app W :=
      (localAt_naturality M N α f x _).trans
        (eq_of_heq (onOverApp_heq (localAt M N α X x) (congrArg op e)))
    exact ConcreteCategory.congr_hom eq m

private lemma weightedHomEquiv_naturality (M N : PresheafOfModules.{u} R)
    {F G : Cᵒᵖ ⥤ Type u} (a : F ⟶ G) (φ : (weighted M).obj G ⟶ N) :
    weightedHomEquiv M N F ((weighted M).map a ≫ φ) =
      a ≫ weightedHomEquiv M N G φ := by
  ext U x
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  ext m
  change φ.app (op W.unop.left)
      (weightedMapApp M a (op W.unop.left) (Finsupp.single (F.map W.unop.hom.op x) m)) =
    φ.app (op W.unop.left) (Finsupp.single (G.map W.unop.hom.op (a.app U x)) m)
  exact congrArg (fun z => φ.app (op W.unop.left) z)
    ((weightedMapApp_single M a _ _ _).trans
      (congrArg (fun y => Finsupp.single y m) (NatTrans.naturality_apply a W.unop.hom.op x)))


private lemma weightedMono (M : PresheafOfModules.{u} R) {F G : Cᵒᵖ ⥤ Type u}
    (a : F ⟶ G) (ha : ∀ U, Function.Injective (a.app U)) : Mono ((weighted M).map a) := by
  apply (PresheafOfModules.toPresheaf R).mono_of_mono_map
  refine (NatTrans.mono_iff_mono_app _).mpr fun U => (AddCommGrpCat.mono_iff_injective _).mpr ?_
  classical
  let e : F.obj U ↪ G.obj U := ⟨a.app U, ha U⟩
  have h : Finsupp.embDomain e = weightedMapApp M a U := by
    funext x
    induction x using Finsupp.induction with
    | zero => simp
    | single_add y m x _ _ ih =>
      rw [Finsupp.embDomain_add, _root_.map_add, Finsupp.embDomain_single,
        weightedMapApp_single, ih]
      rfl
  exact h ▸ Finsupp.embDomain_injective e

private lemma weightedLocallySurj (J : GrothendieckTopology C) (M : PresheafOfModules.{u} R)
    {F G : Cᵒᵖ ⥤ Type u} (a : F ⟶ G) [Presheaf.IsLocallySurjective J a] :
    Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R).map ((weighted M).map a)) where
  imageSieve_mem {U} := by
    let φ := (PresheafOfModules.toPresheaf R).map ((weighted M).map a)
    intro x
    change G.obj (op U) →₀ M.obj (op U) at x
    induction x using Finsupp.induction with
    | zero =>
      apply J.superset_covering _ (J.top_mem U)
      intro V f _
      refine ⟨0, ?_⟩
      change weightedMapApp M a (op V) 0 = weightedRestrict M G f.op 0
      rw [map_zero, map_zero]
    | single_add y m x _ _ ih =>
      apply J.superset_covering _ (J.intersection_covering (Presheaf.imageSieve_mem J a y) ih)
      intro V f h
      obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := h
      change F.obj (op V) →₀ M.obj (op V) at w
      refine ⟨(Finsupp.single z (M.restrictₛₗ f.op m) + w : F.obj (op V) →₀ M.obj (op V)), ?_⟩
      change weightedMapApp M a (op V) (Finsupp.single z (M.restrictₛₗ f.op m) + w) =
        weightedRestrict M G f.op (Finsupp.single y m + x)
      rw [_root_.map_add, _root_.map_add]
      refine congrArg₂ (· + ·) ?_ hw
      rw [weightedMapApp_single, weightedRestrict_single]
      exact congrArg (fun t => Finsupp.single t (M.restrictₛₗ f.op m)) hz

private lemma sieveInclusionLocallySurj (J : GrothendieckTopology C)
    {U : C} (S : Sieve U) (hS : S ∈ J U) : Presheaf.IsLocallySurjective J S.functorInclusion where
  imageSieve_mem {V} f := by
    apply J.superset_covering _ (J.pullback_stable f hS)
    intro W g hg
    exact ⟨⟨g ≫ f, hg⟩, rfl⟩

-- The weighted free module on a covering sieve sheafifies to the weighted module on the representable.
private lemma moduleLocalHom_isSheaf {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : PresheafOfModules.{u} R.obj) (N : SheafOfModules.{u} R) :
    Presheaf.IsSheaf J (moduleLocalHom M N.val) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat)).mpr
  apply (isSheaf_iff_isSheaf_of_type J _).mpr
  intro U S hS
  apply Presieve.isSheafFor_iff_yonedaSheafCondition.mpr
  intro t
  let a := S.functorInclusion
  let L := PresheafOfModules.sheafification (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  haveI : Presheaf.IsLocallySurjective J a := sieveInclusionLocallySurj J S hS
  haveI : Mono ((weighted M).map a) := weightedMono M a (fun _ => Subtype.val_injective)
  have hW : J.W ((PresheafOfModules.toPresheaf R.obj).map ((weighted M).map a)) :=
    (GrothendieckTopology.W_iff_isLocallyBijective _ _).mpr
      ⟨Presheaf.isLocallyInjective_of_injective _ _
        (fun V => (AddCommGrpCat.mono_iff_injective _).mp
          ((NatTrans.mono_iff_mono_app _).mp (Functor.map_mono _ _) V)),
        weightedLocallySurj J M a⟩
  haveI : IsIso (L.map ((weighted M).map a)) := by
    change ((MorphismProperty.isomorphisms _).inverseImage L) ((weighted M).map a)
    rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms (𝟙 R.obj)]
    exact hW
  let e (F : Cᵒᵖ ⥤ Type u) :=
    (adj.homEquiv ((weighted M).obj F) N).trans (weightedHomEquiv M N.val F)
  have hn (k : L.obj ((weighted M).obj (yoneda.obj U)) ⟶ N) :
      e _ (L.map ((weighted M).map a) ≫ k) = a ≫ e _ k := by
    change weightedHomEquiv _ _ _ (adj.homEquiv _ _ (L.map _ ≫ k)) = _
    rw [adj.homEquiv_naturality_left]
    exact weightedHomEquiv_naturality M N.val a _
  refine ⟨e _ (inv (L.map ((weighted M).map a)) ≫ (e _).symm t), ?_, ?_⟩
  · change a ≫ e _ _ = t
    rw [← hn, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  · intro g hg
    obtain ⟨k, rfl⟩ := (e _).surjective g
    apply congrArg (e _)
    change a ≫ e _ k = t at hg
    rw [← hn] at hg
    rw [← (e _).injective (hg.trans ((e _).apply_symm_apply t).symm), IsIso.inv_hom_id_assoc]

private abbrev AbPre (C : Type u) [SmallCategory C] := Cᵒᵖ ⥤ AddCommGrpCat.{u}
private abbrev AbSh (J : GrothendieckTopology C) := Sheaf J AddCommGrpCat.{u}
private abbrev abForget (J : GrothendieckTopology C) := sheafToPresheaf J AddCommGrpCat.{u}
private abbrev abSheafify (J : GrothendieckTopology C) := presheafToSheaf J AddCommGrpCat.{u}
private abbrev abAdj (J : GrothendieckTopology C) := sheafificationAdjunction J AddCommGrpCat.{u}

private def PointwiseTorsionFree (X : AbPre C) : Prop :=
  ∀ U, Module.IsTorsionFree ℤ (X.obj U)

private theorem PointwiseTorsionFree.of_mono {X Y : AbPre C} (i : X ⟶ Y) [Mono i]
    (hY : PointwiseTorsionFree Y) : PointwiseTorsionFree X := by
  intro U
  letI := hY U
  exact Function.Injective.moduleIsTorsionFree (i.app U).hom
    ((AddCommGrpCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app i).mp inferInstance U))
    (fun r x => map_zsmul (i.app U).hom r x)

-- These inclusions stay monic after tensoring pointwise with any abelian presheaf.
private structure ExtendsPure (P : AbPre C) : Prop where
  lift : ∀ {X Y : AbPre C} (i : X ⟶ Y) [Mono i],
    PointwiseTorsionFree Y → PointwiseTorsionFree (cokernel i) →
    ∀ f : X ⟶ P, ∃ g : Y ⟶ P, i ≫ g = f

private theorem sheafInjective_extendsPure (P : AbSh J) [Injective P] :
    ExtendsPure ((abForget J).obj P) := by
  letI : Injective ((abForget J).obj P) := Injective.injective_of_adjoint (abAdj J) P
  constructor
  intro X Y i hi hY hQ f
  exact ⟨Injective.factorThru f i, Injective.comp_factorThru f i⟩

private abbrev abFree (Y : AbPre C) :=
  (Y ⋙ forget AddCommGrpCat) ⋙ AddCommGrpCat.free

private abbrev abFreeπ (Y : AbPre C) : abFree Y ⟶ Y :=
  CategoryTheory.Functor.whiskerLeft Y AddCommGrpCat.adj.counit

private theorem abFreeπ_epi (Y : AbPre C) : Epi (abFreeπ Y) := by
  refine (NatTrans.epi_iff_epi_app _).mpr fun U => (AddCommGrpCat.epi_iff_surjective _).mpr ?_
  intro y
  refine ⟨FreeAbelianGroup.of y, ?_⟩
  change FreeAbelianGroup.lift id (FreeAbelianGroup.of y) = y
  simp

private theorem abFree_torsionFree (Y : AbPre C) : PointwiseTorsionFree (abFree Y) := by
  intro U
  change Module.IsTorsionFree ℤ (FreeAbelianGroup (Y.obj U))
  infer_instance

-- Lift over a free presheaf, then subtract an extension of the error on the kernel.
private theorem pure_lift {S : ShortComplex (AbSh J)} (hS : S.ShortExact)
    (hF : ExtendsPure ((abForget J).obj S.X₁)) {X : AbPre C} (hX : PointwiseTorsionFree X)
    (a : X ⟶ (abForget J).obj S.X₃) :
    ∃ b : X ⟶ (abForget J).obj S.X₂, b ≫ (abForget J).map S.g = a := by
  let F := abForget J
  let L := abSheafify J
  let adj := abAdj J
  let f := F.map S.f
  let g := F.map S.g
  let Y := pullback g a
  let d : abFree Y ⟶ X := abFreeπ Y ≫ pullback.snd g a
  let c : abFree Y ⟶ F.obj S.X₂ := abFreeπ Y ≫ pullback.fst g a
  have hdc : c ≫ g = d ≫ a := by
    simp only [c, d, Category.assoc, pullback.condition]
  let i := kernel.ι d
  have hi : i ≫ c ≫ g = 0 := by rw [hdc, ← Category.assoc, kernel.condition, zero_comp]
  let lk := isLimitForkMapOfIsLimit' F S.zero hS.fIsKernel
  let k : kernel d ⟶ F.obj S.X₁ :=
    lk.lift <| KernelFork.ofι (i ≫ c) (by simpa [g, Category.assoc] using hi)
  have hk : k ≫ f = i ≫ c :=
    lk.fac _ WalkingParallelPair.zero
  have hQ : PointwiseTorsionFree (cokernel i) :=
    PointwiseTorsionFree.of_mono (Abelian.factorThruCoimage d) hX
  obtain ⟨e, he⟩ := hF.lift i (abFree_torsionFree Y) hQ k
  let c' := c - e ≫ f
  have hc' : i ≫ c' = 0 := by
    simp [c', Preadditive.comp_sub, ← Category.assoc, he, hk]
  have he' : c' ≫ g = d ≫ a := by
    have hfg : f ≫ g = 0 := by simp [f, g, ← F.map_comp, S.zero]
    simp [c', Preadditive.sub_comp, Category.assoc, hfg, hdc]
  let e' := cokernel.desc i c' hc'
  have he'' : cokernel.π i ≫ e' = c' := cokernel.π_desc _ _ _
  let j : cokernel i ⟶ X := Abelian.factorThruCoimage d
  have hj : cokernel.π i ≫ j = d := Abelian.coimage.fac d
  haveI : Epi (L.map d) := by
    letI : Epi S.g := hS.epi_g
    letI : Epi (L.map g) := by
      let ε := adj.counit
      have h := ε.naturality S.g
      haveI : Epi (ε.app S.X₂ ≫ S.g) := inferInstance
      haveI : Epi (L.map g ≫ ε.app S.X₃) := h ▸ inferInstance
      have heq : (L.map g ≫ ε.app S.X₃) ≫ inv (ε.app S.X₃) = L.map g := by
        simp
      rw [← heq]
      infer_instance
    letI : Epi (abFreeπ Y) := abFreeπ_epi Y
    haveI : Epi (L.map (pullback.snd g a)) := by
      let e := PreservesPullback.iso L g a
      haveI : Epi (e.hom ≫ pullback.snd (L.map g) (L.map a)) := inferInstance
      simpa [e] using (inferInstance : Epi (e.hom ≫ pullback.snd (L.map g) (L.map a)))
    dsimp [d]
    rw [L.map_comp]
    infer_instance
  haveI : IsIso (L.map j) := by
    haveI : Epi (L.map j) := by
      haveI : Epi (L.map (cokernel.π i) ≫ L.map j) := by rw [← L.map_comp, hj]; infer_instance
      exact epi_of_epi (L.map (cokernel.π i)) _
    exact isIso_of_mono_of_epi _
  let b' := inv (L.map j) ≫ (adj.homEquiv _ _).symm e'
  let b := adj.homEquiv X S.X₂ b'
  refine ⟨b, ?_⟩
  have hb : j ≫ b = e' := by
    rw [← adj.homEquiv_naturality_left]
    change (adj.homEquiv _ _) (L.map j ≫ inv (L.map j) ≫ _) = _
    rw [IsIso.hom_inv_id_assoc]
    exact (adj.homEquiv _ _).apply_symm_apply _
  have h : d ≫ b = c' := by rw [← hj, Category.assoc, hb, he'']
  apply (adj.homEquiv X S.X₃).symm.injective
  rw [← cancel_epi (L.map d)]
  change L.map d ≫ (adj.homEquiv _ _).symm (b ≫ g) =
    L.map d ≫ (adj.homEquiv _ _).symm a
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_left_symm]
  rw [← Category.assoc, h, he']

private theorem pure_quotient {S : ShortComplex (AbSh J)} (hS : S.ShortExact)
    (hF : ExtendsPure ((abForget J).obj S.X₁)) (hG : ExtendsPure ((abForget J).obj S.X₂)) :
    ExtendsPure ((abForget J).obj S.X₃) := by
  constructor
  intro P Q i hi hQ hflat a
  obtain ⟨b, hb⟩ := pure_lift hS hF (PointwiseTorsionFree.of_mono i hQ) a
  obtain ⟨c, hc⟩ := hG.lift i hQ hflat b
  exact ⟨c ≫ (abForget J).map S.g, by rw [← Category.assoc, hc, hb]⟩

private abbrev constantZPre (C : Type u) [SmallCategory C] : AbPre C :=
  (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))

private abbrev constantZSh (J : GrothendieckTopology C) := (abSheafify J).obj (constantZPre C)

private abbrev sectionHom (J : GrothendieckTopology C) :=
  preadditiveCoyoneda.obj (op (constantZSh J))

private lemma pure_sections_epi {S : ShortComplex (AbSh J)} (hS : S.ShortExact)
    (hF : ExtendsPure ((abForget J).obj S.X₁)) : Epi ((sectionHom J).map S.g) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro a
  let adj := abAdj J
  obtain ⟨b, hb⟩ := pure_lift hS hF (X := constantZPre C)
    (by intro U; change Module.IsTorsionFree ℤ (ULift.{u} ℤ); infer_instance)
    (adj.homEquiv _ _ a)
  refine ⟨(adj.homEquiv _ _).symm b, ?_⟩
  apply (adj.homEquiv (constantZPre C) S.X₃).injective
  change adj.homEquiv _ _ ((adj.homEquiv _ _).symm b ≫ S.g) = _
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, hb]

section TensorLocal


private lemma intTensor_hom_ext {M N K : Type u} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup K] {f g : M ⊗[ℤ] N →+ K}
    (h : ∀ m n, f (m ⊗ₜ n) = g (m ⊗ₜ n)) : f = g := by
  exact congrArg LinearMap.toAddMonoidHom
    (TensorProduct.ext' (g := f.toIntLinearMap) (h := g.toIntLinearMap) h)

private def tensorIntRestrict (M : PresheafOfModules.{u} R)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {U V : Cᵒᵖ} (f : U ⟶ V) :
    M.obj U ⊗[ℤ] P.obj U →ₗ[ℤ] M.obj V ⊗[ℤ] P.obj V :=
  TensorProduct.map ((M.restrictₛₗ f).toAddMonoidHom.toIntLinearMap)
    (P.map f).hom.toIntLinearMap

private def tensorRestrict (M : PresheafOfModules.{u} R) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (M.obj U ⊗[ℤ] P.obj U) →ₛₗ[(R.map f).hom] (M.obj V ⊗[ℤ] P.obj V) where
  toFun := tensorIntRestrict M P f
  map_add' := map_add (tensorIntRestrict M P f)
  map_smul' r x := by
    change tensorIntRestrict M P f (r • x) = R.map f r • tensorIntRestrict M P f x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m p =>
      let F := M.restrictₛₗ f
      change F (r • m) ⊗ₜ P.map f p = R.map f r • (F m ⊗ₜ P.map f p)
      rw [map_smulₛₗ]
      rfl
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, smul_add, hx, hy]

private lemma tensorRestrict_tmul (M : PresheafOfModules.{u} R) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    {U V : Cᵒᵖ} (f : U ⟶ V) (m : M.obj U) (p : P.obj U) :
    tensorRestrict M P f (m ⊗ₜ p) = M.map f m ⊗ₜ P.map f p := rfl

private def tensorObj (M : PresheafOfModules.{u} R) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    PresheafOfModules.{u} R where
  obj U := ModuleCat.of _ (M.obj U ⊗[ℤ] P.obj U)
  map f := ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _ (tensorRestrict M P f)
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply intTensor_hom_ext
    intro m p
    change tensorRestrict M P (𝟙 U) (m ⊗ₜ p) = _
    rw [tensorRestrict_tmul, P.map_id]
    have hm : M.map (𝟙 U) m = m := by rw [M.map_id]; rfl
    rw [hm]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply intTensor_hom_ext
    intro m p
    change tensorRestrict M P (f ≫ g) (m ⊗ₜ p) =
      tensorRestrict M P g (tensorRestrict M P f (m ⊗ₜ p))
    change (M.restrictₛₗ (f ≫ g) m ⊗ₜ[ℤ] P.map (f ≫ g) p) =
      (M.restrictₛₗ g (M.restrictₛₗ f m) ⊗ₜ[ℤ] P.map g (P.map f p))
    exact congrArg₂ (fun a b => a ⊗ₜ[ℤ] b) (M.map_comp_apply f g m)
      (by rw [P.map_comp]; rfl)

private def tensorIntMapApp (M : PresheafOfModules.{u} R)
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (a : P ⟶ Q) (U : Cᵒᵖ) :
    (M.obj U ⊗[ℤ] P.obj U) →ₗ[ℤ] (M.obj U ⊗[ℤ] Q.obj U) :=
  TensorProduct.map LinearMap.id (a.app U).hom.toIntLinearMap

private def tensorMapApp (M : PresheafOfModules.{u} R)
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (a : P ⟶ Q) (U : Cᵒᵖ) :
    (M.obj U ⊗[ℤ] P.obj U) →ₗ[R.obj U] (M.obj U ⊗[ℤ] Q.obj U) where
  toFun := tensorIntMapApp M a U
  map_add' := map_add (tensorIntMapApp M a U)
  map_smul' r x := by
    change tensorIntMapApp M a U (r • x) = r • tensorIntMapApp M a U x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m p => rfl
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

private lemma tensorMapApp_tmul (M : PresheafOfModules.{u} R)
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (a : P ⟶ Q) (U : Cᵒᵖ) (m : M.obj U) (p : P.obj U) :
    tensorMapApp M a U (m ⊗ₜ p) = m ⊗ₜ a.app U p := rfl

set_option maxHeartbeats 1000000 in
private def tensorMap (M : PresheafOfModules.{u} R)
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (a : P ⟶ Q) : tensorObj M P ⟶ tensorObj M Q where
  app U := ModuleCat.ofHom (tensorMapApp M a U)
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply intTensor_hom_ext
    intro m p
    change tensorMapApp M a V (tensorRestrict M P f (m ⊗ₜ p)) =
      tensorRestrict M Q f (tensorMapApp M a U (m ⊗ₜ p))
    change (M.restrictₛₗ f m ⊗ₜ[ℤ] a.app V (P.map f p)) =
      (M.restrictₛₗ f m ⊗ₜ[ℤ] Q.map f (a.app U p))
    exact congrArg (fun z => M.restrictₛₗ f m ⊗ₜ[ℤ] z) (NatTrans.naturality_apply a f p)
private abbrev tensorComponent (M N : PresheafOfModules.{u} R)
    (P : AbPre C) (φ : tensorObj M P ⟶ N) (U : Cᵒᵖ) :
    (M.obj U ⊗[ℤ] P.obj U) →ₗ[R.obj U] N.obj U :=
  (φ.app U).hom

private def tensorHomToLocal (M N : PresheafOfModules.{u} R) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (φ : tensorObj M P ⟶ N) : P ⟶ moduleLocalHom M N where
  app U := AddCommGrpCat.ofHom {
    toFun := fun p => {
      app W := by
        change M.obj (op W.unop.left) ⟶ N.obj (op W.unop.left)
        exact ModuleCat.ofHom {
        toFun := fun m => tensorComponent M N P φ (op W.unop.left)
          (m ⊗ₜ P.map W.unop.hom.op p)
        map_add' m m' := by rw [TensorProduct.add_tmul, map_add]
        map_smul' r m := by
          rw [← TensorProduct.smul_tmul', map_smul]
          rfl }
      naturality := by
        intro X Y g
        apply ModuleCat.hom_ext
        ext m
        let f : Y.unop.left ⟶ X.unop.left := g.unop.left
        let m' : M.obj (op X.unop.left) := m
        have hP : P.map f.op (P.map X.unop.hom.op p) = P.map Y.unop.hom.op p := by
          rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp,
            show f ≫ X.unop.hom = Y.unop.hom from g.unop.w]
        have h : tensorRestrict M P f.op (m' ⊗ₜ P.map X.unop.hom.op p) =
            M.map f.op m' ⊗ₜ P.map Y.unop.hom.op p := by
          rw [tensorRestrict_tmul, hP]
        exact (congrArg (tensorComponent M N P φ (op Y.unop.left)) h).symm.trans
          (PresheafOfModules.naturality_apply φ f.op (m' ⊗ₜ P.map X.unop.hom.op p)) }
    map_zero' := by
      apply PresheafOfModules.hom_ext
      intro W
      apply ModuleCat.hom_ext
      ext m
      let m' : M.obj (op W.unop.left) := m
      change tensorComponent M N P φ (op W.unop.left) (m' ⊗ₜ P.map W.unop.hom.op 0) = 0
      rw [map_zero, TensorProduct.tmul_zero, map_zero]
    map_add' p q := by
      apply PresheafOfModules.hom_ext
      intro W
      apply ModuleCat.hom_ext
      ext m
      let m' : M.obj (op W.unop.left) := m
      let k := tensorComponent M N P φ (op W.unop.left)
      change k (m' ⊗ₜ P.map W.unop.hom.op (p + q)) =
        k (m' ⊗ₜ P.map W.unop.hom.op p) + k (m' ⊗ₜ P.map W.unop.hom.op q)
      rw [map_add, TensorProduct.tmul_add, map_add] }
  naturality U V f := by
    ext p
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    ext m
    change φ.app _ (m ⊗ₜ P.map W.unop.hom.op (P.map f p)) =
      φ.app _ (m ⊗ₜ P.map (W.unop.hom ≫ f.unop).op p)
    rw [op_comp, P.map_comp]
    rfl

private abbrev tensorLocalAt (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N)
    (U : Cᵒᵖ) (p : P.obj U) : onOver M U.unop ⟶ onOver N U.unop :=
  α.app U p

private lemma tensorLocalAt_naturality (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N)
    {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.obj U) (W : (Over V.unop)ᵒᵖ) :
    (tensorLocalAt M N α V (P.map f p)).app W =
      (tensorLocalAt M N α U p).app (op ((Over.map f.unop).obj W.unop)) := by
  have h : tensorLocalAt M N α V (P.map f p) =
      (PresheafOfModules.pushforward₀ (Over.map f.unop) _).map (tensorLocalAt M N α U p) :=
    NatTrans.naturality_apply α f p
  rw [h]
  rfl

private def tensorLocalBilinear (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N) (U : Cᵒᵖ) :
    M.obj U →+ P.obj U →+ N.obj U where
  toFun m := {
    toFun := fun p => (tensorLocalAt M N α U p).app (op (Over.mk (𝟙 U.unop))) m
    map_zero' := by
      change (tensorLocalAt M N α U ((0 : P.obj U))).app (op (Over.mk (𝟙 U.unop))) m = 0
      change ((α.app U).hom 0 : onOver M U.unop ⟶ onOver N U.unop).app (op (Over.mk (𝟙 U.unop))) m = _
      rw [map_zero]; rfl
    map_add' p q := by
      change ((α.app U).hom (p + q) : onOver M U.unop ⟶ onOver N U.unop).app (op (Over.mk (𝟙 U.unop))) m = _
      rw [map_add]; rfl }
  map_zero' := by ext p; exact map_zero ((tensorLocalAt M N α U p).app (op (Over.mk (𝟙 U.unop)))).hom
  map_add' m m' := by ext p; exact map_add ((tensorLocalAt M N α U p).app (op (Over.mk (𝟙 U.unop)))).hom m m'

private def tensorLocalAddHom (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N) (U : Cᵒᵖ) :
    M.obj U ⊗[ℤ] P.obj U →+ N.obj U :=
  TensorProduct.liftAddHom (tensorLocalBilinear M N α U)
    (fun r m p => by rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul])

private def tensorLocalApp (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N) (U : Cᵒᵖ) :
    M.obj U ⊗[ℤ] P.obj U →ₗ[R.obj U] N.obj U where
  toFun := tensorLocalAddHom M N α U
  map_add' := map_add (tensorLocalAddHom M N α U)
  map_smul' r x := by
    change tensorLocalAddHom M N α U (r • x) = r • tensorLocalAddHom M N α U x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m p =>
      let k : M.obj U →ₗ[R.obj U] N.obj U :=
        ((tensorLocalAt M N α U p).app (op (Over.mk (𝟙 U.unop)))).hom
      change k (r • m) = r • k m
      exact map_smul k r m
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

private lemma tensorLocalApp_tmul (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N) (U : Cᵒᵖ)
    (m : M.obj U) (p : P.obj U) :
    tensorLocalApp M N α U (m ⊗ₜ p) =
      (tensorLocalAt M N α U p).app (op (Over.mk (𝟙 U.unop))) m := rfl

private def tensorLocalToHom (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N) : tensorObj M P ⟶ N where
  app U := ModuleCat.ofHom (tensorLocalApp M N α U)
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply intTensor_hom_ext
    intro m p
    change tensorLocalApp M N α V (tensorRestrict M P f (m ⊗ₜ p)) =
      N.map f (tensorLocalApp M N α U (m ⊗ₜ p))
    erw [tensorRestrict_tmul, tensorLocalApp_tmul, tensorLocalApp_tmul]
    let g : Over.mk f.unop ⟶ Over.mk (𝟙 U.unop) := Over.homMk f.unop (by simp)
    have eq := PresheafOfModules.naturality_apply (tensorLocalAt M N α U p) g.op m
    have h : (tensorLocalAt M N α U p).app
        (op ((Over.map f.unop).obj (Over.mk (𝟙 V.unop)))) =
        (tensorLocalAt M N α U p).app (op (Over.mk f.unop)) :=
      eq_of_heq (onOverApp_heq (tensorLocalAt M N α U p) (congrArg op (overMkId_eq f.unop)))
    exact (ConcreteCategory.congr_hom
      ((tensorLocalAt_naturality M N α f p _).trans h) ((M.restrictₛₗ f) m)).trans eq

private lemma tensorHomToLocal_tensorLocalToHom (M N : PresheafOfModules.{u} R)
    {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ moduleLocalHom M N) :
    tensorHomToLocal M N P (tensorLocalToHom M N α) = α := by
  ext U p
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  ext m
  change tensorLocalApp M N α (op W.unop.left) (m ⊗ₜ P.map W.unop.hom.op p) =
    (tensorLocalAt M N α U p).app W m
  erw [tensorLocalApp_tmul]
  have e : (Over.map W.unop.hom).obj (Over.mk (𝟙 W.unop.left)) = W.unop :=
    (overMkId_eq W.unop.hom).trans (overMk_eta W.unop)
  have h := (tensorLocalAt_naturality M N α W.unop.hom.op p _).trans
    (eq_of_heq (onOverApp_heq (tensorLocalAt M N α U p) (congrArg op e)))
  exact ConcreteCategory.congr_hom h m

private lemma tensorHomToLocal_naturality (M N : PresheafOfModules.{u} R)
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (a : P ⟶ Q) (φ : tensorObj M Q ⟶ N) :
    tensorHomToLocal M N P (tensorMap M a ≫ φ) = a ≫ tensorHomToLocal M N Q φ := by
  ext U p
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  ext m
  change φ.app _ (tensorMapApp M a (op W.unop.left) (m ⊗ₜ P.map W.unop.hom.op p)) =
    φ.app _ (m ⊗ₜ Q.map W.unop.hom.op (a.app U p))
  erw [tensorMapApp_tmul]
  exact congrArg (fun x => φ.app (op W.unop.left) (m ⊗ₜ x))
    (NatTrans.naturality_apply a W.unop.hom.op p)


private theorem tensorMap_mono (M : PresheafOfModules.{u} R)
    {P Q : AbPre C} (i : P ⟶ Q) [Mono i] (hQ : PointwiseTorsionFree (cokernel i)) :
    Mono (tensorMap M i) := by
  apply (PresheafOfModules.toPresheaf R).mono_of_mono_map
  refine (NatTrans.mono_iff_mono_app _).mpr fun U => (AddCommGrpCat.mono_iff_injective _).mpr ?_
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hs : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel i)
      mono_f := by change Mono i; infer_instance
      epi_g := by change Epi (cokernel.π i); infer_instance }
  let E := (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{u}).obj U
  have h := hs.map E
  letI := hQ U
  let g := ((cokernel.π i).app U).hom.toIntLinearMap
  let f := (i.app U).hom.toIntLinearMap
  have hg : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective _).mp h.epi_g
  have hf : Function.Injective f := (AddCommGrpCat.mono_iff_injective _).mp h.mono_f
  have hfg : Function.Exact f g := (S.map E).ab_exact_iff_function_exact.mp h.exact
  exact LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg (M.obj U)

private theorem moduleLocalHom_extendsPure {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (M : PresheafOfModules.{u} R.obj)
    (N : SheafOfModules.{u} R) [Injective N] : ExtendsPure (moduleLocalHom M N.val) := by
  constructor
  intro P Q i hi hY hQ f
  haveI : Injective N.val :=
    Injective.injective_of_adjoint (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)) N
  haveI : Mono (tensorMap M i) := tensorMap_mono M i hQ
  let k := tensorLocalToHom M N.val f
  let g := Injective.factorThru k (tensorMap M i)
  refine ⟨tensorHomToLocal M N.val Q g, ?_⟩
  rw [← tensorHomToLocal_naturality, Injective.comp_factorThru]
  exact tensorHomToLocal_tensorLocalToHom M N.val f


open OMA.S_mo_492133 CochainComplex.HomComplex

end TensorLocal

section LocalSums

open OMA.S_mo_492133 CochainComplex.HomComplex

variable {R₀ : Sheaf J RingCat.{u}} (A I : CochainComplex (SheafOfModules.{u} R₀) ℤ)

private abbrev localFactor (n p : ℤ) :=
  moduleLocalHom (A.X p).val (I.X (p+n)).val

private def localProj (n p : ℤ) : localHomTerm A I n ⟶ localFactor A I n p where
  app U := AddCommGrpCat.ofHom
    { toFun := fun z => z.v p (p+n) rfl
      map_zero' := rfl
      map_add' := fun x y => Cochain.add_v x y p (p+n) rfl }
  naturality U V f := by
    apply AddCommGrpCat.ext
    intro z
    rfl

private def localAssemble {P : AbPre C} (n : ℤ) (f : ∀ p, P ⟶ localFactor A I n p) :
    P ⟶ localHomTerm A I n where
  app U := AddCommGrpCat.ofHom
    { toFun := fun z => Cochain.mk fun p q hpq => by subst q; exact (f p).app U z
      map_zero' := by
        apply Cochain.ext
        intro p q hpq
        subst q
        rw [Cochain.mk_v, Cochain.zero_v]
        exact map_zero (AddCommGrpCat.Hom.hom ((f p).app U))
      map_add' := by
        intro x y
        apply Cochain.ext
        intro p q hpq
        subst q
        simp only [Cochain.mk_v, Cochain.add_v]
        exact _root_.map_add (AddCommGrpCat.Hom.hom ((f p).app U)) x y }
  naturality U V g := by
    apply AddCommGrpCat.ext
    intro z
    apply Cochain.ext
    intro p q hpq
    subst q
    change (f p).app V (P.map g z) = (localFactor A I n p).map g ((f p).app U z)
    exact NatTrans.naturality_apply (f p) g z

private theorem localAssemble_proj {P : AbPre C} (n : ℤ) (f : ∀ p, P ⟶ localFactor A I n p)
    (p : ℤ) : localAssemble A I n f ≫ localProj A I n p = f p := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro z
  let X := ((restrictModules (R := R₀) U.unop).mapHomologicalComplex (ComplexShape.up ℤ)).obj A
  let Y := ((restrictModules (R := R₀) U.unop).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  change (Cochain.mk (F := X) (G := Y) (n := n) (fun a b hab => by subst b; exact (f a).app U z)).v p (p+n) rfl = _
  rw [Cochain.mk_v]

private theorem localProj_ext {P : AbPre C} (n : ℤ) {f g : P ⟶ localHomTerm A I n}
    (h : ∀ p, f ≫ localProj A I n p = g ≫ localProj A I n p) : f = g := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro z
  apply Cochain.ext
  intro p q hpq
  subst q
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h p) U) z

private theorem localHomTerm_extendsPure (n : ℤ) (hI : ∀ i, Injective (I.X i)) :
    ExtendsPure (localHomTerm A I n) := by
  constructor
  intro P Q i hi hY hQ f
  have h (p : ℤ) : ∃ g : Q ⟶ localFactor A I n p, i ≫ g = f ≫ localProj A I n p := by
    letI := hI (p+n)
    exact (moduleLocalHom_extendsPure (A.X p).val (I.X (p+n))).lift i hY hQ _
  choose g hg using h
  refine ⟨localAssemble A I n g, localProj_ext A I n fun p => ?_⟩
  rw [Category.assoc, localAssemble_proj, hg]

private theorem localHomTerm_isSheaf (n : ℤ) : Presheaf.IsSheaf J (localHomTerm A I n) := by
  let F : Discrete ℤ ⥤ AbSh J := Discrete.functor fun p =>
    ⟨localFactor A I n p, moduleLocalHom_isSheaf (A.X p).val (I.X (p+n))⟩
  let E : Cone (F ⋙ abForget J) :=
    { pt := localHomTerm A I n
      π :=
        { app := fun p => localProj A I n p.as
          naturality := by
            intro p q f
            obtain rfl : p = q := Discrete.ext (Discrete.eq_of_hom f)
            have : f = 𝟙 p := Subsingleton.elim _ _
            subst f
            simp } }
  apply Sheaf.isSheaf_of_isLimit F E
  refine { lift := fun s => localAssemble A I n fun p => s.π.app ⟨p⟩
           fac := fun s p => localAssemble_proj A I n _ p.as
           uniq := ?_ }
  intro s m hm
  apply localProj_ext A I n
  intro p
  exact (hm ⟨p⟩).trans (localAssemble_proj A I n (fun q => s.π.app ⟨q⟩) p).symm

end LocalSums

open HomologicalComplex

private theorem extendsPure_zero {P : AbSh J} (hP : IsZero P) :
    ExtendsPure ((abForget J).obj P) := by
  constructor
  intro X Y i hi hY hQ f
  have hz := (abForget J).map_isZero hP
  exact ⟨0, hz.eq_of_tgt _ _⟩

private def cyclesSequence (K : CochainComplex (AbSh J) ℤ) (n : ℤ) :
    ShortComplex (AbSh J) :=
  ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1)) (by
    rw [← cancel_mono (K.iCycles (n + 1)), Category.assoc, toCycles_i, iCycles_d, zero_comp])

private theorem cyclesSequence_shortExact (K : CochainComplex (AbSh J) ℤ)
    (hK : K.Acyclic) (n : ℤ) : (cyclesSequence K n).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply ShortComplex.exact_of_f_is_kernel
    change IsLimit (KernelFork.ofι (K.iCycles n) (cyclesSequence K n).zero)
    let h := K.cyclesIsKernel n (n + 1) (CochainComplex.next ℤ n)
    apply KernelFork.IsLimit.ofι' _ _
    intro W g hg
    change g ≫ K.toCycles n (n + 1) = 0 at hg
    have hd : g ≫ K.d n (n + 1) = 0 := by
      rw [← K.toCycles_i, ← Category.assoc, hg, zero_comp]
    exact KernelFork.IsLimit.lift' h g hd
  · change Mono (K.iCycles n)
    infer_instance
  · change Epi (K.toCycles n (n + 1))
    have hprev : (ComplexShape.up ℤ).prev (n + 1) = n := by rw [CochainComplex.prev]; omega
    let e := K.cyclesIsoSc' n (n + 1) (n + 1 + 1) hprev (CochainComplex.next ℤ (n + 1))
    apply (epi_comp_iff_of_isIso (K.toCycles n (n + 1)) e.hom).mp
    change Epi (K.toCycles n (n + 1) ≫
      (K.cyclesIsoSc' n (n + 1) (n + 1 + 1) hprev (CochainComplex.next ℤ (n + 1))).hom)
    rw [toCycles_cyclesIsoSc'_hom]
    exact (ShortComplex.exact_iff_epi_toCycles _).mp
      ((K.exactAt_iff' n (n + 1) (n + 1 + 1) hprev (CochainComplex.next ℤ (n + 1))).mp
        (hK (n + 1)))

private theorem pure_sections_shortExact {S : ShortComplex (AbSh J)} (hS : S.ShortExact)
    (hF : ExtendsPure ((abForget J).obj S.X₁)) : (S.map (sectionHom J)).ShortExact := by
  have hi := hS.mono_f
  refine { exact := hS.exact.map_of_mono_of_preservesKernel _ hi inferInstance
           mono_f := ?_
           epi_g := pure_sections_epi hS hF }
  change Mono ((sectionHom J).map S.f)
  infer_instance

-- Below the bound all cycles are zero. Exactness propagates the extension property upward.
private theorem extendsPure_cycles (K : CochainComplex (AbSh J) ℤ)
    (b : ℤ) [K.IsStrictlyGE b] (hK : K.Acyclic)
    (hX : ∀ n, ExtendsPure ((abForget J).obj (K.X n))) (n : ℤ) :
    ExtendsPure ((abForget J).obj (K.cycles n)) := by
  have low (i : ℤ) (hi : i < b) : ExtendsPure ((abForget J).obj (K.cycles i)) :=
    extendsPure_zero (IsZero.of_mono (K.iCycles i) (K.isZero_of_isStrictlyGE b i hi))
  exact Int.inductionOn' (motive := fun n => ExtendsPure ((abForget J).obj (K.cycles n)))
    n (b - 1) (low (b - 1) (by omega))
    (fun k _ hk => pure_quotient (cyclesSequence_shortExact K hK k) hk (hX k))
    (fun k hk _ => low (k - 1) (by omega))

private abbrev sectionsComplex (J : GrothendieckTopology C) :=
  (sectionHom J).mapHomologicalComplex (ComplexShape.up ℤ)

private theorem sections_acyclic (K : CochainComplex (AbSh J) ℤ)
    (b : ℤ) [K.IsStrictlyGE b] (hK : K.Acyclic)
    (hX : ∀ n, ExtendsPure ((abForget J).obj (K.X n))) :
    ((sectionsComplex J).obj K).Acyclic := by
  intro n
  let F := sectionHom J
  let S := cyclesSequence K n
  have hS := pure_sections_shortExact (cyclesSequence_shortExact K hK n)
    (extendsPure_cycles K b hK hX n)
  rw [(((sectionsComplex J).obj K).exactAt_iff' (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)),
    ShortComplex.ab_exact_iff]
  change ∀ x : (constantZSh J ⟶ K.X n), x ≫ K.d n (n + 1) = 0 →
    ∃ z : (constantZSh J ⟶ K.X (n - 1)), z ≫ K.d (n - 1) n = x
  intro x hx
  have hx' : (S.map F).g x = 0 := by
    change x ≫ K.toCycles n (n + 1) = 0
    rw [← cancel_mono (K.iCycles (n + 1)), Category.assoc, toCycles_i, hx, zero_comp]
  obtain ⟨y, hy⟩ := (S.map F).ab_exact_iff.mp hS.exact x hx'
  have hn : n - 1 + 1 = n := by omega
  have hsurj : Epi (F.map (K.toCycles (n - 1) n)) := by
    have h := pure_sections_epi (cyclesSequence_shortExact K hK (n - 1))
      (extendsPure_cycles K b hK hX (n - 1))
    change Epi (F.map (K.toCycles (n - 1) (n - 1 + 1))) at h
    exact (congrArg (fun q => Epi (F.map (K.toCycles (n - 1) q))) hn).mp h
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hsurj y
  refine ⟨z, ?_⟩
  let y' : constantZSh J ⟶ K.cycles n := y
  let z' : constantZSh J ⟶ K.X (n - 1) := z
  change y' ≫ K.iCycles n = x at hy
  change z' ≫ K.toCycles (n - 1) n = y' at hz
  change z' ≫ K.d (n - 1) n = x
  rw [← toCycles_i, ← Category.assoc, hz, hy]

-- The acyclic cokernel of the replacement remains acyclic after taking sections.
private theorem sections_quasiIso_of_injective_replacement
    {K L : CochainComplex (AbSh J) ℤ} (i : K ⟶ L) [Mono i] [QuasiIso i]
    (b : ℤ) [L.IsStrictlyGE b] (hI : ∀ n, Injective (L.X n))
    (hX : ∀ n, ExtendsPure ((abForget J).obj (K.X n))) :
    QuasiIso ((sectionsComplex J).map i) := by
  let S : ShortComplex (CochainComplex (AbSh J) ℤ) :=
    ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  let E (n : ℤ) := HomologicalComplex.eval (AbSh J) (ComplexShape.up ℤ) n
  have hSn (n : ℤ) : (S.map (E n)).ShortExact := by
    have hc : IsColimit (CokernelCofork.ofπ (S.map (E n)).g (S.map (E n)).zero) :=
      CokernelCofork.mapIsColimit _ (cokernelIsCokernel i) (E n)
    exact { exact := ShortComplex.exact_of_g_is_cokernel _ hc
            mono_f := by change Mono ((E n).map i); infer_instance
            epi_g := epi_of_isColimit_cofork hc }
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S hSn
  have hC : S.X₃.Acyclic := hS.acyclic_X₃ (by exact ‹QuasiIso i›)
  haveI : S.X₃.IsStrictlyGE b := by
    constructor
    intro n hn
    rw [ComplexShape.notMem_range_embeddingUpIntGE_iff] at hn
    exact @IsZero.of_epi _ _ _ _ _ ((S.map (E n)).g) (hSn n).epi_g
      (L.isZero_of_isStrictlyGE b n hn)
  have hCX (n : ℤ) : ExtendsPure ((abForget J).obj (S.X₃.X n)) := by
    haveI := hI n
    exact pure_quotient (hSn n) (hX n) (sheafInjective_extendsPure (L.X n))
  let T := S.map (sectionsComplex J)
  have hT : T.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact pure_sections_shortExact (hSn n) (hX n)
  have hT₃ : T.X₃.Acyclic := sections_acyclic S.X₃ b hC hCX
  change QuasiIso T.f
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz (k : ℤ) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hT₃ k)
  haveI : Epi (HomologicalComplex.homologyMap T.f n) :=
    (hT.homology_exact₂ n).epi_f ((hz n).eq_of_tgt _ _)
  haveI : Mono (HomologicalComplex.homologyMap T.f n) :=
    (hT.homology_exact₁ (n - 1) n (by change n - 1 + 1 = n; omega)).mono_g
      ((hz (n - 1)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

private def homComplexToDerived
    {B : Type v} [Category.{u} B] [Abelian B] [HasDerivedCategory.{u+1} B]
    (A I : CochainComplex B ℤ)
    (b : ℤ) [I.IsStrictlyGE b] (hI : ∀ i : ℤ, Injective (I.X i)) (n : ℤ) :
    AddCommGrpCat.of (ULift.{u+1} ((CochainComplex.HomComplex A I).homology n)) ≅
      AddCommGrpCat.of (DerivedCategory.Q.obj A ⟶ (DerivedCategory.Q.obj I)⟦n⟧) := by
  letI : ∀ i : ℤ, Injective (I.X i) := hI
  letI := CochainComplex.isKInjective_of_injective I b
  let T := HomotopyCategory.quotient B (ComplexShape.up ℤ)
  let F := (preadditiveCoyoneda.obj (op (DerivedCategory.Q.obj A)))
  let eQ₁ := (DerivedCategory.quotientCompQhIso B).app A
  let eQ₂ := (DerivedCategory.quotientCompQhIso B).app (I⟦n⟧)
  let e := AddEquiv.ulift.trans ((CochainComplex.HomComplex.homologyAddEquiv A I n).trans
    (CochainComplex.HomComplex.CohomologyClass.homAddEquiv.trans
      (AddEquiv.ofBijective (DerivedCategory.Qh.mapAddHom :
        (T.obj A ⟶ T.obj (I⟦n⟧)) →+ _)
        (CochainComplex.IsKInjective.Qh_map_bijective (T.obj A) (I⟦n⟧)))))
  exact e.toAddCommGrpIso ≪≫ (preadditiveYoneda.obj _).mapIso eQ₁.op.symm ≪≫
    F.mapIso (eQ₂ ≪≫ (DerivedCategory.Q.commShiftIso n).app I)


private def singleHomComplexIso {B : Type u} [Category.{v} B]
    [Preadditive B] [HasZeroObject B] (Z : B) (K : CochainComplex B ℤ) :
    ((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      CochainComplex.HomComplex ((CochainComplex.singleFunctor B 0).obj Z) K := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n =>
    (Cochain.fromSingleEquiv (X := Z) (K := K) (show 0 + n = n by simp)).symm.toAddCommGrpIso) ?_
  intro i j hij
  apply AddCommGrpCat.ext
  intro f
  exact Cochain.δ_fromSingleMk f (show 0 + i = i by simp) j j (by simp)

section RawSections

variable {R₀ : Sheaf J RingCat.{u}}
variable (A I : CochainComplex (SheafOfModules.{u} R₀) ℤ)

private abbrev rawSections (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ P)

private def rawSectionsEval {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (σ : rawSections P) (U : Cᵒᵖ) :
    P.obj U := σ.app U (ULift.up 1)

private theorem rawSectionsEval_naturality {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (σ : rawSections P) {U V : Cᵒᵖ} (f : U ⟶ V) :
    P.map f (rawSectionsEval σ U) = rawSectionsEval σ V := by
  exact (ConcreteCategory.congr_hom (σ.naturality f) (ULift.up 1)).symm

private def restrictGlobalCochain (n : ℤ) (z : Cochain A I n) :
    rawSections (localHomTerm A I n) where
  app U := (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (z.map (restrictModules U.unop))
  naturality U V f := by
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    let xU : (localHomTerm A I n).obj U := z.map (restrictModules U.unop)
    let xV : (localHomTerm A I n).obj V := z.map (restrictModules V.unop)
    have eU := (AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply xU
    have eV := (AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply xV
    change ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm xV) (ULift.up 1) =
      (localHomTerm A I n).map f
        (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm xU) (ULift.up 1))
    change ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm xU) (ULift.up 1) = xU at eU
    change ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm xV) (ULift.up 1) = xV at eV
    rw [eU, eV]
    apply Cochain.ext
    intro p q hpq
    apply PresheafOfModules.hom_ext
    intro T
    rfl

private theorem overMapId {U V : C} (f : V ⟶ U) :
    (Over.map f).obj (Over.mk (𝟙 V)) = Over.mk f := by
  change Over.mk (𝟙 V ≫ f) = Over.mk f
  rw [Category.id_comp]

private theorem overEta {U : C} (W : Over U) :
    Over.mk W.hom = W := by
  cases W with
  | mk L T f =>
    obtain ⟨⟨⟩⟩ := T
    rfl

private theorem presheafHomApp_heq {D : Type u} [SmallCategory D]
    {S : Dᵒᵖ ⥤ RingCat.{u}} {M N : PresheafOfModules.{u} S} (z : M ⟶ N)
    {X Y : Dᵒᵖ} (h : X = Y) : HEq (z.app X) (z.app Y) := by
  cases h
  rfl

private def gluedComponent (n : ℤ) (σ : rawSections (localHomTerm A I n))
    (p q : ℤ) (hpq : p + n = q) : A.X p ⟶ I.X q := by
  refine ⟨{ app := fun U => ((rawSectionsEval σ U).v p q hpq).app (op (Over.mk (𝟙 U.unop))), naturality := ?_ }⟩
  intro U V f
  let g : Over.mk f.unop ⟶ Over.mk (𝟙 U.unop) := Over.homMk f.unop (by simp)
  have eq := (rawSectionsEval σ U).v p q hpq |>.naturality g.op
  rw [← rawSectionsEval_naturality σ f]
  change (A.X p).val.map f ≫ (ModuleCat.restrictScalars (R₀.obj.map f).hom).map
    (((rawSectionsEval σ U).v p q hpq).app (op ((Over.map f.unop).obj (Over.mk (𝟙 V.unop))))) = _
  have h : ((rawSectionsEval σ U).v p q hpq).app
      (op ((Over.map f.unop).obj (Over.mk (𝟙 V.unop)))) =
        ((rawSectionsEval σ U).v p q hpq).app (op (Over.mk f.unop)) := by
    apply eq_of_heq
    apply presheafHomApp_heq
    exact congrArg (op : Over U.unop → _) (overMapId f.unop)
  rw [h]
  exact eq

private def gluedCochain (n : ℤ) (σ : rawSections (localHomTerm A I n)) :
    Cochain A I n :=
  Cochain.mk (fun p q hpq => gluedComponent A I n σ p q hpq)

private theorem gluedCochain_restrict (n : ℤ) (z : Cochain A I n) :
    gluedCochain A I n (restrictGlobalCochain A I n z) = z := by
  apply Cochain.ext
  intro p q hpq
  apply (SheafOfModules.forget R₀).map_injective
  apply PresheafOfModules.hom_ext
  intro U
  let xU : (localHomTerm A I n).obj U := z.map (restrictModules U.unop)
  have eU := (AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply xU
  change ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm xU) (ULift.up 1) = xU at eU
  change ((rawSectionsEval (restrictGlobalCochain A I n z) U).v p q hpq).app
      (op (Over.mk (𝟙 U.unop))) = ((SheafOfModules.forget R₀).map (z.v p q hpq)).app U
  have he : rawSectionsEval (restrictGlobalCochain A I n z) U = xU := eU
  rw [he]
  rfl

private theorem restrict_gluedCochain (n : ℤ) (σ : rawSections (localHomTerm A I n)) :
    restrictGlobalCochain A I n (gluedCochain A I n σ) = σ := by
  apply NatTrans.ext
  funext U
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  let xU : (localHomTerm A I n).obj U := (gluedCochain A I n σ).map (restrictModules U.unop)
  change (AddCommGrpCat.uliftZMultiplesAddEquiv _)
    ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm xU) = rawSectionsEval σ U
  rw [AddEquiv.apply_symm_apply]
  apply Cochain.ext
  intro p q hpq
  apply PresheafOfModules.hom_ext
  intro W
  let f := W.unop.hom
  change ((rawSectionsEval σ (op W.unop.left)).v p q hpq).app
      (op (Over.mk (𝟙 W.unop.left))) = ((rawSectionsEval σ U).v p q hpq).app W
  rw [← rawSectionsEval_naturality σ f.op]
  change ((rawSectionsEval σ U).v p q hpq).app
      (op ((Over.map f).obj (Over.mk (𝟙 W.unop.left)))) =
    ((rawSectionsEval σ U).v p q hpq).app W
  have h : (Over.map f).obj (Over.mk (𝟙 W.unop.left)) = W.unop :=
    (overMapId f).trans (overEta W.unop)
  exact eq_of_heq (presheafHomApp_heq ((rawSectionsEval σ U).v p q hpq)
    (congrArg op h))

private def rawSectionsIso (n : ℤ) : AddCommGrpCat.of (Cochain A I n) ≅
    AddCommGrpCat.of (rawSections (localHomTerm A I n)) := by
  let map : Cochain A I n →+ rawSections (localHomTerm A I n) :=
    { toFun := restrictGlobalCochain A I n
      map_zero' := by
         apply NatTrans.ext
         funext U
         let e := (AddCommGrpCat.uliftZMultiplesAddEquiv ((localHomTerm A I n).obj U)).symm
         change e ((0 : Cochain A I n).map (restrictModules U.unop)) = 0
         rw [Cochain.map_zero]
         exact e.map_zero
      map_add' := by
         intro z w
         apply NatTrans.ext
         funext U
         let e := (AddCommGrpCat.uliftZMultiplesAddEquiv ((localHomTerm A I n).obj U)).symm
         change e ((z + w).map (restrictModules U.unop)) = e (z.map _) + e (w.map _)
         exact (congrArg e (Cochain.map_add z w (restrictModules U.unop))).trans (e.map_add _ _) }
  let e : Cochain A I n ≃+ rawSections (localHomTerm A I n) :=
    AddEquiv.ofBijective map
      ⟨Function.LeftInverse.injective (gluedCochain_restrict A I n),
        Function.RightInverse.surjective (restrict_gluedCochain A I n)⟩
  exact { hom := AddCommGrpCat.ofHom map
          inv := AddCommGrpCat.ofHom e.symm.toAddMonoidHom
          hom_inv_id := AddCommGrpCat.ext e.symm_apply_apply
          inv_hom_id := AddCommGrpCat.ext e.apply_symm_apply }

private abbrev rawSectionsFunctor : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  preadditiveCoyoneda.obj (op <| (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))

private def rawSectionsComplexIso :
    CochainComplex.HomComplex A I ≅
      ((rawSectionsFunctor (C := C)).mapHomologicalComplex _).obj (localHomPresheaf A I) := by
  refine HomologicalComplex.Hom.isoOfComponents (rawSectionsIso A I) ?_
  intro i j hij
  apply AddCommGrpCat.ext
  intro z
  apply NatTrans.ext
  funext U
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  let e := AddCommGrpCat.uliftZMultiplesAddEquiv ((localHomTerm A I j).obj U)
  let f := AddCommGrpCat.uliftZMultiplesAddEquiv ((localHomTerm A I i).obj U)
  let zU : (localHomTerm A I i).obj U := z.map (restrictModules U.unop)
  let wU : (localHomTerm A I j).obj U := (δ i j z).map (restrictModules U.unop)
  change δ i j (f (f.symm zU)) = e (e.symm wU)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact δ_map i j z (restrictModules U.unop)

end RawSections

private def rawSheafSectionsIso (P : CochainComplex (AbPre C) ℤ)
    (hP : ∀ n, Presheaf.IsSheaf J (P.X n)) :
    ((rawSectionsFunctor (C := C)).mapHomologicalComplex _).obj P ≅
      (sectionsComplex J).obj (((abSheafify J).mapHomologicalComplex _).obj P) := by
  let F := rawSectionsFunctor (C := C)
  let L := abSheafify J
  let adj := abAdj J
  refine HomologicalComplex.Hom.isoOfComponents (fun n =>
    F.mapIso (isoSheafify J (hP n)) ≪≫
      (adj.homAddEquiv (constantZPre C) (L.obj (P.X n))).symm.toAddCommGrpIso) ?_
  intro i j hij
  apply AddCommGrpCat.ext
  intro x
  let x' : constantZPre C ⟶ P.X i := x
  apply (adj.homEquiv (constantZPre C) (L.obj (P.X j))).injective
  change adj.homEquiv _ _ ((adj.homEquiv _ _).symm (x' ≫ toSheafify J _) ≫ L.map (P.d i j)) =
    adj.homEquiv _ _ ((adj.homEquiv _ _).symm ((x' ≫ P.d i j) ≫ toSheafify J _))
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]
  exact congrArg (fun k => x' ≫ k) (toSheafify_naturality J (P.d i j)).symm

private theorem extendsPure_sheafify (P : AbPre C) (hP : Presheaf.IsSheaf J P)
    (h : ExtendsPure P) : ExtendsPure ((abForget J).obj ((abSheafify J).obj P)) := by
  constructor
  intro X Y i hi hY hQ f
  let e := isoSheafify J hP
  obtain ⟨g, hg⟩ := h.lift i hY hQ (f ≫ e.inv)
  refine ⟨g ≫ e.hom, ?_⟩
  change i ≫ (g ≫ e.hom) = (f : X ⟶ sheafify J P)
  let f' : X ⟶ sheafify J P := f
  change i ≫ g = f' ≫ e.inv at hg
  change i ≫ (g ≫ e.hom) = f'
  rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem derivedSectionsIso
    [HasDerivedCategory.{u+1} (AbSh J)]
    (K : CochainComplex (AbSh J) ℤ) (b : ℤ) [K.IsStrictlyGE b]
    (hK : ∀ n, ExtendsPure ((abForget J).obj (K.X n))) (n : ℤ) :
    Nonempty (AddCommGrpCat.of (((DerivedCategory.singleFunctor (AbSh J) 0).obj
        (constantZSh J)) ⟶ (DerivedCategory.Q.obj K)⟦n⟧) ≅
      AddCommGrpCat.of (ULift.{u+1} (((sectionsComplex J).obj K).homology n))) := by
  obtain ⟨L, i, hi, hi', hL, hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K (b - 1) b
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) n
  let U := AddCommGrpCat.uliftFunctor.{u+1, u}
  letI : QuasiIso ((sectionsComplex J).map i) :=
    sections_quasiIso_of_injective_replacement i (b - 1) hL hK
  letI : IsIso (H.map ((sectionsComplex J).map i)) := by
    change IsIso (HomologicalComplex.homologyMap ((sectionsComplex J).map i) n)
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  let e : H.obj ((sectionsComplex J).obj K) ≅ H.obj ((sectionsComplex J).obj L) :=
    asIso (H.map ((sectionsComplex J).map i))
  let e₀ := ((shiftFunctor _ n).mapIso (asIso (DerivedCategory.Q.map i)))
  let e₁ := homComplexToDerived ((CochainComplex.singleFunctor (AbSh J) 0).obj
    (constantZSh J)) L (b - 1) hL n
  let e₂ := H.mapIso (singleHomComplexIso (constantZSh J) L)
  exact ⟨(preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor (AbSh J) 0).obj
      (constantZSh J)))).mapIso e₀ ≪≫ e₁.symm ≪≫ U.mapIso (e ≪≫ e₂).symm⟩

end GlobalSections

section Sheaves

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}

private theorem moduleSheafGrothendieck (R : Sheaf J RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := by
  let α := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  refine { hasFilteredColimitsOfSize := ⟨fun K _ _ => by infer_instance⟩
           ab5OfSize := ⟨fun K _ _ => ?_⟩
           hasSeparator := ?_ }
  · letI : HasExactColimitsOfShape K (PresheafOfModules.{u} R.obj) :=
      HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf.{u} R.obj)
    exact α.hasExactColimitsOfShape K
  · let G := ∐ (yoneda ⋙ PresheafOfModules.free.{u} R.obj).obj
    have hG : IsSeparator G :=
      (PresheafOfModules.freeYoneda.isSeparating R.obj).isSeparator_coproduct
    refine ⟨⟨(PresheafOfModules.sheafification (𝟙 R.obj)).obj G, (isSeparator_def _).2 ?_⟩⟩
    intro M N f g h
    apply (SheafOfModules.forget.{u} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map_injective
    apply hG.def
    intro k
    obtain ⟨k, rfl⟩ := (α.homEquiv G M).surjective k
    rw [← α.homEquiv_naturality_right, ← α.homEquiv_naturality_right, h k]

private instance : HasDerivedCategory.{u+1} (Sheaf J AddCommGrpCat.{u}) :=
  HasDerivedCategory.standard _

private abbrev constantIntegers (J : GrothendieckTopology C) : Sheaf J AddCommGrpCat.{u} :=
  (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))

private abbrev localHomSheaf (A I : CochainComplex (SheafOfModules.{u} R) ℤ) :
    CochainComplex (Sheaf J AddCommGrpCat.{u}) ℤ :=
  ((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj (localHomPresheaf A I)

private theorem localHomBound (A I : CochainComplex (SheafOfModules.{u} R) ℤ)
    (a b : ℤ) [A.IsStrictlyLE a] [I.IsStrictlyGE b] :
    (localHomSheaf A I).IsStrictlyGE (b - a) := by
  constructor
  intro n hn
  rw [ComplexShape.notMem_range_embeddingUpIntGE_iff] at hn
  apply (presheafToSheaf J AddCommGrpCat.{u}).map_isZero
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro z
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  change z.v p q hpq = 0
  by_cases hp : a < p
  · exact (((restrictModules (R := R) U.unop).map_isZero
      (A.isZero_of_isStrictlyLE a p hp))).eq_of_src _ _
  · exact (((restrictModules (R := R) U.unop).map_isZero
      (I.isZero_of_isStrictlyGE b q (by omega)))).eq_of_tgt _ _

private def localHomCohomology (A I : CochainComplex (SheafOfModules.{u} R) ℤ) (q : ℤ) :
    (DerivedCategory.homologyFunctor _ q).obj (DerivedCategory.Q.obj (localHomSheaf A I)) ≅
      sheafExt A I q :=
  (DerivedCategory.homologyFunctorFactors _ q).app _ ≪≫
    ((localHomPresheaf A I).sc q).mapHomologyIso (presheafToSheaf J AddCommGrpCat.{u})

-- Compare derived sections with ordinary sections and identify the latter with the Hom complex.
private theorem localHomGlobalSections
    (A I : CochainComplex (SheafOfModules.{u} R) ℤ)
    (a b : ℤ) [A.IsStrictlyLE a] [I.IsStrictlyGE b]
    (hI : ∀ i : ℤ, Injective (I.X i)) (n : ℤ) :
    Nonempty (hypercohomology (constantIntegers J)
      (DerivedCategory.Q.obj (localHomSheaf A I)) n ≅
      AddCommGrpCat.of (ULift.{u+1} ((CochainComplex.HomComplex A I).homology n))) := by
  letI := localHomBound A I a b
  let K := localHomSheaf A I
  have hK (k : ℤ) : ExtendsPure ((abForget J).obj (K.X k)) :=
    extendsPure_sheafify _ (localHomTerm_isSheaf A I k) (localHomTerm_extendsPure A I k hI)
  obtain ⟨e⟩ := derivedSectionsIso K (b-a) hK n
  let e₁ := rawSectionsComplexIso A I ≪≫ rawSheafSectionsIso (localHomPresheaf A I)
    (localHomTerm_isSheaf A I)
  exact ⟨e ≪≫ AddCommGrpCat.uliftFunctor.{u+1,u}.mapIso
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) n).mapIso e₁.symm)⟩

private theorem localHomComparison
    [HasDerivedCategory.{u+1} (SheafOfModules.{u} R)]
    (A I : CochainComplex (SheafOfModules.{u} R) ℤ)
    (a b : ℤ) [A.IsStrictlyLE a] [I.IsStrictlyGE b]
    (hI : ∀ i : ℤ, Injective (I.X i)) (n : ℤ) :
    Nonempty (hypercohomology (constantIntegers J)
      (DerivedCategory.Q.obj (localHomSheaf A I)) n ≅
      AddCommGrpCat.of (DerivedCategory.Q.obj A ⟶ (DerivedCategory.Q.obj I)⟦n⟧)) := by
  obtain ⟨e⟩ := localHomGlobalSections A I a b hI n
  exact ⟨e ≪≫ homComplexToDerived A I b hI n⟩

private theorem singleHypercohomology (F : Sheaf J AddCommGrpCat.{u}) (p : ℤ) :
    Nonempty (hypercohomology (constantIntegers J)
      ((DerivedCategory.singleFunctor _ 0).obj F) p ≅ sheafCohomology F p) := by
  letI : HasExt.{u+1} (Sheaf J AddCommGrpCat.{u}) := HasExt.standard _
  unfold sheafCohomology
  split_ifs with hp
  · have key : ∀ f : (DerivedCategory.singleFunctor _ 0).obj (constantIntegers J) ⟶
        ((DerivedCategory.singleFunctor _ 0).obj F)⟦p⟧, f = 0 := by
      intro f
      have := DerivedCategory.TStructure.t.isGE_shift
        ((DerivedCategory.singleFunctor _ 0).obj F) 0 p (-p)
      exact DerivedCategory.TStructure.t.zero f 0 (-p)
    letI : Subsingleton (hypercohomology (constantIntegers J)
        ((DerivedCategory.singleFunctor _ 0).obj F) p) :=
      subsingleton_of_forall_eq 0 key
    exact ⟨(AddCommGrpCat.isZero_of_subsingleton _).iso
      (AddCommGrpCat.isZero_of_subsingleton _)⟩
  · have h : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have e : hypercohomology (constantIntegers J)
        ((DerivedCategory.singleFunctor _ 0).obj F) (p.toNat : ℤ) ≅
        AddCommGrpCat.of (F.H p.toNat) :=
      (Abelian.Ext.homAddEquiv (X := constantIntegers J) (Y := F) (n := p.toNat)).symm.toAddCommGrpIso
    rw [h] at e
    exact ⟨e⟩

end Sheaves

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_492133.main := by
  classical
  intro C _ J R
  letI := HasDerivedCategory.standard (SheafOfModules R)
  letI := moduleSheafGrothendieck R
  intro K L hK hL
  obtain ⟨a, ha⟩ := hK
  obtain ⟨b, hb⟩ := hL
  obtain ⟨A, hA, ⟨eA⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE K a
  obtain ⟨B, hB, ⟨eB⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE L b
  obtain ⟨I, i, hi, hI, hIb⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective B b
  let eI : DerivedCategory.Q.obj I ≅ L := (asIso (DerivedCategory.Q.map i)).symm ≪≫ eB.symm
  refine ⟨A, I, ⟨a, hA⟩, ⟨b, hIb⟩, hI, ⟨eA.symm⟩, ⟨eI⟩, ?_⟩
  let X := DerivedCategory.Q.obj (localHomSheaf A I)
  let Z := constantIntegers J
  refine ⟨(truncationSpectralObject Z X).E₂SpectralSequence, ?_, ?_⟩
  · intro p q
    obtain ⟨pageIso⟩ := truncationPageTwo Z X p q
    obtain ⟨e₃⟩ := singleHypercohomology (sheafExt A I q) p
    exact ⟨pageIso ≪≫ ((preadditiveCoyoneda.obj
      (op ((DerivedCategory.singleFunctor _ 0).obj Z))).shift p).mapIso
        ((DerivedCategory.singleFunctor _ 0).mapIso (localHomCohomology A I q)) ≪≫ e₃⟩
  · have hX : X.IsGE (b - a) := by
      letI := localHomBound A I a b
      infer_instance
    refine truncationAbuts Z X (b - a) hX _ fun n => ?_
    let e := (localHomComparison A I a b hI n).some
    let e' := (shiftFunctor _ n).mapIso eI
    exact e ≪≫ (preadditiveYoneda.obj _).mapIso eA.op ≪≫
      (preadditiveCoyoneda.obj (op K)).mapIso e'
