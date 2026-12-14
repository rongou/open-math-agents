import OMAStatements.S_mo_329973

/-
Crux. For every field k, let X be the scheme obtained by gluing
Spec (k[t]) and Spec (k[s]) along Spec (k[t,t⁻¹]) with s = t⁻¹.
For every line bundle F on X, there exist m : ℕ with 0 < m and
sections a : Γ(F, U₀) and b : Γ(F, U₁), with a ≠ 0, such that
on U₀ ∩ U₁ the restriction of a equals t^m times the restriction of b.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped LaurentPolynomial

noncomputable section
universe u

namespace P1

variable (k : Type u) [Field k]

abbrev A := Spec (CommRingCat.of (Polynomial k))
abbrev G := Spec (CommRingCat.of (LaurentPolynomial k))

def posRing : Polynomial k →+* LaurentPolynomial k := Polynomial.toLaurent
def negRing : Polynomial k →+* LaurentPolynomial k :=
  (LaurentPolynomial.invert (R := k)).toRingHom.comp (posRing k)

def pos : G k ⟶ A k := Spec.map (CommRingCat.ofHom (posRing k))
def neg : G k ⟶ A k := Spec.map (CommRingCat.ofHom (negRing k))

instance : IsOpenImmersion (pos k) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial k) Polynomial.X

def invert : G k ≅ G k :=
  Scheme.Spec.mapIso ((LaurentPolynomial.invert (R := k)).toRingEquiv.toCommRingCatIso.op)

lemma neg_eq : neg k = (invert k).hom ≫ pos k := by
  rw [neg, negRing, CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

instance : IsOpenImmersion (neg k) := by rw [neg_eq]; infer_instance

def join : Bool → (G k ⟶ A k)
  | false => pos k
  | true => neg k

instance (i : Bool) : IsOpenImmersion (join k i) := by cases i <;> dsimp [join] <;> infer_instance

abbrev diagram := WidePushoutShape.wideSpan (G k) (fun _ : Bool => A k) (join k)

instance {i j : WidePushoutShape Bool} (f : i ⟶ j) : IsOpenImmersion ((diagram k).map f) := by
  change IsOpenImmersion ((diagram k).map (show WidePushoutShape.Hom i j from f))
  cases (show WidePushoutShape.Hom i j from f)
  · change IsOpenImmersion (𝟙 _); infer_instance
  · exact inferInstanceAs (IsOpenImmersion (join k _))

abbrev X : Scheme := colimit (diagram k)

abbrev chart (i : Bool) : A k ⟶ X k := colimit.ι (diagram k) (some i)
abbrev overlap : G k ⟶ X k := colimit.ι (diagram k) none

instance (i : Bool) : IsOpenImmersion (chart k i) :=
  (Scheme.IsLocallyDirected.openCover (diagram k)).map_prop (some i)

instance : IsOpenImmersion (overlap k) :=
  (Scheme.IsLocallyDirected.openCover (diagram k)).map_prop none

@[simp] lemma chart_join (i : Bool) : join k i ≫ chart k i = overlap k :=
  colimit.w (diagram k) (.init i)

lemma chart_cover (x : X k) : ∃ i, x ∈ Set.range (chart k i) := by
  obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram k) x
  cases i with
  | none => exact ⟨false, join k false x, congrArg (fun h : G k ⟶ X k => h x) (chart_join k false)⟩
  | some i => exact ⟨i, x, rfl⟩

def baseA : A k ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom Polynomial.C)
def baseG : G k ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom LaurentPolynomial.C)

lemma join_base (i : Bool) : join k i ≫ baseA k = baseG k := by
  cases i
  · rw [join, pos, baseA, ← Spec.map_comp]
    congr 1
    ext c
    simp [posRing, baseG]
  · rw [join, neg, baseA, ← Spec.map_comp]
    congr 1
    ext c
    simp [negRing, posRing, baseG]

def base : X k ⟶ Spec (CommRingCat.of k) :=
  WidePushout.desc (baseG k) (fun _ => baseA k) (join_base k)

lemma base_chart (i : Bool) : chart k i ≫ base k = baseA k :=
  WidePushout.ι_desc (join k) (baseG k) (fun _ => baseA k) (join_base k) i

lemma base_overlap : overlap k ≫ base k = baseG k := by
  rw [← chart_join k false, Category.assoc, base_chart, join_base]

lemma connected : ConnectedSpace (X k) := by
  let x : G k := ⟨⊥, Ideal.bot_prime⟩
  rw [connectedSpace_iff_univ]
  have huniv : (Set.univ : Set (X k)) = ⋃ i, Set.range (chart k i) := by
    ext y
    exact ⟨fun _ => Set.mem_iUnion.mpr (chart_cover k y), fun _ => Set.mem_univ _⟩
  rw [huniv]
  apply IsConnected.iUnion_of_reflTransGen
  · intro i
    exact isConnected_range (chart k i).continuous
  · intro i j
    apply Relation.ReflTransGen.single
    exact ⟨overlap k x, ⟨join k i x, by rw [← Scheme.Hom.comp_apply, chart_join]⟩,
      ⟨join k j x, by rw [← Scheme.Hom.comp_apply, chart_join]⟩⟩


lemma smooth : Smooth (base k) := by
  let C := Scheme.IsLocallyDirected.openCover (diagram k)
  haveI (i : C.I₀) : IsAffine (C.X i) := by
    change IsAffine ((diagram k).obj i)
    cases i <;> exact isAffine_Spec _
  refine HasRingHomProperty.of_source_openCover (P := @Smooth.{u}) (Q := RingHom.Smooth)
    (f := base k) C ?_
  have hA : Smooth (baseA k) := by
    apply HasRingHomProperty.Spec_iff.mpr
    letI : Algebra.Smooth k (MvPolynomial PUnit.{1} k) := {}
    exact (RingHom.smooth_algebraMap (R := k) (S := Polynomial k)).mpr
      (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv k PUnit.{1}))
  intro i
  apply HasRingHomProperty.appTop (P := @Smooth.{u})
  change Smooth (colimit.ι (diagram k) i ≫ base k)
  cases i with
  | none =>
    change Smooth (overlap k ≫ base k)
    rw [← chart_join k false, Category.assoc, base_chart]
    letI : Smooth (baseA k) := hA
    infer_instance
  | some i =>
    change Smooth (chart k i ≫ base k)
    rwa [base_chart]

abbrev U (i : Bool) : (X k).Opens := (chart k i).opensRange
abbrev W : (X k).Opens := (overlap k).opensRange

lemma W_le (i : Bool) : W k ≤ U k i := by
  rintro x ⟨y, rfl⟩
  exact ⟨join k i y, by rw [← Scheme.Hom.comp_apply, chart_join]⟩

lemma U_cover : U k false ⊔ U k true = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := chart_cover k x
  cases i
  · exact Or.inl hi
  · exact Or.inr hi

lemma W_eq : W k = U k false ⊓ U k true := by
  apply le_antisymm (le_inf (W_le k false) (W_le k true))
  rintro x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
  obtain ⟨i, f, g, t, ht, _⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := diagram k)
      (i := some false) (j := some true)).mp (hy.trans hz.symm)
  cases (show WidePushoutShape.Hom i (some false) from f) with
  | id => cases (show WidePushoutShape.Hom (some false) (some true) from g)
  | init =>
    exact ⟨t, (congrArg (fun m : (diagram k).obj none ⟶ X k => m t)
      (colimit.w (diagram k) f)).symm.trans ((congrArg (chart k false) ht).trans hy)⟩

lemma pos_range : (pos k).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  apply Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k) Polynomial.X

lemma join_range (i : Bool) :
    (join k i).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  cases i
  · exact pos_range k
  · change (neg k).opensRange = _
    rw [← pos_range k]
    apply Opens.ext
    change Set.range (neg k) = Set.range (pos k)
    rw [neg_eq]
    exact ((invert k).hom.homeomorph.surjective.range_comp (pos k))

lemma compact : CompactSpace (X k) := by
  rw [← isCompact_univ_iff, show Set.univ = (U k false : Set (X k)) ∪ U k true from
    congrArg (fun V : (X k).Opens => (V : Set (X k))) (U_cover k).symm]
  exact (isAffineOpen_opensRange (chart k false)).isCompact.union
    (isAffineOpen_opensRange (chart k true)).isCompact

lemma quasiSeparated : QuasiSeparatedSpace (X k) := by
  apply Scheme.quasiSeparatedSpace_of_isOpenCover (U k)
  · apply IsOpenCover.mk
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr (chart_cover k x)
  · intro i
    exact isAffineOpen_opensRange (chart k i)
  · intro i j
    cases i <;> cases j
    · simpa using (isAffineOpen_opensRange (chart k false)).isCompact
    · change IsCompact ((U k false ⊓ U k true : (X k).Opens) : Set (X k))
      rw [← W_eq k]
      exact (isAffineOpen_opensRange (overlap k)).isCompact
    · rw [Set.inter_comm]
      change IsCompact ((U k false ⊓ U k true : (X k).Opens) : Set (X k))
      rw [← W_eq k]
      exact (isAffineOpen_opensRange (overlap k)).isCompact
    · simpa using (isAffineOpen_opensRange (chart k true)).isCompact

end P1

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OMA.S_mo_329973

noncomputable section

namespace P1

lemma negativeCoeff {k : Type u} [CommRing k] (p : Polynomial k) {n : ℤ}
    (hn : n < 0) : p.toLaurent.coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨i, hi⟩
  change (i : ℤ) = n at hi
  omega

lemma noNegativeSections {k : Type u} [CommRing k] (p q : Polynomial k) {n : ℤ}
    (hn : n < 0)
    (h : p.toLaurent = LaurentPolynomial.T n * LaurentPolynomial.invert q.toLaurent) :
    p = 0 ∧ q = 0 := by
  have hp : p.toLaurent = 0 := by
    ext i
    change p.toLaurent.coeff i = 0
    by_cases hi : i < 0
    · exact negativeCoeff p hi
    · rw [h, show i = n + (i - n) by omega]
      change (AddMonoidAlgebra.single n (1 : k) *
        LaurentPolynomial.invert q.toLaurent).coeff (n + (i - n)) = 0
      rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul, LaurentPolynomial.invert_apply]
      exact negativeCoeff q (by omega)
  refine ⟨Polynomial.toLaurent_eq_zero.mp hp, ?_⟩
  apply Polynomial.toLaurent_eq_zero.mp
  apply LaurentPolynomial.invert.injective
  rw [map_zero]
  apply (LaurentPolynomial.isUnit_T n).mul_right_cancel
  rwa [zero_mul, mul_comm, ← h]

lemma not_ample_of_no_sections {X : Scheme.{u}} [Nonempty X] (L : X.Modules)
    (h : ∀ n : ℕ, 0 < n → ∀ s : Γ(tensorPower L n, ⊤), s = 0) :
    ¬ IsAmple L := by
  intro ample
  let x : X := Classical.choice inferInstance
  obtain ⟨n, hn, s, U, hx, _, hU⟩ := ample.2 x
  have hs : s = 0 := by
    apply (SheafOfModules.unitHomEquiv _).injective
    apply Subtype.ext
    funext V
    let f : op (⊤ : X.Opens) ⟶ V := (homOfLE (le_top (a := V.unop))).op
    have eqTop := congrArg ((tensorPower L n).val.map f) (h n hn (s.val.app (op ⊤)
      (1 : Γ(X, ⊤))))
    change s.val.app V (1 : Γ(X, V.unop)) = 0
    have e := PresheafOfModules.naturality_apply s.val f (1 : Γ(X, ⊤))
    change s.val.app V ((PresheafOfModules.unit X.ringCatSheaf.obj).map f
      (1 : Γ(X, ⊤))) = _ at e
    have e₁ := congrArg (s.val.app V) (PresheafOfModules.unit_map_one (R := X.ringCatSheaf.obj) f)
    exact (e₁.symm.trans e).trans (eqTop.trans ((tensorPower L n).val.map f).hom.map_zero)
  have hx' : x ∈ nonvanishing s := hU ▸ (show x ∈ (U : Set X) from hx)
  obtain ⟨V, hxV, hV⟩ := hx'
  rw [hs, Functor.map_zero] at hV
  let E := (Scheme.Modules.restrictFunctor V.ι).obj (structureModule X)
  let G : V.toScheme.Modules := (Scheme.Modules.restrictFunctor V.ι).obj (tensorPower L n)
  haveI : IsIso (0 : E ⟶ G) := hV
  have hzero : 𝟙 E = 0 := by
    apply (cancel_mono (0 : E ⟶ G)).mp
    simp
  have hu : 𝟙 (structureModule V.toScheme) = 0 := by
    let e : E ≅ structureModule V.toScheme := Scheme.Modules.restrictUnitIso V.ι
    calc
      _ = e.inv ≫ 𝟙 E ≫ e.hom := by simp
      _ = 0 := by simp [hzero]
  have hz := congrArg (fun f : structureModule V.toScheme ⟶ structureModule V.toScheme =>
    f.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) hu
  have hz' : (1 : Γ(V.toScheme, ⊤)) = 0 := hz
  let y : V.toScheme := ⟨x, hxV⟩
  have hy := congrArg (V.toScheme.presheaf.germ ⊤ y trivial) hz'
  exact one_ne_zero (by simpa only [map_one, map_zero] using hy)

end P1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OMA.S_mo_329973

noncomputable section

namespace Twist

variable {X : Scheme.{u}}

def res (F : X.Modules) {U V : X.Opens} (h : U ≤ V) : Γ(F, V) ⟶ Γ(F, U) :=
  F.presheaf.map (homOfLE h).op

def rres {U V : X.Opens} (h : U ≤ V) : Γ(X, V) ⟶ Γ(X, U) :=
  X.presheaf.map (homOfLE h).op

@[simp] lemma res_self (F : X.Modules) (U : X.Opens) (x : Γ(F, U)) :
    res F le_rfl x = x := by simp [res]

@[simp] lemma res_res (F : X.Modules) {U V W : X.Opens} (h : U ≤ V) (h' : V ≤ W) (x : Γ(F, W)) :
    res F h (res F h' x) = res F (h.trans h') x := by
  simp [res, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp, ← op_comp]

@[simp] lemma rres_rres {U V W : X.Opens} (h : U ≤ V) (h' : V ≤ W) (x : Γ(X, W)) :
    rres h (rres h' x) = rres (h.trans h') x := by
  simp [rres, ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp]

@[simp] lemma res_smul (F : X.Modules) {U V : X.Opens} (h : U ≤ V) (a : Γ(X, V)) (x : Γ(F, V)) :
    res F h (a • x) = rres h a • res F h x := F.map_smul _ _ _

structure Cover (X : Scheme.{u}) where
  left : X.Opens
  right : X.Opens
  covers : left ⊔ right = ⊤
  transition : Γ(X, left ⊓ right)ˣ

variable (D : Cover X)
abbrev left (U : X.Opens) := U ⊓ D.left
abbrev right (U : X.Opens) := U ⊓ D.right
abbrev both (U : X.Opens) := U ⊓ (D.left ⊓ D.right)

lemma both_le_left (U : X.Opens) : both D U ≤ left D U :=
  inf_le_inf_left _ inf_le_left

lemma both_le_right (U : X.Opens) : both D U ≤ right D U :=
  inf_le_inf_left _ inf_le_right

def tr (n : ℤ) (U : X.Opens) : Γ(X, both D U)ˣ :=
  Units.map (rres (X := X) (inf_le_right : both D U ≤ D.left ⊓ D.right)).hom.toMonoidHom
    (D.transition ^ n)

@[simp] lemma rres_tr (n : ℤ) {U V : X.Opens} (h : U ≤ V) :
    rres (inf_le_inf_right _ h : both D U ≤ both D V) (tr D n V : Γ(X, both D V)) =
      (tr D n U : Γ(X, both D U)) := by
  change rres _ (rres _ _) = rres _ _
  rw [rres_rres]

variable (F : X.Modules) (n : ℤ) (U : X.Opens)

local instance leftModule : Module Γ(X, U) Γ(F, left D U) :=
  Module.compHom _ (rres (inf_le_left : left D U ≤ U)).hom

local instance rightModule : Module Γ(X, U) Γ(F, right D U) :=
  Module.compHom _ (rres (inf_le_left : right D U ≤ U)).hom

def sections : Submodule Γ(X, U) (Γ(F, left D U) × Γ(F, right D U)) where
  carrier := {v | res F (both_le_left D U) v.1 =
    (tr D n U : Γ(X, both D U)) • res F (both_le_right D U) v.2}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change _ = _ at ha hb ⊢
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
    rw [ha, hb]
  smul_mem' := by
    intro c a ha
    change res F (both_le_left D U) (rres (inf_le_left : left D U ≤ U) c • a.1) =
      (tr D n U : Γ(X, both D U)) • res F (both_le_right D U) (rres (inf_le_left : right D U ≤ U) c • a.2)
    simp only [res_smul, rres_rres]
    change res F (both_le_left D U) a.1 = _ at ha
    rw [ha, smul_comm]

variable {U} in
lemma compatible (a : sections D F n U) :
    res F (both_le_left D U) a.1.1 =
      (tr D n U : Γ(X, both D U)) • res F (both_le_right D U) a.1.2 := a.2

def restrict {U V : X.Opens} (h : U ≤ V) (a : sections D F n V) : sections D F n U :=
  ⟨⟨res F (inf_le_inf_right _ h) a.1.1, res F (inf_le_inf_right _ h) a.1.2⟩, by
    change res F (both_le_left D U) (res F _ a.1.1) =
      (tr D n U : Γ(X, both D U)) • res F (both_le_right D U) (res F _ a.1.2)
    have e := congrArg (res F (inf_le_inf_right _ h : both D U ≤ both D V)) (compatible D F n a)
    rw [res_smul, rres_tr D n h] at e
    simpa only [res_res] using e⟩

def presheaf : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X, U.unop) (sections D F n U.unop)
  map {V W} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj
      (ModuleCat.of Γ(X, W.unop) (sections D F n W.unop)))
    { toFun := restrict D F n (leOfHom f.unop)
      map_add' := by intro a b; apply Subtype.ext; ext <;> apply map_add
      map_smul' := by
        intro c a
        apply Subtype.ext
        apply Prod.ext
        · change res F (inf_le_inf_right D.left (leOfHom f.unop))
              (rres (inf_le_left : left D V.unop ≤ V.unop) c • a.1.1) =
            rres (inf_le_left : left D W.unop ≤ W.unop) (rres (leOfHom f.unop) c) •
              res F (inf_le_inf_right D.left (leOfHom f.unop)) a.1.1
          simp only [res_smul, rres_rres]
        · change res F (inf_le_inf_right D.right (leOfHom f.unop))
              (rres (inf_le_left : right D V.unop ≤ V.unop) c • a.1.2) =
            rres (inf_le_left : right D W.unop ≤ W.unop) (rres (leOfHom f.unop) c) •
              res F (inf_le_inf_right D.right (leOfHom f.unop)) a.1.2
          simp only [res_smul, rres_rres] }
  map_id U := by
    ext a : 2
    apply Subtype.ext
    exact Prod.ext (res_self F _ _) (res_self F _ _)
  map_comp f g := by
    ext a : 2
    change restrict D F n (leOfHom (f ≫ g).unop) a =
      restrict D F n (leOfHom g.unop) (restrict D F n (leOfHom f.unop) a)
    apply Subtype.ext
    exact Prod.ext (res_res F _ _ _).symm (res_res F _ _ _).symm

lemma sheafCondition : TopCat.Presheaf.IsSheaf (presheaf D F n).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V f hf
  let S : TopCat.Sheaf Ab X := ⟨F.presheaf, F.isSheaf⟩
  have cover (A : X.Opens) : (⨆ i, V i) ⊓ A ≤ ⨆ i, V i ⊓ A := (iSup_inf_eq V A).le
  have compat (A : X.Opens) (π : ∀ U, sections D F n U → Γ(F, U ⊓ A))
      (hπ : ∀ {U W} (h : U ≤ W) (a : sections D F n W),
        π U (restrict D F n h a) = res F (inf_le_inf_right A h) (π W a)) :
      TopCat.Presheaf.IsCompatible F.presheaf (fun i => V i ⊓ A)
        (fun i => π (V i) (f i)) := by
    intro i j
    have h := congrArg (π (V i ⊓ V j)) (hf i j)
    change π (V i ⊓ V j) (restrict D F n inf_le_left (f i)) =
      π (V i ⊓ V j) (restrict D F n inf_le_right (f j)) at h
    have h := (hπ inf_le_left (f i)).symm.trans (h.trans (hπ inf_le_right (f j)))
    have e : (V i ⊓ A) ⊓ (V j ⊓ A) ≤ (V i ⊓ V j) ⊓ A := by
      exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    have h' := congrArg (res F e) h
    simp only [res_res] at h'
    exact h'
  obtain ⟨a, ha, huniqA⟩ := S.existsUnique_gluing' (fun i => left D (V i))
    (left D (iSup V)) (fun i => homOfLE (inf_le_inf_right _ (le_iSup V i))) (cover D.left)
    (fun i => (f i).1.1) (compat D.left (fun _ s => s.1.1) (by intros; rfl))
  obtain ⟨b, hb, huniqB⟩ := S.existsUnique_gluing' (fun i => right D (V i))
    (right D (iSup V)) (fun i => homOfLE (inf_le_inf_right _ (le_iSup V i))) (cover D.right)
    (fun i => (f i).1.2) (compat D.right (fun _ s => s.1.2) (by intros; rfl))
  have agree : res F (both_le_left D (iSup V)) a =
      (tr D n (iSup V) : Γ(X, both D (iSup V))) • res F (both_le_right D (iSup V)) b := by
    apply S.eq_of_locally_eq' (fun i => both D (V i)) (both D (iSup V))
      (fun i => homOfLE (inf_le_inf_right _ (le_iSup V i))) (cover (D.left ⊓ D.right))
    intro i
    change res F _ (res F _ a) = res F (inf_le_inf_right _ (le_iSup V i))
      ((tr D n (iSup V) : Γ(X, both D (iSup V))) • res F _ b)
    rw [res_smul, rres_tr D n (le_iSup V i)]
    have ha' : res F (inf_le_inf_right D.left (le_iSup V i)) a = (f i).1.1 := ha i
    have hb' : res F (inf_le_inf_right D.right (le_iSup V i)) b = (f i).1.2 := hb i
    have e := compatible D F n (f i)
    rw [← ha', ← hb'] at e
    simpa only [res_res] using e
  refine ⟨⟨⟨a, b⟩, agree⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    exact Prod.ext (ha i) (hb i)
  · intro s hs
    apply Subtype.ext
    exact Prod.ext (huniqA _ fun i => congrArg (fun z => z.1.1) (hs i))
      (huniqB _ fun i => congrArg (fun z => z.1.2) (hs i))

def twist : X.Modules := ⟨presheaf D F n, sheafCondition D F n⟩

end Twist

namespace P1

open IsLocalRing

variable (k : Type u) [Field k]

lemma factors_chart {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Spec (CommRingCat.of R) ⟶ X k) :
    ∃ i, ∃ h : Spec (CommRingCat.of R) ⟶ A k, h ≫ chart k i = g := by
  obtain ⟨i, hi⟩ := chart_cover k (g (closedPoint R))
  have hsub : Set.range g ⊆ Set.range (chart k i) := by
    rintro _ ⟨x, rfl⟩
    exact ((specializes_closedPoint x).map g.continuous).mem_open
      (chart k i).isOpenEmbedding.isOpen_range hi
  exact ⟨i, IsOpenImmersion.lift (chart k i) g hsub, IsOpenImmersion.lift_fac _ _ _⟩

lemma eval_join {R : Type u} [CommRing R] (c : k →+* R) (t : Rˣ) (i : Bool) :
    Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ c t)) ≫ join k i =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c (if i then ↑t⁻¹ else ↑t))) := by
  cases i
  · rw [join, pos, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      simp [posRing]
    · simp [posRing]
  · rw [join, neg, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      simp [negRing, posRing]
    · simp [negRing, posRing, LaurentPolynomial.eval₂_T_neg_n c t 1]

lemma eval_base {R : Type u} [CommRing R] (c : k →+* R) (t : R) (i : Bool) :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c t)) ≫ chart k i ≫ base k =
      Spec.map (CommRingCat.ofHom c) := by
  rw [base_chart, baseA, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  simp

lemma field_eval_eq {R : Type u} [Field R] (c : k →+* R)
    (t : Rˣ) (i : Bool) :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c (↑t : R))) ≫ chart k i =
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c (↑t⁻¹ : R))) ≫ chart k (!i) := by
  cases i
  · rw [← eval_join k c t false, ← eval_join k c t true]
    simp
  · rw [← eval_join k c t⁻¹ true, ← eval_join k c t⁻¹ false]
    simp

lemma valuativeExistence : ValuativeCriterion.Existence (base k) := by
  intro S
  let ρ := algebraMap S.R S.K
  let c : k →+* S.R := (Spec.preimage S.i₂).hom
  obtain ⟨i, g, hg⟩ := factors_chart k S.i₁
  let b : Polynomial k →+* S.K := (Spec.preimage g).hom
  have hb : Spec.map (CommRingCat.ofHom b) = g := Spec.map_preimage g
  have hC (a : k) : b (Polynomial.C a) = ρ (c a) := by
    have hbase : g ≫ baseA k = Spec.map (CommRingCat.ofHom ρ) ≫ S.i₂ := by
      rw [← base_chart k i, ← Category.assoc, hg]
      exact S.commSq.w
    have e := congrArg Spec.preimage hbase
    simpa [Spec.preimage_comp, baseA, b, c] using
      congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of S.K => f a) e
  have hge : g = Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (ρ.comp c) (b Polynomial.X))) := by
    rw [← hb]
    congr 2
    apply Polynomial.ringHom_ext <;> simp [hC]
  have mk (j : Bool) (r : S.R)
      (h : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (ρ.comp c) (ρ r))) ≫ chart k j =
        S.i₁) : S.commSq.HasLift := by
    refine ⟨⟨⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c r)) ≫ chart k j, ?_, ?_⟩⟩⟩
    · rw [← Category.assoc, ← Spec.map_comp, ← h]
      apply congrArg (fun f => Spec.map f ≫ chart k j)
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext <;> simp [ρ]
    · rw [Category.assoc, eval_base]
      exact Spec.map_preimage S.i₂
  obtain ⟨r, hr⟩ | ⟨r, hr⟩ := ValuationRing.isInteger_or_isInteger S.R (b Polynomial.X)
  · apply mk i r
    change ρ r = b Polynomial.X at hr
    rw [hr, ← hge, hg]
  · by_cases h0 : b Polynomial.X = 0
    · apply mk i 0
      rw [map_zero, ← h0, ← hge, hg]
    · apply mk (!i) r
      change ρ r = (b Polynomial.X)⁻¹ at hr
      rw [hr, ← show (↑(Units.mk0 (b Polynomial.X) h0)⁻¹ : S.K) = (b Polynomial.X)⁻¹ from rfl,
        ← field_eval_eq]
      change Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (ρ.comp c) (b Polynomial.X))) ≫
        chart k i = S.i₁
      rwa [← hge]

end P1
namespace Twist

variable {X : Scheme.{u}}

def resEquiv (F : X.Modules) {U V : X.Opens} (h : U = V) :
    Γ(F, V) ≃+ Γ(F, U) where
  toFun := res F h.le
  invFun := res F h.ge
  left_inv x := by rw [res_res, res_self]
  right_inv x := by rw [res_res, res_self]
  map_add' := (res F h.le).hom.map_add

end Twist

namespace P1

variable {Y Z : Scheme.{u}}

lemma preimage_of_range_le (f : Y ⟶ Z) [IsOpenImmersion f] {U : Z.Opens}
    (h : f.opensRange ≤ U) : ⊤ ≤ f ⁻¹ᵁ U := by
  rw [← f.preimage_opensRange]
  exact f.preimage_mono h

lemma appLE_eq_ΓIsoTop_inv (f : Y ⟶ Z) [IsOpenImmersion f] :
    f.appLE f.opensRange ⊤ (preimage_of_range_le f le_rfl) = (IsOpenImmersion.ΓIsoTop f).inv := by
  rw [← cancel_mono (f.appIso ⊤).inv, f.appLE_appIso_inv]
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Functor.mapIso_inv, Iso.op_inv]
  congr 2

variable (k : Type u) [Field k]

def chartRingIso (i : Bool) : Γ(X k, U k i) ≅ CommRingCat.of (Polynomial k) :=
  (IsOpenImmersion.ΓIsoTop (chart k i)).symm ≪≫ Scheme.ΓSpecIso _

def overlapRingIso : Γ(X k, W k) ≅ CommRingCat.of (LaurentPolynomial k) :=
  (IsOpenImmersion.ΓIsoTop (overlap k)).symm ≪≫ Scheme.ΓSpecIso _

def coordinate (i : Bool) : Polynomial k →+* LaurentPolynomial k :=
  if i then negRing k else posRing k

lemma join_eq_map (i : Bool) : join k i = Spec.map (CommRingCat.ofHom (coordinate k i)) := by
  cases i <;> rfl

lemma ring_restriction (i : Bool) :
    Twist.rres (W_le k i) ≫ (overlapRingIso k).hom =
      (chartRingIso k i).hom ≫ CommRingCat.ofHom (coordinate k i) := by
  have e :
      Twist.rres (W_le k i) ≫ (overlap k).appLE (W k) ⊤
        (preimage_of_range_le (overlap k) le_rfl) =
      (chart k i).appLE (U k i) ⊤ (preimage_of_range_le (chart k i) le_rfl) ≫
        (join k i).appTop := by
    have ht (i : Bool) : (join k i).appTop =
        (join k i).appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) := by
      change (join k i).appTop = (join k i).appTop ≫ (G k).presheaf.map (𝟙 (op (⊤ : (G k).Opens)))
      rfl
    rw [Twist.rres, Scheme.Hom.map_appLE, ht, Scheme.Hom.appLE_comp_appLE]
    simp only [chart_join]
  change Twist.rres (W_le k i) ≫ (IsOpenImmersion.ΓIsoTop (overlap k)).inv ≫ _ =
    ((IsOpenImmersion.ΓIsoTop (chart k i)).inv ≫ _) ≫ _
  simp only [Category.assoc]
  rw [← appLE_eq_ΓIsoTop_inv, ← appLE_eq_ΓIsoTop_inv, ← Category.assoc, e, Category.assoc,
    join_eq_map, Scheme.ΓSpecIso_naturality]

def laurentUnit : Multiplicative ℤ →* (LaurentPolynomial k)ˣ where
  toFun n := Units.mkOfMulEqOne (LaurentPolynomial.T n.toAdd) (LaurentPolynomial.T (-n.toAdd)) (by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
  map_one' := by
    apply Units.ext
    exact LaurentPolynomial.T_zero
  map_mul' a b := by
    apply Units.ext
    exact LaurentPolynomial.T_add a.toAdd b.toAdd

lemma laurentUnit_zpow (n : ℤ) :
    (↑((laurentUnit k (Multiplicative.ofAdd 1)) ^ n) : LaurentPolynomial k) =
      LaurentPolynomial.T n := by
  rw [← map_zpow, ← Int.ofAdd_mul, one_mul]
  rfl

def overlapCoordinate : Γ(X k, W k)ˣ :=
  Units.map (overlapRingIso k).inv.hom.toMonoidHom (laurentUnit k (Multiplicative.ofAdd 1))

def twistCover : Twist.Cover (X k) where
  left := U k false
  right := U k true
  covers := U_cover k
  transition := Units.map (Twist.rres (W_eq k).ge).hom.toMonoidHom (overlapCoordinate k)

lemma rres_transition (n : ℤ) :
    Twist.rres (W_eq k).le
      (↑((twistCover k).transition ^ n) : Γ(X k, (twistCover k).left ⊓ (twistCover k).right)) =
      (↑(overlapCoordinate k ^ n) : Γ(X k, W k)) := by
  change Twist.rres (W_eq k).le
      (↑((Units.map (Twist.rres (W_eq k).ge).hom.toMonoidHom (overlapCoordinate k)) ^ n)) = _
  rw [← map_zpow]
  change Twist.rres (W_eq k).le (Twist.rres (W_eq k).ge _) = _
  rw [Twist.rres_rres]
  change (X k).presheaf.map (𝟙 _) _ = _
  exact ConcreteCategory.congr_hom ((X k).presheaf.map_id _) _

end P1


namespace P1

open Twist

variable (k : Type u) [Field k]

abbrev leftTop : left (twistCover k) ⊤ = U k false := top_inf_eq _
abbrev rightTop : right (twistCover k) ⊤ = U k true := top_inf_eq _
abbrev bothTop : both (twistCover k) ⊤ = W k := (top_inf_eq _).trans (W_eq k).symm

lemma top_transition (n : ℤ) :
    rres (bothTop k).ge (tr (twistCover k) n ⊤ : Γ(X k, both (twistCover k) ⊤)) =
      (↑(overlapCoordinate k ^ n) : Γ(X k, W k)) := by
  change rres (bothTop k).ge (rres inf_le_right _) = _
  rw [rres_rres]
  exact rres_transition k n

lemma transition_top (n : ℤ) :
    rres (bothTop k).le (↑(overlapCoordinate k ^ n) : Γ(X k, W k)) =
      (tr (twistCover k) n ⊤ : Γ(X k, both (twistCover k) ⊤)) := by
  rw [← top_transition k n, rres_rres]
  change (X k).presheaf.map (𝟙 _) _ = _
  exact ConcreteCategory.congr_hom ((X k).presheaf.map_id _) _

def gluedSection (F : (X k).Modules) (n : ℤ)
    (a : Γ(F, U k false)) (b : Γ(F, U k true))
    (h : res F (W_le k false) a =
      (↑(overlapCoordinate k ^ n) : Γ(X k, W k)) • res F (W_le k true) b) :
    Γ(twist (twistCover k) F n, ⊤) := by
  refine ⟨⟨res F (leftTop k).le a, res F (rightTop k).le b⟩, ?_⟩
  change res F (both_le_left _ _) (res F (leftTop k).le a) =
    (↑(tr (twistCover k) n ⊤) : Γ(X k, both (twistCover k) ⊤)) •
      res F (both_le_right _ _) (res F (rightTop k).le b)
  have eh := congrArg (res F (bothTop k).le) h
  rw [res_smul, transition_top] at eh
  simpa only [res_res] using eh

lemma gluedSection_ne_zero (F : (X k).Modules) (n : ℤ)
    (a : Γ(F, U k false)) (b : Γ(F, U k true))
    (h : res F (W_le k false) a =
      (↑(overlapCoordinate k ^ n) : Γ(X k, W k)) • res F (W_le k true) b) (ha : a ≠ 0) :
    gluedSection k F n a b h ≠ 0 := by
  intro eq
  have lhs := congrArg (fun s : sections (twistCover k) F n ⊤ => s.1.1) eq
  apply ha
  exact (resEquiv F (leftTop k)).injective
    (lhs.trans (resEquiv F (leftTop k)).map_zero.symm)

lemma overlapRingIso_pow (n : ℤ) :
    (overlapRingIso k).hom (↑(overlapCoordinate k ^ n)) = LaurentPolynomial.T n := by
  change (overlapRingIso k).hom (↑((Units.map (overlapRingIso k).inv.hom.toMonoidHom
    (laurentUnit k (Multiplicative.ofAdd 1))) ^ n)) = _
  rw [← map_zpow]
  change (overlapRingIso k).hom ((overlapRingIso k).inv _) = _
  exact (ConcreteCategory.congr_hom (overlapRingIso k).inv_hom_id _).trans (laurentUnit_zpow k n)

lemma negative_twist (n : ℤ) (hn : n < 0)
    (s : Γ(twist (twistCover k) (structureModule (X k)) n, ⊤)) : s = 0 := by
  let F := structureModule (X k)
  change sections (twistCover k) F n ⊤ at s
  let a : Γ(X k, U k false) := rres (leftTop k).ge s.1.1
  let b : Γ(X k, U k true) := rres (rightTop k).ge s.1.2
  have eq := congrArg (res F (bothTop k).ge) (compatible (twistCover k) F n s)
  rw [res_smul, top_transition, res_res, res_res] at eq
  have e : rres (W_le k false) a =
      (↑(overlapCoordinate k ^ n) : Γ(X k, W k)) * rres (W_le k true) b := by
    change res F (W_le k false) (res F (leftTop k).ge s.1.1) =
      (↑(overlapCoordinate k ^ n) : Γ(X k, W k)) •
        res F (W_le k true) (res F (rightTop k).ge s.1.2)
    simpa only [res_res] using eq
  let p := (chartRingIso k false).hom a
  let q := (chartRingIso k true).hom b
  have ep : p.toLaurent = LaurentPolynomial.T n * LaurentPolynomial.invert q.toLaurent := by
    have e' := congrArg (overlapRingIso k).hom e
    have ea := ConcreteCategory.congr_hom (ring_restriction k false) a
    have eb := ConcreteCategory.congr_hom (ring_restriction k true) b
    change (overlapRingIso k).hom (rres (W_le k false) a) = p.toLaurent at ea
    change (overlapRingIso k).hom (rres (W_le k true) b) = LaurentPolynomial.invert q.toLaurent at eb
    rw [map_mul, ea, eb, overlapRingIso_pow] at e'
    exact e'
  obtain ⟨hp, hq⟩ := noNegativeSections p q hn ep
  apply Subtype.ext
  apply Prod.ext
  · change s.1.1 = 0
    apply (resEquiv F (leftTop k).symm).injective
    exact (ConcreteCategory.bijective_of_isIso (chartRingIso k false).hom).injective
      (hp.trans ((congrArg (chartRingIso k false).hom
        (resEquiv F (leftTop k).symm).map_zero).trans
          (chartRingIso k false).hom.hom.map_zero).symm)
  · change s.1.2 = 0
    apply (resEquiv F (rightTop k).symm).injective
    exact (ConcreteCategory.bijective_of_isIso (chartRingIso k true).hom).injective
      (hq.trans ((congrArg (chartRingIso k true).hom
        (resEquiv F (rightTop k).symm).map_zero).trans
          (chartRingIso k true).hom.hom.map_zero).symm)

end P1

namespace P1

variable (k : Type u) [Field k]

lemma valuativeUniqueness : ValuativeCriterion.Uniqueness (base k) := by
  intro S
  let ρ := algebraMap S.R S.K
  let α := Spec.map (CommRingCat.ofHom ρ)
  have hinj := IsFractionRing.injective S.R S.K
  let c : k →+* S.R := (Spec.preimage S.i₂).hom
  have coeffs (a : S.commSq.LiftStruct) (i : Bool) (g : Spec (CommRingCat.of S.R) ⟶ A k)
      (hg : g ≫ chart k i = a.l) :
      g = Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c ((Spec.preimage g).hom Polynomial.X))) := by
    have eqBase : g ≫ baseA k = S.i₂ := by rw [← base_chart k i, ← Category.assoc, hg, a.fac_right]
    have ha := congrArg Spec.preimage eqBase
    rw [baseA, Spec.preimage_comp, Spec.preimage_map] at ha
    rw [← Spec.map_preimage g]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      simpa [c] using ConcreteCategory.congr_hom ha r
    · simp
  have cancel_affine {B : CommRingCat.{u}} (g h : Spec (CommRingCat.of S.R) ⟶ Spec B)
      (e : α ≫ g = α ≫ h) : g = h := by
    have ee := congrArg Spec.preimage e
    dsimp [α] at ee
    rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map] at ee
    have e' : Spec.preimage g = Spec.preimage h := by
      ext r
      apply hinj
      exact ConcreteCategory.congr_hom ee r
    rw [← Spec.map_preimage g, ← Spec.map_preimage h, e']
  have cross (a b : S.commSq.LiftStruct)
      (g h : Spec (CommRingCat.of S.R) ⟶ A k)
      (hg : g ≫ chart k false = a.l) (hh : h ≫ chart k true = b.l) : a.l = b.l := by
    have eqGen : α ≫ g ≫ chart k false = α ≫ h ≫ chart k true := by
      rw [hg, hh, a.fac_left, b.fac_left]
    have sub : Set.range (α ≫ g) ⊆ Set.range (join k false) := by
      rintro _ ⟨x, rfl⟩
      have hx : chart k false ((α ≫ g) x) ∈ W k := by
        rw [W_eq]
        refine ⟨⟨_, rfl⟩, ?_⟩
        exact ⟨(α ≫ h) x, by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, eqGen]⟩
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, (chart k false).isOpenEmbedding.injective (by
        rwa [← Scheme.Hom.comp_apply, chart_join])⟩
    let z := IsOpenImmersion.lift (join k false) (α ≫ g) sub
    have h₀ : z ≫ join k false = α ≫ g := IsOpenImmersion.lift_fac _ _ _
    have h₁ : z ≫ join k true = α ≫ h := by
      apply (cancel_mono (chart k true)).mp
      rw [Category.assoc, chart_join, ← chart_join k false, ← Category.assoc, h₀,
        Category.assoc, eqGen, Category.assoc]
    let r := (Spec.preimage g).hom Polynomial.X
    let s := (Spec.preimage h).hom Polynomial.X
    have hprod : r * s = 1 := by
      have hc (i : Bool) (j : Spec (CommRingCat.of S.R) ⟶ A k)
          (hj : z ≫ join k i = α ≫ j) :
          (Spec.preimage z).hom (if i then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1) =
            ρ ((Spec.preimage j).hom Polynomial.X) := by
        have ee := congrArg Spec.preimage hj
        dsimp [α] at ee
        rw [join_eq_map, Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at ee
        have eqx := ConcreteCategory.congr_hom ee (Polynomial.X : Polynomial k)
        cases i <;> simpa [coordinate, posRing, negRing, ρ] using eqx
      apply hinj
      rw [map_mul, map_one, ← hc false g h₀, ← hc true h h₁]
      change (Spec.preimage z).hom (LaurentPolynomial.T 1) *
        (Spec.preimage z).hom (LaurentPolynomial.T (-1)) = 1
      rw [← map_mul, ← LaurentPolynomial.T_add, show (1 : ℤ) + (-1) = 0 from rfl,
        LaurentPolynomial.T_zero, map_one]
    let t := Units.mkOfMulEqOne r s hprod
    have eg := coeffs a false g hg
    have eh := coeffs b true h hh
    rw [← hg, ← hh, eg, eh]
    change Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c (↑t : S.R))) ≫ chart k false =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c (↑t⁻¹ : S.R))) ≫ chart k true
    rw [← eval_join k c t false, ← eval_join k c t true]
    simp
  refine ⟨fun a b => CommSq.LiftStruct.ext ?_⟩
  obtain ⟨i, g, hg⟩ := factors_chart k a.l
  obtain ⟨j, l, hl⟩ := factors_chart k b.l
  have same (i : Bool) (hg : g ≫ chart k i = a.l) (hl : l ≫ chart k i = b.l) : a.l = b.l := by
    have e : α ≫ g = α ≫ l := by
      apply (cancel_mono (chart k i)).mp
      rw [Category.assoc, Category.assoc, hg, hl, a.fac_left, b.fac_left]
    rw [← hg, ← hl, cancel_affine g l e]
  cases i <;> cases j
  · exact same false hg hl
  · exact cross a b g l hg hl
  · exact (cross b a l g hl hg).symm
  · exact same true hg hl

end P1


namespace Twist

variable {X : Scheme.{u}} (D : Cover X) (F : X.Modules)

@[simp] lemma tr_zero (U : X.Opens) : tr D 0 U = 1 := by simp [tr]

def zeroMap (U : X.Opens) : F.val.obj (op U) ⟶ (presheaf D F 0).obj (op U) := by
  change ModuleCat.of Γ(X, U) Γ(F, U) ⟶ ModuleCat.of Γ(X, U) (sections D F 0 U)
  exact ModuleCat.ofHom (R := Γ(X, U)) (X := ModuleCat.of Γ(X, U) Γ(F, U))
    (Y := ModuleCat.of Γ(X, U) (sections D F 0 U))
    { toFun := fun s => ⟨⟨res F inf_le_left s, res F inf_le_left s⟩, by
        change res F (both_le_left D U) (res F inf_le_left s) =
          (tr D 0 U : Γ(X, both D U)) • res F (both_le_right D U) (res F inf_le_left s)
        simp only [res_res, tr_zero, Units.val_one, one_smul]⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        apply Prod.ext <;> exact (res F inf_le_left).hom.map_add a b
      map_smul' := by
        intro c a
        apply Subtype.ext
        apply Prod.ext <;> exact res_smul F inf_le_left c a }

lemma zeroMap_iso (U : X.Opens) : IsIso (zeroMap D F U) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let S : TopCat.Sheaf Ab X := ⟨F.presheaf, F.isSheaf⟩
  let V : Bool → X.Opens := fun i => if i then right D U else left D U
  have hV (i) : V i ≤ U := by cases i <;> exact inf_le_left
  have hcover : U ≤ iSup V := by
    have e := sup_le (le_iSup V false) (le_iSup V true)
    change (U ⊓ D.left) ⊔ (U ⊓ D.right) ≤ _ at e
    rw [← inf_sup_left, D.covers, inf_top_eq] at e
    exact e
  constructor
  · intro a b e
    apply S.eq_of_locally_eq' V U (fun i => homOfLE (hV i)) hcover
    have ea := congrArg (fun s : sections D F 0 U => s.1.1) e
    have eb := congrArg (fun s : sections D F 0 U => s.1.2) e
    intro i
    cases i
    · exact ea
    · exact eb
  · intro a
    let s (i) : Γ(F, V i) := match i with
      | false => a.1.1
      | true => a.1.2
    have e := compatible D F 0 a
    rw [tr_zero, Units.val_one, one_smul] at e
    have eV : V false ⊓ V true = both D U := by
      change (U ⊓ D.left) ⊓ (U ⊓ D.right) = U ⊓ (D.left ⊓ D.right)
      exact le_antisymm (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
        (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
    have e' := congrArg (res F eV.le) e
    simp only [res_res] at e'
    have hs : TopCat.Presheaf.IsCompatible F.presheaf V s := by
      have h : res F (inf_le_left : V false ⊓ V true ≤ V false) (s false) =
          res F (inf_le_right : V false ⊓ V true ≤ V true) (s true) := e'
      intro i j
      cases i <;> cases j
      · rfl
      · exact h
      · have h' := congrArg (res F (inf_comm (a := V true) (b := V false)).le) h.symm
        change res F (inf_le_left : V true ⊓ V false ≤ V true) (s true) =
          res F (inf_le_right : V true ⊓ V false ≤ V false) (s false)
        simpa only [res_res] using h'
      · rfl
    obtain ⟨g, hg, -⟩ := S.existsUnique_gluing' V U (fun i => homOfLE (hV i)) hcover s hs
    refine ⟨g, Subtype.ext (Prod.ext (hg false) (hg true))⟩

def zeroIso : twist D F 0 ≅ F := by
  let e (U : X.Opens) : IsIso (zeroMap D F U) := zeroMap_iso D F U
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  symm
  refine PresheafOfModules.isoMk (fun U => @asIso _ _ _ _ (zeroMap D F U.unop) (e U.unop)) ?_
  intro V W f
  ext s : 2
  apply Subtype.ext
  apply Prod.ext
  · exact (res_res F _ _ _).trans (res_res F _ _ _).symm
  · exact (res_res F _ _ _).trans (res_res F _ _ _).symm

end Twist

namespace Twist

variable {X : Scheme.{u}} (D : Cover X) (F : X.Modules) (n : ℤ)

def chartProj (i : Bool) (U : X.Opens)
    (h : U ≤ if i then D.right else D.left) :
    ModuleCat.of Γ(X, U) (sections D F n U) ⟶ ModuleCat.of Γ(X, U) Γ(F, U) := by
  cases i
  · exact ModuleCat.ofHom (R := Γ(X, U))
      (X := ModuleCat.of Γ(X, U) (sections D F n U)) (Y := ModuleCat.of Γ(X, U) Γ(F, U))
      { toFun := fun a => res F (le_inf le_rfl (show U ≤ D.left from h)) a.1.1
        map_add' := fun a b => (res F (le_inf le_rfl (show U ≤ D.left from h))).hom.map_add a.1.1 b.1.1
        map_smul' := by
          intro c a
          change res F (le_inf le_rfl (show U ≤ D.left from h))
              (rres (inf_le_left : left D U ≤ U) c • a.1.1) =
            c • res F (le_inf le_rfl (show U ≤ D.left from h)) a.1.1
          rw [res_smul, rres_rres]
          change (X.presheaf.map (𝟙 (op U))) c • _ = _
          rw [X.presheaf.map_id, ConcreteCategory.id_apply] }
  · exact ModuleCat.ofHom (R := Γ(X, U))
      (X := ModuleCat.of Γ(X, U) (sections D F n U)) (Y := ModuleCat.of Γ(X, U) Γ(F, U))
      { toFun := fun a => res F (le_inf le_rfl (show U ≤ D.right from h)) a.1.2
        map_add' := fun a b => (res F (le_inf le_rfl (show U ≤ D.right from h))).hom.map_add a.1.2 b.1.2
        map_smul' := by
          intro c a
          change res F (le_inf le_rfl (show U ≤ D.right from h))
              (rres (inf_le_left : right D U ≤ U) c • a.1.2) =
            c • res F (le_inf le_rfl (show U ≤ D.right from h)) a.1.2
          rw [res_smul, rres_rres]
          change (X.presheaf.map (𝟙 (op U))) c • _ = _
          rw [X.presheaf.map_id, ConcreteCategory.id_apply] }

lemma chartProj_iso (i : Bool) (U : X.Opens)
    (h : U ≤ if i then D.right else D.left) : IsIso (chartProj D F n i U h) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  cases i
  · have H : right D U ≤ both D U := le_inf inf_le_left (le_inf (inf_le_left.trans h) inf_le_right)
    have hrec (a : sections D F n U) :
        a.1.2 = res F H ((↑((tr D n U)⁻¹) : Γ(X, both D U)) •
          res F (both_le_left D U) a.1.1) := by
      rw [compatible D F n a, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul, res_res, res_self]
    constructor
    · intro a b e
      have e₁ : a.1.1 = b.1.1 := by
        have e' := congrArg (res F (inf_le_left : left D U ≤ U)) e
        change res F inf_le_left (res F (le_inf le_rfl h) a.1.1) =
          res F inf_le_left (res F (le_inf le_rfl h) b.1.1) at e'
        simpa only [res_res, res_self] using e'
      exact Subtype.ext (Prod.ext e₁ (by rw [hrec a, hrec b, e₁]))
    · intro a
      let b : Γ(F, both D U) :=
        (↑((tr D n U)⁻¹) : Γ(X, both D U)) • res F (inf_le_left : both D U ≤ U) a
      refine ⟨⟨⟨res F inf_le_left a, res F H b⟩, ?_⟩, ?_⟩
      · change res F (both_le_left D U) (res F inf_le_left a) =
          (tr D n U : Γ(X, both D U)) • res F (both_le_right D U) (res F H b)
        simp only [res_res, res_self, b, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      · change res F (le_inf le_rfl h) (res F inf_le_left a) = a
        rw [res_res, res_self]
  · have H : left D U ≤ both D U := le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans h))
    have hrec (a : sections D F n U) :
        a.1.1 = res F H ((tr D n U : Γ(X, both D U)) • res F (both_le_right D U) a.1.2) := by
      rw [← compatible D F n a, res_res, res_self]
    constructor
    · intro a b e
      have e₂ : a.1.2 = b.1.2 := by
        have e' := congrArg (res F (inf_le_left : right D U ≤ U)) e
        change res F inf_le_left (res F (le_inf le_rfl h) a.1.2) =
          res F inf_le_left (res F (le_inf le_rfl h) b.1.2) at e'
        simpa only [res_res, res_self] using e'
      exact Subtype.ext (Prod.ext (by rw [hrec a, hrec b, e₂]) e₂)
    · intro a
      let b : Γ(F, both D U) :=
        (tr D n U : Γ(X, both D U)) • res F (inf_le_left : both D U ≤ U) a
      refine ⟨⟨⟨res F H b, res F inf_le_left a⟩, ?_⟩, ?_⟩
      · change res F (both_le_left D U) (res F H b) =
          (tr D n U : Γ(X, both D U)) • res F (both_le_right D U) (res F inf_le_left a)
        simp only [res_res, res_self, b]
      · change res F (le_inf le_rfl h) (res F inf_le_left a) = a
        rw [res_res, res_self]

def chartIso (i : Bool) :
    let V := if i then D.right else D.left
    (twist D F n).restrict V.ι ≅ F.restrict V.ι := by
  intro V
  have h (U : V.toScheme.Opens) : V.ι ''ᵁ U ≤ if i then D.right else D.left := by
    change V.ι ''ᵁ U ≤ V
    exact (V.ι.image_mono le_top).trans
      (V.ι.image_top_eq_opensRange.trans (Scheme.Opens.opensRange_ι V)).le
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun U => ?_) ?_
  · let W := V.ι ''ᵁ U.unop
    let p := chartProj D F n i W (h U.unop)
    letI : IsIso p := chartProj_iso D F n i W (h U.unop)
    let r := (V.ι.appIso U.unop).inv.hom
    change (ModuleCat.restrictScalars r).obj (ModuleCat.of Γ(X, W) (sections D F n W)) ≅
      (ModuleCat.restrictScalars r).obj (ModuleCat.of Γ(X, W) Γ(F, W))
    exact (ModuleCat.restrictScalars r).mapIso (asIso p)
  · intro U W f
    ext a : 2
    cases i
    · symm
      change res F (V.ι.image_mono (leOfHom f.unop)) (res F (le_inf le_rfl (h U.unop)) a.1.1) =
        res F (le_inf le_rfl (h W.unop)) (res F (inf_le_inf_right D.left (V.ι.image_mono (leOfHom f.unop))) a.1.1)
      simp only [res_res]
    · symm
      change res F (V.ι.image_mono (leOfHom f.unop)) (res F (le_inf le_rfl (h U.unop)) a.1.2) =
        res F (le_inf le_rfl (h W.unop)) (res F (inf_le_inf_right D.right (V.ι.image_mono (leOfHom f.unop))) a.1.2)
      simp only [res_res]

lemma lineBundle (n : ℤ) : IsLineBundle (twist D (structureModule X) n) := by
  intro x
  have hx : x ∈ D.left ⊔ D.right := by rw [D.covers]; trivial
  rcases hx with hx | hx
  · exact ⟨D.left, hx, ⟨chartIso D _ n false ≪≫ Scheme.Modules.restrictUnitIso D.left.ι⟩⟩
  · exact ⟨D.right, hx, ⟨chartIso D _ n true ≪≫ Scheme.Modules.restrictUnitIso D.right.ι⟩⟩

end Twist


namespace Twist

open CategoryTheory.MonoidalCategory
open scoped TensorProduct MonoidalCategory

variable {X : Scheme.{u}} (D : Cover X) (F : X.Modules) (p q : ℤ)

abbrev scalar {U : X.Opens} (a : Γ(structureModule X, U)) : Γ(X, U) := a

lemma tr_add (U : X.Opens) : tr D (p + q) U = tr D p U * tr D q U := by
  simp only [tr, zpow_add, map_mul]

def mulSections {U : X.Opens}
    (a : sections D (structureModule X) p U) (b : sections D F q U) :
    sections D F (p + q) U :=
  ⟨⟨(scalar a.1.1) • b.1.1, (scalar a.1.2) • b.1.2⟩, by
    change res F (both_le_left D U) ((scalar a.1.1) • b.1.1) =
      (tr D (p + q) U : Γ(X, both D U)) • res F (both_le_right D U) ((scalar a.1.2) • b.1.2)
    have ha := compatible D (structureModule X) p a
    change rres (both_le_left D U) a.1.1 =
      (tr D p U : Γ(X, both D U)) * rres (both_le_right D U) a.1.2 at ha
    have ha' : rres (both_le_left D U) (scalar a.1.1) =
        (tr D p U : Γ(X, both D U)) * rres (both_le_right D U) (scalar a.1.2) := ha
    rw [res_smul, res_smul, ha', compatible D F q b, tr_add, Units.val_mul]
    simp only [smul_smul]
    rw [mul_right_comm (tr D p U : Γ(X, both D U))]⟩

def tensorMapApp (U : X.Opens) :
    MonoidalCategoryStruct.tensorObj (C := ModuleCat Γ(X, U))
      (ModuleCat.of Γ(X, U) (sections D (structureModule X) p U))
      (ModuleCat.of Γ(X, U) (sections D F q U)) ⟶
      ModuleCat.of Γ(X, U) (sections D F (p + q) U) := by
  refine ModuleCat.MonoidalCategory.tensorLift (R := Γ(X, U)) (mulSections D F p q) ?_ ?_ ?_ ?_
  · intro a a' b
    apply Subtype.ext
    apply Prod.ext
    · exact add_smul (scalar a.1.1) a'.1.1 b.1.1
    · exact add_smul (scalar a.1.2) a'.1.2 b.1.2
  · intro c a b
    apply Subtype.ext
    apply Prod.ext
    · exact mul_smul (rres (inf_le_left : left D U ≤ U) c) (scalar a.1.1) b.1.1
    · exact mul_smul (rres (inf_le_left : right D U ≤ U) c) (scalar a.1.2) b.1.2
  · intro a b b'
    apply Subtype.ext
    apply Prod.ext
    · exact smul_add (scalar a.1.1) b.1.1 b'.1.1
    · exact smul_add (scalar a.1.2) b.1.2 b'.1.2
  · intro c a b
    apply Subtype.ext
    apply Prod.ext
    · exact smul_comm (scalar a.1.1) (rres (inf_le_left : left D U ≤ U) c) b.1.1
    · exact smul_comm (scalar a.1.2) (rres (inf_le_left : right D U ≤ U) c) b.1.2

lemma tensorMapApp_tmul (U : X.Opens)
    (a : sections D (structureModule X) p U) (b : sections D F q U) :
    tensorMapApp D F p q U (a ⊗ₜ[Γ(X,U)] b) = mulSections D F p q a b := rfl

abbrev tensorPre := PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
  (presheaf D (structureModule X) p) (presheaf D F q)

lemma tensorMap_naturality {U V : X.Opensᵒᵖ} (f : U ⟶ V) :
    (tensorPre D F p q).map f ≫
      (ModuleCat.restrictScalars (X.presheaf.map f).hom).map (tensorMapApp D F p q V.unop) =
    tensorMapApp D F p q U.unop ≫ (presheaf D F (p + q)).map f := by
  refine ModuleCat.MonoidalCategory.tensor_ext (R := Γ(X,U.unop))
    (M₁ := ModuleCat.of Γ(X,U.unop) (sections D (structureModule X) p U.unop))
    (M₂ := ModuleCat.of Γ(X,U.unop) (sections D F q U.unop)) ?_
  intro a b
  change tensorMapApp D F p q V.unop
    ((tensorPre D F p q).map f (a ⊗ₜ[Γ(X,U.unop)] b)) =
    restrict D F (p + q) (leOfHom f.unop)
      (tensorMapApp D F p q U.unop (a ⊗ₜ[Γ(X,U.unop)] b))
  have h :
      (tensorPre D F p q).map f (a ⊗ₜ[Γ(X,U.unop)] b) =
        (restrict D (structureModule X) p (leOfHom f.unop) a ⊗ₜ[Γ(X,V.unop)]
          restrict D F q (leOfHom f.unop) b) := rfl
  rw [h, tensorMapApp_tmul, tensorMapApp_tmul]
  apply Subtype.ext
  apply Prod.ext
  · exact (res_smul F (inf_le_inf_right D.left (leOfHom f.unop)) (scalar a.1.1) b.1.1).symm
  · exact (res_smul F (inf_le_inf_right D.right (leOfHom f.unop)) (scalar a.1.2) b.1.2).symm

def tensorMap : tensorPre D F p q ⟶ presheaf D F (p + q) where
  app U := tensorMapApp D F p q U.unop
  naturality f := tensorMap_naturality D F p q f

lemma tensorMapApp_iso (i : Bool) (U : X.Opens)
    (h : U ≤ if i then D.right else D.left) :
    IsIso (tensorMapApp D F p q U) := by
  let a : ModuleCat.of Γ(X, U) (sections D (structureModule X) p U) ⟶
      (𝟙_ (ModuleCat Γ(X, U))) := chartProj D (structureModule X) p i U h
  let b := chartProj D F q i U h
  let c := chartProj D F (p + q) i U h
  letI : IsIso a := chartProj_iso D (structureModule X) p i U h
  letI : IsIso b := chartProj_iso D F q i U h
  letI : IsIso c := chartProj_iso D F (p + q) i U h
  let e :=
    MonoidalCategory.tensorIso (asIso a) (asIso b) ≪≫
    (λ_ (ModuleCat.of Γ(X, U) Γ(F, U))) ≪≫ (asIso c).symm
  have he : tensorMapApp D F p q U ≫ c =
      (MonoidalCategory.tensorIso (asIso a) (asIso b)).hom ≫ (λ_ (ModuleCat.of Γ(X, U) Γ(F, U))).hom := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    change c (tensorMapApp D F p q U (s ⊗ₜ t)) =
      (λ_ (ModuleCat.of Γ(X, U) Γ(F, U))).hom ((a ⊗ₘ b) (s ⊗ₜ t))
    rw [tensorMapApp_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul]
    have hUnitor := ModuleCat.MonoidalCategory.leftUnitor_hom_apply
      (R := Γ(X, U)) (M := ModuleCat.of Γ(X, U) Γ(F, U)) (a s) (b t)
    refine Eq.trans ?_ hUnitor.symm
    cases i
    · exact res_smul F (le_inf le_rfl h) (scalar s.1.1) t.1.1
    · exact res_smul F (le_inf le_rfl h) (scalar s.1.2) t.1.2
  have eq : tensorMapApp D F p q U = e.hom := by
    apply (cancel_mono c).mp
    have hc : (asIso c).inv ≫ c = 𝟙 _ := (asIso c).inv_hom_id
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, hc, Category.comp_id] using he
  rw [eq]
  infer_instance

lemma chooseChart (U : X.Opens) {x : X} (hx : x ∈ U) :
    ∃ (V : X.Opens) (i : Bool), V ≤ U ∧ (V ≤ if i then D.right else D.left) ∧ x ∈ V := by
  have hh : x ∈ D.left ⊔ D.right := by rw [D.covers]; trivial
  rcases hh with h | h
  · exact ⟨left D U, false, inf_le_left, inf_le_right, hx, h⟩
  · exact ⟨right D U, true, inf_le_left, inf_le_right, hx, h⟩

lemma tensorMap_W :
    (Opens.grothendieckTopology X).W ((PresheafOfModules.toPresheaf _).map (tensorMap D F p q)) := by
  let J := Opens.grothendieckTopology X
  let φ := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (tensorMap D F p q)
  refine (J.W_iff_isLocallyBijective φ).2 ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro U a b hab x hx
    obtain ⟨V, i, hVU, hi, hxV⟩ := chooseChart D U.unop hx
    let f : V ⟶ U.unop := homOfLE hVU
    refine ⟨V, f, ?_, hxV⟩
    letI := tensorMapApp_iso D F p q i V hi
    have inj := (ConcreteCategory.bijective_of_isIso (tensorMapApp D F p q V)).injective
    apply inj
    let P := (PresheafOfModules.toPresheaf _).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (presheaf D (structureModule X) p) (presheaf D F q))
    change φ.app (op V) (P.map f.op a) = φ.app (op V) (P.map f.op b)
    let Q := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj (presheaf D F (p + q))
    have ea := ConcreteCategory.congr_hom (φ.naturality f.op) a
    have eb := ConcreteCategory.congr_hom (φ.naturality f.op) b
    exact ea.trans ((congrArg (fun y => Q.map f.op y) hab).trans eb.symm)
  · intro U a x hx
    obtain ⟨V, i, hVU, hi, hxV⟩ := chooseChart D U hx
    let f : V ⟶ U := homOfLE hVU
    refine ⟨V, f, ?_, hxV⟩
    letI := tensorMapApp_iso D F p q i V hi
    exact (ConcreteCategory.bijective_of_isIso (tensorMapApp D F p q V)).surjective _

def tensorIso :
    tensor (twist D (structureModule X) p) (twist D F q) ≅ twist D F (p + q) := by
  let α := 𝟙 X.ringCatSheaf.obj
  let m := tensorMap D F p q
  let e := (PresheafOfModules.sheafification α).map m
  let he : IsIso e := by
    have h := tensorMap_W D F p q
    have hr := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms (J := Opens.grothendieckTopology X) α
    change ((Opens.grothendieckTopology X).W.inverseImage
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj)) m at h
    rw [hr] at h
    exact h
  let B := twist D F (p + q)
  let a := PresheafOfModules.sheafificationAdjunction (J := Opens.grothendieckTopology X) α
  letI : IsIso a.counit := inferInstanceAs (IsIso (PresheafOfModules.sheafificationAdjunction α).counit)
  let i : (PresheafOfModules.sheafification α).obj B.val ≅ B := (asIso a.counit).app B
  exact (@asIso _ _ _ _ e he) ≪≫ i

end Twist

namespace Twist

variable {X : Scheme.{u}} (D : Cover X)

def tensorCongr {A B C E : X.Modules} (h : A ≅ B) (h' : C ≅ E) :
    tensor A C ≅ tensor B E := by
  letI : MonoidalCategory X.PresheafOfModules := PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (MonoidalCategory.tensorIso ((SheafOfModules.forget _).mapIso h) ((SheafOfModules.forget _).mapIso h'))

def negativePower (m : ℕ) :
    tensorPower (twist D (structureModule X) (-1)) m ≅ twist D (structureModule X) (-(m : ℤ)) := by
  induction m with
  | zero => exact (zeroIso D _).symm
  | succ m ih =>
    exact tensorCongr ih (Iso.refl _) ≪≫ tensorIso D _ _ _ ≪≫
      eqToIso (congrArg (twist D (structureModule X)) (by omega))

lemma section_of_iso {A B : X.Modules} (e : A ≅ B) (h : ∃ s : Γ(A, ⊤), s ≠ 0) :
    ∃ s : Γ(B, ⊤), s ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  let i := ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso e).app (op (⊤ : X.Opens))
  refine ⟨i.hom s, ?_⟩
  intro h
  apply hs
  have he := ConcreteCategory.congr_hom i.hom_inv_id s
  change i.inv (i.hom s) = s at he
  exact he.symm.trans ((congrArg i.inv h).trans i.inv.hom.map_zero)

end Twist

namespace Twist

open SheafOfModules

variable {X : Scheme.{u}}

def freeOverIso (F : X.Modules) (V : X.Opens)
    (e : F.restrict V.ι ≅ structureModule V.toScheme) :
    SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit.{u+1} ≅ F.over V := by
  let t := Scheme.Modules.overFunctorEquiv V
  have q : SheafOfModules.unit (X.ringCatSheaf.over V) ≅ F.over V :=
    (Scheme.Modules.overEquiv V).fullyFaithfulFunctor.preimageIso
      (t.app (structureModule X) ≪≫ Scheme.Modules.restrictUnitIso V.ι ≪≫ e.symm ≪≫ (t.app F).symm)
  exact coproductUniqueIso (fun _ : PUnit.{u+1} => SheafOfModules.unit _) ≪≫ q

def freeOverGenerators (F : X.Modules) (V : X.Opens)
    (e : F.restrict V.ι ≅ structureModule V.toScheme) :
    (F.over V).GeneratingSections :=
  (SheafOfModules.free.generatingSections PUnit.{u+1}).ofEpi (freeOverIso F V e).hom

lemma freeOverGenerators_iso (F : X.Modules) (V : X.Opens)
    (e : F.restrict V.ι ≅ structureModule V.toScheme) :
    IsIso (freeOverGenerators F V e).π := by
  unfold freeOverGenerators
  rw [SheafOfModules.GeneratingSections.ofEpi_π, free.generatingSections_π]
  have h : 𝟙 _ ≫ (freeOverIso F V e).hom = (freeOverIso F V e).hom := Category.id_comp _
  exact h.symm ▸ (freeOverIso F V e).isIso_hom

def lineGenerators (F : X.Modules) (V : X → X.Opens) (hV : ∀ x, x ∈ V x)
    (e : ∀ x, F.restrict (V x).ι ≅ structureModule (V x).toScheme) : F.LocalGeneratorsData where
  I := X
  X := V
  coversTop := (Opens.coversTop_iff _ V).2 (by
    apply IsOpenCover.mk
    rw [eq_top_iff]
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hV x⟩)
  generators x := freeOverGenerators F (V x) (e x)

lemma lineGenerators_free (F : X.Modules) (V : X → X.Opens) (hV : ∀ x, x ∈ V x)
    (e : ∀ x, F.restrict (V x).ι ≅ structureModule (V x).toScheme) :
    (lineGenerators F V hV e).IsLocallyFreeData := by
  have h (x : X) : IsIso (freeOverGenerators F (V x) (e x)).π := freeOverGenerators_iso F (V x) (e x)
  exact SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.mk (q := lineGenerators F V hV e) h

lemma line_quasicoherent (F : X.Modules) (hF : IsLineBundle F) :
    F.IsQuasicoherent := by
  classical
  choose V hV e using hF
  let t (x : X) := (e x).some
  let q := lineGenerators F V hV t
  letI : q.IsLocallyFreeData := lineGenerators_free F V hV t
  exact q.quasiCoherentData.isQuasicoherent

end Twist

namespace Twist

open SheafOfModules

lemma clear_denominator {R : CommRingCat.{u}} (F : (Spec R).Modules) [F.IsQuasicoherent]
    (f : R) (s : Γ(F, (show (Spec R).Opens from PrimeSpectrum.basicOpen f))) :
    let U : (Spec R).Opens := PrimeSpectrum.basicOpen f
    ∃ (m : ℕ) (a : Γ(F, ⊤)), res F (le_top (a := U)) a =
      rres (X := Spec R) (le_top (a := U)) ((Scheme.ΓSpecIso R).inv (f ^ m)) • s := by
  dsimp only
  have hl := (isIso_fromTildeΓ_iff_isLocalizing F).mp (inferInstance : IsIso F.fromTildeΓ) f
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen f
  letI : IsLocalizedModule.Away f
      ((modulesSpecToSheaf.obj F).obj.map (homOfLE (le_top (a := U))).op).hom := hl
  let s' : ((modulesSpecToSheaf.obj F).obj.obj (op U)) := s
  obtain ⟨m, a, ha⟩ := IsLocalizedModule.Away.surj
    ((modulesSpecToSheaf.obj F).obj.map (homOfLE (le_top (a := U))).op).hom f s'
  exact ⟨m, a, ha.symm⟩

lemma sectionsOnBasic_nonzero {R : CommRingCat.{u}} (F : (Spec R).Modules)
    [F.IsQuasicoherent] (f : R) (s : Γ(F, PrimeSpectrum.basicOpen f)) (hs : s ≠ 0) :
    ∃ a : Γ(F, ⊤), a ≠ 0 := by
  obtain ⟨m, a, ha⟩ := clear_denominator F f s
  refine ⟨a, fun h => hs ?_⟩
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen f
  letI : Module R Γ(F, U) := inferInstanceAs (Module R ((modulesSpecToSheaf.obj F).obj.obj (op U)))
  have hr : IsSMulRegular Γ(F, U) f := F.isSMulRegular_of_le_basicOpen le_rfl
  apply hr.pow m
  change rres (X := Spec R) (le_top (a := U)) ((Scheme.ΓSpecIso R).inv (f ^ m)) • s = _ • (0 : Γ(F, U))
  exact ha.symm.trans ((congrArg (res F _) h).trans
    (Eq.trans ((res F _).hom.map_zero) (smul_zero _).symm))

end Twist

namespace Twist

variable {X : Scheme.{u}}

def restrictTopEquiv {Y : Scheme.{u}} (F : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] : Γ(F.restrict f, ⊤) ≃+ Γ(F, f.opensRange) :=
  (F.restrictAppIso f ⊤).addCommGroupIsoToAddEquiv.trans
    (resEquiv F f.image_top_eq_opensRange.symm)

lemma structureModule_has_section (Y : Scheme.{u}) [Nonempty Y] :
    ∃ t : Γ(structureModule Y, ⊤), t ≠ 0 := by
  refine ⟨(1 : Γ(Y, ⊤)), ?_⟩
  intro h
  change (1 : Γ(Y, ⊤)) = 0 at h
  let y : Y := Classical.choice inferInstance
  exact one_ne_zero (by
    simpa only [map_one, map_zero] using congrArg (Y.presheaf.germ ⊤ y trivial) h)

lemma basic_ne_zero {R : CommRingCat.{u}} (F : (Spec R).Modules)
    (U : (Spec R).Opens) (x : Spec R) (hx : x ∈ U)
    (e : F.restrict U.ι ≅ structureModule U.toScheme) : ∃ s : Γ(F, U), s ≠ 0 := by
  letI : Nonempty U.toScheme := ⟨⟨x, hx⟩⟩
  let i := restrictTopEquiv F U.ι
  obtain ⟨s, hs⟩ := structureModule_has_section U.toScheme
  let a := e.inv.val.app (op ⊤) s
  let b := i a
  have hb : b ≠ 0 := by
    intro hz
    have ha : a = 0 := i.injective (hz.trans i.map_zero.symm)
    apply hs
    have hh := congrArg
      (fun g : structureModule U.toScheme ⟶ structureModule U.toScheme => g.val.app (op ⊤) s)
      e.inv_hom_id
    change e.hom.val.app (op ⊤) a = s at hh
    exact hh.symm.trans ((congrArg (e.hom.val.app (op ⊤)) ha).trans
      (e.hom.val.app (op ⊤)).hom.map_zero)
  refine ⟨res F (Scheme.Opens.opensRange_ι U).ge b, ?_⟩
  intro h
  exact hb ((resEquiv F (Scheme.Opens.opensRange_ι U).symm).injective (h.trans
    (resEquiv F (Scheme.Opens.opensRange_ι U).symm).map_zero.symm))

lemma affine_restrict_has_section {R : CommRingCat.{u}} [Nonempty (Spec R)]
    (F : X.Modules) (hF : IsLineBundle F) (f : Spec R ⟶ X) [IsOpenImmersion f] :
    ∃ s : Γ(F.restrict f, ⊤), s ≠ 0 := by
  letI := line_quasicoherent F hF
  let x : Spec R := Classical.choice inferInstance
  obtain ⟨V, hx, ⟨e⟩⟩ := hF (f x)
  have hx' : x ∈ f ⁻¹ᵁ V := hx
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, hrV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx' (f ⁻¹ᵁ V).2
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have H : U ≤ f ⁻¹ᵁ V := hrV
  let g := f.resLE V U H
  have eg : g ≫ V.ι = U.ι ≫ f := f.resLE_comp_ι H
  letI : IsOpenImmersion (g ≫ V.ι) := eg ▸ inferInstanceAs (IsOpenImmersion (U.ι ≫ f))
  letI : IsOpenImmersion g := IsOpenImmersion.of_comp g V.ι
  have t : (F.restrict f).restrict U.ι ≅ structureModule U.toScheme :=
    ((Scheme.Modules.restrictFunctorComp U.ι f).app F).symm ≪≫
    ((Scheme.Modules.restrictFunctorCongr eg).app F).symm ≪≫
    (Scheme.Modules.restrictFunctorComp g V.ι).app F ≪≫
    (Scheme.Modules.restrictFunctor g).mapIso e ≪≫ Scheme.Modules.restrictUnitIso g
  obtain ⟨s, hs⟩ := basic_ne_zero (F.restrict f) U x hr t
  exact sectionsOnBasic_nonzero (F.restrict f) r s hs

end Twist


namespace P1

open Twist

variable (k : Type u) [Field k]

lemma chart_clear (F : (X k).Modules) [F.IsQuasicoherent] (i : Bool) (s : Γ(F, W k)) :
    ∃ (m : ℕ) (a : Γ(F, U k i)),
      res F (W_le k i) a =
        (↑(overlapCoordinate k ^ (if i then -(m : ℤ) else (m : ℤ))) : Γ(X k, W k)) • s := by
  let f := chart k i
  let B : (A k).Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)
  have hB : f ''ᵁ B = W k := by
    change chart k i ''ᵁ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) = W k
    rw [← join_range k i, ← Scheme.Hom.opensRange_comp]
    apply Opens.ext
    exact congrArg (fun g : G k ⟶ X k => Set.range g) (chart_join k i)
  let M := F.restrict f
  let t : Γ(M, B) := (F.restrictAppIso f B).inv (res F hB.le s)
  obtain ⟨m, a, ha⟩ := clear_denominator M (Polynomial.X : Polynomial k) t
  let b := restrictTopEquiv F f a
  refine ⟨m, b, ?_⟩
  let c := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv (Polynomial.X ^ m)
  let d := (chartRingIso k i).inv (Polynomial.X ^ m)
  have ha' : res M (le_top (a := B)) a = rres (X := A k) (le_top (a := B)) c • t := ha
  have hd : rres (W_le k i) d =
      (↑(overlapCoordinate k ^ (if i then -(m : ℤ) else (m : ℤ))) : Γ(X k, W k)) := by
    apply (ConcreteCategory.bijective_of_isIso (overlapRingIso k).hom).injective
    rw [overlapRingIso_pow]
    have ee := ConcreteCategory.congr_hom (ring_restriction k i) d
    change (overlapRingIso k).hom (rres (W_le k i) d) = coordinate k i ((chartRingIso k i).hom d) at ee
    rw [ee, show (chartRingIso k i).hom d = (Polynomial.X ^ m : Polynomial k) from
      ConcreteCategory.congr_hom (chartRingIso k i).inv_hom_id _, map_pow]
    have hT (j : ℤ) (m : ℕ) : (LaurentPolynomial.T j : LaurentPolynomial k) ^ m =
        LaurentPolynomial.T ((m : ℤ) * j) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, ← LaurentPolynomial.T_add]
        congr 1
        push_cast
        ring
    cases i <;> simp [coordinate, posRing, negRing, hT]
  have haB := congrArg (F.restrictAppIso f B).hom ha'
  change res F (f.image_mono (le_top (a := B))) ((F.restrictAppIso f ⊤).hom a) =
    (f.appIso B).inv (rres (X := A k) (le_top (a := B)) c) • (F.restrictAppIso f B).hom t at haB
  have hc := ConcreteCategory.congr_hom
    (f.appIso_inv_naturality (homOfLE (le_top (a := B))).op) c
  have hc' : (f.appIso B).inv (rres (X := A k) (le_top (a := B)) c) =
      rres (f.image_mono (le_top (a := B))) ((f.appIso ⊤).inv c) := hc
  rw [hc'] at haB
  have eq := congrArg (res F hB.ge) haB
  rw [res_res, res_smul, rres_rres] at eq
  have et : res F hB.ge ((F.restrictAppIso f B).hom t) = s := by
    change res F hB.ge ((F.restrictAppIso f B).hom ((F.restrictAppIso f B).inv (res F hB.le s))) = s
    have e := ConcreteCategory.congr_hom (F.restrictAppIso f B).inv_hom_id (res F hB.le s)
    change (F.restrictAppIso f B).hom ((F.restrictAppIso f B).inv (res F hB.le s)) = res F hB.le s at e
    rw [e, res_res, res_self]
  rw [et] at eq
  rw [← hd]
  change res F (W_le k i) (res F f.image_top_eq_opensRange.symm.le
    ((F.restrictAppIso f ⊤).hom a)) =
      rres (W_le k i) (rres f.image_top_eq_opensRange.symm.le ((f.appIso ⊤).inv c)) • s
  simpa only [res_res, rres_rres] using eq

lemma positive_twist (F : (X k).Modules) (hF : IsLineBundle F) :
    ∃ m : ℕ, ∃ s : Γ(twist (twistCover k) F ((m : ℤ) + 1), ⊤), s ≠ 0 := by
  letI := line_quasicoherent F hF
  obtain ⟨a, ha⟩ := affine_restrict_has_section F hF (overlap k)
  let s := restrictTopEquiv F (overlap k) a
  have hs : s ≠ 0 := fun h => ha ((restrictTopEquiv F (overlap k)).injective
    (h.trans (restrictTopEquiv F (overlap k)).map_zero.symm))
  let t := overlapCoordinate k
  obtain ⟨m, p, hp⟩ := chart_clear k F false ((t : Γ(X k, W k)) • s)
  obtain ⟨n, q, hq⟩ := chart_clear k F true s
  change res F (W_le k false) p = (↑(t ^ (m : ℤ)) : Γ(X k, W k)) • ((t : Γ(X k, W k)) • s) at hp
  change res F (W_le k true) q = (↑(t ^ (-(n : ℤ))) : Γ(X k, W k)) • s at hq
  have h : res F (W_le k false) p =
      (↑(t ^ ((↑(m + n) : ℤ) + 1)) : Γ(X k, W k)) • res F (W_le k true) q := by
    have ht : t ^ ((m : ℤ) + 1) = t ^ ((↑(m + n) : ℤ) + 1 + -(n : ℤ)) := by
      congr 1
      omega
    rw [zpow_add, zpow_one, zpow_add] at ht
    rw [hp, hq, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ht]
  have hpn : p ≠ 0 := by
    intro hz
    have ez := ((congrArg (res F (W_le k false)) hz).trans
      ((res F (W_le k false)).hom.map_zero))
    exact hs ((Units.isUnit t).smul_eq_zero.mp
      ((Units.isUnit (t ^ (m : ℤ))).smul_eq_zero.mp (hp.symm.trans ez)))
  exact ⟨m + n, gluedSection k F _ p q h, gluedSection_ne_zero k F _ p q h hpn⟩

end P1

namespace P1

variable (k : Type u) [Field k]

lemma proper : IsProper (base k) := by
  letI := compact k
  letI := quasiSeparated k
  letI := smooth k
  letI : QuasiCompact (base k) := quasiCompact_of_compactSpace (base k)
  exact IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.mpr
    ⟨valuativeExistence k, valuativeUniqueness k⟩)

end P1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_329973.main) := by
  intro h
  let k := ULift ℂ
  let X := P1.X k
  let D := P1.twistCover k
  let L := Twist.twist D (structureModule X) (-1)
  let ha := h X (P1.base k) (P1.connected k) (P1.smooth k) (P1.proper k) L (Twist.lineBundle D _)
  letI : ConnectedSpace X := P1.connected k
  apply P1.not_ample_of_no_sections L
  · intro n hn s
    apply by_contra
    intro hs
    obtain ⟨t, ht⟩ := Twist.section_of_iso (Twist.negativePower D n) ⟨s, hs⟩
    exact ht (P1.negative_twist k _ (by omega) t)
  · apply ha
    intro F hF
    obtain ⟨m, s, hs⟩ := P1.positive_twist k F hF
    let M := Twist.twist D (structureModule X) ((m : ℤ) + 1)
    refine ⟨Int.negSucc m, M, ⟨?_⟩, ?_⟩
    · exact Twist.tensorCongr (Iso.refl M) (Twist.negativePower D (m + 1)) ≪≫
        Twist.tensorIso D _ _ _ ≪≫
        eqToIso (congrArg (Twist.twist D (structureModule X)) (by omega)) ≪≫ Twist.zeroIso D _
    · exact Twist.section_of_iso
        (Twist.tensorCongr (Iso.refl M) (Twist.zeroIso D F).symm ≪≫
          Twist.tensorIso D F _ _ ≪≫
          eqToIso (congrArg (Twist.twist D F) (by omega))).symm ⟨s, hs⟩
