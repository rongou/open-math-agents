import OMAStatements.S_mo_377232

/-
Crux. For every scheme X, effective Cartier divisor D with twist B and regular
section d, line bundles L and L' on X, sections s and s', and isomorphism phi
from L restricted to D to L' restricted to D carrying s to s', there exists
an open cover of X with local lifts g_i : L|U_i ≅ L'|U_i of phi and maps
h_i : B|U_i → L'|U_i satisfying s|U_i ≫ g_i + d|U_i ≫ h_i = s'|U_i.
For all indices i and j, every open V contained in U_i and U_j, every test
scheme T over V, and every invertible quotient of the pullback to T of the
second presentation cokernel, precomposition with the two restricted
triangular presentation changes gives quotients with the same kernel.

In common bases the two lifts are g and g+d*c, with corrections h and h-c*s
by regularity. The difference between the second matrix and the first
scaled by (g+d*c)/g factors through the relation (s',d) on X. The
comparison therefore persists after arbitrary base change.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

namespace OMA.Mo377232

open OMA.S_mo_377232

universe u

private noncomputable def precomposePoint {T : Scheme.{u}} {M N : T.Modules} (e : N ≅ M) :
    Quotient (LineQuotient.isoSetoid M) → Quotient (LineQuotient.isoSetoid N) :=
  Quotient.map (fun q ↦ q.precompose e) (by
    rintro q r ⟨i, hi⟩
    exact ⟨i, by change (e.hom ≫ q.hom) ≫ i.hom = e.hom ≫ r.hom
                 rw [Category.assoc, hi]⟩)

private noncomputable def precomposePointEquiv {T : Scheme.{u}} {M N : T.Modules} (e : M ≅ N) :
    Quotient (LineQuotient.isoSetoid M) ≃ Quotient (LineQuotient.isoSetoid N) where
  toFun := precomposePoint e.symm
  invFun := precomposePoint e
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun q ↦ Quotient.sound ⟨Iso.refl _, ?_⟩)
    change (e.hom ≫ e.inv ≫ q.hom) ≫ 𝟙 _ = q.hom
    simp
  right_inv := by
    intro q
    refine Quotient.inductionOn q (fun q ↦ Quotient.sound ⟨Iso.refl _, ?_⟩)
    change (e.inv ≫ e.hom ≫ q.hom) ≫ 𝟙 _ = q.hom
    simp

noncomputable def projectiveIsoOfIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    ProjectiveIso M N where
  equiv f := precomposePointEquiv ((Scheme.Modules.pullback f).mapIso e)
  naturality := by
    intro T S f f' g w q
    let h := (Scheme.Modules.pullbackCongr w.symm).hom ≫
      (Scheme.Modules.pullbackComp g f).inv
    refine Quotient.inductionOn q (fun q ↦ Quotient.sound ⟨Iso.refl _, ?_⟩)
    change (((Scheme.Modules.pullback f').map e.inv ≫
        h.app M ≫ (Scheme.Modules.pullback g).map q.hom) ≫ 𝟙 _) =
      h.app N ≫ (Scheme.Modules.pullback g).map
        ((Scheme.Modules.pullback f).map e.inv ≫ q.hom)
    simp only [Category.comp_id, Functor.map_comp, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ (Scheme.Modules.pullback g).map q.hom) (h.naturality e.inv)

variable {X Y : Scheme.{u}}

private noncomputable def scalarAt (r : Γ(X, ⊤)) (U : X.Opens) : Γ(X,U) :=
  X.presheaf.map (homOfLE le_top).op r

private lemma scalarAt_map (r : Γ(X, ⊤)) {U V : X.Opens} (i : U ⟶ V) :
    X.presheaf.map i.op (scalarAt r V) = scalarAt r U := by
  change (X.presheaf.map _ ≫ X.presheaf.map i.op) r = _
  rw [← Functor.map_comp]
  rfl

private noncomputable def scale (r : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app := fun U ↦ M.smul (scalarAt r U.unop)
      naturality := fun U V i ↦ by
        change M.presheaf.map i.unop.op ≫ M.smul (scalarAt r V.unop) =
          M.smul (scalarAt r U.unop) ≫ M.presheaf.map i.unop.op
        rw [Scheme.Modules.map_comp_smul, scalarAt_map r i.unop] }
    (fun U a b ↦ by
      let a' : Γ(X,U.unop) := a
      let b' : Γ(M,U.unop) := b
      change scalarAt r U.unop • (a' • b') = a' • (scalarAt r U.unop • b')
      rw [smul_comm])⟩

@[simp] private lemma scale_app (r : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (z : Γ(M,U)) :
    (scale r M).app U z = scalarAt r U • z := rfl

private lemma scale_naturality (r : Γ(X, ⊤)) {M N : X.Modules} (f : M ⟶ N) :
    scale r M ≫ f = f ≫ scale r N := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro z
  exact f.app_smul (scalarAt r U) z

private noncomputable def unitEndScalar (g : structureModule X ⟶ structureModule X) :
    Γ(X,⊤) := g.app ⊤ (1 : Γ(X,⊤))

private lemma scale_unitEndScalar (g : structureModule X ⟶ structureModule X) :
    scale (unitEndScalar g) (structureModule X) = g := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro z
  have h := ConcreteCategory.congr_hom
    (g.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) (1 : Γ(X,⊤))
  change g.app U (X.presheaf.map (homOfLE le_top).op (1 : Γ(X,⊤))) =
    scalarAt (unitEndScalar g) U at h
  rw [map_one] at h
  let z' : Γ(X,U) := z
  change scalarAt (unitEndScalar g) U * z' = g.app U z'
  rw [mul_comm, ← h]
  have hz := (g.app_smul z' (1 : Γ(X,U))).symm
  let v : Γ(X,U) := g.app U (1 : Γ(X,U))
  change z' * v = g.app U (z' * (1 : Γ(X,U))) at hz
  rwa [mul_one] at hz

private lemma unitEnd_comp_comm (g h : structureModule X ⟶ structureModule X) :
    g ≫ h = h ≫ g := by
  nth_rw 1 [← scale_unitEndScalar g]
  nth_rw 2 [← scale_unitEndScalar g]
  exact scale_naturality _ h

private noncomputable def scaleUnitIso (r : Γ(X,⊤)ˣ) (M : X.Modules) : M ≅ M where
  hom := scale r M
  inv := scale (↑r⁻¹ : Γ(X,⊤)) M
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro z
    change scalarAt (↑r⁻¹ : Γ(X,⊤)) U • (scalarAt (r : Γ(X,⊤)) U • z) = z
    unfold scalarAt
    rw [smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro z
    change scalarAt (r : Γ(X,⊤)) U • (scalarAt (↑r⁻¹ : Γ(X,⊤)) U • z) = z
    unfold scalarAt
    rw [smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul]

private lemma isUnit_unitEndScalar (g : structureModule X ≅ structureModule X) :
    IsUnit (unitEndScalar g.hom) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun k : structureModule X ⟶ structureModule X ↦ k.app ⊤) g.hom_inv_id)
    (1 : Γ(X,⊤))
  change g.inv.app ⊤ (unitEndScalar g.hom) = (1 : Γ(X,⊤)) at h
  have h' := g.inv.app_smul (unitEndScalar g.hom) (1 : Γ(X,⊤))
  change g.inv.app ⊤ (unitEndScalar g.hom * (1 : Γ(X,⊤))) =
    unitEndScalar g.hom * unitEndScalar g.inv at h'
  rw [mul_one, h] at h'
  exact isUnit_iff_exists_inv.mpr ⟨unitEndScalar g.inv, h'.symm⟩

private lemma pushforward_scale (f : Y ⟶ X) (r : Γ(X,⊤)) (M : Y.Modules) :
    (Scheme.Modules.pushforward f).map (scale (f.appTop r) M) =
      scale r ((Scheme.Modules.pushforward f).obj M) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro z
  let z' : Γ(M,f ⁻¹ᵁ U) := z
  change scalarAt (f.appTop r) (f ⁻¹ᵁ U) • z' = f.app U (scalarAt r U) • z' 
  have h := ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : U ≤ ⊤)).op) r
  change f.app U (scalarAt r U) = scalarAt (f.appTop r) (f ⁻¹ᵁ U) at h
  exact congrArg (fun a : Γ(Y, f ⁻¹ᵁ U) ↦ a • z') h.symm

private lemma pullback_scale (f : Y ⟶ X) (r : Γ(X,⊤)) (M : X.Modules) :
    (Scheme.Modules.pullback f).map (scale r M) =
      scale (f.appTop r) ((Scheme.Modules.pullback f).obj M) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (a.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  rw [pushforward_scale]
  exact (a.unit.naturality (scale r M)).symm.trans (scale_naturality r (a.unit.app M))

section Matrix

variable {C : Type*} [Category C] [Abelian C]
  {O L L' B : C}

private noncomputable def triangular (g : L ⟶ L') (h : B ⟶ L') : L ⊞ B ⟶ L' ⊞ B :=
  biprod.lift (biprod.desc g h) biprod.snd

@[simp]
private lemma triangular_fst (g : L ⟶ L') (h : B ⟶ L') :
    triangular g h ≫ biprod.fst = biprod.desc g h :=
  biprod.lift_fst _ _

@[simp]
private lemma triangular_snd (g : L ⟶ L') (h : B ⟶ L') :
    triangular g h ≫ biprod.snd = biprod.snd :=
  biprod.lift_snd _ _

private noncomputable def triangularIso (g : L ≅ L') (h : B ⟶ L') : L ⊞ B ≅ L' ⊞ B where
  hom := triangular g.hom h
  inv := triangular g.inv (-(h ≫ g.inv))
  hom_inv_id := by
    apply biprod.hom_ext
    · rw [Category.assoc, triangular_fst, Category.id_comp]
      apply biprod.hom_ext' <;> simp [triangular]
    · simp
  inv_hom_id := by
    apply biprod.hom_ext
    · rw [Category.assoc, triangular_fst, Category.id_comp]
      apply biprod.hom_ext' <;> simp [triangular]
    · simp

private noncomputable def changePresentation
    (s : O ⟶ L) (t : O ⟶ L') (d : O ⟶ B) (g : L ≅ L') (h : B ⟶ L')
    (hs : s ≫ g.hom + d ≫ h = t) :
    cokernel (biprod.lift s d) ≅ cokernel (biprod.lift t d) :=
  cokernel.mapIso _ _ (Iso.refl _) (triangularIso g h) (by
    apply biprod.hom_ext
    · simp [triangularIso, hs]
    · simp [triangularIso])

private lemma triangular_difference
    (s t d : O ⟶ O) (g g' : O ≅ O) (h h' c : O ⟶ O)
    (w : s ≫ g.hom + d ≫ h = t)
    (hg : g'.hom = g.hom + c ≫ d) (hh : h' = h - c ≫ s)
    (comm : ∀ a b : O ⟶ O, a ≫ b = b ≫ a) :
    triangular g'.hom h' =
      triangular g.hom h ≫ biprod.map (g.inv ≫ g'.hom) (g.inv ≫ g'.hom) +
      biprod.snd ≫ (-(c ≫ g.inv)) ≫ biprod.lift t d := by
  have r : g.inv ≫ g'.hom = 𝟙 _ + c ≫ g.inv ≫ d := by
    rw [hg, Preadditive.comp_add, g.inv_hom_id, ← Category.assoc, comm g.inv c,
      Category.assoc]
  have ht : h' = h ≫ (g.inv ≫ g'.hom) + (-(c ≫ g.inv)) ≫ t := by
    have h₁ : h ≫ c ≫ g.inv ≫ d = c ≫ g.inv ≫ d ≫ h := by
      simpa only [Category.assoc] using comm h (c ≫ g.inv ≫ d)
    have h₂ : c ≫ g.inv ≫ s ≫ g.hom = c ≫ s := by
      rw [← Category.assoc g.inv s, comm g.inv s, Category.assoc, g.inv_hom_id,
        Category.comp_id]
    rw [hh, r, ← w]
    simp only [Preadditive.comp_add, Preadditive.neg_comp, Category.assoc, Category.comp_id,
      neg_add_rev, h₁, h₂]
    abel
  apply biprod.hom_ext
  · apply biprod.hom_ext'
    · simp [Preadditive.comp_add, Preadditive.add_comp, triangular]
    · simpa [Preadditive.comp_add, Preadditive.add_comp, triangular] using ht
  · apply biprod.hom_ext'
    · simp [Preadditive.comp_add, Preadditive.add_comp, triangular]
    · simp [Preadditive.comp_add, Preadditive.add_comp, triangular, r]

end Matrix

private lemma precomposePoint_scale {M N : X.Modules} (e e' : M ≅ N)
    (r : Γ(X, ⊤)ˣ) (he : e'.hom = e.hom ≫ scale r N)
    (f : Y ⟶ X) (q : projectivePoints f N) :
    precomposePoint ((Scheme.Modules.pullback f).mapIso e') q =
      precomposePoint ((Scheme.Modules.pullback f).mapIso e) q := by
  refine Quotient.inductionOn q (fun q ↦ ?_)
  let r' := Units.map f.appTop.hom.toMonoidHom r
  symm
  apply Quotient.sound
  use scaleUnitIso r' q.line
  change (((Scheme.Modules.pullback f).map e.hom ≫ q.hom) ≫ scale (f.appTop r) q.line) =
    (Scheme.Modules.pullback f).map e'.hom ≫ q.hom
  rw [he, Functor.map_comp, pullback_scale, Category.assoc, Category.assoc, scale_naturality]

private lemma biprod_scale {M N : X.Modules} (r : Γ(X,⊤)) :
    biprod.map (scale r M) (scale r N) = scale r (M ⊞ N) := by
  apply biprod.hom_ext
  · simp only [biprod.map_fst, scale_naturality]
  · simp only [biprod.map_snd, scale_naturality]

private lemma changePresentation_difference
    (s t d : structureModule X ⟶ structureModule X)
    (g g' : structureModule X ≅ structureModule X)
    (h h' c : structureModule X ⟶ structureModule X)
    (w : s ≫ g.hom + d ≫ h = t) (w' : s ≫ g'.hom + d ≫ h' = t)
    (hg : g'.hom = g.hom + c ≫ d) (hh : h' = h - c ≫ s) :
    ∃ r : Γ(X, ⊤)ˣ, (changePresentation s t d g' h' w').hom =
      (changePresentation s t d g h w).hom ≫ scale r _ := by
  obtain ⟨r, hr⟩ := isUnit_unitEndScalar (g.symm ≪≫ g')
  refine ⟨r, ?_⟩
  have rg : scale r (structureModule X) = g.inv ≫ g'.hom := by
    rw [hr]
    exact scale_unitEndScalar _
  have wdiff := triangular_difference s t d g g' h h' c w hg hh unitEnd_comp_comm
  rw [← rg, biprod_scale] at wdiff
  apply (cancel_epi (cokernel.π (biprod.lift s d))).mp
  unfold changePresentation
  simp only [cokernel.mapIso_hom, cokernel.π_desc, ← Category.assoc]
  change triangular g'.hom h' ≫ cokernel.π (biprod.lift t d) =
    (triangular g.hom h ≫ cokernel.π (biprod.lift t d)) ≫ scale r _
  rw [wdiff, Preadditive.add_comp]
  simp only [Category.assoc, cokernel.condition, comp_zero, add_zero, scale_naturality]

private noncomputable def eval (U : X.Opens) : X.Modules ⥤ ModuleCat Γ(X,U) :=
  SheafOfModules.evaluation X.ringCatSheaf (.op U)

private instance (U : X.Opens) : PreservesLimits (eval U) :=
  inferInstanceAs (PreservesLimits (SheafOfModules.evaluation X.ringCatSheaf (.op U)))

private lemma isKernelOnSections {A B C : X.Modules} {i : A ⟶ B} {f : B ⟶ C}
    {h : i ≫ f = 0} (hi : IsLimit (KernelFork.ofι i h)) (U : X.Opens) :
    Function.Injective (i.app U) ∧ ∀ b : Γ(B,U), f.app U b = 0 ↔ ∃ a, i.app U a = b := by
  let ev := eval U
  let k := KernelFork.mapIsLimit _ hi ev
  let e := IsLimit.conePointUniqueUpToIso k (ModuleCat.kernelIsLimit (ev.map f))
  have fac : e.hom ≫ ModuleCat.ofHom (ev.map f).hom.ker.subtype = ev.map i :=
    IsLimit.conePointUniqueUpToIso_hom_comp k (ModuleCat.kernelIsLimit (ev.map f)) .zero
  have fac' (x : Γ(A,U)) : (e.hom x).val = i.app U x :=
    congrArg (fun (g : ev.obj A ⟶ ev.obj B) ↦ g x) fac
  constructor
  · intro a a' he
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    exact Subtype.ext ((fac' a).trans (he.trans (fac' a').symm))
  · intro b
    constructor
    · intro hb
      let y : (ev.map f).hom.ker := ⟨b, hb⟩
      refine ⟨e.inv y, ?_⟩
      have hy : e.hom (e.inv y) = y := by
        exact ConcreteCategory.congr_hom e.inv_hom_id y
      exact (fac' (e.inv y)).symm.trans
        (congrArg (fun z : (ev.map f).hom.ker ↦ z.val) hy)
    · rintro ⟨a, rfl⟩
      exact (congrArg (f.app U) (fac' a)).symm.trans (e.hom a).property

private lemma kernelSections {A B : X.Modules} (f : A ⟶ B) (U : X.Opens) :
    Function.Injective ((kernel.ι f).app U) ∧
    ∀ a : Γ(A,U), f.app U a = 0 ↔ ∃ k, (kernel.ι f).app U k = a :=
  isKernelOnSections (h := kernel.condition f) (kernelIsKernel f) U

private lemma lineBundle_of_iso {A B : X.Modules} (e : A ≅ B) (h : IsLineBundle B) :
    IsLineBundle A := by
  intro x
  obtain ⟨U, hx, ⟨i⟩⟩ := h x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ i⟩⟩

private lemma lineBundle_of_openCover {A : X.Modules} {I : Type u} (U : I → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsLineBundle ((Scheme.Modules.restrictFunctor (U i).ι).obj A)) :
    IsLineBundle A := by
  intro x
  obtain ⟨i, hx⟩ := cover x
  obtain ⟨V, hv, ⟨e⟩⟩ := h i ⟨x, hx⟩
  let j := V.ι ≫ (U i).ι
  let W := j.opensRange
  let a := j.isoOpensRange
  have hW : x ∈ W := ⟨⟨⟨x, hx⟩, hv⟩, rfl⟩
  have w : a.inv ≫ j = W.ι := j.isoOpensRange_inv_comp
  refine ⟨W, hW, ⟨(Scheme.Modules.pullbackCongr w.symm).app A ≪≫
    ((Scheme.Modules.pullbackComp a.inv j).app A).symm ≪≫ ?_⟩⟩
  exact (Scheme.Modules.pullback a.inv).mapIso
      (((Scheme.Modules.pullbackComp V.ι (U i).ι).app A).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app A).symm ≪≫ e) ≪≫
    pullbackUnit a.inv

private lemma zero_of_locally_zero {A B : X.Modules} {I : Type u} (U : I → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (g : A ⟶ B)
    (localZero : ∀ i V, V ≤ U i → ∀ b : Γ(A,V), g.app V b = 0) : g = 0 := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro b
  change g.app V b = 0
  let W i := V ⊓ U i
  let inc i : W i ⟶ V := homOfLE inf_le_left
  have coverW : V ≤ ⨆ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := cover x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  let F : TopCat.Sheaf Ab X := ⟨B.presheaf, B.isSheaf⟩
  apply F.eq_of_locally_eq' W V inc coverW
  intro i
  have e := ConcreteCategory.congr_hom (g.mapPresheaf.naturality (inc i).op) b
  exact e.symm.trans ((localZero i (W i) inf_le_right _).trans
    (AddMonoidHom.map_zero _).symm)

private lemma epi_iso_of_sameKernel {M A B : X.Modules}
    (a : M ⟶ A) (b : M ⟶ B) [Epi a] [Epi b]
    (ab : kernel.ι a ≫ b = 0) (ba : kernel.ι b ≫ a = 0) :
    ∃ e : A ≅ B, a ≫ e.hom = b := by
  refine ⟨⟨Abelian.epiDesc a b ab, Abelian.epiDesc b a ba, ?_, ?_⟩, ?_⟩
  · apply (cancel_epi a).mp
    simp [← Category.assoc]
  · apply (cancel_epi b).mp
    simp [← Category.assoc]
  · simp

private lemma local_kernel_ext {M : X.Modules} {I : Type u} (U : I → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (q r : LineQuotient M)
    (h : ∀ i (V : X.Opens), V ≤ U i → ∀ b : Γ(M,V),
      q.hom.app V b = 0 ↔ r.hom.app V b = 0) :
    (LineQuotient.isoSetoid M).r q r := by
  haveI := q.epi
  haveI := r.epi
  apply epi_iso_of_sameKernel
  · apply zero_of_locally_zero U cover
    intro i V hv b
    exact (h i V hv _).mp (((kernelSections q.hom V).2 _).mpr ⟨_, rfl⟩)
  · apply zero_of_locally_zero U cover
    intro i V hv b
    exact (h i V hv _).mpr (((kernelSections r.hom V).2 _).mpr ⟨_, rfl⟩)

private noncomputable def adjointOnOpen {A : X.Modules} {U : X.Opens}
    {Q : U.toScheme.Modules} (v : (Scheme.Modules.restrictFunctor U.ι).obj A ⟶ Q) :
    A ⟶ (Scheme.Modules.pushforward U.ι).obj Q :=
  (Scheme.Modules.restrictAdjunction U.ι).homEquiv _ _ v

private lemma adjointOnOpen_app_image {A : X.Modules} {U : X.Opens}
    {Q : U.toScheme.Modules} (v : (Scheme.Modules.restrictFunctor U.ι).obj A ⟶ Q)
    (W : U.toScheme.Opens) (b : Γ(A,U.ι ''ᵁ W)) :
    (adjointOnOpen v).app (U.ι ''ᵁ W) b = 0 ↔ v.app W b = 0 := by
  let e : U.ι ⁻¹ᵁ (U.ι ''ᵁ W) ≅ W := eqToIso (U.ι.preimage_image_eq W)
  have h :
      (adjointOnOpen v).app (U.ι ''ᵁ W) ≫ Q.presheaf.map e.inv.op =
        v.app W := by
    rw [adjointOnOpen, Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforward_map_app, Scheme.Modules.restrictAdjunction_unit_app_app]
    have hn := v.mapPresheaf.naturality e.inv.op
    simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at hn
    let j := (homOfLE (U.ι.image_preimage_le (U.ι ''ᵁ W))).op
    change (A.presheaf.map j ≫
      v.app (U.ι ⁻¹ᵁ (U.ι ''ᵁ W))) ≫ Q.presheaf.map e.inv.op = v.app W
    let R := (Scheme.Modules.restrictFunctor U.ι).obj A
    have hj : A.presheaf.map j = R.presheaf.map e.hom.op := by
      change A.presheaf.map j = A.presheaf.map ((Scheme.Hom.opensFunctor U.ι).map e.hom).op
      exact congrArg (fun m ↦ A.presheaf.map m) (Subsingleton.elim _ _)
    have hr : R.presheaf.map e.hom.op ≫ R.presheaf.map e.inv.op = 𝟙 _ :=
      (R.presheaf.mapIso e.op).hom_inv_id
    have hh : (R.presheaf.map e.hom.op ≫ v.app (U.ι ⁻¹ᵁ (U.ι ''ᵁ W))) ≫
        Q.presheaf.map e.inv.op = v.app W := by
      rw [Category.assoc, ← hn, ← Category.assoc, hr, Category.id_comp]
    exact (congrArg (fun t : Γ(R,W) ⟶ Γ(R,U.ι ⁻¹ᵁ (U.ι ''ᵁ W)) ↦
      (t ≫ v.app (U.ι ⁻¹ᵁ (U.ι ''ᵁ W))) ≫ Q.presheaf.map e.inv.op) hj).trans hh

  have hi := (ConcreteCategory.bijective_of_isIso (Q.presheaf.map e.inv.op)).1
  have hb : Q.presheaf.map e.inv.op ((adjointOnOpen v).app (U.ι ''ᵁ W) b) =
      v.app W b := ConcreteCategory.congr_hom h b
  rw [← hb]
  constructor
  · intro hz
    exact (congrArg (fun z : Γ(Q,U.ι ⁻¹ᵁ (U.ι ''ᵁ W)) ↦ Q.presheaf.map e.inv.op z)
      hz).trans (AddMonoidHom.map_zero (Q.presheaf.map e.inv.op).hom)
  · intro hz
    exact hi (hz.trans (AddMonoidHom.map_zero (Q.presheaf.map e.inv.op).hom).symm)

private lemma productMap_app_eq_zero {A : X.Modules} {I : Type u} {B : I → X.Modules}
    (f : ∀ i, A ⟶ B i) (V : X.Opens) (b : Γ(A,V))
    (h : ∀ i, (f i).app V b = 0) : (Pi.lift f).app V b = 0 := by
  let ev := eval V
  let z : ModuleCat.of Γ(X,V) Γ(X,V) ⟶ ev.obj A :=
    ModuleCat.ofHom (Y := ModuleCat.of Γ(X,V) Γ(A,V))
      (LinearMap.toSpanSingleton Γ(X,V) Γ(A,V) b)
  have he : z ≫ ev.map (Pi.lift f) = 0 := by
    apply (isLimitOfPreserves ev (productIsProduct B)).hom_ext
    rintro ⟨i⟩
    change (z ≫ ev.map (Pi.lift f)) ≫ ev.map (Pi.π B i) = 0 ≫ ev.map (Pi.π B i)
    rw [Category.assoc, ← Functor.map_comp, Pi.lift_π, zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (f i).app V (r • b) = 0
    rw [Scheme.Modules.Hom.app_smul, h, smul_zero]
  have he' := ConcreteCategory.congr_hom he (1 : Γ(X,V))
  change (Pi.lift f).app V ((1 : Γ(X,V)) • b) = 0 at he'
  simpa only [one_smul] using he'

private lemma adjoint_overlap_zero {A : X.Modules} {U : X.Opens}
    {Q : U.toScheme.Modules} (a : A ⟶ (Scheme.Modules.pushforward U.ι).obj Q)
    (V : X.Opens) (b : Γ(A,V)) :
    a.app V b = 0 ↔
      a.app (V ⊓ U) (A.presheaf.map (homOfLE inf_le_left).op b) = 0 := by
  have hU : U.ι ⁻¹ᵁ U = ⊤ := by
    ext x
    exact iff_of_true x.property trivial
  have hV : U.ι ⁻¹ᵁ (V ⊓ U) = U.ι ⁻¹ᵁ V := by
    rw [Scheme.Hom.preimage_inf, hU, inf_top_eq]
  let m := (homOfLE (inf_le_left : V ⊓ U ≤ V)).op
  have hm : IsIso (((Scheme.Modules.pushforward U.ι).obj Q).presheaf.map m) := by
    change IsIso (Q.presheaf.map (((TopologicalSpace.Opens.map U.ι.base).map m.unop).op))
    have : IsIso (((TopologicalSpace.Opens.map U.ι.base).map m.unop)) := by
      have hh : (TopologicalSpace.Opens.map U.ι.base).map m.unop = eqToHom hV :=
        Subsingleton.elim _ _
      rw [hh]
      infer_instance
    infer_instance
  have eq := ConcreteCategory.congr_hom (a.mapPresheaf.naturality m) b
  change a.app (V ⊓ U) (A.presheaf.map m b) =
    ((Scheme.Modules.pushforward U.ι).obj Q).presheaf.map m (a.app V b) at eq
  let p := ((Scheme.Modules.pushforward U.ι).obj Q).presheaf.map m
  have hp : p (0 : Γ((Scheme.Modules.pushforward U.ι).obj Q,V)) = 0 :=
    AddMonoidHom.map_zero p.hom
  rw [eq]
  constructor
  · intro hz
    exact (congrArg (fun z : Γ((Scheme.Modules.pushforward U.ι).obj Q,V) ↦ p z) hz).trans hp
  · intro hz
    exact (ConcreteCategory.bijective_of_isIso p).1 (hz.trans hp.symm)

private lemma image_preimage_of_le (U V : X.Opens) (h : V ≤ U) :
    U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr h

private lemma image_le_open (U : X.Opens) (W : U.toScheme.Opens) : U.ι ''ᵁ W ≤ U := by
  rintro x ⟨y, hy, rfl⟩
  exact y.property

private lemma glueLineQuotients {A : X.Modules} {I : Type u} (U : I → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    (q : ∀ i, LineQuotient ((Scheme.Modules.restrictFunctor (U i).ι).obj A))
    (agree : ∀ i j (V : X.Opens), V ≤ U i → V ≤ U j → ∀ b : Γ(A,V),
      (adjointOnOpen (q i).hom).app V b = 0 ↔ (adjointOnOpen (q j).hom).app V b = 0) :
    ∃ r : LineQuotient A, ∀ i,
      ∃ e : ((Scheme.Modules.restrictFunctor (U i).ι).obj r.line) ≅ (q i).line,
        (Scheme.Modules.restrictFunctor (U i).ι).map r.hom ≫ e.hom = (q i).hom := by
  let a (i : I) := adjointOnOpen (q i).hom
  let m := Pi.lift a
  let k := kernel.ι m
  have mk (i : I) : k ≫ a i = 0 := by
    rw [← Pi.lift_π a i, ← Category.assoc, kernel.condition, zero_comp]
  have localKernel (i : I) (V : X.Opens) (hV : V ≤ U i) (b : Γ(A,V)) :
      (a i).app V b = 0 ↔ m.app V b = 0 := by
    constructor
    · intro hz
      apply productMap_app_eq_zero a
      intro j
      have hn := ConcreteCategory.congr_hom
        ((a i).mapPresheaf.naturality (homOfLE (inf_le_left : V ⊓ U j ≤ V)).op) b
      change (a i).app (V ⊓ U j) (A.presheaf.map (homOfLE inf_le_left).op b) =
        ((Scheme.Modules.pushforward (U i).ι).obj (q i).line).presheaf.map
          (homOfLE (inf_le_left : V ⊓ U j ≤ V)).op ((a i).app V b) at hn
      apply (adjoint_overlap_zero (a j) V b).2
      apply (agree i j (V ⊓ U j) (inf_le_left.trans hV) inf_le_right _).1
      rw [hn, hz]
      exact AddMonoidHom.map_zero _
    · intro hz
      have hm := ConcreteCategory.congr_hom
        (congrArg (fun g ↦ Scheme.Modules.Hom.app g V) (Pi.lift_π a i)) b
      change (Pi.π (fun j ↦ (Scheme.Modules.pushforward (U j).ι).obj (q j).line) i).app V (m.app V b) = (a i).app V b at hm
      rw [hz] at hm
      exact hm.symm.trans (AddMonoidHom.map_zero _)
  have localLimit (i : I) :
      ∃ w : (Scheme.Modules.restrictFunctor (U i).ι).map k ≫ (q i).hom = 0,
        Nonempty (IsLimit (KernelFork.ofι _ w)) := by
    let R := Scheme.Modules.restrictFunctor (U i).ι
    let ai := Scheme.Modules.restrictAdjunction (U i).ι
    have w : R.map k ≫ (q i).hom = 0 := by
      apply (ai.homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_left]
      rw [ai.homEquiv_unit (f := 0), Functor.map_zero, comp_zero]
      exact mk i
    let l := kernel.lift (q i).hom (R.map k) w
    have fac : l ≫ kernel.ι (q i).hom = R.map k := kernel.lift_ι _ _ _
    have e : IsIso l := by
      apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
      intro W
      apply (ConcreteCategory.isIso_iff_bijective (l.app W)).mpr
      have hfac (z : Γ(R.obj (kernel m),W)) :
          (kernel.ι (q i).hom).app W (l.app W z) = (R.map k).app W z :=
        ConcreteCategory.congr_hom (congrArg (fun g ↦ Scheme.Modules.Hom.app g W) fac) z
      let V := (U i).ι ''ᵁ W
      have hk := kernelSections m V
      have hq := kernelSections (q i).hom W
      constructor
      · intro z z' hz
        exact hk.1 ((hfac z).symm.trans (congrArg ((kernel.ι (q i).hom).app W) hz |>.trans (hfac z')))
      · intro y
        let b := (kernel.ι (q i).hom).app W y
        have hb := (hq.2 b).2 ⟨y, rfl⟩
        have ha := (adjointOnOpen_app_image (q i).hom W b).2 hb
        obtain ⟨z, hz⟩ := (hk.2 b).1 ((localKernel i V (image_le_open (U i) W) b).1 ha)
        exact ⟨z, hq.1 ((hfac z).trans hz)⟩
    refine ⟨w, ⟨IsLimit.ofIsoLimit (kernelIsKernel (q i).hom) ?_⟩⟩
    exact (Fork.ext (asIso l) fac).symm
  have localCokernel (i : I) :
      ∃ e : ((Scheme.Modules.restrictFunctor (U i).ι).obj (cokernel k)) ≅ (q i).line,
        (Scheme.Modules.restrictFunctor (U i).ι).map (cokernel.π k) ≫ e.hom = (q i).hom := by
    let R := Scheme.Modules.restrictFunctor (U i).ι
    obtain ⟨w, ⟨h⟩⟩ := localLimit i
    haveI := (q i).epi
    let p := CokernelCofork.mapIsColimit _ (cokernelIsCokernel k) R
    let p' := Abelian.epiIsCokernelOfKernel _ h
    exact ⟨IsColimit.coconePointUniqueUpToIso p p',
      IsColimit.comp_coconePointUniqueUpToIso_hom p p' .one⟩
  refine ⟨⟨cokernel k, ?_, cokernel.π k, inferInstance⟩, localCokernel⟩
  apply lineBundle_of_openCover U cover
  intro i
  obtain ⟨e, _⟩ := localCokernel i
  exact lineBundle_of_iso e (q i).invertible

universe v

section
variable {C : Type v} [Category C] [Abelian C] {O L L' B Z : C}

private lemma liftCorrection
    (s t g d : O ⟶ O) (k : O ⟶ Z) {w : d ≫ k = 0}
    (hk : IsLimit (KernelFork.ofι d w))
    (comm : ∀ a b : O ⟶ O, a ≫ b = b ≫ a)
    (agree : (s ≫ g) ≫ k = t ≫ k) :
    ∃ h : O ⟶ O, s ≫ g + d ≫ h = t := by
  have hzero : (t - s ≫ g) ≫ k = 0 := by
    rw [Preadditive.sub_comp, agree, sub_self]
  let z := hk.lift (KernelFork.ofι _ hzero)
  have hz : z ≫ d = t - s ≫ g :=
    hk.fac (KernelFork.ofι _ hzero) WalkingParallelPair.zero
  refine ⟨z, ?_⟩
  rw [comm d z, hz]
  abel

end

private lemma correction_difference {X : Scheme.{u}}
    (s t d g g' h h' c : structureModule X ⟶ structureModule X) [Mono d]
    (comm : ∀ a b : structureModule X ⟶ structureModule X, a ≫ b = b ≫ a)
    (p : s ≫ g + d ≫ h = t) (p' : s ≫ g' + d ≫ h' = t)
    (q : g' = g + c ≫ d) : h' = h - c ≫ s := by
  apply (cancel_mono d).mp
  rw [Preadditive.sub_comp, comm h' d, comm h d]
  have aux : s ≫ c ≫ d = (c ≫ s) ≫ d := by
    rw [← Category.assoc, comm s c]
  rw [q, Preadditive.comp_add, aux] at p'
  apply (eq_sub_iff_add_eq).mpr
  apply add_left_cancel (a := s ≫ g)
  rw [p, ← p']
  abel

private lemma mem_basicOpen_of_app_isUnit {X Y : Scheme.{u}} (f : Y ⟶ X)
    {U : X.Opens} {x : Y} (hx : f x ∈ U) (g : Γ(X,U))
    (hg : IsUnit (f.app U g)) : f x ∈ X.basicOpen g := by
  apply (X.mem_basicOpen g (f x) hx).2
  apply IsUnit.of_map (f.stalkMap x).hom
  change IsUnit (f.stalkMap x (X.presheaf.germ U (f x) hx g))
  rw [f.germ_stalkMap_apply U x hx]
  exact hg.map (Y.presheaf.germ (f ⁻¹ᵁ U) x hx).hom

section
variable {C : Type u} {E : Type v} [Category C] [Category E] [Abelian C] [Abelian E]

private noncomputable def transportPresentation (F : C ⥤ E)
    [PreservesFiniteColimits F] [F.Additive]
    {O B L : C} {O' B' L' : E}
    (s : O ⟶ L) (d : O ⟶ B)
    (eO : F.obj O ≅ O') (eL : F.obj L ≅ L') (eB : F.obj B ≅ B') :
    F.obj (cokernel (biprod.lift s d)) ≅
      cokernel (biprod.lift (eO.inv ≫ F.map s ≫ eL.hom) (eO.inv ≫ F.map d ≫ eB.hom)) := by
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  refine (PreservesCokernel.iso F (biprod.lift s d)) ≪≫
    cokernel.mapIso _ _ eO (F.mapBiprod L B ≪≫ biprod.mapIso eL eB) ?_
  rw [Iso.trans_hom, ← Category.assoc, biprod.map_lift_mapBiprod]
  apply biprod.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc]

end

section BaseChange

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)

private noncomputable def pushCommutation :
    Scheme.Modules.pushforward (f ∣_ U) ⋙ Scheme.Modules.pushforward U.ι ≅
      Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward f :=
  Scheme.Modules.pushforwardComp _ _ ≪≫
    Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U) ≪≫
    (Scheme.Modules.pushforwardComp _ _).symm

private noncomputable def restrictBaseChange :
    TwoSquare (Scheme.Modules.pushforward f)
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι)
      (Scheme.Modules.restrictFunctor U.ι)
      (Scheme.Modules.pushforward (f ∣_ U)) :=
  (mateEquiv (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι)
    (Scheme.Modules.restrictAdjunction U.ι)).symm (TwoSquare.mk _ _ _ _ (pushCommutation f U).inv)

private lemma restrictBaseChange_app_app (M : Y.Modules) (W : U.toScheme.Opens) :
    ((restrictBaseChange f U).app M).app W =
      M.presheaf.map (eqToHom (image_morphismRestrict_preimage f U W)).op := by
  simp only [restrictBaseChange, mateEquiv_symm_apply, pushCommutation,
    TwoSquare.mk, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.leftUnitor_inv_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
    Functor.id_obj, Functor.map_id, Category.id_comp, Category.comp_id]
  have appR {A B : X.Modules} (v : A ⟶ B) :
      ((Scheme.Modules.restrictFunctor U.ι).map v).app W = v.app (U.ι ''ᵁ W) := rfl
  simp only [appR, Functor.map_id, Category.id_comp, Category.comp_id,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.Hom.id_app, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Scheme.Modules.pushforwardCongr_inv_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.restrictAdjunction_counit_app_app]
  let V := f ⁻¹ᵁ U
  let j := f ∣_ U
  let A := f ⁻¹ᵁ (U.ι ''ᵁ W)
  let W' := U.ι ⁻¹ᵁ (U.ι ''ᵁ W)
  let I := (homOfLE (V.ι.image_preimage_le A)).op
  have h : j ⁻¹ᵁ W' = V.ι ⁻¹ᵁ A := by
    change (j ≫ U.ι) ⁻¹ᵁ (U.ι ''ᵁ W) = (V.ι ≫ f) ⁻¹ᵁ (U.ι ''ᵁ W)
    rw [morphismRestrict_ι]
  let J := (eqToHom (congrArg (fun S ↦ V.ι ''ᵁ S) h)).op
  let K := ((Scheme.Hom.opensFunctor V.ι).map
    (((TopologicalSpace.Opens.map j.base).map (eqToHom (U.ι.preimage_image_eq W).symm)))).op
  change (((M.presheaf.map I ≫ 𝟙 _) ≫ M.presheaf.map J) ≫ 𝟙 _) ≫
      M.presheaf.map K = _
  simp only [Category.id_comp, Category.comp_id, ← Functor.map_comp]
  exact congrArg (fun m ↦ M.presheaf.map m) (Subsingleton.elim _ _)

private instance (M : Y.Modules) : IsIso ((restrictBaseChange f U).app M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  rw [restrictBaseChange_app_app, eqToHom_op]
  let e := eqToIso (congrArg Opposite.op (image_morphismRestrict_preimage f U W).symm)
  exact inferInstanceAs (IsIso (M.presheaf.mapIso e).hom)

private noncomputable def pullRestrictCommutation :
    TwoSquare (Scheme.Modules.restrictFunctor U.ι)
      (Scheme.Modules.pullback f)
      (Scheme.Modules.pullback (f ∣_ U))
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι) :=
  (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U))).symm
    (restrictBaseChange f U)

private instance (M : X.Modules) : IsIso ((pullRestrictCommutation f U).app M) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let b := Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)
  let c := Scheme.Modules.restrictAdjunction U.ι
  let d := Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι
  let e := conjugateIsoEquiv (a.comp d) (c.comp b)
  let β := TwoSquare.mk _ _ _ _ (pushCommutation f U).inv
  have he := iterated_mateEquiv_conjugateEquiv_symm a b c d β
  have h : IsIso (pullRestrictCommutation f U).natTrans := by
    rw [show (pullRestrictCommutation f U).natTrans =
      ((e.symm (pushCommutation f U).symm).hom) from ?_]
    infer_instance
    exact congrArg TwoSquare.natTrans he
  letI := h
  exact inferInstanceAs (IsIso ((pullRestrictCommutation f U).natTrans.app M))

private lemma restrict_unit_comm (M : X.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
      (restrictBaseChange f U).app ((Scheme.Modules.pullback f).obj M) =
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app
        ((Scheme.Modules.restrictFunctor U.ι).obj M) ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map ((pullRestrictCommutation f U).app M) :=
  unit_mateEquiv_symm _ _ _ _

end BaseChange

private noncomputable def isKernelOfSectionwise {A B C : X.Modules} {d : A ⟶ B} {k : B ⟶ C}
    (w : d ≫ k = 0)
    (h : ∀ U : X.Opens, Function.Injective (d.app U) ∧
      ∀ b : Γ(B,U), k.app U b = 0 ↔ ∃ a, d.app U a = b) :
    IsLimit (KernelFork.ofι d w) := by
  let l := kernel.lift k d w
  have fac : l ≫ kernel.ι k = d := kernel.lift_ι _ _ _
  have hIso : IsIso l := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    apply (ConcreteCategory.isIso_iff_bijective (l.app U)).mpr
    have hfac (a : Γ(A,U)) : (kernel.ι k).app U (l.app U a) = d.app U a :=
      ConcreteCategory.congr_hom (congrArg (fun g ↦ Scheme.Modules.Hom.app g U) fac) a
    constructor
    · intro a a' ha
      exact (h U).1 ((hfac a).symm.trans
        ((congrArg ((kernel.ι k).app U) ha).trans (hfac a')))
    · intro z
      let b := (kernel.ι k).app U z
      have hb := ((kernelSections k U).2 b).2 ⟨z, rfl⟩
      obtain ⟨a, ha⟩ := ((h U).2 b).1 hb
      exact ⟨a, (kernelSections k U).1 ((hfac a).trans ha)⟩
  exact IsLimit.ofIsoLimit (kernelIsKernel k) (Fork.ext (asIso l) fac).symm

private lemma restrict_preservesKernel {A B C : X.Modules} {d : A ⟶ B} {k : B ⟶ C}
    (U : X.Opens) {w : d ≫ k = 0} (h : IsLimit (KernelFork.ofι d w)) :
    ∃ w' : (Scheme.Modules.restrictFunctor U.ι).map d ≫
      (Scheme.Modules.restrictFunctor U.ι).map k = 0,
      Nonempty (IsLimit (KernelFork.ofι _ w')) := by
  refine ⟨by rw [← Functor.map_comp, w, Functor.map_zero], ⟨?_⟩⟩
  apply isKernelOfSectionwise
  intro W
  exact isKernelOnSections h (U.ι ''ᵁ W)


private lemma localZeroScheme (D : CartierDivisor X) (U : X.Opens) :
    ∃ w : (Scheme.Modules.restrictFunctor U.ι).map D.sectionMap ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (D.ι ∣_ U)).unit.app
          ((Scheme.Modules.restrictFunctor U.ι).obj D.twist) = 0,
      Nonempty (IsLimit (KernelFork.ofι _ w)) := by
  haveI := D.regular
  obtain ⟨w, h⟩ := D.zeroScheme
  let k := (Scheme.Modules.pullbackPushforwardAdjunction D.ι).unit.app D.twist
  obtain ⟨w', ⟨hi⟩⟩ := restrict_preservesKernel U (h.fIsKernel)
  let a := asIso ((restrictBaseChange D.ι U).app ((Scheme.Modules.pullback D.ι).obj D.twist))
  let b := (Scheme.Modules.pushforward (D.ι ∣_ U)).mapIso
    (asIso ((pullRestrictCommutation D.ι U).app D.twist))
  let l := (Scheme.Modules.pullbackPushforwardAdjunction (D.ι ∣_ U)).unit.app
    ((Scheme.Modules.restrictFunctor U.ι).obj D.twist)
  let R := Scheme.Modules.restrictFunctor U.ι
  have hl : l ≫ (b ≪≫ a.symm).hom = R.map k := by
    change l ≫ b.hom ≫ a.inv = R.map k
    rw [← Category.assoc]
    have e : R.map k ≫ a.hom = l ≫ b.hom := restrict_unit_comm D.ι U D.twist
    rw [← e, Category.assoc, a.hom_inv_id]
    exact Category.comp_id (R.map k)
  exact ⟨_, ⟨IsKernel.ofCompIso (R.map k) l (b ≪≫ a.symm) hl hi⟩⟩


open Scheme.Modules hiding pullback
section
variable {R S T X : Scheme.{u}}

noncomputable abbrev PB {A B : Scheme.{u}} (f : A ⟶ B) := Scheme.Modules.pullback f

noncomputable def pbComp {f : T ⟶ X} {g : S ⟶ T} {fg : S ⟶ X} (w : g ≫ f = fg) :
    PB fg ≅ PB f ⋙ PB g :=
  pullbackCongr w.symm ≪≫ (pullbackComp g f).symm

theorem pbComp_assoc {f : T ⟶ X} {g : S ⟶ T} {h : R ⟶ S}
    {fg : S ⟶ X} {hg : R ⟶ T} {fgh : R ⟶ X}
    (a : g ≫ f = fg) (b : h ≫ g = hg) (c : h ≫ fg = fgh) (d : hg ≫ f = fgh)
    (M : X.Modules) :
    (pbComp c).hom.app M ≫ (PB h).map ((pbComp a).hom.app M) =
      (pbComp d).hom.app M ≫ (pbComp b).hom.app ((PB f).obj M) := by
  subst fg
  subst hg
  subst fgh
  let e₁ := pullbackComp h (g ≫ f)
  let e₂ := pullbackComp g f
  let e₃ := pullbackComp h g
  let e₄ := pullbackComp (h ≫ g) f
  have e := congrArg (fun α ↦ α.app M) (pseudofunctor_associativity h g f)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app] at e
  change e₁.inv.app M ≫ (PB h).map (e₂.inv.app M) ≫ 𝟙 _ ≫
    e₃.hom.app ((PB f).obj M) ≫ e₄.hom.app M = _ at e
  have ee : (eqToHom (by simp) : PB (h ≫ g ≫ f) ⟶ PB ((h ≫ g) ≫ f)) =
      (pullbackCongr d.symm).hom := rfl
  simp only [Category.id_comp] at e
  rw [ee] at e
  let I := e₃.app ((PB f).obj M) ≪≫ e₄.app M
  let c' := (pullbackCongr d.symm).hom.app M
  apply (cancel_mono I.hom).mp
  change (e₁.inv.app M ≫ (PB h).map (e₂.inv.app M)) ≫ I.hom =
    ((c' ≫ e₄.inv.app M) ≫ e₃.inv.app ((PB f).obj M)) ≫ I.hom
  rw [Category.assoc c' (e₄.inv.app M) (e₃.inv.app ((PB f).obj M))]
  change (e₁.inv.app M ≫ (PB h).map (e₂.inv.app M)) ≫ I.hom = (c' ≫ I.inv) ≫ I.hom
  rw [Category.assoc c', I.inv_hom_id, Category.comp_id]
  exact (Category.assoc _ _ _).trans e
end

section
variable {R S T X : Scheme.{u}}

noncomputable def isoConj {C : Type*} [Category C] {A B A' B' : C}
    (a : A ≅ A') (b : B ≅ B') (e : A' ≅ B') : A ≅ B :=
  a ≪≫ e ≪≫ b.symm

theorem isoConj_trans {C : Type*} [Category C] {A B A' B' A'' B'' : C}
    (a : A ≅ A') (b : B ≅ B') (c : A' ≅ A'') (d : B' ≅ B'') (e : A'' ≅ B'') :
    isoConj a b (isoConj c d e) = isoConj (a ≪≫ c) (b ≪≫ d) e := by
  simp [isoConj, Iso.trans_assoc, Iso.trans_symm]

theorem isoConj_map {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {A B A' B' : C} (a : A ≅ A') (b : B ≅ B') (e : A' ≅ B') :
    F.mapIso (isoConj a b e) = isoConj (F.mapIso a) (F.mapIso b) (F.mapIso e) := by
  simp [isoConj, Functor.mapIso_trans, Functor.mapIso_symm]

noncomputable def conjPB {f : T ⟶ X} {g : S ⟶ T} {fg : S ⟶ X} {M N : X.Modules}
    (w : g ≫ f = fg) (e : (PB f).obj M ≅ (PB f).obj N) :
    (PB fg).obj M ≅ (PB fg).obj N :=
  isoConj ((pbComp w).app M) ((pbComp w).app N) ((PB g).mapIso e)

theorem conjPB_comp {f : T ⟶ X} {g : S ⟶ T} {h : R ⟶ S}
    {fg : S ⟶ X} {hg : R ⟶ T} {fgh : R ⟶ X}
    (a : g ≫ f = fg) (b : h ≫ g = hg) (c : h ≫ fg = fgh) (d : hg ≫ f = fgh)
    {M N : X.Modules} (e : (PB f).obj M ≅ (PB f).obj N) :
    conjPB c (conjPB a e) = conjPB d e := by
  have eq (B : X.Modules) : (pbComp c).app B ≪≫ (PB h).mapIso ((pbComp a).app B) =
      (pbComp d).app B ≪≫ (pbComp b).app ((PB f).obj B) :=
    Iso.ext (pbComp_assoc a b c d B)
  unfold conjPB
  rw [isoConj_map, isoConj_trans, eq M, eq N, ← isoConj_trans]
  congr 1
  apply Iso.ext
  change (pbComp b).hom.app ((PB f).obj M) ≫ (PB g ⋙ PB h).map e.hom ≫
      (pbComp b).inv.app ((PB f).obj N) = (PB hg).map e.hom
  rw [← (pbComp b).hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]


noncomputable def reindexHom {f : T ⟶ X} {g : S ⟶ T} {fg : S ⟶ X} {M : X.Modules}
    (a : g ≫ f = fg) {Z : T.Modules} (m : (PB f).obj M ⟶ Z) :
    (PB fg).obj M ⟶ (PB g).obj Z :=
  (pbComp a).hom.app M ≫ (PB g).map m

theorem reindexHom_comp {f : T ⟶ X} {g : S ⟶ T} {h : R ⟶ S}
    {fg : S ⟶ X} {hg : R ⟶ T} {fgh : R ⟶ X}
    (a : g ≫ f = fg) (b : h ≫ g = hg) (c : h ≫ fg = fgh) (d : hg ≫ f = fgh)
    {M : X.Modules} {Z : T.Modules} (m : (PB f).obj M ⟶ Z) :
    reindexHom c (reindexHom a m) ≫ (pbComp b).inv.app Z = reindexHom d m := by
  unfold reindexHom
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((pbComp c).hom.app M) ((PB h).map ((pbComp a).hom.app M))]
  rw [pbComp_assoc a b c d M, Category.assoc]
  change (pbComp d).hom.app M ≫ (pbComp b).hom.app ((PB f).obj M) ≫
    (PB g ⋙ PB h).map m ≫ (pbComp b).inv.app Z = _
  rw [← (pbComp b).hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]

theorem pullbackPoint_comp {f : T ⟶ X} {g : S ⟶ T} {h : R ⟶ S}
    {fg : S ⟶ X} {hg : R ⟶ T} {fgh : R ⟶ X}
    (a : g ≫ f = fg) (b : h ≫ g = hg) (c : h ≫ fg = fgh) (d : hg ≫ f = fgh)
    (M : X.Modules) (q : projectivePoints f M) :
    pullbackPoint c M (pullbackPoint a M q) = pullbackPoint d M q := by
  refine Quotient.inductionOn q (fun q ↦ Quotient.sound ⟨((pbComp b).app q.line).symm, ?_⟩)
  change ((pbComp c).hom.app M ≫ (PB h).map ((pbComp a).hom.app M ≫ (PB g).map q.hom)) ≫
    (pbComp b).inv.app q.line = (pbComp d).hom.app M ≫ (PB hg).map q.hom
  exact reindexHom_comp a b c d q.hom
end


private noncomputable def restrictionComp (U V : X.Opens) (h : V ≤ U) :
    restrictFunctor V.ι ≅ restrictFunctor U.ι ⋙ restrictFunctor (X.homOfLE h) :=
  restrictFunctorIsoPullback V.ι ≪≫ pbComp (X.homOfLE_ι h) ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoPullback U.ι).symm (PB (X.homOfLE h)) ≪≫
    Functor.isoWhiskerLeft (restrictFunctor U.ι) (restrictFunctorIsoPullback (X.homOfLE h)).symm

private noncomputable def divisorUnit (f : Y ⟶ X) (M : X.Modules) :
    M ⟶ (pushforward f).obj ((Scheme.Modules.pullback f).obj M) :=
  (pullbackPushforwardAdjunction f).unit.app M

private lemma localLiftEquation (f : Y ⟶ X) (U : X.Opens)
    {L N : X.Modules} (φ : (Scheme.Modules.pullback f).obj L ⟶ (Scheme.Modules.pullback f).obj N)
    (g : L.restrict U.ι ⟶ N.restrict U.ι)
    (hg : (Scheme.Modules.pullback (f ∣_ U)).map g ≫ (pullRestrictCommutation f U).app N =
      (pullRestrictCommutation f U).app L ≫ (restrictFunctor (f ⁻¹ᵁ U).ι).map φ) :
    g ≫ (restrictFunctor U.ι).map (divisorUnit f N) =
      (restrictFunctor U.ι).map (divisorUnit f L ≫ (pushforward f).map φ) := by
  let A := (restrictBaseChange f U).app ((Scheme.Modules.pullback f).obj N)
  let P := pushforward (f ∣_ U)
  let j := f ∣_ U
  let R := restrictFunctor U.ι
  apply (cancel_mono A).mp
  change (g ≫ R.map (divisorUnit f N)) ≫ A =
    R.map (divisorUnit f L ≫ (pushforward f).map φ) ≫ A
  have hN : R.map (divisorUnit f N) ≫ A = divisorUnit j _ ≫
      P.map ((pullRestrictCommutation f U).app N) := restrict_unit_comm f U N
  have hL : R.map (divisorUnit f L) ≫ (restrictBaseChange f U).app ((Scheme.Modules.pullback f).obj L) =
      divisorUnit j _ ≫ P.map ((pullRestrictCommutation f U).app L) := restrict_unit_comm f U L
  rw [Category.assoc, hN, Functor.map_comp, Category.assoc]
  have h := (restrictBaseChange f U).natTrans.naturality φ
  change R.map ((pushforward f).map φ) ≫ A =
    (restrictBaseChange f U).app ((Scheme.Modules.pullback f).obj L) ≫
      P.map ((restrictFunctor (f ⁻¹ᵁ U).ι).map φ) at h
  rw [h, ← Category.assoc (R.map (divisorUnit f L)), hL, Category.assoc]
  have hn := (pullbackPushforwardAdjunction j).unit.naturality g
  change g ≫ divisorUnit j _ = divisorUnit j _ ≫ P.map ((Scheme.Modules.pullback j).map g) at hn
  rw [← Category.assoc, hn, Category.assoc, ← P.map_comp, hg, P.map_comp]

private lemma refineLiftEquation (f : Y ⟶ X) {U V : X.Opens} (h : V ≤ U)
    {L N : X.Modules} (φ : (Scheme.Modules.pullback f).obj L ⟶ (Scheme.Modules.pullback f).obj N)
    (g : L.restrict U.ι ⟶ N.restrict U.ι)
    (hg : g ≫ (restrictFunctor U.ι).map (divisorUnit f N) =
      (restrictFunctor U.ι).map (divisorUnit f L ≫ (pushforward f).map φ)) :
    (restrictionComp U V h).hom.app L ≫ (restrictFunctor (X.homOfLE h)).map g ≫
      (restrictionComp U V h).inv.app N ≫ (restrictFunctor V.ι).map (divisorUnit f N) =
        (restrictFunctor V.ι).map (divisorUnit f L ≫ (pushforward f).map φ) := by
  let K := restrictFunctor (X.homOfLE h)
  let R := restrictFunctor U.ι
  let e := restrictionComp U V h
  let k := divisorUnit f N
  let l := divisorUnit f L ≫ (pushforward f).map φ
  rw [← e.inv.naturality k]
  change e.hom.app L ≫ K.map g ≫ K.map (R.map k) ≫ e.inv.app _ =
    (restrictFunctor V.ι).map l
  rw [← Category.assoc (K.map g), ← K.map_comp, hg]
  exact (e.hom.naturality_assoc l _).symm.trans (by simp)

private lemma affineUnitLift (f : Y ⟶ X) [IsClosedImmersion f] {x : X} {U : X.Opens}
    (hx : x ∈ U) (hU : IsAffineOpen U)
    (H : x ∈ Set.range f ∨ IsEmpty (f ⁻¹ᵁ U).toScheme)
    (v : Γ((f ⁻¹ᵁ U).toScheme, ⊤)ˣ) :
    ∃ r : Γ(U.toScheme, ⊤), (f ∣_ U).appTop r = v ∧
      (⟨x, hx⟩ : U.toScheme) ∈ U.toScheme.basicOpen r := by
  rcases H with ⟨y, rfl⟩ | h
  · letI : IsAffine U.toScheme := hU
    obtain ⟨r, hr⟩ := (f ∣_ U).app_surjective ⊤ (isAffineOpen_top _) (v : Γ((f ⁻¹ᵁ U).toScheme, ⊤))
    have hv : (f ∣_ U) (⟨y, hx⟩ : (f ⁻¹ᵁ U).toScheme) = (⟨f y, hx⟩ : U.toScheme) := by
      apply Subtype.ext
      exact congrArg (fun m : (f ⁻¹ᵁ U).toScheme ⟶ X ↦ m ⟨y, hx⟩) (morphismRestrict_ι f U)
    refine ⟨r, hr, ?_⟩
    rw [← hv]
    apply mem_basicOpen_of_app_isUnit (f ∣_ U) (U := ⊤) (x := ⟨y, hx⟩) (by trivial)
    rw [hr]
    exact ⟨v, rfl⟩
  · letI := h
    exact ⟨1, Subsingleton.elim _ _, by rw [Scheme.basicOpen_of_isUnit _ isUnit_one]; trivial⟩

private lemma isUnit_appTop_basicOpen (r : Γ(X, ⊤)) :
    IsUnit ((X.basicOpen r).ι.appTop r) := by
  let V := X.basicOpen r
  have h : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V := by simp
  have e : IsUnit (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r) :=
    X.toRingedSpace.isUnit_res_basicOpen r
  have eq : V.ι.appTop = X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫
      (X.presheaf.map (eqToHom h).op) := by
    rw [Scheme.Opens.ι_appTop, ← Functor.map_comp]
    rfl
  rw [eq]
  exact e.map (X.presheaf.map (eqToHom h).op).hom

private lemma localLiftOnAffine (f : Y ⟶ X) [IsClosedImmersion f]
    {x : X} {U : X.Opens} (hx : x ∈ U) (hU : IsAffineOpen U)
    (H : x ∈ Set.range f ∨ IsEmpty (f ⁻¹ᵁ U).toScheme)
    {L N : X.Modules} (φ : (Scheme.Modules.pullback f).obj L ≅ (Scheme.Modules.pullback f).obj N)
    (eL : L.restrict U.ι ≅ structureModule U.toScheme)
    (eN : N.restrict U.ι ≅ structureModule U.toScheme) :
    ∃ (W : X.Opens) (_ : x ∈ W) (_ : W ≤ U)
      (g : L.restrict W.ι ≅ N.restrict W.ι),
      g.hom ≫ (restrictFunctor W.ι).map (divisorUnit f N) =
        (restrictFunctor W.ι).map (divisorUnit f L ≫ (pushforward f).map φ.hom) := by
  let j := f ∣_ U
  let F := Scheme.Modules.pullback j
  let e (M : X.Modules) := asIso ((pullRestrictCommutation f U).app M)
  let E := e L ≪≫ (restrictFunctor (f ⁻¹ᵁ U).ι).mapIso φ ≪≫ (e N).symm
  let a := F.mapIso eL ≪≫ pullbackUnit j
  let b := F.mapIso eN ≪≫ pullbackUnit j
  let v := a.symm ≪≫ E ≪≫ b
  obtain ⟨rv, hrv⟩ := isUnit_unitEndScalar v
  obtain ⟨r, hr, hrx⟩ := affineUnitLift f hx hU H rv
  let g := eL.hom ≫ scale r (structureModule U.toScheme) ≫ eN.inv
  have hg : F.map g = E.hom := by
    change F.map (eL.hom ≫ scale r _ ≫ eN.inv) = E.hom
    rw [Functor.map_comp, Functor.map_comp, pullback_scale, hr, hrv]
    have hh :
        scale (unitEndScalar v.hom) (F.obj (structureModule U.toScheme)) =
          (pullbackUnit j).hom ≫ v.hom ≫ (pullbackUnit j).inv := by
      calc
        _ = (scale (unitEndScalar v.hom) _ ≫ (pullbackUnit j).hom) ≫ (pullbackUnit j).inv :=
          by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = _ := by rw [scale_naturality, scale_unitEndScalar, Category.assoc]
    rw [hh]
    dsimp only [v, a, b, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Functor.mapIso_hom,
      Functor.mapIso_inv, Functor.mapIso_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      Iso.inv_hom_id, Functor.map_id, Category.id_comp]
    rw [F.map_id, Category.id_comp, ← F.map_comp, eN.hom_inv_id, F.map_id]
    exact Category.comp_id _
  have eq := localLiftEquation f U φ.hom g (by
    change F.map g ≫ (e N).hom = (e L).hom ≫ (restrictFunctor (f ⁻¹ᵁ U).ι).map φ.hom
    rw [hg]
    simp [E, Category.assoc])
  let V := U.toScheme.basicOpen r
  let W := U.ι ''ᵁ V
  let h : W ≤ U := U.ι_image_le V
  let k := X.homOfLE h
  let K := restrictFunctor k
  let c := restrictionComp U W h
  have hk : IsUnit (k.appTop r) := by
    change IsUnit ((X.homOfLE (U.ι_image_le V)).appTop r)
    rw [← Scheme.Opens.isoImage_ι_inv_ι U V, Scheme.Hom.comp_appTop]
    exact (isUnit_appTop_basicOpen r).map (U.ι.isoImage V).inv.appTop.hom
  have hscale : IsIso ((Scheme.Modules.pullback k).map (scale r (structureModule U.toScheme))) := by
    rw [pullback_scale]
    obtain ⟨r', hr'⟩ := hk
    rw [← hr']
    exact (scaleUnitIso r' _).isIso_hom
  have hKscale : IsIso (K.map (scale r (structureModule U.toScheme))) := by
    let e' := restrictFunctorIsoPullback k
    have he := e'.hom.naturality (scale r (structureModule U.toScheme))
    change K.map (scale r (structureModule U.toScheme)) ≫ e'.hom.app _ =
      e'.hom.app _ ≫ (Scheme.Modules.pullback k).map (scale r (structureModule U.toScheme)) at he
    have he' : K.map (scale r (structureModule U.toScheme)) =
        e'.hom.app _ ≫ (Scheme.Modules.pullback k).map (scale r (structureModule U.toScheme)) ≫ e'.inv.app _ := by
      rw [← Category.assoc, ← he, Category.assoc, e'.hom_inv_id_app, Category.comp_id]
    rw [he']
    infer_instance
  have hg' : IsIso (K.map g) := by
    change IsIso (K.map (eL.hom ≫ scale r _ ≫ eN.inv))
    simp only [Functor.map_comp]
    infer_instance
  refine ⟨W, ⟨⟨x, hx⟩, hrx, rfl⟩, h, c.app L ≪≫ asIso (K.map g) ≪≫ (c.app N).symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  change (c.hom.app L ≫ (K.map g ≫ c.inv.app N)) ≫ _ = _
  rw [Category.assoc, Category.assoc]
  exact refineLiftEquation f h φ.hom g eq

private noncomputable def shrinkLineTriv {M : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (e : M.restrict U.ι ≅ structureModule U.toScheme) :
    M.restrict V.ι ≅ structureModule V.toScheme :=
  (restrictionComp U V h).app M ≪≫ (restrictFunctor (X.homOfLE h)).mapIso e ≪≫
    restrictUnitIso (X.homOfLE h)

private lemma exists_trivializing_lift (D : CartierDivisor X) {L N : X.Modules}
    (hL : IsLineBundle L) (hN : IsLineBundle N)
    (φ : (Scheme.Modules.pullback D.ι).obj L ≅ (Scheme.Modules.pullback D.ι).obj N)
    (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (eB : D.twist.restrict U.ι ≅ structureModule U.toScheme)
      (eN : N.restrict U.ι ≅ structureModule U.toScheme) (g : L.restrict U.ι ≅ N.restrict U.ι),
      g.hom ≫ (restrictFunctor U.ι).map (divisorUnit D.ι N) =
        (restrictFunctor U.ι).map (divisorUnit D.ι L ≫ (pushforward D.ι).map φ.hom) := by
  letI := D.closed
  obtain ⟨U₁, hx₁, ⟨a⟩⟩ := hL x
  obtain ⟨U₂, hx₂, ⟨b⟩⟩ := hN x
  obtain ⟨U₃, hx₃, ⟨c⟩⟩ := D.invertible x
  let V := U₁ ⊓ U₂ ⊓ U₃
  have hxV : x ∈ V := ⟨⟨hx₁, hx₂⟩, hx₃⟩
  obtain ⟨U, hU, hxU, hUV, hD⟩ :
      ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ V ∧
        (x ∈ Set.range D.ι ∨ IsEmpty (D.ι ⁻¹ᵁ U).toScheme) := by
    by_cases hx : x ∈ Set.range D.ι
    · obtain ⟨U, ha, hu, hle⟩ := exists_isAffineOpen_mem_and_subset hxV
      exact ⟨U, ha, hu, hle, Or.inl hx⟩
    · let W : X.Opens := ⟨(Set.range D.ι)ᶜ, D.ι.isClosedEmbedding.isClosed_range.isOpen_compl⟩
      obtain ⟨U, ha, hu, hle⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ V ⊓ W from ⟨hxV, hx⟩)
      refine ⟨U, ha, hu, fun y hy ↦ (hle hy).1, Or.inr ⟨?_⟩⟩
      intro y
      exact (hle y.property).2 ⟨y.1, rfl⟩
  let a' := shrinkLineTriv (hUV.trans (inf_le_left.trans inf_le_left))
    ((restrictFunctorIsoPullback U₁.ι).app L ≪≫ a)
  let b' := shrinkLineTriv (hUV.trans (inf_le_left.trans inf_le_right))
    ((restrictFunctorIsoPullback U₂.ι).app N ≪≫ b)
  let c' := shrinkLineTriv (hUV.trans inf_le_right)
    ((restrictFunctorIsoPullback U₃.ι).app D.twist ≪≫ c)
  obtain ⟨W, hxW, hw, g, hg⟩ := localLiftOnAffine D.ι hxU hU hD φ a' b'
  exact ⟨W, hxW, shrinkLineTriv hw c', shrinkLineTriv hw b', g, hg⟩

private lemma comp_localUnit_eq_zero_iff (f : Y ⟶ X) (U : X.Opens)
    {A : U.toScheme.Modules} {N : X.Modules} (a : A ⟶ N.restrict U.ι) :
    a ≫ divisorUnit (f ∣_ U) (N.restrict U.ι) = 0 ↔
      a ≫ (restrictFunctor U.ι).map (divisorUnit f N) = 0 := by
  let b := (restrictBaseChange f U).app ((Scheme.Modules.pullback f).obj N)
  let c := (pushforward (f ∣_ U)).map ((pullRestrictCommutation f U).app N)
  have he : (restrictFunctor U.ι).map (divisorUnit f N) ≫ b =
      divisorUnit (f ∣_ U) (N.restrict U.ι) ≫ c := restrict_unit_comm f U N
  constructor
  · intro h
    apply (cancel_mono b).mp
    rw [Category.assoc, he, ← Category.assoc, h, zero_comp, zero_comp]
  · intro h
    apply (cancel_mono c).mp
    rw [Category.assoc, ← he, ← Category.assoc, h, zero_comp, zero_comp]


private lemma eq_of_section_comp {O B N : X.Modules} (eO : O ≅ structureModule X)
    (eB : B ≅ structureModule X) (eN : N ≅ structureModule X)
    (d : O ⟶ B) [Mono d] {g h : B ⟶ N} (eq : d ≫ g = d ≫ h) : g = h := by
  let d' := eO.inv ≫ d ≫ eB.hom
  let g' := eB.inv ≫ g ≫ eN.hom
  let h' := eB.inv ≫ h ≫ eN.hom
  have ht : d' ≫ g' = d' ≫ h' := by
    simpa [d', g', h', Category.assoc] using
      congrArg (fun k : O ⟶ N ↦ eO.inv ≫ k ≫ eN.hom) eq
  rw [unitEnd_comp_comm d' g', unitEnd_comp_comm d' h'] at ht
  have hh := (cancel_mono d').mp ht
  simpa [g', h', Category.assoc] using
    congrArg (fun k : structureModule X ⟶ structureModule X ↦ eB.hom ≫ k ≫ eN.inv) hh

private lemma scale_of_iso {N : X.Modules} (eN : N ≅ structureModule X) (g : N ≅ N) :
    ∃ r : Γ(X, ⊤)ˣ, g.hom = scale r N := by
  let e := eN.symm ≪≫ g ≪≫ eN
  obtain ⟨r, hr⟩ := isUnit_unitEndScalar e
  have he : g.hom ≫ eN.hom = eN.hom ≫ e.hom := by simp [e]
  refine ⟨r, (cancel_mono eN.hom).mp ?_⟩
  rw [he, hr, scale_naturality, scale_unitEndScalar]

private lemma exists_local_correction {O L N B Z : X.Modules}
    (eO : O ≅ structureModule X) (b : B ≅ N)
    (s : O ⟶ L) (t : O ⟶ N) (d : O ⟶ B) (g : L ⟶ N)
    (k : B ⟶ Z) {w : d ≫ k = 0}
    (hi : IsLimit (KernelFork.ofι d w))
    (agree : (t - s ≫ g) ≫ b.inv ≫ k = 0) :
    ∃ h : B ⟶ N, s ≫ g + d ≫ h = t := by
  let z := hi.lift (KernelFork.ofι ((t - s ≫ g) ≫ b.inv) (by simpa [Category.assoc] using agree))
  have hz : z ≫ d = (t - s ≫ g) ≫ b.inv := hi.fac _ .zero
  let r := unitEndScalar (eO.inv ≫ z ≫ eO.hom)
  have hr : scale r O = z := by
    apply (cancel_mono eO.hom).mp
    rw [scale_naturality, scale_unitEndScalar]
    simp [Category.assoc]
  refine ⟨scale r B ≫ b.hom, ?_⟩
  rw [← Category.assoc d, ← scale_naturality, hr, hz, Category.assoc, b.inv_hom_id, Category.comp_id]
  abel

private lemma presentationChangeData {O L N B Z : X.Modules}
    (eO : O ≅ structureModule X) (eB : B ≅ structureModule X)
    (eN : N ≅ structureModule X)
    (s : O ⟶ L) (t : O ⟶ N) (d : O ⟶ B) [Mono d]
    (g g' : L ≅ N) (h h' : B ⟶ N)
    (w : s ≫ g.hom + d ≫ h = t) (w' : s ≫ g'.hom + d ≫ h' = t)
    (k : B ⟶ Z) {hk : d ≫ k = 0} (hi : IsLimit (KernelFork.ofι d hk))
    (agree : (g'.hom - g.hom) ≫ (eB ≪≫ eN.symm).inv ≫ k = 0) :
    ∃ (r : Γ(X, ⊤)ˣ) (z : B ⟶ O), g.hom ≫ scale r N = g'.hom ∧
      h' = h ≫ scale r N + z ≫ t ∧ z ≫ d = 𝟙 B - scale r B := by
  let b := eB ≪≫ eN.symm
  let c := hi.lift (KernelFork.ofι ((g'.hom - g.hom) ≫ b.inv)
    (by simpa only [Category.assoc] using agree))
  have hc : c ≫ d = (g'.hom - g.hom) ≫ b.inv := hi.fac _ .zero
  obtain ⟨r, hr⟩ := scale_of_iso eN (g.symm ≪≫ g')
  change g.inv ≫ g'.hom = scale r N at hr
  have hg : g.hom ≫ scale r N = g'.hom := by rw [← hr, Iso.hom_inv_id_assoc]
  let z := -(b.hom ≫ g.inv ≫ c)
  have hz : z ≫ d = 𝟙 B - scale r B := by
    dsimp only [z]
    rw [Preadditive.neg_comp, Category.assoc, Category.assoc, hc]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, hr]
    rw [← Category.assoc g.inv g'.hom, hr, g.inv_hom_id_assoc, scale_naturality,
      ← Category.assoc b.hom b.inv, b.hom_inv_id, Category.id_comp, neg_sub]
  have hz' : d ≫ z = 𝟙 O - scale r O := by
    apply (cancel_mono d).mp
    rw [Category.assoc, hz, Preadditive.comp_sub, Preadditive.sub_comp,
      Category.id_comp, Category.comp_id, scale_naturality]
  have hh : h' = h ≫ scale r N + z ≫ t := by
    apply eq_of_section_comp eO eB eN d
    simp only [Preadditive.comp_add, ← Category.assoc]
    rw [hz', Preadditive.sub_comp, Category.id_comp, scale_naturality]
    have hw := congrArg (fun v : O ⟶ N ↦ v ≫ scale r N) w
    rw [Preadditive.add_comp, Category.assoc s, hg] at hw
    rw [← hw]
    rw [← w']
    abel
  exact ⟨r, z, hg, hh, hz⟩

section PresentationComponents
variable {C : Type u} {E : Type v} [Category C] [Category E] [Abelian C] [Abelian E]
  {O B L N : C}

private noncomputable def presentationInl (s : O ⟶ L) (d : O ⟶ B) :
    L ⟶ cokernel (biprod.lift s d) :=
  biprod.inl ≫ cokernel.π (biprod.lift s d)

private noncomputable def presentationInr (s : O ⟶ L) (d : O ⟶ B) :
    B ⟶ cokernel (biprod.lift s d) :=
  biprod.inr ≫ cokernel.π (biprod.lift s d)

private lemma presentation_relation (s : O ⟶ L) (d : O ⟶ B) :
    s ≫ presentationInl s d + d ≫ presentationInr s d = 0 := by
  simpa only [presentationInl, presentationInr, ← Category.assoc, ← Preadditive.add_comp,
    biprod.lift_eq] using cokernel.condition (biprod.lift s d)

private instance (F : C ⥤ E) [PreservesFiniteColimits F] : PreservesBinaryBiproducts F :=
  preservesBinaryBiproducts_of_preservesBinaryCoproducts F

variable (F : C ⥤ E) [PreservesFiniteColimits F] [F.Additive]

private noncomputable def mapPresentation (s : O ⟶ L) (d : O ⟶ B) :
    F.obj (cokernel (biprod.lift s d)) ≅ cokernel (biprod.lift (F.map s) (F.map d)) := by
  refine (PreservesCokernel.iso F (biprod.lift s d)) ≪≫
    cokernel.mapIso _ _ (Iso.refl _) (F.mapBiprod L B) ?_
  simpa only [Iso.refl_hom, Category.id_comp] using biprod.map_lift_mapBiprod F L B s d

private lemma mapPresentation_π (s : O ⟶ L) (d : O ⟶ B) :
    F.map (cokernel.π (biprod.lift s d)) ≫ (mapPresentation F s d).hom =
      (F.mapBiprod L B).hom ≫ cokernel.π (biprod.lift (F.map s) (F.map d)) := by
  unfold mapPresentation
  simp [Category.assoc]

private lemma mapPresentation_inl (s : O ⟶ L) (d : O ⟶ B) :
    F.map (presentationInl s d) ≫ (mapPresentation F s d).hom =
      presentationInl (F.map s) (F.map d) := by
  have he : F.map biprod.inl ≫ (F.mapBiprod L B).hom = biprod.inl := by
    apply (cancel_mono (F.mapBiprod L B).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.mapBiprod_inv, biprod.inl_desc]
  rw [presentationInl, Functor.map_comp, Category.assoc, mapPresentation_π,
    ← Category.assoc, he]
  rfl

private lemma mapPresentation_inr (s : O ⟶ L) (d : O ⟶ B) :
    F.map (presentationInr s d) ≫ (mapPresentation F s d).hom =
      presentationInr (F.map s) (F.map d) := by
  have he : F.map biprod.inr ≫ (F.mapBiprod L B).hom = biprod.inr := by
    apply (cancel_mono (F.mapBiprod L B).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.mapBiprod_inv, biprod.inr_desc]
  rw [presentationInr, Functor.map_comp, Category.assoc, mapPresentation_π,
    ← Category.assoc, he]
  rfl

private lemma presentation_hom_ext (s : O ⟶ L) (d : O ⟶ B) {Q : E}
    {a b : F.obj (cokernel (biprod.lift s d)) ⟶ Q}
    (hl : F.map (presentationInl s d) ≫ a = F.map (presentationInl s d) ≫ b)
    (hr : F.map (presentationInr s d) ≫ a = F.map (presentationInr s d) ≫ b) : a = b := by
  apply (cancel_epi (mapPresentation F s d).inv).mp
  apply (cancel_epi (cokernel.π (biprod.lift (F.map s) (F.map d)))).mp
  apply biprod.hom_ext'
  · have e := mapPresentation_inl F s d
    have e' : presentationInl (F.map s) (F.map d) ≫ (mapPresentation F s d).inv =
        F.map (presentationInl s d) := by rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change biprod.inl ≫ cokernel.π _ ≫ (mapPresentation F s d).inv ≫ a =
      biprod.inl ≫ cokernel.π _ ≫ (mapPresentation F s d).inv ≫ b
    simpa only [presentationInl, Category.assoc] using
      (show (presentationInl _ _ ≫ _) ≫ a = (presentationInl _ _ ≫ _) ≫ b by rw [e', hl])
  · have e := mapPresentation_inr F s d
    have e' : presentationInr (F.map s) (F.map d) ≫ (mapPresentation F s d).inv =
        F.map (presentationInr s d) := by rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change biprod.inr ≫ cokernel.π _ ≫ (mapPresentation F s d).inv ≫ a =
      biprod.inr ≫ cokernel.π _ ≫ (mapPresentation F s d).inv ≫ b
    simpa only [presentationInr, Category.assoc] using
      (show (presentationInr _ _ ≫ _) ≫ a = (presentationInr _ _ ≫ _) ≫ b by rw [e', hr])

private noncomputable def localPresentationChange (s : O ⟶ L) (t : O ⟶ N) (d : O ⟶ B)
    (g : F.obj L ≅ F.obj N) (h : F.obj B ⟶ F.obj N)
    (w : F.map s ≫ g.hom + F.map d ≫ h = F.map t) :
    F.obj (cokernel (biprod.lift s d)) ≅ F.obj (cokernel (biprod.lift t d)) :=
  mapPresentation F s d ≪≫ changePresentation (F.map s) (F.map t) (F.map d) g h w ≪≫
    (mapPresentation F t d).symm

private lemma localPresentationChange_inl (s : O ⟶ L) (t : O ⟶ N) (d : O ⟶ B)
    (g : F.obj L ≅ F.obj N) (h : F.obj B ⟶ F.obj N) (w) :
    F.map (presentationInl s d) ≫ (localPresentationChange F s t d g h w).hom =
      g.hom ≫ F.map (presentationInl t d) := by
  apply (cancel_mono (mapPresentation F t d).hom).mp
  rw [Category.assoc, Category.assoc, mapPresentation_inl]
  simp only [localPresentationChange, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, mapPresentation_inl]
  simp [presentationInl, changePresentation, triangularIso, triangular, Category.assoc,
    biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add]

private lemma localPresentationChange_inr (s : O ⟶ L) (t : O ⟶ N) (d : O ⟶ B)
    (g : F.obj L ≅ F.obj N) (h : F.obj B ⟶ F.obj N) (w) :
    F.map (presentationInr s d) ≫ (localPresentationChange F s t d g h w).hom =
      h ≫ F.map (presentationInl t d) + F.map (presentationInr t d) := by
  apply (cancel_mono (mapPresentation F t d).hom).mp
  rw [Preadditive.add_comp, Category.assoc h, mapPresentation_inl, mapPresentation_inr]
  simp only [localPresentationChange, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, mapPresentation_inr]
  simp [presentationInl, presentationInr, changePresentation, triangularIso, triangular,
    Category.assoc, biprod.lift_eq, Preadditive.add_comp, Preadditive.comp_add]
end PresentationComponents

private lemma restrict_additive {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] :
    (restrictFunctor f).Additive := by
  let F := restrictFunctor f
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F


private noncomputable def natConj {C : Type u} {E : Type*} [Category C] [Category E]
    {F G : C ⥤ E} (e : F ≅ G) {A B : C} (f : G.obj A ⟶ G.obj B) : F.obj A ⟶ F.obj B :=
  e.hom.app A ≫ f ≫ e.inv.app B

private lemma natConj_map {C : Type u} {E : Type*} [Category C] [Category E]
    {F G : C ⥤ E} (e : F ≅ G) {A B : C} (f : A ⟶ B) :
    natConj e (G.map f) = F.map f := by
  rw [natConj, ← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]

private lemma natConj_comp {C : Type u} {E : Type*} [Category C] [Category E]
    {F G : C ⥤ E} (e : F ≅ G) {A B Z : C} (a : G.obj A ⟶ G.obj B) (b : G.obj B ⟶ G.obj Z) :
    natConj e (a ≫ b) = natConj e a ≫ natConj e b := by
  simp [natConj, Category.assoc]

private lemma natConj_add {C : Type u} {E : Type*} [Category C] [Category E] [Preadditive E]
    {F G : C ⥤ E} (e : F ≅ G) {A B : C} (a b : G.obj A ⟶ G.obj B) :
    natConj e (a + b) = natConj e a + natConj e b := by
  simp only [natConj, Preadditive.add_comp, Preadditive.comp_add]

private lemma section_agree (f : Y ⟶ X) {L N : X.Modules}
    (s : structureModule X ⟶ L) (t : structureModule X ⟶ N)
    (φ : (Scheme.Modules.pullback f).obj L ⟶ (Scheme.Modules.pullback f).obj N)
    (w : (Scheme.Modules.pullback f).map s ≫ φ = (Scheme.Modules.pullback f).map t) :
    s ≫ divisorUnit f L ≫ (pushforward f).map φ = t ≫ divisorUnit f N := by
  let adj := pullbackPushforwardAdjunction f
  change s ≫ adj.unit.app L ≫ _ = t ≫ adj.unit.app N
  have hs : s ≫ adj.unit.app L =
      adj.unit.app (structureModule X) ≫ (pushforward f).map ((PB f).map s) :=
    adj.unit.naturality s
  rw [← Category.assoc, hs, Category.assoc]
  change adj.unit.app (structureModule X) ≫ (pushforward f).map ((PB f).map s) ≫
    (pushforward f).map φ = t ≫ adj.unit.app N
  rw [← Functor.map_comp, w]
  exact (adj.unit.naturality t).symm

private lemma annihilationThroughTwist (f : Y ⟶ X) (U : X.Opens) {N B : X.Modules}
    (b : B.restrict U.ι ≅ N.restrict U.ι) {A : U.toScheme.Modules}
    (a : A ⟶ N.restrict U.ι)
    (h : a ≫ (restrictFunctor U.ι).map (divisorUnit f N) = 0) :
    a ≫ b.inv ≫ divisorUnit (f ∣_ U) (B.restrict U.ι) = 0 := by
  have hh := (comp_localUnit_eq_zero_iff f U a).mpr h
  have e := (pullbackPushforwardAdjunction (f ∣_ U)).unit.naturality b.inv
  change b.inv ≫ divisorUnit (f ∣_ U) (B.restrict U.ι) =
    divisorUnit (f ∣_ U) (N.restrict U.ι) ≫ _ at e
  rw [e, ← Category.assoc a, hh, zero_comp]

private structure PresentationChart (D : CartierDivisor X) {L N : X.Modules}
    (s : structureModule X ⟶ L) (t : structureModule X ⟶ N)
    (φ : (Scheme.Modules.pullback D.ι).obj L ⟶ (Scheme.Modules.pullback D.ι).obj N)
    (U : X.Opens) where
  trivialB : D.twist.restrict U.ι ≅ structureModule U.toScheme
  trivialN : N.restrict U.ι ≅ structureModule U.toScheme
  g : L.restrict U.ι ≅ N.restrict U.ι
  h : D.twist.restrict U.ι ⟶ N.restrict U.ι
  lift_eq : g.hom ≫ (restrictFunctor U.ι).map (divisorUnit D.ι N) =
    (restrictFunctor U.ι).map (divisorUnit D.ι L ≫ (pushforward D.ι).map φ)
  section_eq : (restrictFunctor U.ι).map s ≫ g.hom +
    (restrictFunctor U.ι).map D.sectionMap ≫ h = (restrictFunctor U.ι).map t
  changeIso : (cokernel (biprod.lift s D.sectionMap)).restrict U.ι ≅ (cokernel (biprod.lift t D.sectionMap)).restrict U.ι
  inl_eq : (restrictFunctor U.ι).map (presentationInl s D.sectionMap) ≫ changeIso.hom =
    g.hom ≫ (restrictFunctor U.ι).map (presentationInl t D.sectionMap)
  inr_eq : (restrictFunctor U.ι).map (presentationInr s D.sectionMap) ≫ changeIso.hom =
    h ≫ (restrictFunctor U.ι).map (presentationInl t D.sectionMap) +
      (restrictFunctor U.ι).map (presentationInr t D.sectionMap)

set_option maxHeartbeats 800000 in
private lemma exists_presentationChart (D : CartierDivisor X) {L N : X.Modules}
    (hL : IsLineBundle L) (hN : IsLineBundle N)
    (s : structureModule X ⟶ L) (t : structureModule X ⟶ N)
    (φ : (Scheme.Modules.pullback D.ι).obj L ≅ (Scheme.Modules.pullback D.ι).obj N)
    (w : (Scheme.Modules.pullback D.ι).map s ≫ φ.hom = (Scheme.Modules.pullback D.ι).map t)
    (x : X) : ∃ U : X.Opens, x ∈ U ∧ Nonempty (PresentationChart D s t φ.hom U) := by
  obtain ⟨U, hx, b, n, g, hg⟩ := exists_trivializing_lift D hL hN φ x
  let R := restrictFunctor U.ι
  letI : R.Additive := restrict_additive U.ι
  let k := divisorUnit (D.ι ∣_ U) (D.twist.restrict U.ι)
  obtain ⟨wk, ⟨hi⟩⟩ := localZeroScheme D U
  have e : (R.map t - R.map s ≫ g.hom) ≫ R.map (divisorUnit D.ι N) = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hg, ← R.map_comp, ← R.map_comp,
      section_agree D.ι s t φ.hom w, R.map_comp, sub_self]
  obtain ⟨h, hh⟩ := exists_local_correction (restrictUnitIso U.ι) (b ≪≫ n.symm)
    (R.map s) (R.map t) (R.map D.sectionMap) g.hom k (w := wk) hi
    (annihilationThroughTwist D.ι U (b ≪≫ n.symm) _ e)
  exact ⟨U, hx, ⟨⟨b, n, g, h, hg, hh, localPresentationChange R s t D.sectionMap g h hh,
    localPresentationChange_inl R s t D.sectionMap g h hh,
    localPresentationChange_inr R s t D.sectionMap g h hh⟩⟩⟩

set_option maxRecDepth 3500 in
set_option maxHeartbeats 900000 in
private noncomputable def PresentationChart.refine {D : CartierDivisor X} {L N : X.Modules}
    {s : structureModule X ⟶ L} {t : structureModule X ⟶ N}
    {φ : (Scheme.Modules.pullback D.ι).obj L ⟶ (Scheme.Modules.pullback D.ι).obj N}
    {U V : X.Opens} (a : PresentationChart D s t φ U) (h : V ≤ U) :
    PresentationChart D s t φ V := by
  let R := restrictFunctor U.ι
  letI : R.Additive := restrict_additive U.ι
  let K := restrictFunctor (X.homOfLE h)
  letI : K.Additive := restrict_additive (X.homOfLE h)
  let e := restrictionComp U V h
  let g := isoConj (e.app L) (e.app N) (K.mapIso a.g)
  let z := natConj e (K.map a.h)
  let c := isoConj (e.app (cokernel (biprod.lift s D.sectionMap))) (e.app (cokernel (biprod.lift t D.sectionMap))) (K.mapIso a.changeIso)
  have mapC {A B : X.Modules} (m : A ⟶ B) :
      natConj e (K.map ((restrictFunctor U.ι).map m)) = (restrictFunctor V.ι).map m :=
    natConj_map e m
  refine ⟨shrinkLineTriv h a.trivialB, shrinkLineTriv h a.trivialN, g, z, ?_, ?_, c, ?_, ?_⟩
  · have he := refineLiftEquation D.ι h φ a.g.hom a.lift_eq
    change (e.hom.app L ≫ K.map a.g.hom ≫ e.inv.app N) ≫ _ = _
    simpa only [Category.assoc] using he
  · have he := congrArg (fun v ↦ natConj e (K.map v)) a.section_eq
    simp only [Functor.map_add, Functor.map_comp, natConj_add, natConj_comp, mapC] at he
    exact he
  · have he := congrArg (fun v ↦ natConj e (K.map v)) a.inl_eq
    simp only [Functor.map_comp, natConj_comp, mapC] at he
    exact he
  · have he := congrArg (fun v ↦ natConj e (K.map v)) a.inr_eq
    simp only [Functor.map_add, Functor.map_comp, natConj_add, natConj_comp, mapC] at he
    exact he

set_option maxHeartbeats 800000 in
private lemma PresentationChart.compare {D : CartierDivisor X} {L N : X.Modules}
    {s : structureModule X ⟶ L} {t : structureModule X ⟶ N}
    {φ : (Scheme.Modules.pullback D.ι).obj L ⟶ (Scheme.Modules.pullback D.ι).obj N}
    {U : X.Opens} (a b : PresentationChart D s t φ U) :
    ∃ r : Γ(U.toScheme, ⊤)ˣ, b.changeIso.hom =
      a.changeIso.hom ≫ scale r ((cokernel (biprod.lift t D.sectionMap)).restrict U.ι) := by
  let R := restrictFunctor U.ι
  letI : R.Additive := restrict_additive U.ι
  let k := divisorUnit (D.ι ∣_ U) (D.twist.restrict U.ι)
  obtain ⟨wk, ⟨hi⟩⟩ := localZeroScheme D U
  haveI : Mono (R.map D.sectionMap) := mono_of_isLimit_fork hi
  have he : (b.g.hom - a.g.hom) ≫ R.map (divisorUnit D.ι N) = 0 := by
    rw [Preadditive.sub_comp, a.lift_eq, b.lift_eq, sub_self]
  obtain ⟨r, z, hg, hh, hz⟩ := presentationChangeData (restrictUnitIso U.ι) a.trivialB a.trivialN
    (R.map s) (R.map t) (R.map D.sectionMap) a.g b.g a.h b.h a.section_eq b.section_eq k
    (hk := wk) hi (annihilationThroughTwist D.ι U _ _ he)
  refine ⟨r, presentation_hom_ext R s D.sectionMap ?_ ?_⟩
  · change (restrictFunctor U.ι).map (presentationInl s D.sectionMap) ≫ b.changeIso.hom =
      (restrictFunctor U.ι).map (presentationInl s D.sectionMap) ≫ a.changeIso.hom ≫ scale r _
    rw [b.inl_eq, ← Category.assoc, a.inl_eq, Category.assoc, ← scale_naturality, ← Category.assoc, hg]
  · let l := R.map (presentationInl t D.sectionMap)
    let m := R.map (presentationInr t D.sectionMap)
    have rel : R.map t ≫ l + R.map D.sectionMap ≫ m = 0 := by
      have he' := congrArg R.map (presentation_relation t D.sectionMap)
      simpa only [Functor.map_add, Functor.map_comp, Functor.map_zero] using he'
    have hl : R.map t ≫ l = -(R.map D.sectionMap ≫ m) := eq_neg_of_add_eq_zero_left rel
    change (restrictFunctor U.ι).map (presentationInr s D.sectionMap) ≫ b.changeIso.hom =
      (restrictFunctor U.ι).map (presentationInr s D.sectionMap) ≫ a.changeIso.hom ≫ scale r _
    rw [b.inr_eq, ← Category.assoc, a.inr_eq]
    change b.h ≫ l + m = (a.h ≫ l + m) ≫ scale r _
    rw [hh, Preadditive.add_comp, Preadditive.add_comp, Category.assoc z, hl, Preadditive.comp_neg,
      ← Category.assoc z, hz, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      scale_naturality r l, scale_naturality r m, ← Category.assoc]
    abel

private def PointRepresents {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    (p : projectivePoints f M) {B : T.Modules} (a : (PB f).obj M ⟶ B) : Prop :=
  ∃ q : LineQuotient ((PB f).obj M), (⟦q⟧ : projectivePoints f M) = p ∧
    ∃ e : q.line ≅ B, q.hom ≫ e.hom = a

private lemma PointRepresents.mk {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    (q : LineQuotient ((PB f).obj M)) : PointRepresents (⟦q⟧ : projectivePoints f M) q.hom :=
  ⟨q, rfl, Iso.refl _, Category.comp_id _⟩

private lemma PointRepresents.postcomp {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    {p : projectivePoints f M} {B C : T.Modules} {a : (PB f).obj M ⟶ B}
    (h : PointRepresents p a) (i : B ≅ C) : PointRepresents p (a ≫ i.hom) := by
  obtain ⟨q, hq, e, he⟩ := h
  exact ⟨q, hq, e ≪≫ i, by rw [Iso.trans_hom, ← Category.assoc, he]⟩

private lemma PointRepresents.pull {S T X : Scheme.{u}} {f : T ⟶ X} {g : S ⟶ T}
    {fg : S ⟶ X} (w : g ≫ f = fg) {M : X.Modules}
    {p : projectivePoints f M} {B : T.Modules} {a : (PB f).obj M ⟶ B}
    (h : PointRepresents p a) :
    PointRepresents (pullbackPoint w M p) (reindexHom w a) := by
  obtain ⟨q, rfl, e, rfl⟩ := h
  refine ⟨(q.pullback g).precompose ((pbComp w).app M), rfl, (PB g).mapIso e, ?_⟩
  change ((pbComp w).hom.app M ≫ (PB g).map q.hom) ≫ (PB g).map e.hom =
    (pbComp w).hom.app M ≫ (PB g).map (q.hom ≫ e.hom)
  rw [Functor.map_comp, Category.assoc]

private lemma PointRepresents.iso {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    {p : projectivePoints f M} {B C : T.Modules} {a : (PB f).obj M ⟶ B}
    {b : (PB f).obj M ⟶ C} (ha : PointRepresents p a) (hb : PointRepresents p b) :
    ∃ e : B ≅ C, a ≫ e.hom = b := by
  obtain ⟨q, hq, e, rfl⟩ := ha
  obtain ⟨r, hr, i, rfl⟩ := hb
  obtain ⟨d, hd⟩ := Quotient.exact (hq.trans hr.symm)
  refine ⟨e.symm ≪≫ d ≪≫ i, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, hd]

private lemma PointRepresents.unique {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    {p q : projectivePoints f M} {B : T.Modules} {a : (PB f).obj M ⟶ B}
    (hp : PointRepresents p a) (hq : PointRepresents q a) : p = q := by
  obtain ⟨P, rfl, e, h⟩ := hp
  obtain ⟨Q, rfl, i, h'⟩ := hq
  exact Quotient.sound ⟨e ≪≫ i.symm, by
    rw [Iso.trans_hom, ← Category.assoc, h, ← h', Category.assoc]
    simp⟩

private noncomputable def openCompare {T X : Scheme.{u}} (f : T ⟶ X) (U : T.Opens) (M : X.Modules) :
    (PB (U.ι ≫ f)).obj M ≅ (restrictFunctor U.ι).obj ((PB f).obj M) :=
  (pbComp (rfl : U.ι ≫ f = U.ι ≫ f)).app M ≪≫
    ((restrictFunctorIsoPullback U.ι).app ((PB f).obj M)).symm

private lemma represents_restrict {T X : Scheme.{u}} {f : T ⟶ X} {U : T.Opens} {M : X.Modules}
    {p : projectivePoints (U.ι ≫ f) M} {B : T.Modules} (a : (PB f).obj M ⟶ B) :
    PointRepresents p (reindexHom (rfl : U.ι ≫ f = U.ι ≫ f) a) ↔
    PointRepresents p ((openCompare f U M).hom ≫ (restrictFunctor U.ι).map a) := by
  let e := restrictFunctorIsoPullback U.ι
  have he : ((openCompare f U M).hom ≫ (restrictFunctor U.ι).map a) ≫ e.hom.app B =
      reindexHom (rfl : U.ι ≫ f = U.ι ≫ f) a := by
    simp only [openCompare, reindexHom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    change (pbComp (rfl : U.ι ≫ f = U.ι ≫ f)).hom.app M ≫ e.inv.app ((PB f).obj M) ≫
      (restrictFunctor U.ι).map a ≫ e.hom.app B = _
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  constructor
  · intro h
    have h' := h.postcomp (e.app B).symm
    change PointRepresents p (reindexHom (rfl : U.ι ≫ f = U.ι ≫ f) a ≫ e.inv.app B) at h'
    rw [← he, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h'
    exact h'
  · intro h
    have h' := h.postcomp (e.app B)
    change PointRepresents p (((openCompare f U M).hom ≫ (restrictFunctor U.ι).map a) ≫
      e.hom.app B) at h'
    rwa [he] at h' 

private lemma represents_refine {T X : Scheme.{u}} {f : T ⟶ X} {U V : T.Opens} (h : V ≤ U)
    {M : X.Modules} {p : projectivePoints (U.ι ≫ f) M} {B : T.Modules} {a : (PB f).obj M ⟶ B}
    (hp : PointRepresents p ((openCompare f U M).hom ≫ (restrictFunctor U.ι).map a)) :
    PointRepresents (pullbackPoint (by rw [← Category.assoc, T.homOfLE_ι h] :
      T.homOfLE h ≫ (U.ι ≫ f) = V.ι ≫ f) M p)
      ((openCompare f V M).hom ≫ (restrictFunctor V.ι).map a) := by
  let w : T.homOfLE h ≫ (U.ι ≫ f) = V.ι ≫ f := by rw [← Category.assoc, T.homOfLE_ι h]
  have hp' := ((represents_restrict a).mpr hp).pull w
  have hh := hp'.postcomp ((pbComp (T.homOfLE_ι h)).app B).symm
  change PointRepresents (pullbackPoint w M p)
    (reindexHom w (reindexHom (rfl : U.ι ≫ f = U.ι ≫ f) a) ≫
      (pbComp (T.homOfLE_ι h)).inv.app B) at hh
  rw [reindexHom_comp rfl (T.homOfLE_ι h) w rfl] at hh
  exact (represents_restrict a).mp hh

private lemma represents_adj {T X : Scheme.{u}} (f : T ⟶ X) (U : T.Opens) (M : X.Modules)
    (q : LineQuotient ((restrictFunctor U.ι).obj ((PB f).obj M))) :
    PointRepresents (precomposePoint (openCompare f U M) ⟦q⟧)
      ((openCompare f U M).hom ≫ (restrictFunctor U.ι).map (adjointOnOpen q.hom)) := by
  let adj := restrictAdjunction U.ι
  let e := asIso (adj.counit.app q.line)
  refine ⟨q.precompose (openCompare f U M), rfl, e.symm, ?_⟩
  have hh : (restrictFunctor U.ι).map (adjointOnOpen q.hom) ≫ e.hom = q.hom :=
    (adj.homEquiv_counit _ _ (adjointOnOpen q.hom)).symm.trans ((adj.homEquiv _ _).symm_apply_apply q.hom)
  change ((openCompare f U M).hom ≫ q.hom) ≫ e.inv = _
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, hh]

private lemma same_local_section_kernel {T X : Scheme.{u}} (f : T ⟶ X) (U : T.Opens) (M : X.Modules)
    {B C : T.Modules} {a : (PB f).obj M ⟶ B} {b : (PB f).obj M ⟶ C}
    {p : projectivePoints (U.ι ≫ f) M}
    (ha : PointRepresents p ((openCompare f U M).hom ≫ (restrictFunctor U.ι).map a))
    (hb : PointRepresents p ((openCompare f U M).hom ≫ (restrictFunctor U.ι).map b))
    (V : T.Opens) (hV : V ≤ U) (z : Γ((PB f).obj M,V)) :
    a.app V z = 0 ↔ b.app V z = 0 := by
  obtain ⟨e, he⟩ := ha.iso hb
  have hh : (restrictFunctor U.ι).map a ≫ e.hom = (restrictFunctor U.ι).map b := by
    apply (cancel_epi (openCompare f U M).hom).mp
    rw [← Category.assoc, he]
  have aux (W : U.toScheme.Opens) (z : Γ((PB f).obj M,U.ι ''ᵁ W)) :
      a.app (U.ι ''ᵁ W) z = 0 ↔ b.app (U.ι ''ᵁ W) z = 0 := by
    have eW := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (show IsIso e.hom from inferInstance)) W
    have eq := ConcreteCategory.congr_hom (congrArg (fun g ↦ Scheme.Modules.Hom.app g W) hh) z
    change e.hom.app W (a.app (U.ι ''ᵁ W) z) = b.app (U.ι ''ᵁ W) z at eq
    rw [← eq]
    exact ⟨fun h ↦ h ▸ AddMonoidHom.map_zero _, fun h ↦
      (ConcreteCategory.bijective_of_isIso (e.hom.app W)).1
        (h.trans (AddMonoidHom.map_zero _).symm)⟩
  have hV' := image_preimage_of_le U V hV
  generalize U.ι ⁻¹ᵁ V = W at hV'
  subst V
  exact aux W z

private lemma local_point_ext {T X : Scheme.{u}} (f : T ⟶ X) (M : X.Modules) {I : Type u}
    (U : I → T.Opens) (cover : ∀ x : T, ∃ i, x ∈ U i) (p q : projectivePoints f M)
    (he : ∀ i, pullbackPoint (rfl : (U i).ι ≫ f = (U i).ι ≫ f) M p =
      pullbackPoint (rfl : (U i).ι ≫ f = (U i).ι ≫ f) M q) : p = q := by
  revert he
  refine Quotient.inductionOn₂ p q (fun a b he ↦ Quotient.sound (local_kernel_ext U cover a b ?_))
  intro i V hV z
  let w : (U i).ι ≫ f = (U i).ι ≫ f := rfl
  have ha := (represents_restrict a.hom).mp ((PointRepresents.mk a).pull w)
  have hb := (represents_restrict b.hom).mp ((PointRepresents.mk b).pull w)
  exact same_local_section_kernel f (U i) M ha (he i ▸ hb) V hV z

private lemma glue_local_points {T X : Scheme.{u}} (f : T ⟶ X) (M : X.Modules) {I : Type u}
    (U : I → T.Opens) (cover : ∀ x : T, ∃ i, x ∈ U i)
    (p : ∀ i, projectivePoints ((U i).ι ≫ f) M)
    (agree : ∀ i j (V : T.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
      pullbackPoint (show T.homOfLE hi ≫ ((U i).ι ≫ f) = V.ι ≫ f by
        rw [← Category.assoc, T.homOfLE_ι hi]) M (p i) =
      pullbackPoint (show T.homOfLE hj ≫ ((U j).ι ≫ f) = V.ι ≫ f by
        rw [← Category.assoc, T.homOfLE_ι hj]) M (p j)) :
    ∃! q : projectivePoints f M,
      ∀ i, pullbackPoint (rfl : (U i).ι ≫ f = (U i).ι ≫ f) M q = p i := by
  classical
  have ex (i : I) : ∃ q : LineQuotient ((restrictFunctor (U i).ι).obj ((PB f).obj M)),
      precomposePoint (openCompare f (U i) M) ⟦q⟧ = p i := by
    have hs := (precomposePointEquiv (openCompare f (U i) M).symm).surjective (p i)
    obtain ⟨q, hq⟩ := hs
    obtain ⟨q, rfl⟩ := Quotient.exists_rep q
    exact ⟨q, hq⟩
  choose q hq using ex
  have reps (i : I) := represents_adj f (U i) M (q i)
  simp only [hq] at reps
  obtain ⟨r, hr⟩ := glueLineQuotients U cover q (fun i j V hi hj z ↦ by
    have ha := represents_refine hi (reps i)
    have hb := represents_refine hj (reps j)
    have he := agree i j V hi hj
    rw [← he] at hb
    exact same_local_section_kernel f V M ha hb V le_rfl z)
  have eq (i : I) : pullbackPoint (rfl : (U i).ι ≫ f = (U i).ι ≫ f) M
      (⟦r⟧ : projectivePoints f M) = p i := by
    obtain ⟨e, he⟩ := hr i
    let w : (U i).ι ≫ f = (U i).ι ≫ f := rfl
    have ha := ((represents_restrict r.hom).mp ((PointRepresents.mk r).pull w)).postcomp e
    rw [Category.assoc, he] at ha
    apply ha.unique
    rw [← hq]
    exact PointRepresents.mk ((q i).precompose (openCompare f (U i) M))
  exact ⟨⟦r⟧, eq, fun t ht ↦ local_point_ext f M U cover t ⟦r⟧ (fun i ↦ (ht i).trans (eq i).symm)⟩

private lemma pullbackPoint_conj {S T X : Scheme.{u}} {f : T ⟶ X} {g : S ⟶ T}
    {fg : S ⟶ X} (w : g ≫ f = fg) {M N : X.Modules}
    (e : (PB f).obj M ≅ (PB f).obj N) (p : projectivePoints f N) :
    pullbackPoint w M (precomposePoint e p) =
    precomposePoint (conjPB w e) (pullbackPoint w N p) := by
  refine Quotient.inductionOn p (fun q ↦ Quotient.sound ⟨Iso.refl _, ?_⟩)
  change ((pbComp w).hom.app M ≫ (PB g).map (e.hom ≫ q.hom)) ≫ 𝟙 _ =
    (conjPB w e).hom ≫ (pbComp w).hom.app N ≫ (PB g).map q.hom
  simp [conjPB, isoConj, Functor.map_comp, Category.assoc]


private lemma over_open {S T X : Scheme.{u}} {f : T ⟶ X} {g : S ⟶ T} {fg : S ⟶ X}
    (w : g ≫ f = fg) (U : X.Opens) : fg ⁻¹ᵁ U ≤ g ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  subst fg
  exact le_rfl

private structure LocalProjectiveEquiv {X : Scheme.{u}} {I : Type u} (U : I → X.Opens)
    (M N : X.Modules) where
  equiv : ∀ {T : Scheme.{u}} {f : T ⟶ X} (i : I) {j : T ⟶ (U i).toScheme},
    j ≫ (U i).ι = f → projectivePoints f M ≃ projectivePoints f N
  natural : ∀ {T S : Scheme.{u}} {f : T ⟶ X} {fg : S ⟶ X} (i : I)
      {j : T ⟶ (U i).toScheme} (a : j ≫ (U i).ι = f) {g : S ⟶ T}
      (b : g ≫ f = fg) (p : projectivePoints f M),
    pullbackPoint b N (equiv i a p) =
      equiv i (show (g ≫ j) ≫ (U i).ι = fg by rw [Category.assoc, a, b]) (pullbackPoint b M p)
  agree : ∀ {T : Scheme.{u}} {f : T ⟶ X} (i k : I)
      {j : T ⟶ (U i).toScheme} {l : T ⟶ (U k).toScheme}
      (a : j ≫ (U i).ι = f) (b : l ≫ (U k).ι = f),
    equiv i a = equiv k b

private noncomputable def LocalProjectiveEquiv.symm {X : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} {M N : X.Modules} (e : LocalProjectiveEquiv U M N) :
    LocalProjectiveEquiv U N M where
  equiv := by
    intro T f i j a
    exact (e.equiv i a).symm
  natural := by
    intro T S f fg i j a g b p
    let d : (g ≫ j) ≫ (U i).ι = fg := by rw [Category.assoc, a, b]
    change pullbackPoint b M ((e.equiv i a).symm p) =
      (e.equiv i d).symm (pullbackPoint b N p)
    apply (e.equiv i d).injective
    rw [Equiv.apply_symm_apply, ← e.natural i a b, Equiv.apply_symm_apply]
  agree := by
    intro T f i k j l a b
    exact congrArg Equiv.symm (e.agree i k a b)

private lemma local_global_exists {X T : Scheme.{u}} {I : Type u} {U : I → X.Opens}
    {M N : X.Modules} (e : LocalProjectiveEquiv U M N) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (f : T ⟶ X) (p : projectivePoints f M) :
    ∃ q : projectivePoints f N, ∀ i,
      pullbackPoint (rfl : (f ⁻¹ᵁ U i).ι ≫ f = (f ⁻¹ᵁ U i).ι ≫ f) N q =
        e.equiv i (f.resLE_comp_ι (le_rfl : f ⁻¹ᵁ U i ≤ f ⁻¹ᵁ U i))
          (pullbackPoint (rfl : (f ⁻¹ᵁ U i).ι ≫ f = (f ⁻¹ᵁ U i).ι ≫ f) M p) := by
  let V (i : I) := f ⁻¹ᵁ U i
  let a (i : I) : f.resLE (U i) (V i) le_rfl ≫ (U i).ι = (V i).ι ≫ f := f.resLE_comp_ι _
  let q (i : I) : projectivePoints ((V i).ι ≫ f) N := e.equiv i (a i) (pullbackPoint rfl M p)
  obtain ⟨r, hr, _⟩ := glue_local_points f N V (fun x ↦ cover (f x)) q (fun i k W hi hk ↦ by
    let b : T.homOfLE hi ≫ ((V i).ι ≫ f) = W.ι ≫ f := by rw [← Category.assoc, T.homOfLE_ι hi]
    let c : T.homOfLE hk ≫ ((V k).ι ≫ f) = W.ι ≫ f := by rw [← Category.assoc, T.homOfLE_ι hk]
    change pullbackPoint b N (q i) = pullbackPoint c N (q k)
    unfold q
    rw [e.natural i (a i) b, e.natural k (a k) c]
    rw [pullbackPoint_comp rfl (T.homOfLE_ι hi) b rfl,
      pullbackPoint_comp rfl (T.homOfLE_ι hk) c rfl, e.agree i k])
  exact ⟨r, hr⟩

private noncomputable def LocalProjectiveEquiv.globalMap {X T : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} {M N : X.Modules} (e : LocalProjectiveEquiv U M N)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (f : T ⟶ X) (p : projectivePoints f M) :
    projectivePoints f N := (local_global_exists e cover f p).choose

private lemma LocalProjectiveEquiv.globalMap_local {X T : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} {M N : X.Modules} (e : LocalProjectiveEquiv U M N)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (f : T ⟶ X) (p : projectivePoints f M) (i : I) :
    pullbackPoint (rfl : (f ⁻¹ᵁ U i).ι ≫ f = (f ⁻¹ᵁ U i).ι ≫ f) N (e.globalMap cover f p) =
      e.equiv i (f.resLE_comp_ι (le_rfl : f ⁻¹ᵁ U i ≤ f ⁻¹ᵁ U i))
        (pullbackPoint (rfl : (f ⁻¹ᵁ U i).ι ≫ f = (f ⁻¹ᵁ U i).ι ≫ f) M p) :=
  (local_global_exists e cover f p).choose_spec i

private lemma LocalProjectiveEquiv.globalMap_inv {X T : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} {M N : X.Modules} (e : LocalProjectiveEquiv U M N)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (f : T ⟶ X) (p : projectivePoints f M) :
    e.symm.globalMap cover f (e.globalMap cover f p) = p := by
  apply local_point_ext f M (fun i ↦ f ⁻¹ᵁ U i) (fun x ↦ cover (f x))
  intro i
  rw [e.symm.globalMap_local, e.globalMap_local]
  change (e.equiv i (f.resLE_comp_ι (le_rfl : f ⁻¹ᵁ U i ≤ f ⁻¹ᵁ U i))).symm
    (e.equiv i (f.resLE_comp_ι (le_rfl : f ⁻¹ᵁ U i ≤ f ⁻¹ᵁ U i)) _) = _
  simp only [Equiv.symm_apply_apply]

private lemma LocalProjectiveEquiv.globalMap_natural {X S T : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} {M N : X.Modules} (e : LocalProjectiveEquiv U M N)
    (cover : ∀ x : X, ∃ i, x ∈ U i) {f : T ⟶ X} {fg : S ⟶ X}
    {g : S ⟶ T} (b : g ≫ f = fg) (p : projectivePoints f M) :
    e.globalMap cover fg (pullbackPoint b M p) = pullbackPoint b N (e.globalMap cover f p) := by
  apply local_point_ext fg N (fun i ↦ fg ⁻¹ᵁ U i) (fun x ↦ cover (fg x))
  intro i
  let V := f ⁻¹ᵁ U i
  let W := fg ⁻¹ᵁ U i
  let k := g.resLE V W (over_open b (U i))
  have hk : k ≫ V.ι = W.ι ≫ g := g.resLE_comp_ι _
  let d : k ≫ (V.ι ≫ f) = W.ι ≫ fg := by rw [← Category.assoc, hk, Category.assoc, b]
  let a : f.resLE (U i) V le_rfl ≫ (U i).ι = V.ι ≫ f := f.resLE_comp_ι _
  have pe (A : X.Modules) (q : projectivePoints f A) :
      pullbackPoint (rfl : W.ι ≫ fg = W.ι ≫ fg) A (pullbackPoint b A q) =
      pullbackPoint d A (pullbackPoint (rfl : V.ι ≫ f = V.ι ≫ f) A q) := by
    rw [pullbackPoint_comp b rfl rfl (by rw [Category.assoc, b]),
      pullbackPoint_comp rfl hk d (by rw [Category.assoc, b])]
  rw [e.globalMap_local, pe M p, pe N, e.globalMap_local, e.natural i a d]
  rw [e.agree i i]

private noncomputable def LocalProjectiveEquiv.toProjectiveIso {X : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} {M N : X.Modules} (e : LocalProjectiveEquiv U M N)
    (cover : ∀ x : X, ∃ i, x ∈ U i) : ProjectiveIso M N where
  equiv f :=
    { toFun := e.globalMap cover f
      invFun := e.symm.globalMap cover f
      left_inv := e.globalMap_inv cover f
      right_inv := by
        intro q
        apply local_point_ext f N (fun i ↦ f ⁻¹ᵁ U i) (fun x ↦ cover (f x))
        intro i
        rw [e.globalMap_local, e.symm.globalMap_local]
        change (e.equiv i (f.resLE_comp_ι (le_rfl : f ⁻¹ᵁ U i ≤ f ⁻¹ᵁ U i)))
          ((e.equiv i (f.resLE_comp_ι (le_rfl : f ⁻¹ᵁ U i ≤ f ⁻¹ᵁ U i))).symm _) = _
        simp only [Equiv.apply_symm_apply] }
  naturality w p := e.globalMap_natural cover w p


private noncomputable def chartIso {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ N.restrict U.ι) : (PB U.ι).obj M ≅ (PB U.ι).obj N :=
  let r := restrictFunctorIsoPullback U.ι
  isoConj (r.app M).symm (r.app N).symm e

private lemma chartIso_refine {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
    (h : V ≤ U) (e : M.restrict U.ι ≅ N.restrict U.ι) :
    chartIso (isoConj ((restrictionComp U V h).app M) ((restrictionComp U V h).app N)
      ((restrictFunctor (X.homOfLE h)).mapIso e)) =
    conjPB (X.homOfLE_ι h) (chartIso e) := by
  let k := X.homOfLE h
  let r := restrictFunctorIsoPullback k
  let b := pbComp (X.homOfLE_ι h)
  let a := restrictFunctorIsoPullback U.ι
  have ce (A : X.Modules) : ((restrictFunctorIsoPullback V.ι).app A).symm ≪≫
      (restrictionComp U V h).app A =
    b.app A ≪≫ (PB k).mapIso (a.app A).symm ≪≫ (r.app (A.restrict U.ι)).symm := by
    apply Iso.ext
    simp [restrictionComp, b, a, r, k, Category.assoc]
  have ne : isoConj (r.app (M.restrict U.ι)).symm (r.app (N.restrict U.ι)).symm
      ((restrictFunctor k).mapIso e) = (PB k).mapIso e := by
    apply Iso.ext
    exact natConj_map r.symm e.hom
  unfold chartIso conjPB
  rw [isoConj_trans, ce M, ce N, isoConj_map, isoConj_trans]
  have aux := isoConj_trans
    (b.app M ≪≫ (PB k).mapIso (a.app M).symm)
    (b.app N ≪≫ (PB k).mapIso (a.app N).symm)
    (r.app (M.restrict U.ι)).symm (r.app (N.restrict U.ι)).symm
    ((restrictFunctor k).mapIso e)
  rw [ne] at aux
  simpa only [Iso.trans_assoc] using aux.symm

private noncomputable def chartAt {T X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    {j : T ⟶ U.toScheme} {f : T ⟶ X} (w : j ≫ U.ι = f)
    (e : M.restrict U.ι ≅ N.restrict U.ι) : (PB f).obj M ≅ (PB f).obj N :=
  conjPB w (chartIso e)

private lemma chartAt_refine {T X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
    (h : V ≤ U) {j : T ⟶ V.toScheme} {f : T ⟶ X} (w : j ≫ V.ι = f)
    (e : M.restrict U.ι ≅ N.restrict U.ι) :
    chartAt w (isoConj ((restrictionComp U V h).app M) ((restrictionComp U V h).app N)
      ((restrictFunctor (X.homOfLE h)).mapIso e)) =
    chartAt (show (j ≫ X.homOfLE h) ≫ U.ι = f by
      rw [Category.assoc, X.homOfLE_ι h, w]) e := by
  unfold chartAt
  rw [chartIso_refine]
  exact conjPB_comp (X.homOfLE_ι h) rfl w _ _

private lemma chartAt_pull {S T X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    {j : T ⟶ U.toScheme} {f : T ⟶ X} (w : j ≫ U.ι = f) {g : S ⟶ T} {fg : S ⟶ X}
    (b : g ≫ f = fg) (e : M.restrict U.ι ≅ N.restrict U.ι) :
    conjPB b (chartAt w e) =
      chartAt (show (g ≫ j) ≫ U.ι = fg by rw [Category.assoc, w, b]) e :=
  conjPB_comp w rfl b _ _

private lemma chartAt_scale {T X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    {j : T ⟶ U.toScheme} {f : T ⟶ X} (w : j ≫ U.ι = f)
    (a b : M.restrict U.ι ≅ N.restrict U.ι) (r : Γ(U.toScheme, ⊤)ˣ)
    (he : b.hom = a.hom ≫ scale r (N.restrict U.ι)) :
    precomposePoint (chartAt w b) = precomposePoint (chartAt w a) := by
  let r' := Units.map j.appTop.hom.toMonoidHom r
  funext p
  refine Quotient.inductionOn p (fun q ↦ ?_)
  symm
  apply Quotient.sound
  use scaleUnitIso r' q.line
  have eq : (chartAt w b).hom = (chartAt w a).hom ≫ scale r' ((PB f).obj N) := by
    simp only [chartAt, conjPB, chartIso, isoConj, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, he, Functor.mapIso_hom, Functor.map_comp, pullback_scale]
    simp only [← scale_naturality (j.appTop r), Category.assoc, r']
    simp only [scale_naturality (j.appTop r), Category.assoc]
    rfl
  change ((chartAt w a).hom ≫ q.hom) ≫ scale r' q.line = (chartAt w b).hom ≫ q.hom
  rw [eq, Category.assoc, Category.assoc, scale_naturality]

private lemma chartAt_equiv_agree {T X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    {j : T ⟶ U.toScheme} {f : T ⟶ X} (w : j ≫ U.ι = f)
    (a b : M.restrict U.ι ≅ N.restrict U.ι) (r : Γ(U.toScheme, ⊤)ˣ)
    (he : b.hom = a.hom ≫ scale r (N.restrict U.ι)) :
    precomposePointEquiv (chartAt w b).symm = precomposePointEquiv (chartAt w a).symm :=
  Equiv.ext (congrFun (chartAt_scale w a b r he))

private lemma chartAt_congr {T X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    {j k : T ⟶ U.toScheme} {f : T ⟶ X} (w : j ≫ U.ι = f) (w' : k ≫ U.ι = f)
    (h : j = k) (e : M.restrict U.ι ≅ N.restrict U.ι) :
    chartAt w e = chartAt w' e := by
  subst k
  rfl

set_option maxRecDepth 3500 in
set_option maxHeartbeats 900000 in
private noncomputable def atlasOfCharts {X : Scheme.{u}} {D : CartierDivisor X} {L N : X.Modules}
    {s : structureModule X ⟶ L} {t : structureModule X ⟶ N}
    {φ : (PB D.ι).obj L ⟶ (PB D.ι).obj N} {I : Type u} {U : I → X.Opens}
    (a : ∀ i, PresentationChart D s t φ (U i)) :
    LocalProjectiveEquiv U (presentedModule D t) (presentedModule D s) where
  equiv := by
    intro T f i j w
    exact precomposePointEquiv (chartAt w (a i).changeIso).symm
  natural := by
    intro T S f fg i j w g b p
    exact (pullbackPoint_conj b (chartAt w (a i).changeIso) p).trans
      (congrArg (fun v ↦ precomposePoint v (pullbackPoint b (presentedModule D t) p))
        (chartAt_pull w b (a i).changeIso))
  agree := by
    intro T f i k j l w w'
    let V := U i ⊓ U k
    have hj : Set.range f ⊆ Set.range V.ι := by
      rintro x ⟨y, rfl⟩
      have hi' : f y ∈ U i := by rw [← w, Scheme.Hom.comp_apply]; exact (j y).property
      have hk' : f y ∈ U k := by rw [← w', Scheme.Hom.comp_apply]; exact (l y).property
      exact ⟨⟨f y, hi', hk'⟩, rfl⟩
    let g := IsOpenImmersion.lift V.ι f hj
    have hg : g ≫ V.ι = f := IsOpenImmersion.lift_fac _ _ _
    have hi : V ≤ U i := inf_le_left
    have hk : V ≤ U k := inf_le_right
    have eqj : g ≫ X.homOfLE hi = j := by
      apply (cancel_mono (U i).ι).mp
      rw [Category.assoc, X.homOfLE_ι hi, hg, w]
    have eql : g ≫ X.homOfLE hk = l := by
      apply (cancel_mono (U k).ι).mp
      rw [Category.assoc, X.homOfLE_ι hk, hg, w']
    obtain ⟨r, hr⟩ := ((a i).refine hi).compare ((a k).refine hk)
    have e := (chartAt_equiv_agree hg ((a i).refine hi).changeIso ((a k).refine hk).changeIso r hr).symm
    have ei : chartAt hg ((a i).refine hi).changeIso = chartAt w (a i).changeIso := by
      have ex := chartAt_refine hi hg (a i).changeIso
      change chartAt hg ((a i).refine hi).changeIso = _ at ex
      exact ex.trans (chartAt_congr _ w eqj _)
    have ek : chartAt hg ((a k).refine hk).changeIso = chartAt w' (a k).changeIso := by
      have ex := chartAt_refine hk hg (a k).changeIso
      change chartAt hg ((a k).refine hk).changeIso = _ at ex
      exact ex.trans (chartAt_congr _ w' eql _)
    rw [← ei, ← ek]
    exact e

end OMA.Mo377232

open OMA.Mo377232 in
theorem OMA.solution : type_of% @OMA.S_mo_377232.main := by
  intro X D L N hL hN s t φ w
  classical
  choose U hU a using exists_presentationChart D hL hN s t φ w
  let e := atlasOfCharts (fun x ↦ Classical.choice (a x))
  exact ⟨e.symm.toProjectiveIso (fun x ↦ ⟨x, hU x⟩)⟩
