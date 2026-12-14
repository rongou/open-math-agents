import OMAStatements.S_mo_266355

/-
Crux. For every finite field k, there is a finite-term homotopy-category object X
with the following data for all n : ℕ. There is a finite-term quasi-isomorphism
q_n : X ⟶ Y_n, a K-injective integer-indexed complex I_n, and maps
a_n : X ⟶ I_n and b_n : I_n ⟶ Y_n in the homotopy category.
For every n m : ℕ there is a map p_nm : Y_n ⟶ I_m in the homotopy category
such that q_n ≫ p_nm = a_m. For every n : ℕ, b_n ≫ p_nn = 𝟙 I_n
and H⁰ of the degreewise residue Hom applied to I_n has a nonzero element.
For every n m : ℕ with n ≠ m, b_n ≫ p_nm = 0.
-/

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_266355

universe u

noncomputable local instance (C : Type (u + 1)) [Category.{u} C] [Abelian C] :
    HasDerivedCategory.{u + 1} C := HasDerivedCategory.standard _

variable (k : Type u) [Field k]

private abbrev K := ModuleHomotopy k
private abbrev CK := CochainComplex (Modules k) ℤ
private abbrev QK := HomotopyCategory.quotient (Modules k) CochainShape
private noncomputable abbrev H := DerivedCategory.homologyFunctor (VectorSpaces k) 0
private noncomputable abbrev FQ : K k ⥤ DerivedCategory (VectorSpaces k) :=
  (residueHom k).mapHomotopyCategory CochainShape ⋙ DerivedCategory.Qh
private noncomputable abbrev FH := FQ k ⋙ H k
private abbrev Ix (X : FiniteHomotopy k) := (finiteQuasiIsomorphisms k X).FullSubcategory
private abbrev tgt {X : FiniteHomotopy k} (j : Ix k X) := j.obj.right.obj
private abbrev arr {X : FiniteHomotopy k} (j : Ix k X) : X.obj ⟶ tgt k j := j.obj.hom.hom

-- The representable at the cocone point detects a split epimorphic leg.
private lemma has_split_leg {J : Type (u + 1)} [Category.{u} J]
    {D : Type (u + 1)} [Category.{u + 1} D] {F : J ⥤ D} (c : Cocone F)
    (h : ∀ (E : Type (u + 2)) [Category.{u + 1} E] (G : D ⥤ E),
      Nonempty (IsColimit (G.mapCocone c))) :
    ∃ j, ∃ g : c.pt ⟶ F.obj j, g ≫ c.ι.app j = 𝟙 c.pt := by
  obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit
    (h (Type (u + 1)) (coyoneda.obj (Opposite.op c.pt))).some (𝟙 c.pt)
  exact ⟨j, g, hg⟩

private noncomputable def fh_iso (Y : CK k) :
    (FH k).obj ((QK k).obj Y) ≅
      ((residueHom k).mapHomologicalComplex CochainShape |>.obj Y).homology 0 := by
  let R := residueHom k
  let C := (R.mapHomologicalComplex CochainShape).obj Y
  exact (H k).mapIso (DerivedCategory.Qh.mapIso
    ((R.mapHomotopyCategoryFactors CochainShape).app Y)) ≪≫
    (H k).mapIso ((DerivedCategory.quotientCompQhIso (VectorSpaces k)).app C) ≪≫
    (DerivedCategory.homologyFunctorFactors (VectorSpaces k) 0).app C

private lemma fh_finite [Finite k] (Y : FiniteHomotopy k) :
    Finite ((FH k).obj Y.obj) := by
  let R := residueHom k
  let C := (R.mapHomologicalComplex CochainShape).obj Y.obj.as
  let S := C.sc 0
  letI : Module.Finite k ((forgetToField k).obj (Y.obj.as.X 0)) := Y.property 0
  letI : Finite (Y.obj.as.X 0) :=
    show Finite ((forgetToField k).obj (Y.obj.as.X 0)) from Module.finite_of_finite k
  letI : Finite (C.X 0) := by
    let B := (ModuleCat.restrictScalars (residueMap k)).obj (ModuleCat.of k k)
    letI : Finite B := inferInstanceAs (Finite k)
    change Finite (B →ₗ[A k] Y.obj.as.X 0)
    exact Finite.of_injective (fun f : B →ₗ[A k] Y.obj.as.X 0 => ⇑f) DFunLike.coe_injective
  letI : Finite S.X₂ := inferInstanceAs (Finite (C.X 0))
  letI : Finite S.moduleCatLeftHomologyData.K :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Finite S.moduleCatLeftHomologyData.H :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  let e : (FH k).obj Y.obj ≅ S.moduleCatLeftHomologyData.H :=
    fh_iso k Y.obj.as ≪≫ S.moduleCatHomologyIso
  exact Finite.of_injective e.hom ((ModuleCat.mono_iff_injective _).1 inferInstance)

private lemma lift_bijective {X : FiniteHomotopy k} (j : Ix k X)
    (I : CK k) [I.IsKInjective] :
    Function.Bijective (fun p : tgt k j ⟶ (QK k).obj I => arr k j ≫ p) := by
  let Q := DerivedCategory.Qh (C := Modules k)
  haveI : IsIso (Q.map (arr k j)) :=
    Localization.inverts Q (HomotopyCategory.quasiIso (Modules k) CochainShape) _ j.property
  have b₁ := CochainComplex.IsKInjective.Qh_map_bijective X.obj I
  have b₂ := CochainComplex.IsKInjective.Qh_map_bijective (tgt k j) I
  constructor
  · intro f g hfg
    apply b₂.1
    apply (cancel_epi (Q.map (arr k j))).1
    change Q.map (arr k j) ≫ Q.map f = Q.map (arr k j) ≫ Q.map g
    rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map hfg
  · intro f
    obtain ⟨g, hg⟩ := b₂.2 (inv (Q.map (arr k j)) ≫ Q.map f)
    refine ⟨g, b₁.1 ?_⟩
    show Q.map (arr k j ≫ g) = Q.map f
    rw [Q.map_comp, hg, IsIso.hom_inv_id_assoc]

private structure Family (X : FiniteHomotopy k) where
  I : ℕ → CK k
  inj : ∀ n, (I n).IsKInjective
  q : ℕ → Ix k X
  a : ∀ n : ℕ, X.obj ⟶ (QK k).obj (I n)
  b : ∀ n : ℕ, (QK k).obj (I n) ⟶ tgt k (q n)
  p : ∀ n m : ℕ, tgt k (q n) ⟶ (QK k).obj (I m)
  fac : ∀ n m, arr k (q n) ≫ p n m = a m
  diag : ∀ n, b n ≫ p n n = 𝟙 _
  offdiag : ∀ n m, n ≠ m → b n ≫ p n m = 0
  nontriv : ∀ n, ∃ x : (FH k).obj ((QK k).obj (I n)), x ≠ 0

private lemma family_obstruction [Finite k] (X : FiniteHomotopy k) (A : Family k X)
    (c : Cocone (derivedValueDiagram k X)) (hc : IsColimit c)
    (h : ∀ (E : Type (u + 2)) [Category.{u + 1} E]
      (G : DerivedCategory (VectorSpaces k) ⥤ E),
      Nonempty (IsColimit (G.mapCocone c))) : False := by
  classical
  obtain ⟨j, g, hg⟩ := has_split_leg c h
  letI : Finite ((H k).obj ((derivedValueDiagram k X).obj j)) := fh_finite k j.obj.right
  letI : Finite ((H k).obj c.pt) := by
    apply Finite.of_injective ((H k).map g)
    have hcomp : (H k).map g ≫ (H k).map (c.ι.app j) = 𝟙 _ := by
      rw [← (H k).map_comp, hg, (H k).map_id]
    haveI : IsSplitMono ((H k).map g) := IsSplitMono.mk' ⟨_, hcomp⟩
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  letI (n : ℕ) : (A.I n).IsKInjective := A.inj n
  let l (n : ℕ) (t : Ix k X) : tgt k t ⟶ (QK k).obj (A.I n) :=
    (lift_bijective k t (A.I n)).2 (A.a n) |>.choose
  have hl (n : ℕ) (t : Ix k X) : arr k t ≫ l n t = A.a n :=
    (lift_bijective k t (A.I n)).2 (A.a n) |>.choose_spec
  let d (n : ℕ) : Cocone (derivedValueDiagram k X) :=
    { pt := (FQ k).obj ((QK k).obj (A.I n))
      ι :=
        { app := fun t => (FQ k).map (l n t)
          naturality := by
            intro t t' f
            change (FQ k).map f.hom.right.hom ≫ (FQ k).map (l n t') =
              (FQ k).map (l n t) ≫ 𝟙 _
            rw [Category.comp_id, ← Functor.map_comp]
            congr 1
            apply (lift_bijective k t (A.I n)).1
            change arr k t ≫ (f.hom.right.hom ≫ l n t') = arr k t ≫ l n t
            have hw := congrArg (fun z : X ⟶ t'.obj.right => z.hom) (Under.w f.hom)
            change arr k t ≫ f.hom.right.hom = arr k t' at hw
            rw [← Category.assoc, hw, hl, hl] } }
  have hd (n m : ℕ) : (d m).ι.app (A.q n) = (FQ k).map (A.p n m) := by
    change (FQ k).map (l m (A.q n)) = (FQ k).map (A.p n m)
    congr 1
    exact (lift_bijective k (A.q n) (A.I m)).1 ((hl m (A.q n)).trans (A.fac n m).symm)
  choose x hx using A.nontriv
  let y (n : ℕ) : (H k).obj c.pt :=
    (H k).map ((FQ k).map (A.b n) ≫ c.ι.app (A.q n)) (x n)
  have hy (n m : ℕ) :
      (H k).map (hc.desc (d m)) (y n) = (FH k).map (A.b n ≫ A.p n m) (x n) := by
    have hh : ((FQ k).map (A.b n) ≫ c.ι.app (A.q n)) ≫ hc.desc (d m) =
        (FQ k).map (A.b n ≫ A.p n m) := by
      calc
        _ = (FQ k).map (A.b n) ≫ (c.ι.app (A.q n) ≫ hc.desc (d m)) :=
          Category.assoc _ _ _
        _ = (FQ k).map (A.b n) ≫ (d m).ι.app (A.q n) :=
          congrArg (fun f => (FQ k).map (A.b n) ≫ f) (hc.fac (d m) (A.q n))
        _ = _ := by rw [hd, (FQ k).map_comp]
    have he := congrArg ((H k).map) hh
    rw [Functor.map_comp] at he
    exact congrArg (fun z : (H k).obj _ ⟶ (H k).obj _ => z (x n)) he
  have hyinj : Function.Injective y := by
    intro n m hnm
    by_contra hne
    have he := congrArg (fun z => (H k).map (hc.desc (d n)) z) hnm
    rw [hy, hy, A.diag, A.offdiag m n (Ne.symm hne), (FH k).map_id, (FH k).map_zero] at he
    exact hx n he
  exact (Finite.of_injective y hyinj).false


open HomologicalComplex

private abbrev B := ModuleCat.of (A k) (A k)
private noncomputable abbrev R :=
  (ModuleCat.restrictScalars (residueMap k)).obj (ModuleCat.of k k)

private def epsMap : B k ⟶ B k := ModuleCat.ofHom
  { toFun := fun x => x * DualNumber.eps
    map_add' := by intros; apply add_mul
    map_smul' := by intros; apply mul_assoc }

private noncomputable def inc : R k ⟶ B k := ModuleCat.ofHom (X := R k) (Y := B k)
  { toFun := TrivSqZeroExt.inr
    map_add' := fun x y => TrivSqZeroExt.inr_add k (show k from x) (show k from y)
    map_smul' := fun a x => by
      change TrivSqZeroExt.inr (a.fst * (show k from x)) =
        a * TrivSqZeroExt.inr (show k from x)
      apply TrivSqZeroExt.ext
      · change (0 : k) = a.fst * 0
        simp
      · change a.fst * (show k from x) = a.fst * (show k from x) + a.snd * 0
        simp }

private lemma eps_sq : epsMap k ≫ epsMap k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * DualNumber.eps) * DualNumber.eps = 0
  simp [mul_assoc]

private lemma inc_eps : inc k ≫ epsMap k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change TrivSqZeroExt.inr (show k from x) * (DualNumber.eps : A k) = 0
  exact TrivSqZeroExt.inr_mul_inr k _ _

private lemma eps_eq_zero_iff (x : A k) :
    epsMap k x = 0 ↔ x.fst = 0 := by
  change x * DualNumber.eps = 0 ↔ x.fst = 0
  constructor
  · intro h
    simpa using congrArg (fun y : A k => y.snd) h
  · intro h
    apply TrivSqZeroExt.ext <;> simp [h]

-- The residue module has a periodic resolution by the regular module.
private noncomputable abbrev periodic : CochainComplex (Modules k) ℕ :=
  CochainComplex.of (fun _ => B k) (fun _ => epsMap k) (fun _ => eps_sq k)

private lemma periodic_d (n : ℕ) : (periodic k).d n (n + 1) = epsMap k :=
  CochainComplex.of_d (fun _ => B k) (fun _ => epsMap k) n

private noncomputable def tau : (CochainComplex.single₀ (Modules k)).obj (R k) ⟶ periodic k :=
  mkHomFromSingle (inc k) (by
    intro i hi
    have hi' : i = 0 + 1 := hi.symm
    subst i
    rw [periodic_d]
    exact inc_eps k)

private lemma tau_quasi : QuasiIso (tau k) := by
  constructor
  intro i
  cases i with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    rw [ShortComplex.quasiIso_iff_isIso_liftCycles _ (by rfl) (by rfl)
      ((periodic k).shape 0 0 (by decide))]
    rw [ConcreteCategory.isIso_iff_bijective]
    let S := (periodic k).sc' 0 0 1
    let U := (CochainComplex.single₀ (Modules k)).obj (R k)
    let e := singleObjXSelf (ComplexShape.up ℕ) 0 (R k)
    let l : U.X 0 ⟶ S.cycles := S.liftCycles (tau k |>.f 0) (by
      change (tau k).f 0 ≫ (periodic k).d 0 1 = 0
      rw [tau, mkHomFromSingle_f, Category.assoc, periodic_d, inc_eps, comp_zero])
    change Function.Bijective l
    have hl (x : U.X 0) : (show A k from S.iCycles (l x)) =
        TrivSqZeroExt.inr (show k from e.hom x) := by
      have hh : l ≫ S.iCycles = e.hom ≫ inc k := by
        calc
          _ = (tau k).f 0 := ShortComplex.liftCycles_i S _ _
          _ = _ := mkHomFromSingle_f _ _
      exact congrArg (fun z : U.X 0 ⟶ B k => z x) hh
    constructor
    · intro x y hxy
      apply (ModuleCat.mono_iff_injective e.hom).1 inferInstance
      apply TrivSqZeroExt.inr_injective (R := k) (M := k)
      exact (hl x).symm.trans ((congrArg (fun z => (show A k from S.iCycles z)) hxy).trans (hl y))
    · intro y
      let z : A k := S.iCycles y
      have hz : epsMap k z = 0 := by
        have hh := S.iCycles_g
        change S.iCycles ≫ (periodic k).d 0 1 = 0 at hh
        rw [periodic_d] at hh
        exact congrArg (fun f : S.cycles ⟶ B k => f y) hh
      refine ⟨e.inv (show R k from z.snd), ?_⟩
      apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
      change (show A k from S.iCycles (l (e.inv z.snd))) = z
      rw [hl]
      have he : e.hom (e.inv (show R k from z.snd)) = (show R k from z.snd) :=
        congrArg (fun f : R k ⟶ R k => f z.snd) e.inv_hom_id
      rw [he]
      apply TrivSqZeroExt.ext <;> simp [(eps_eq_zero_iff k z).mp hz]
  | succ i =>
    have hz : IsZero (((CochainComplex.single₀ (Modules k)).obj (R k)).X (i + 1)) :=
      isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero i)
    apply (quasiIsoAt_iff_exactAt _ _ (ExactAt.of_isZero hz)).mpr
    rw [(periodic k).exactAt_iff' (i := i) (j := i + 1) (k := i + 1 + 1)
      (by simp) (by simp)]
    have hf : ((periodic k).sc' i (i + 1) (i + 1 + 1)).f = epsMap k := periodic_d k i
    have hg : ((periodic k).sc' i (i + 1) (i + 1 + 1)).g = epsMap k :=
      periodic_d k (i + 1)
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hzero : epsMap k (show A k from x) = 0 :=
      (congrArg (fun f : B k ⟶ B k => f (show A k from x)) hg).symm.trans hx
    have hx' := (eps_eq_zero_iff k x).1 hzero
    refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
    refine (congrArg (fun f : B k ⟶ B k => f (TrivSqZeroExt.inl x.snd)) hf).trans ?_
    change TrivSqZeroExt.inl x.snd * DualNumber.eps = (show A k from x)
    apply TrivSqZeroExt.ext <;> simp [hx']

private noncomputable abbrev I (s : ℤ) : CochainComplex (Modules k) ℤ :=
  (periodic k).extend (ComplexShape.embeddingUpIntGE s)

private noncomputable def tauI (s : ℤ) :
    ((single (Modules k) CochainShape s).obj (R k)) ⟶ I k s :=
  (extendSingleIso (ComplexShape.embeddingUpIntGE s) (R k) 0 s (by simp)).inv ≫
    extendMap (tau k) (ComplexShape.embeddingUpIntGE s)

private lemma tauI_quasi (s : ℤ) : QuasiIso (tauI k s) := by
  let f := extendMap (tau k) (ComplexShape.embeddingUpIntGE s)
  haveI : QuasiIso f := (quasiIso_extendMap_iff _ _).2 (tau_quasi k)
  change QuasiIso ((extendSingleIso _ (R k) 0 s _).inv ≫ f)
  infer_instance

-- The pairing given by the epsilon coefficient of a product identifies the
-- regular module with the coinduced dual of the field.
private lemma reg_inj : Injective (B k) := by
  let T := (forgetToField k).obj (B k)
  let V := ModuleCat.of k k
  let f := algebraMap k (A k)
  have hdual : Injective ((ModuleCat.coextendScalars f).obj V) :=
    (ModuleCat.restrictCoextendScalarsAdj f).map_injective V (by
      constructor
      intro X Y g j hj
      obtain ⟨p, hp⟩ := j.hom.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective j).1 hj))
      exact ⟨ModuleCat.ofHom p ≫ g, by
        rw [← Category.assoc, show j ≫ ModuleCat.ofHom p = 𝟙 X from ModuleCat.hom_ext hp]
        exact Category.id_comp _⟩)
  let e : A k →ₗ[A k] ((ModuleCat.coextendScalars f).obj V) :=
    { toFun := fun a => (ModuleCat.CoextendScalars.equiv f V).symm
        { toFun := fun b => ((show A k from b) * a).snd
          map_add' := fun b c => by
            change (((show A k from b) + (show A k from c)) * a).snd = _
            rw [add_mul, TrivSqZeroExt.snd_add]
          map_smul' := fun r b => by
            change ((algebraMap k (A k) r * (show A k from b)) * a).snd =
              r * ((show A k from b) * a).snd
            rw [mul_assoc, ← Algebra.smul_def]
            rfl }
      map_add' := fun a b => by
        apply (ModuleCat.CoextendScalars.equiv f V).injective
        apply LinearMap.ext
        intro c
        change ((show A k from c) * (a + b)).snd =
          ((show A k from c) * a).snd + ((show A k from c) * b).snd
        rw [mul_add, TrivSqZeroExt.snd_add]
      map_smul' := fun a b => by
        apply (ModuleCat.CoextendScalars.equiv f V).injective
        apply LinearMap.ext
        intro c
        change ((show A k from c) * (a * b)).snd = (((show A k from c) * a) * b).snd
        rw [mul_assoc] }
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      have h₁ := congrArg (fun g => ModuleCat.CoextendScalars.equiv f V g (1 : A k)) h
      have hε := congrArg (fun g => ModuleCat.CoextendScalars.equiv f V g (DualNumber.eps : A k)) h
      apply TrivSqZeroExt.ext
      · change (DualNumber.eps * a).snd = (DualNumber.eps * b).snd at hε
        simpa using hε
      · change ((1 : A k) * a).snd = ((1 : A k) * b).snd at h₁
        simpa using h₁
    · intro g
      let l := ModuleCat.CoextendScalars.equiv f V g
      refine ⟨⟨l (show T from (DualNumber.eps : A k)), l (show T from (1 : A k))⟩, ?_⟩
      apply (ModuleCat.CoextendScalars.equiv f V).injective
      apply LinearMap.ext
      intro b
      change (show A k from b).fst * l (show T from (1 : A k)) +
        (show A k from b).snd * l (show T from (DualNumber.eps : A k)) = l b
      have hb : b = (show A k from b).fst • (show T from (1 : A k)) +
          (show A k from b).snd • (show T from (DualNumber.eps : A k)) := by
        change (show A k from b) = algebraMap k (A k) (show A k from b).fst * (1 : A k) +
          algebraMap k (A k) (show A k from b).snd * (DualNumber.eps : A k)
        simp only [← Algebra.smul_def]
        apply TrivSqZeroExt.ext <;> simp
      calc
        _ = l ((show A k from b).fst • (show T from (1 : A k)) +
              (show A k from b).snd • (show T from (DualNumber.eps : A k))) := by
          rw [map_add, map_smul, map_smul]
          rfl
        _ = l b := congrArg l hb.symm
  exact Injective.of_iso (LinearEquiv.ofBijective e he).toModuleIso.symm hdual

private lemma I_inj (s : ℤ) : (I k s).IsKInjective := by
  letI : (I k s).IsStrictlyGE s := inferInstanceAs
    (((periodic k).extend (ComplexShape.embeddingUpIntGE s)).IsStrictlySupported _)
  haveI (i : ℤ) : Injective ((I k s).X i) := by
    by_cases h : ∃ n : ℕ, (ComplexShape.embeddingUpIntGE s).f n = i
    · obtain ⟨n, hn⟩ := h
      exact Injective.of_iso ((periodic k).extendXIso _ hn).symm (reg_inj k)
    · exact ((periodic k).isZero_extend_X _ _ (not_exists.mp h)).injective
  exact CochainComplex.isKInjective_of_injective _ s

private lemma residue_eps : (residueHom k).map (epsMap k) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  apply (ModuleCat.CoextendScalars.equiv (residueMap k) (B k)).injective
  apply LinearMap.ext
  intro x
  let f := ModuleCat.CoextendScalars.equiv (residueMap k) (B k) g
  have hf := f.map_smul (DualNumber.eps : A k) x
  have hx : (DualNumber.eps : A k) • x = 0 := by
    change (0 : k) * (show k from x) = 0
    exact zero_mul _
  rw [hx, map_zero] at hf
  change (0 : A k) = DualNumber.eps * f x at hf
  change f x * DualNumber.eps = 0
  rw [mul_comm, ← hf]

private lemma residue_I_d (s i j : ℤ) :
    (residueHom k).map ((I k s).d i j) = 0 := by
  let e := ComplexShape.embeddingUpIntGE s
  by_cases hi : ∃ a : ℕ, e.f a = i
  · by_cases hj : ∃ b : ℕ, e.f b = j
    · obtain ⟨a, ha⟩ := hi
      obtain ⟨b, hb⟩ := hj
      change (residueHom k).map (((periodic k).extend e).d i j) = 0
      rw [(periodic k).extend_d_eq e ha hb, Functor.map_comp, Functor.map_comp]
      by_cases hab : a + 1 = b
      · subst b
        rw [periodic_d, residue_eps, zero_comp, comp_zero]
      · rw [(periodic k).shape _ _ hab, Functor.map_zero, zero_comp, comp_zero]
    · rw [((periodic k).isZero_extend_X e j (not_exists.mp hj)).eq_of_tgt
        ((I k s).d i j) 0, Functor.map_zero]
  · rw [((periodic k).isZero_extend_X e i (not_exists.mp hi)).eq_of_src
      ((I k s).d i j) 0, Functor.map_zero]


open scoped ZeroObject

private abbrev zeroDiff (M : ℤ → Modules k) : CK k where
  X := M
  d := fun _ _ => 0

-- Split off the stalk in degree s so it can be resolved independently.
private noncomputable abbrev X₀ := zeroDiff k (fun _ => R k)
private noncomputable abbrev C (s : ℤ) := zeroDiff k (fun i => if i = s then 0 else R k)
private noncomputable abbrev S (s : ℤ) := (single (Modules k) CochainShape s).obj (R k)

private noncomputable def fromC (s : ℤ) : C k s ⟶ X₀ k where
  f i := if h : i = s then 0 else eqToHom (if_neg h)
  comm' _ _ _ := by simp [C, X₀, zeroDiff]

private noncomputable def toC (s : ℤ) : X₀ k ⟶ C k s where
  f i := if h : i = s then 0 else eqToHom (if_neg h).symm
  comm' _ _ _ := by simp [C, X₀, zeroDiff]

private noncomputable def fromS (s : ℤ) : S k s ⟶ X₀ k :=
  mkHomFromSingle (𝟙 (R k)) (fun _ _ => comp_zero)

private noncomputable def toS (s : ℤ) : X₀ k ⟶ S k s :=
  mkHomToSingle (𝟙 (R k)) (fun _ _ => zero_comp)

private lemma omit_id (s : ℤ) : fromC k s ≫ toC k s = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases h : i = s
  · have hz : IsZero ((C k s).X i) := by
      change IsZero (if i = s then 0 else R k)
      rw [if_pos h]
      exact isZero_zero _
    exact hz.eq_of_src _ _
  · simp [fromC, toC, h]

private lemma stalk_id (s : ℤ) : fromS k s ≫ toS k s = 𝟙 _ := by
  apply from_single_hom_ext
  simp only [comp_f, id_f, fromS, toS, mkHomFromSingle_f, mkHomToSingle_f,
    Category.comp_id, Category.id_comp, Iso.hom_inv_id]

private lemma omit_stalk (s : ℤ) : fromC k s ≫ toS k s = 0 := by
  apply to_single_hom_ext
  simp [fromC]

private lemma stalk_omit (s : ℤ) : fromS k s ≫ toC k s = 0 := by
  apply from_single_hom_ext
  simp [toC]

private lemma cross_stalk {s t : ℤ} (h : s ≠ t) : fromS k s ≫ toS k t = 0 := by
  apply from_single_hom_ext
  exact (isZero_single_obj_X _ _ _ _ h).eq_of_tgt _ _

private lemma decomposition (s : ℤ) :
    toC k s ≫ fromC k s + toS k s ≫ fromS k s = 𝟙 (X₀ k) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases h : i = s
  · subst i
    simp [fromC, toC, fromS, toS]
  · simp [fromC, toC, fromS, toS, mkHomToSingle, mkHomFromSingle, h]

private noncomputable def decomp (s : ℤ) : X₀ k ≅ C k s ⊞ S k s where
  hom := biprod.lift (toC k s) (toS k s)
  inv := biprod.desc (fromC k s) (fromS k s)
  hom_inv_id := by
    rw [biprod.lift_desc, decomposition]
  inv_hom_id := by
    apply biprod.hom_ext
    · apply biprod.hom_ext' <;> simp [omit_id, stalk_omit]
    · apply biprod.hom_ext' <;> simp [stalk_id, omit_stalk]

private lemma biprod_quasi {W X Y Z : CK k} (f : W ⟶ Y) (g : X ⟶ Z)
    [QuasiIso f] [QuasiIso g] : QuasiIso (biprod.map f g) := by
  constructor
  intro i
  let P := HomologicalComplex.homologyFunctor (Modules k) CochainShape i
  have : P.Additive := inferInstanceAs
    ((HomologicalComplex.homologyFunctor (Modules k) CochainShape i).Additive)
  have : PreservesBinaryBiproducts P := preservesBinaryBiproducts_of_preservesBiproducts P
  let e₁ := P.mapBiprod W X
  let e₂ := P.mapBiprod Y Z
  have he : P.map (biprod.map f g) =
      e₁.hom ≫ biprod.map (P.map f) (P.map g) ≫ e₂.inv := by
    apply (cancel_mono e₂.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext
    · have h₁ : e₁.hom ≫ biprod.fst = P.map biprod.fst := biprod.lift_fst _ _
      have h₂ : e₂.hom ≫ biprod.fst = P.map biprod.fst := biprod.lift_fst _ _
      calc
        _ = P.map (biprod.map f g ≫ biprod.fst) := by
          rw [Category.assoc, h₂, ← P.map_comp]
        _ = P.map biprod.fst ≫ P.map f := by rw [biprod.map_fst, P.map_comp]
        _ = _ := by rw [Category.assoc, biprod.map_fst, ← Category.assoc, h₁]
    · have h₁ : e₁.hom ≫ biprod.snd = P.map biprod.snd := biprod.lift_snd _ _
      have h₂ : e₂.hom ≫ biprod.snd = P.map biprod.snd := biprod.lift_snd _ _
      calc
        _ = P.map (biprod.map f g ≫ biprod.snd) := by
          rw [Category.assoc, h₂, ← P.map_comp]
        _ = P.map biprod.snd ≫ P.map g := by rw [biprod.map_snd, P.map_comp]
        _ = _ := by rw [Category.assoc, biprod.map_snd, ← Category.assoc, h₁]
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (P.map (biprod.map f g))
  rw [he]
  haveI : IsIso (P.map f) := inferInstanceAs (IsIso (homologyMap f i))
  haveI : IsIso (P.map g) := inferInstanceAs (IsIso (homologyMap g i))
  haveI : IsIso (biprod.map (P.map f) (P.map g)) :=
    (biprod.mapIso (asIso (P.map f)) (asIso (P.map g))).isIso_hom
  infer_instance

private noncomputable abbrev Y (s : ℤ) := C k s ⊞ I k s

private noncomputable def qC (s : ℤ) : X₀ k ⟶ Y k s :=
  (decomp k s).hom ≫ biprod.map (𝟙 (C k s)) (tauI k s)

private lemma qC_quasi (s : ℤ) : QuasiIso (qC k s) := by
  haveI := tauI_quasi k s
  haveI := biprod_quasi k (𝟙 (C k s)) (tauI k s)
  unfold qC
  infer_instance

private noncomputable def aC (s : ℤ) : X₀ k ⟶ I k s := toS k s ≫ tauI k s

private noncomputable def pC (s t : ℤ) : Y k s ⟶ I k t := by
  by_cases h : s = t
  · subst t
    exact biprod.snd
  · exact biprod.fst ≫ fromC k s ≫ aC k t

private lemma pC_same (s : ℤ) : pC k s s = biprod.snd := by
  simp [pC]

private lemma pC_ne {s t : ℤ} (h : s ≠ t) : pC k s t = biprod.fst ≫ fromC k s ≫ aC k t := by
  simp [pC, h]

private lemma qC_pC (s t : ℤ) : qC k s ≫ pC k s t = aC k t := by
  by_cases h : s = t
  · subst t
    simp [qC, pC_same, decomp, aC]
  · rw [pC_ne k h]
    have hz : fromS k s ≫ aC k t = 0 := by
      rw [aC, ← Category.assoc, cross_stalk k h, zero_comp]
    have ha : (toC k s ≫ fromC k s) ≫ aC k t = aC k t := by
      have hh := congrArg (fun z : X₀ k ⟶ X₀ k => z ≫ aC k t) (decomposition k s)
      simpa [Preadditive.add_comp, Category.assoc, hz] using hh
    simpa [qC, decomp, Category.assoc] using ha

private lemma finite_iso {M N : Modules k} (e : M ≅ N) [Finite N] : Finite M :=
  Finite.of_injective e.hom ((ModuleCat.mono_iff_injective _).1 inferInstance)

private lemma finite_zero {M : Modules k} (h : IsZero M) : Finite M := by
  letI := ModuleCat.isZero_iff_subsingleton.1 h
  infer_instance

private lemma xTerms [Finite k] : finiteTerms k ((QK k).obj (X₀ k)) := by
  intro i
  change Module.Finite k ((forgetToField k).obj (R k))
  letI : Finite ((forgetToField k).obj (R k)) := inferInstanceAs (Finite k)
  exact Module.Finite.of_finite

private lemma yTerms [Finite k] (s : ℤ) : finiteTerms k ((QK k).obj (Y k s)) := by
  intro i
  haveI : Finite ((C k s).X i) := by
    change Finite (↥(if i = s then 0 else R k))
    split_ifs
    · exact finite_zero k (isZero_zero _)
    · exact inferInstanceAs (Finite k)
  haveI : Finite ((I k s).X i) := by
    let e := ComplexShape.embeddingUpIntGE s
    by_cases h : ∃ n : ℕ, e.f n = i
    · obtain ⟨n, hn⟩ := h
      letI : Finite (A k) := Finite.of_injective
        (fun a : A k => (a.fst, a.snd)) (fun _ _ h => TrivSqZeroExt.ext
          (congrArg Prod.fst h) (congrArg Prod.snd h))
      letI : Finite ((periodic k).X n) := inferInstanceAs (Finite (A k))
      exact finite_iso k ((periodic k).extendXIso e hn)
    · exact finite_zero k ((periodic k).isZero_extend_X e i (not_exists.mp h))
  haveI : Finite ((Y k s).X i) :=
    finite_iso k (HomologicalComplex.biprodXIso (C k s) (I k s) i ≪≫ ModuleCat.biprodIsoProd _ _)
  change Module.Finite k ((forgetToField k).obj ((Y k s).X i))
  letI : Finite ((forgetToField k).obj ((Y k s).X i)) := inferInstanceAs (Finite ((Y k s).X i))
  exact Module.Finite.of_finite

private lemma I_nonzero (s : ℤ) (hs : s ≤ 0) :
    ∃ x : (FH k).obj ((QK k).obj (I k s)), x ≠ 0 := by
  let J := ((residueHom k).mapHomologicalComplex CochainShape).obj (I k s)
  have hd (i j : ℤ) : J.d i j = 0 := residue_I_d k s i j
  let e₁ : J.homology 0 ≅ J.X 0 :=
    (J.isoHomologyπ _ 0 rfl (hd _ _)).symm ≪≫ J.iCyclesIso 0 _ rfl (hd _ _)
  have hn : (ComplexShape.embeddingUpIntGE s).f (-s).toNat = 0 := by
    simp only [ComplexShape.embeddingUpIntGE_f]
    omega
  let e₂ : J.X 0 ≅ (residueHom k).obj (B k) :=
    (residueHom k).mapIso ((periodic k).extendXIso _ hn)
  let e := fh_iso k (I k s) ≪≫ e₁ ≪≫ e₂
  let v : (residueHom k).obj (B k) :=
    (ModuleCat.CoextendScalars.equiv (residueMap k) (B k)).symm (inc k).hom
  refine ⟨e.inv v, ?_⟩
  intro hv
  have hv' : v = 0 := by
    simpa using congrArg (fun x => e.hom x) hv
  have hh := congrArg (fun f => ModuleCat.CoextendScalars.equiv (residueMap k) (B k) f
    (show R k from (1 : k))) hv'
  have hh' : (1 : k) = 0 := congrArg (fun a : A k => a.snd) hh
  exact one_ne_zero hh'

private lemma crux [Finite k] : ∃ X : FiniteHomotopy k, Nonempty (Family k X) := by
  let X : FiniteHomotopy k := ⟨(QK k).obj (X₀ k), xTerms k⟩
  let s (n : ℕ) : ℤ := -(n : ℤ)
  let Z (n : ℕ) : FiniteHomotopy k := ⟨(QK k).obj (Y k (s n)), yTerms k _⟩
  let z (n : ℕ) : X ⟶ Z n := ⟨(QK k).map (qC k (s n))⟩
  let q (n : ℕ) : Ix k X := ⟨Under.mk (z n),
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 (qC_quasi k _)⟩
  refine ⟨X, ⟨{
    I := fun n => I k (s n)
    inj := fun n => I_inj k (s n)
    q := q
    a := fun n => (QK k).map (aC k (s n))
    b := fun _ => (QK k).map biprod.inr
    p := fun n m => (QK k).map (pC k (s n) (s m))
    fac := ?_
    diag := ?_
    offdiag := ?_
    nontriv := fun n => I_nonzero k (s n) (by dsimp [s]; omega)
  }⟩⟩
  · intro n m
    change (QK k).map (qC k (s n)) ≫ (QK k).map (pC k (s n) (s m)) = _
    rw [← (QK k).map_comp, qC_pC]
  · intro n
    change (QK k).map biprod.inr ≫ (QK k).map (pC k (s n) (s n)) = _
    rw [← (QK k).map_comp, pC_same, biprod.inr_snd, (QK k).map_id]
  · intro n m h
    have hs : s n ≠ s m := by dsimp [s]; omega
    change (QK k).map biprod.inr ≫ (QK k).map (pC k (s n) (s m)) = _
    rw [← (QK k).map_comp, pC_ne k hs, ← Category.assoc, biprod.inr_fst, zero_comp,
      (QK k).map_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266355.main) := by
  intro h
  let k := ULift (ZMod 2)
  obtain ⟨X, ⟨A⟩⟩ := crux k
  obtain ⟨c, ⟨hc⟩, h⟩ := h k X
  exact family_obstruction k X A c hc h
