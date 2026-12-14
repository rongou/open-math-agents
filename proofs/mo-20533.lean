import OMAStatements.S_mo_20533

/-
Crux. For every module universe v, every ring universe u, and every left
module M in universe v over the Kronecker algebra R of F₂ lifted to universe u,
there exist an ordinal o in universe v, a left R-module N in universe v, and
an element x of N such that x ≠ 0 and x ∈ F_o(N), and for every R-linear
map f : M → N and every y ∈ F_o(M), f y = 0.
Here F_o(M) = ⋂ j < o, arrowB '' (arrowA ⁻¹' F_j(M)).
-/

universe u v w

open CategoryTheory Limits Pretriangulated ZeroObject
open OMA.S_mo_20533 (K IsCompactlyGenerated)

private abbrev F := ZMod 2
private abbrev D := F × F
private abbrev E := Fin 2 → F

local instance : Module D E := Module.compHom E (RingHom.fst F F)
local instance : Module Dᵐᵒᵖ E :=
  Module.compHom E {
    toFun r := r.unop.2
    map_one' := rfl
    map_zero' := rfl
    map_add' _ _ := rfl
    map_mul' r s := mul_comm s.unop.2 r.unop.2 }

private theorem left_smul (r : D) (m : E) : r • m = r.1 • m := rfl
private theorem right_smul (r : Dᵐᵒᵖ) (m : E) : r • m = r.unop.2 • m := rfl

local instance : SMulCommClass D Dᵐᵒᵖ E where
  smul_comm r s m := by simp only [left_smul, right_smul, smul_smul, mul_comm r.1]

local instance : IsScalarTower F D E where
  smul_assoc r s m := by simp only [left_smul, Prod.smul_fst, smul_eq_mul, smul_smul]

local instance : IsScalarTower F Dᵐᵒᵖ E where
  smul_assoc r s m := by simp only [right_smul, MulOpposite.unop_smul, Prod.smul_snd, smul_eq_mul, smul_smul]

-- The two factors of D give the vertex idempotents, and E gives the two arrows.
private abbrev Ring0 := TrivSqZeroExt D E

private abbrev R := ULift.{u} Ring0

noncomputable local instance : Algebra (ULift.{w} F) R.{u} := by
  letI : Algebra F R.{u} := inferInstance
  exact Algebra.compHom R.{u} (ULift.ringEquiv : ULift.{w} F ≃+* F).toRingHom

private noncomputable def repAction {V : Type v} [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V) (r : R.{u}) (p : V × V) : V × V :=
  (r.down.fst.1 • p.1 + r.down.snd 0 • p.2 + r.down.snd 1 • T p.2,
    r.down.fst.2 • p.2)

private noncomputable def repModule (V : Type v) [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V) : Module R.{u} (V × V) where
  smul := repAction T
  one_smul p := by
    change (1 • p.1 + 0 • p.2 + 0 • T p.2, 1 • p.2) = p
    simp
  mul_smul r s p := by
    apply Prod.ext
    · change (r.down * s.down).fst.1 • p.1 + (r.down * s.down).snd 0 • p.2 +
        (r.down * s.down).snd 1 • T p.2 =
        r.down.fst.1 • (s.down.fst.1 • p.1 + s.down.snd 0 • p.2 + s.down.snd 1 • T p.2) +
        r.down.snd 0 • (s.down.fst.2 • p.2) +
        r.down.snd 1 • T (s.down.fst.2 • p.2)
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, left_smul, right_smul,
        MulOpposite.unop_op, Prod.fst_mul, Pi.add_apply, Pi.smul_apply, add_smul, smul_add,
        map_smul, smul_smul, smul_eq_mul, mul_comm (s.down.fst.2)]
      abel
    · change (r.down * s.down).fst.2 • p.2 = r.down.fst.2 • (s.down.fst.2 • p.2)
      simp [smul_smul]
  smul_zero r := by
    change repAction T r 0 = 0
    simp [repAction]
  smul_add r p q := by
    change repAction T r (p + q) = repAction T r p + repAction T r q
    apply Prod.ext
    · simp only [repAction, Prod.fst_add, Prod.snd_add, smul_add, map_add]
      abel
    · simp [repAction, smul_add]
  add_smul r s p := by
    apply Prod.ext
    · change (r.down + s.down).fst.1 • p.1 + (r.down + s.down).snd 0 • p.2 +
        (r.down + s.down).snd 1 • T p.2 =
        (r.down.fst.1 • p.1 + r.down.snd 0 • p.2 + r.down.snd 1 • T p.2) +
        (s.down.fst.1 • p.1 + s.down.snd 0 • p.2 + s.down.snd 1 • T p.2)
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Prod.fst_add, Pi.add_apply, add_smul]
      abel
    · change (r.down + s.down).fst.2 • p.2 = r.down.fst.2 • p.2 + s.down.fst.2 • p.2
      simp [add_smul]
  zero_smul p := by
    change (0 • p.1 + 0 • p.2 + 0 • T p.2, 0 • p.2) = 0
    simp

private def arrowA : R.{u} := ⟨TrivSqZeroExt.inr (fun i => if i = 0 then 1 else 0)⟩
private def arrowB : R.{u} := ⟨TrivSqZeroExt.inr (fun i => if i = 1 then 1 else 0)⟩

private theorem arrowA_rep {V : Type v} [AddCommGroup V] [Module F V] (T : V →ₗ[F] V)
    (p : V × V) : @SMul.smul _ _ (repModule V T).toSMul arrowA.{u} p = (p.2, 0) := by
  change repAction T arrowA p = _
  simp [repAction, arrowA]

private theorem arrowB_rep {V : Type v} [AddCommGroup V] [Module F V] (T : V →ₗ[F] V)
    (p : V × V) : @SMul.smul _ _ (repModule V T).toSMul arrowB.{u} p = (T p.2, 0) := by
  change repAction T arrowB p = _
  simp [repAction, arrowB]

noncomputable local instance : IsArtinianRing (ULift.{w} F) := by
  exact IsArtinianRing.of_finite F _

private theorem kronecker_finite : Module.Finite (ULift.{w} F) R.{u} := by
  letI : Finite Ring0 := inferInstanceAs (Finite (D × E))
  exact Module.Finite.of_finite

open CategoryTheory Set OrdinalApprox

private def descend (M : ModuleCat.{v} R.{u}) : Set M →o Set M where
  toFun S := (fun x : M => arrowB.{u} • x) '' ((fun x : M => arrowA.{u} • x) ⁻¹' S)
  monotone' _ _ h := Set.image_mono (Set.preimage_mono h)

private noncomputable def filtration (M : ModuleCat.{v} R.{u}) (o : Ordinal.{v}) : Set M :=
  gfpApprox (descend M) ⊤ o

private theorem mem_filtration (M : ModuleCat.{v} R.{u}) (o : Ordinal.{v}) (x : M) :
    x ∈ filtration M o ↔
      ∀ j < o, ∃ y : M, arrowA.{u} • y ∈ filtration M j ∧ arrowB.{u} • y = x := by
  rw [filtration, gfpApprox]
  simp only [top_inf_eq]
  change x ∈ (⋂ j, ⋂ (_ : j < o), descend M (filtration M j)) ↔ _
  simp only [Set.mem_iInter]
  rfl

private theorem filtration_map {M N : ModuleCat.{v} R.{u}} (f : M ⟶ N)
    (o : Ordinal.{v}) (x : M) (hx : x ∈ filtration M o) : f x ∈ filtration N o := by
  induction o using WellFoundedLT.induction generalizing x with
  | ind o ih =>
    rw [mem_filtration] at hx ⊢
    intro j hj
    obtain ⟨y, hy, he⟩ := hx j hj
    exact ⟨f y, by simpa using ih j hj _ hy, by simpa using congrArg (fun z : M => f z) he⟩

private inductive OrdinalPath (I : Type v) [LT I] : I → Type v
  | root (i : I) : OrdinalPath I i
  | child {i : I} (p : OrdinalPath I i) (j : I) (h : j < i) : OrdinalPath I j

private abbrev Paths (o : Ordinal.{v}) := Σ i : o.ToType, OrdinalPath o.ToType i

private noncomputable def rank {o : Ordinal.{v}} (p : Paths o) : Ordinal.{v} :=
  p.1.toOrd.1

private theorem rank_lt {o : Ordinal.{v}} (p : Paths o) : rank p < o :=
  p.1.toOrd.2

-- A basis vector on a nonroot path maps to the basis vector on its prefix.
private noncomputable def parentVector {o : Ordinal.{v}} (p : Paths o) : Paths o →₀ F :=
  match p with
  | ⟨_, .root _⟩ => 0
  | ⟨_, .child (i := i) p _ _⟩ => Finsupp.single ⟨i, p⟩ 1

private noncomputable def parentMap (o : Ordinal.{v}) : (Paths o →₀ F) →ₗ[F] (Paths o →₀ F) :=
  Finsupp.linearCombination F parentVector

private theorem rank_child {o : Ordinal.{v}} {i j : o.ToType} (p : OrdinalPath o.ToType i)
    (h : j < i) : rank (⟨j, .child p j h⟩ : Paths o) < rank (⟨i, p⟩ : Paths o) :=
  Ordinal.ToType.mk.symm.lt_iff_lt.mpr h

private theorem parentMap_support {o : Ordinal.{v}} (z : Paths o →₀ F) (p : Paths o)
    (h : parentMap o z p ≠ 0) : ∃ q ∈ z.support, rank q < rank p := by
  classical
  contrapose! h
  rw [parentMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  have hh := h q hq
  rcases q with ⟨_, q⟩
  cases q with
  | root i => simp [parentVector]
  | @child i q j hji =>
    have hn : (⟨i, q⟩ : Paths o) ≠ p := by
      rintro rfl
      exact (not_lt_of_ge hh) (rank_child q hji)
    simp [parentVector, Finsupp.single_apply, hn]

private noncomputable def pathModule (o : Ordinal.{v}) : ModuleCat.{v} R.{u} :=
  letI := repModule (Paths o →₀ F) (parentMap o)
  ModuleCat.of R.{u} ((Paths o →₀ F) × (Paths o →₀ F))

private theorem path_A (o : Ordinal.{v}) (x : pathModule.{u} o) :
    arrowA.{u} • x = (x.2, 0) :=
  arrowA_rep (parentMap o) x

private theorem path_B (o : Ordinal.{v}) (x : pathModule.{u} o) :
    arrowB.{u} • x = (parentMap o x.2, 0) :=
  arrowB_rep (parentMap o) x

private theorem path_mem (o j : Ordinal.{v}) (p : Paths o) (h : j ≤ rank p) :
    (Finsupp.single p 1, 0) ∈ filtration (pathModule.{u} o) j := by
  classical
  induction j using WellFoundedLT.induction generalizing p with
  | ind j ih =>
    have H := (mem_filtration (pathModule.{u} o) j (Finsupp.single p 1, 0)).2
    apply H
    intro k hk
    have hk' : k < rank p := hk.trans_le h
    let i : o.ToType := Ordinal.ToType.mk ⟨k, hk'.trans (rank_lt p)⟩
    have hi' : i.toOrd = ⟨k, hk'.trans (rank_lt p)⟩ :=
      Ordinal.ToType.mk.symm_apply_apply _
    have hi : i < p.1 := Ordinal.ToType.mk.symm.lt_iff_lt.mp (by
      change i.toOrd.1 < rank p
      rw [hi']
      exact hk')
    let q : Paths o := ⟨i, .child p.2 i hi⟩
    let z : pathModule.{u} o := (0, Finsupp.single q 1)
    refine ⟨z, ?_, ?_⟩
    · exact (path_A o z) ▸ ih k hk q (by
        change k ≤ i.toOrd.1
        rw [hi'])
    · refine (path_B o z).trans ?_
      change (parentMap o (Finsupp.single q 1), 0) = (Finsupp.single p 1, 0)
      simp [parentMap, q, parentVector]

private theorem path_fixed (o : Ordinal.{v}) {S : Set (pathModule.{u} o)}
    (hS : S ⊆ descend (pathModule.{u} o) S) (x : pathModule.{u} o) (hx : x ∈ S) : x = 0 := by
  classical
  -- A nonzero coordinate in a postfixed set would force a nonzero
  -- coordinate of smaller rank in the same set.
  have hfst (p : Paths o) : ∀ y : pathModule.{u} o, y ∈ S → y.1 p = 0 := by
    induction p using (InvImage.wf rank wellFounded_lt).induction with
    | h p ih =>
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hS hy
      change arrowA.{u} • z ∈ S at hz
      rw [path_A] at hz
      change (arrowB.{u} • z).1 p = 0
      rw [path_B]
      by_contra hn
      obtain ⟨q, hq, hq'⟩ := parentMap_support z.2 p hn
      exact (Finsupp.mem_support_iff.mp hq) (ih q hq' _ hz)
  have h1 : x.1 = 0 := Finsupp.ext fun p => hfst p x hx
  have h2 : x.2 = 0 := by
    obtain ⟨z, _, rfl⟩ := hS hx
    change (arrowB.{u} • z).2 = 0
    rw [path_B]
  exact Prod.ext h1 h2

private theorem kronecker_crux (M : ModuleCat.{v} R.{u}) :
    ∃ (o : Ordinal.{v}) (N : ModuleCat.{v} R.{u}) (x : N),
      x ≠ 0 ∧ x ∈ filtration N o ∧
      ∀ (f : M ⟶ N) (y : M), y ∈ filtration M o → f y = 0 := by
  classical
  let o := (Order.succ (Cardinal.mk (Set M))).ord
  let p : Paths (Order.succ o) :=
    ⟨Ordinal.ToType.mk ⟨o, Order.lt_succ o⟩, .root _⟩
  have hp : rank p = o := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
  refine ⟨o, pathModule.{u} (Order.succ o), (Finsupp.single p 1, 0), ?_, path_mem _ _ p hp.ge, ?_⟩
  · intro h
    have := congrArg (fun z : pathModule.{u} (Order.succ o) => z.1 p) h
    change (Finsupp.single p (1 : F)) p = (0 : Paths (Order.succ o) →₀ F) p at this
    simpa using this
  · intro f y hy
    have hM : descend M (filtration M o) = filtration M o :=
      (gfpApprox_ord_mem_fixedPoint (descend M) (x := ⊤) le_top).eq
    let S : Set (pathModule.{u} (Order.succ o)) := f '' filtration M o
    refine path_fixed _ (S := S) ?_ _ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [← hM] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨f q, ⟨arrowA.{u} • q, hq, by simp⟩, by simp⟩


section Category

variable {R : Type u} [Ring R]

private abbrev Cx (R : Type u) [Ring R] := CochainComplex (ModuleCat.{v} R) ℤ

private abbrev Q (R : Type u) [Ring R] : Cx.{u,v} R ⥤ K.{u,v} R :=
  HomotopyCategory.quotient _ _

private noncomputable def qCofan {J : Type v} {X : J → Cx.{u,v} R} (s : Cofan X) :
    Cofan (fun j => (Q R).obj (X j)) :=
  Cofan.mk ((Q R).obj s.pt) (fun j => (Q R).map (s.inj j))

private noncomputable def qCofanIsColimit {J : Type v} {X : J → Cx.{u,v} R}
    (s : Cofan X) (hs : IsColimit s) : IsColimit (qCofan s) := by
  let lift (t : Cofan fun j => (Q R).obj (X j)) : Cofan X :=
    Cofan.mk t.pt.as (fun j => (t.ι.app ⟨j⟩).out)
  have hdesc (t : Cofan fun j => (Q R).obj (X j)) (j : J) :
      s.inj j ≫ hs.desc (lift t) = (t.ι.app ⟨j⟩).out := hs.fac (lift t) ⟨j⟩
  refine {
    desc := fun t => (Q R).map (hs.desc (lift t))
    fac := ?_
    uniq := ?_ }
  · rintro t ⟨j⟩
    let f : (Q R).obj (X j) ⟶ (Q R).obj t.pt.as := t.ι.app ⟨j⟩
    change (Q R).map (s.inj j) ≫ (Q R).map (hs.desc (lift t)) = f
    rw [← Functor.map_comp, hdesc]
    change (Q R).map f.out = f
    exact HomotopyCategory.quotient_map_out f
  · intro t f hh
    change (Q R).obj s.pt ⟶ (Q R).obj t.pt.as at f
    let g : s.pt ⟶ t.pt.as := hs.desc (lift t)
    have H (i : J) : Homotopy (s.inj i ≫ f.out) (s.inj i ≫ g) := by
      apply HomotopyCategory.homotopyOfEq
      let fi : (Q R).obj (X i) ⟶ (Q R).obj t.pt.as := t.ι.app ⟨i⟩
      have hi : (Q R).map (s.inj i) ≫ f = fi := hh ⟨i⟩
      change (Q R).map (s.inj i ≫ f.out) = (Q R).map (s.inj i ≫ hs.desc (lift t))
      rw [hdesc t i]
      let f₀ : s.pt ⟶ t.pt.as := f.out
      have hf : (Q R).map f₀ = f := HomotopyCategory.quotient_map_out f
      change (Q R).map (s.inj i ≫ f₀) = (Q R).map fi.out
      have hcomp : (Q R).map (s.inj i ≫ f₀) =
          (Q R).map (s.inj i) ≫ (Q R).map f₀ := (Q R).map_comp (s.inj i) f₀
      have hfi : (Q R).map fi.out = fi := HomotopyCategory.quotient_map_out fi
      have hEq : (Q R).map (s.inj i) ≫ (Q R).map f₀ = fi :=
        (congrArg (fun k : (Q R).obj s.pt ⟶ (Q R).obj t.pt.as =>
          (Q R).map (s.inj i) ≫ k) hf).trans hi
      exact Eq.trans hcomp (Eq.trans hEq hfi.symm)
    -- Glue the component homotopies using the degreewise coproducts.
    let hs' (n : ℤ) := isColimitOfPreserves (HomologicalComplex.eval _ _ n) hs
    let tc (n m : ℤ) : Cocone ((Discrete.functor X) ⋙ HomologicalComplex.eval _ _ n) :=
      { pt := t.pt.as.X m
        ι := Discrete.natTrans fun i => (H i.as).hom n m }
    let hmap (n m : ℤ) : s.pt.X n ⟶ t.pt.as.X m := (hs' n).desc (tc n m)
    have hfac (i : J) (n m : ℤ) :
        (s.inj i).f n ≫ hmap n m = (H i).hom n m :=
      (hs' n).fac (tc n m) ⟨i⟩
    have he : Homotopy f.out g := by
      refine { hom := hmap, zero := ?_, comm := ?_ }
      · intro n m hnm
        apply (hs' n).hom_ext
        intro ⟨i⟩
        change (s.inj i).f n ≫ hmap n m = (s.inj i).f n ≫ 0
        rw [hfac, (H i).zero n m hnm, comp_zero] <;> rfl
      · intro n
        apply (hs' n).hom_ext
        intro ⟨i⟩
        change (s.inj i).f n ≫ f.out.f n =
          (s.inj i).f n ≫ (dNext n hmap + prevD n hmap + g.f n)
        have hc := (H i).comm n
        dsimp only [dNext, prevD, AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          HomologicalComplex.comp_f] at hc ⊢
        rw [Preadditive.comp_add, Preadditive.comp_add, (s.inj i).comm_assoc,
          hfac, ← Category.assoc, hfac]
        exact hc
    exact (HomotopyCategory.quotient_map_out f).symm.trans
      (HomotopyCategory.eq_of_homotopy _ _ he)

private def degreewise (P : ObjectProperty (ModuleCat.{v} R)) : ObjectProperty (K.{u,v} R) :=
  fun X => ∃ C : Cx.{u,v} R, (∀ n, P (C.X n)) ∧ Nonempty (X ≅ (Q R).obj C)

private instance degreewiseIso (P : ObjectProperty (ModuleCat.{v} R)) :
    (degreewise P).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨C, h, ⟨f⟩⟩ => ⟨C, h, ⟨e.symm.trans f⟩⟩

private theorem degreewiseTri (P : ObjectProperty (ModuleCat.{v} R))
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (hbin : ∀ M N, P M → P N → P (M ⊞ N)) : (degreewise P).IsTriangulated := by
  letI : (degreewise P).IsStableUnderShift ℤ := ⟨fun a => ⟨by
    rintro X ⟨C, hC, ⟨e⟩⟩
    exact ⟨C⟦a⟧, fun n => hC (n+a), ⟨((shiftFunctor _ a).mapIso e).trans
      (((Q R).commShiftIso a).app C).symm⟩⟩⟩⟩
  letI : (degreewise P).IsTriangulatedClosed₃ := .mk' (by
    rintro T hT ⟨C, hC, ⟨eC⟩⟩ ⟨D, hD, ⟨eD⟩⟩
    let f : C ⟶ D := (Q R).preimage (eC.inv ≫ T.mor₁ ≫ eD.hom)
    let e := isoTriangleOfIso₁₂ _ T (HomotopyCategory.mappingCone_triangleh_distinguished f)
      hT eC.symm eD.symm (by
        change (Q R).map f ≫ eD.inv = eC.inv ≫ T.mor₁
        simp [f])
    refine ⟨CochainComplex.mappingCone f, fun n => ?_, ⟨Triangle.π₃.mapIso e.symm⟩⟩
    exact P.prop_of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n+1) rfl).symm
      (hbin _ _ (hC _) (hD _)))
  refine {
    toIsStableUnderShift := inferInstance
    toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
    exists_zero := ?_ }
  refine ⟨(Q R).obj 0, (Q R).map_isZero (isZero_zero _), 0, fun n => ?_, ⟨Iso.refl _⟩⟩
  exact P.prop_of_isZero ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _))

private theorem degreewiseCoprod (P : ObjectProperty (ModuleCat.{max u v} R))
    {J : Type (max u v)} [P.IsClosedUnderColimitsOfShape (Discrete J)] :
    (degreewise P).IsClosedUnderColimitsOfShape (Discrete J) := by
  classical
  refine ⟨?_⟩
  rintro Z ⟨c⟩
  choose X hX e using fun j : Discrete J => c.prop_diag_obj j
  let s := Cofan.mk (∐ fun j : J => X ⟨j⟩) (Sigma.ι fun j : J => X ⟨j⟩)
  let hs : IsColimit s := coproductIsCoproduct _
  have e' : Discrete.functor (fun j : J => (Q R).obj (X ⟨j⟩)) ≅ c.diag :=
    Discrete.natIso (fun j => (e j).some.symm)
  exact ⟨s.pt, fun n => P.prop_of_isColimit
    (isColimitOfPreserves (HomologicalComplex.eval _ _ n) hs) (fun j => hX j n),
    ⟨((qCofanIsColimit s hs).coconePointsIsoOfNatIso c.isColimit e').symm⟩⟩

private theorem stalk_test (P : ObjectProperty (ModuleCat.{v} R))
    (hretract : ∀ {M N : ModuleCat.{v} R} (i : M ⟶ N) (r : N ⟶ M),
      i ≫ r = 𝟙 M → P N → P M) (M : ModuleCat.{v} R)
    (h : degreewise P ((Q R).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))) :
    P M := by
  obtain ⟨C, hC, ⟨e⟩⟩ := h
  let S := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  let f : S ⟶ C := (Q R).preimage e.hom
  let g : C ⟶ S := (Q R).preimage e.inv
  let H := HomotopyCategory.homotopyOfEq (f ≫ g) (𝟙 S) (by simp [f, g])
  have hh : f.f 0 ≫ g.f 0 = 𝟙 (S.X 0) := by
    simpa [S, dNext, prevD] using H.comm 0
  let i := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
  exact hretract (i.inv ≫ f.f 0) (g.f 0 ≫ i.hom) (by simp [Category.assoc, reassoc_of% hh]) (hC 0)

end Category

private def annihilates (o : Ordinal.{v}) (N : ModuleCat.{v} R.{u}) :
    ObjectProperty (ModuleCat.{v} R.{u}) :=
  fun M => ∀ (f : M ⟶ N) (x : M), x ∈ filtration M o → f x = 0

private theorem annihilates_retract (o : Ordinal.{v}) {N M M' : ModuleCat.{v} R.{u}}
    (i : M ⟶ M') (r : M' ⟶ M) (h : i ≫ r = 𝟙 M)
    (hM : annihilates o N M') : annihilates o N M := by
  intro f x hx
  have hr : r (i x) = x := congrArg (fun g : M ⟶ M => g x) h
  have hh := hM (r ≫ f) (i x) (filtration_map i o x hx)
  simpa [ModuleCat.comp_apply, hr] using hh

private instance annihilatesIso (o : Ordinal.{v}) (N : ModuleCat.{v} R.{u}) :
    (annihilates o N).IsClosedUnderIsomorphisms where
  of_iso e := annihilates_retract o e.inv e.hom e.inv_hom_id

private instance annihilatesZero (o : Ordinal.{v}) (N : ModuleCat.{v} R.{u}) :
    (annihilates o N).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, by
    intro f x _
    have hf : f = 0 := (isZero_zero _).eq_of_src f 0
    simp [hf]⟩

private theorem annihilatesBin (o : Ordinal.{v}) (N M L : ModuleCat.{v} R.{u})
    (hM : annihilates o N M) (hL : annihilates o N L) :
    annihilates o N (M ⊞ L) := by
  intro f x hx
  let p : M ⊞ L ⟶ M := biprod.fst
  let q : M ⊞ L ⟶ L := biprod.snd
  let i : M ⟶ M ⊞ L := biprod.inl
  let j : L ⟶ M ⊞ L := biprod.inr
  have h₁ : f (i (p x)) = 0 := hM (i ≫ f) (p x) (filtration_map p o x hx)
  have h₂ : f (j (q x)) = 0 := hL (j ≫ f) (q x) (filtration_map q o x hx)
  have htotal : i (p x) + j (q x) = x :=
    congrArg (fun g : (M ⊞ L) ⟶ (M ⊞ L) => g x) (biprod.total (X := M) (Y := L))
  rw [← htotal, map_add, h₁, h₂, add_zero]

private theorem annihilatesSum {J : Type (max u v)} (o : Ordinal.{max u v})
    (N : ModuleCat.{max u v} R.{u}) (M : J → ModuleCat.{max u v} R.{u})
    (h : ∀ j, annihilates o N (M j)) :
    annihilates o N (ModuleCat.of R.{u} (Π₀ j, M j)) := by
  classical
  intro f x hx
  let y : Π₀ j, M j := x
  have hpart (j : J) : f (DFinsupp.single j (y j)) = 0 :=
    h j (ModuleCat.ofHom (DFinsupp.lsingle (M := fun j => M j) j) ≫ f) (y j)
      (filtration_map (ModuleCat.ofHom (DFinsupp.lapply (M := fun j => M j) j)) o x hx)
  have hsum : (∑ j ∈ y.support, DFinsupp.single j (y j)) = y := DFinsupp.sum_single
  change f y = 0
  conv_lhs => rw [← hsum]
  rw [map_sum]
  exact Finset.sum_eq_zero (fun j _ => hpart j)

private theorem annihilatesCoprod {J : Type (max u v)} (o : Ordinal.{max u v})
    (N : ModuleCat.{max u v} R.{u}) :
    (annihilates o N).IsClosedUnderColimitsOfShape (Discrete J) := by
  classical
  refine ⟨?_⟩
  rintro Z ⟨c⟩
  let M (j : J) := c.diag.obj ⟨j⟩
  let e := c.isColimit.coconePointsIsoOfNatIso (ModuleCat.coproductCoconeIsColimit M)
    Discrete.natIsoFunctor
  exact (annihilates o N).prop_of_iso e.symm (annihilatesSum o N M (fun j => c.prop_diag_obj ⟨j⟩))

private theorem kronecker_not_generated : ¬ IsCompactlyGenerated (K.{u, max u v} R.{u}) := by
  rintro ⟨_, I, G, _, hgen⟩
  classical
  let C (i : I) : Cx.{u,max u v} R.{u} := (G i).as
  let X (j : I × ℤ) : ModuleCat.{max u v} R.{u} := (C j.1).X j.2
  let M := ModuleCat.of R.{u} (Π₀ j, X j)
  obtain ⟨o, N, x, hx, hxmem, hann⟩ := kronecker_crux M
  -- Every term of every proposed generator is a summand of M.
  let P := annihilates o N
  have hG (i : I) : degreewise P (G i) := by
    refine ⟨C i, fun n => ?_, ⟨Iso.refl _⟩⟩
    exact annihilates_retract o (N := N) (M := X (i,n)) (M' := M)
      (ModuleCat.ofHom (DFinsupp.lsingle (M := fun j => X j) (i,n)))
      (ModuleCat.ofHom (DFinsupp.lapply (M := fun j => X j) (i,n))) (by
        apply ModuleCat.hom_ext
        exact DFinsupp.lapply_comp_lsingle_same (R := R.{u}) (M := fun j => X j) (i,n)) hann
  have h := hgen (degreewise P) inferInstance (degreewiseTri P (annihilatesBin o N))
    (fun J => by
      letI := annihilatesCoprod (J := J) o N
      exact degreewiseCoprod P) hG
  have hN : P N := stalk_test P (annihilates_retract o) N (h _)
  exact hx (hN (𝟙 N) x hxmem)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20533.main) := by
  intro h
  exact kronecker_not_generated
    (@h (ULift F) inferInstance inferInstance R inferInstance inferInstance kronecker_finite)
