import OMAStatements.S_mo_507738

/- Crux.
   ∀ (E B : DoubleCat) (F : StrictDoubleFunctor E B) (a b c : E.Obj1)
     (α : E.Mor1 a b) (β : E.Mor1 b c),
     IsCartesian1 F α → IsCartesian1 F β → IsCartesian1 F (E.mor1Comp β α)
-/

open OMA.S_mo_507738

private theorem cartesian_comp {E B : DoubleCat} (F : StrictDoubleFunctor E B)
    {a b c : E.Obj1} (β : E.Mor1 b c) (α : E.Mor1 a b)
    (hβ : IsCartesian1 F β) (hα : IsCartesian1 F α) :
    IsCartesian1 F (E.mor1Comp β α) := by
  intro d ψ δ h
  rw [F.F1_comp, B.mor1_assoc] at h
  obtain ⟨v, hv, hβv, uniqv⟩ := hβ ψ _ h
  obtain ⟨w, hw, hαw, uniqw⟩ := hα v δ hv.symm
  refine ⟨w, hw, ?_, ?_⟩
  · rw [E.mor1_assoc, hαw, hβv]
  · intro w' hw' hcomp
    apply uniqw w' hw'
    apply uniqv
    · rw [F.F1_comp, hw']
    · rw [← E.mor1_assoc, hcomp]

private theorem cartesian_id {E B : DoubleCat} (F : StrictDoubleFunctor E B)
    (a : E.Obj1) : IsCartesian1 F (E.mor1Id a) := by
  intro d ψ δ h
  rw [F.F1_id, B.mor1_id_comp] at h
  refine ⟨ψ, h.symm, E.mor1_id_comp ψ, ?_⟩
  intro w _ hw
  simpa only [E.mor1_id_comp] using hw

private theorem cartesian_cancel {E B : DoubleCat} {F : StrictDoubleFunctor E B}
    {a b d : E.Obj1} {φ : E.Mor1 a b} (hcart : IsCartesian1 F φ)
    {u v : E.Mor1 d a} (hover : F.F1Map u = F.F1Map v)
    (hcomp : E.mor1Comp φ u = E.mor1Comp φ v) : u = v := by
  obtain ⟨w, _, _, uniq⟩ := hcart (E.mor1Comp φ v) (F.F1Map v) (F.F1_comp φ v).symm
  exact (uniq u hover hcomp).trans (uniq v rfl rfl).symm

private theorem cast_comp {B : DoubleCat} {A A' C C' D D' : B.Obj1}
    (ha : A = A') (hc : C = C') (hd : D = D')
    (g : B.Mor1 C D) (f : B.Mor1 A C) :
    B.mor1Comp (mor1Cast hc hd g) (mor1Cast ha hc f) =
      mor1Cast ha hd (B.mor1Comp g f) := by
  cases ha
  cases hc
  cases hd
  rfl

private theorem cast_id {B : DoubleCat} {A A' : B.Obj1} (h : A = A') :
    mor1Cast h h (B.mor1Id A) = B.mor1Id A' := by
  cases h
  rfl

private theorem cast_both {B : DoubleCat} {A A' C C' : B.Obj1}
    (ha : A = A') (hc : C = C') (f : B.Mor1 A C) :
    (ha ▸ (hc ▸ f) : B.Mor1 A' C') = mor1Cast ha hc f := by
  cases ha
  cases hc
  rfl

private theorem fiberHom_ext {E B : DoubleCat} {F : StrictDoubleFunctor E B}
    {M : B.Obj1} {x y : FiberObj F M} {f g : FiberHom F x y}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem compare_cartesian {E B : DoubleCat} {F : StrictDoubleFunctor E B}
    {N M : B.Obj1} {x y : FiberObj F N} {z : FiberObj F M}
    (θ : B.Mor1 N M) {α : E.Mor1 x.obj z.obj} {β : E.Mor1 y.obj z.obj}
    (hα : F.F1Map α = mor1Cast x.over.symm z.over.symm θ)
    (hβ : F.F1Map β = mor1Cast y.over.symm z.over.symm θ)
    (cα : IsCartesian1 F α) (cβ : IsCartesian1 F β) : Nonempty (FiberIso F x y) := by
  have h₁ : B.mor1Comp (F.F1Map β)
      (mor1Cast x.over.symm y.over.symm (B.mor1Id N)) = F.F1Map α := by
    rw [hβ, cast_comp, B.mor1_comp_id, hα]
  have h₂ : B.mor1Comp (F.F1Map α)
      (mor1Cast y.over.symm x.over.symm (B.mor1Id N)) = F.F1Map β := by
    rw [hα, cast_comp, B.mor1_comp_id, hβ]
  obtain ⟨u, hu, eu, _⟩ := cβ α _ h₁
  obtain ⟨v, hv, ev, _⟩ := cα β _ h₂
  refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, ?_, ?_⟩⟩
  · apply fiberHom_ext
    change E.mor1Comp v u = E.mor1Id x.obj
    apply cartesian_cancel cα
    · rw [F.F1_comp, hv, hu, cast_comp, B.mor1_comp_id, F.F1_id, cast_id]
    · rw [← E.mor1_assoc, ev, eu, E.mor1_comp_id]
  · apply fiberHom_ext
    change E.mor1Comp u v = E.mor1Id y.obj
    apply cartesian_cancel cβ
    · rw [F.F1_comp, hu, hv, cast_comp, B.mor1_comp_id, F.F1_id, cast_id]
    · rw [← E.mor1_assoc, eu, ev, E.mor1_comp_id]

private theorem choose_middle {A : Sort _} {p q r : A → Prop}
    (h : ∃ a, p a ∧ q a ∧ r a) : q (Classical.choose h) :=
  (Classical.choose_spec h).2.1

private def reindexLift {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M) :
    E.Mor1 (reindexObj F θ x).obj x.obj :=
  F.lift1Mor (show B.Mor1 N (F.F1 x.obj) from x.over.symm ▸ θ)

private theorem reindexLift_map {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M) :
    F.F1Map (reindexLift F θ x) =
      mor1Cast (reindexObj F θ x).over.symm x.over.symm θ := by
  exact (F.lift1Map (e := x.obj) (N := N) (x.over.symm ▸ θ)).trans
    (cast_both (reindexObj F θ x).over.symm x.over.symm θ)

private theorem reindexLift_cart {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M) :
    IsCartesian1 F.toStrictDoubleFunctor (reindexLift F θ x) :=
  F.lift1Cart (show B.Mor1 N (F.F1 x.obj) from x.over.symm ▸ θ)

private theorem reindexMap_lift {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {x y : FiberObj F.toStrictDoubleFunctor M}
    (f : FiberHom F.toStrictDoubleFunctor x y) :
    E.mor1Comp (reindexLift F θ y) (reindexMap F θ f).hom =
      E.mor1Comp f.hom (reindexLift F θ x) := by
  unfold reindexMap reindexLift
  exact choose_middle
    (q := fun h => E.mor1Comp (reindexLift F θ y) h = E.mor1Comp f.hom (reindexLift F θ x)) _

private theorem fiber_cancel {E B : DoubleCat} {F : StrictDoubleFunctor E B}
    {N : B.Obj1} {x y : FiberObj F N} {z : E.Obj1} {φ : E.Mor1 y.obj z}
    (hcart : IsCartesian1 F φ) {u v : FiberHom F x y}
    (hcomp : E.mor1Comp φ u.hom = E.mor1Comp φ v.hom) : u = v :=
  fiberHom_ext (cartesian_cancel hcart (u.over.trans v.over.symm) hcomp)

private theorem reindex_id {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : FiberObj F.toStrictDoubleFunctor M) :
    reindexMap F θ (fiberId F.toStrictDoubleFunctor x) =
      fiberId F.toStrictDoubleFunctor (reindexObj F θ x) := by
  apply fiber_cancel (reindexLift_cart F θ x)
  rw [reindexMap_lift]
  change E.mor1Comp (E.mor1Id x.obj) (reindexLift F θ x) =
    E.mor1Comp (reindexLift F θ x) (E.mor1Id (reindexObj F θ x).obj)
  rw [E.mor1_id_comp, E.mor1_comp_id]

private theorem reindex_comp {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {x y z : FiberObj F.toStrictDoubleFunctor M}
    (g : FiberHom F.toStrictDoubleFunctor y z) (f : FiberHom F.toStrictDoubleFunctor x y) :
    reindexMap F θ (fiberComp F.toStrictDoubleFunctor g f) =
      fiberComp F.toStrictDoubleFunctor (reindexMap F θ g) (reindexMap F θ f) := by
  apply fiber_cancel (reindexLift_cart F θ z)
  rw [reindexMap_lift]
  change E.mor1Comp (E.mor1Comp g.hom f.hom) (reindexLift F θ x) =
    E.mor1Comp (reindexLift F θ z) (E.mor1Comp (reindexMap F θ g).hom (reindexMap F θ f).hom)
  rw [← E.mor1_assoc (reindexLift F θ z), reindexMap_lift, E.mor1_assoc g.hom (reindexLift F θ y),
    reindexMap_lift, E.mor1_assoc g.hom f.hom]

private theorem reindex_id_iso {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {M : B.Obj1} (x : FiberObj F.toStrictDoubleFunctor M) :
    Nonempty (FiberIso F.toStrictDoubleFunctor (reindexObj F (B.mor1Id M) x) x) :=
  compare_cartesian (z := x) (B.mor1Id M) (reindexLift_map F _ x)
    ((F.F1_id x.obj).trans (cast_id x.over.symm).symm)
    (reindexLift_cart F _ x) (cartesian_id _ x.obj)

private theorem reindex_comp_iso {E B : DoubleCat} (F : StrictDoubleFibration E B)
    {L N M : B.Obj1} (θ₂ : B.Mor1 N M) (θ₁ : B.Mor1 L N)
    (x : FiberObj F.toStrictDoubleFunctor M) :
    Nonempty (FiberIso F.toStrictDoubleFunctor (reindexObj F (B.mor1Comp θ₂ θ₁) x)
      (reindexObj F θ₁ (reindexObj F θ₂ x))) := by
  let y := reindexObj F θ₂ x
  refine compare_cartesian (z := x) (B.mor1Comp θ₂ θ₁) (reindexLift_map F _ x) ?_
    (reindexLift_cart F _ x)
    (cartesian_comp F.toStrictDoubleFunctor (reindexLift F θ₂ x) (reindexLift F θ₁ y)
      (reindexLift_cart F θ₂ x) (reindexLift_cart F θ₁ y))
  rw [F.F1_comp, reindexLift_map, reindexLift_map, cast_comp]

private theorem sliceHom_ext {B : DoubleCat} {M : B.Obj1} {x y : SliceObj B M}
    {f g : SliceHom x y} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem slice_pullback_cancel {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {x : SliceObj B N} {y : SliceObj B M}
    {u v : SliceHom x (baseChangeObj hb θ y)}
    (h₂ : B.mor1Comp (hb.pbPr2 θ y.proj) u.hom =
      B.mor1Comp (hb.pbPr2 θ y.proj) v.hom) : u = v := by
  have hcomm : B.mor1Comp θ x.proj = B.mor1Comp y.proj (B.mor1Comp (hb.pbPr2 θ y.proj) v.hom) := by
    erw [← B.mor1_assoc, ← (hb.pbSpec θ y.proj).1, B.mor1_assoc]
    exact congrArg (B.mor1Comp θ) v.comm.symm
  obtain ⟨w, _, _, uniq⟩ := (hb.pbSpec θ y.proj).2 x.proj _ hcomm
  exact sliceHom_ext ((uniq u.hom u.comm h₂).trans (uniq v.hom v.comm rfl).symm)

private theorem baseChangeMap_second {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {y₁ y₂ : SliceObj B M} (f : SliceHom y₁ y₂) :
    B.mor1Comp (hb.pbPr2 θ y₂.proj) (baseChangeMap hb θ f).hom =
      B.mor1Comp f.hom (hb.pbPr2 θ y₁.proj) := by
  unfold baseChangeMap
  exact choose_middle
    (q := fun u => B.mor1Comp (hb.pbPr2 θ y₂.proj) u = B.mor1Comp f.hom (hb.pbPr2 θ y₁.proj)) _

private theorem baseChange_id {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (y : SliceObj B M) :
    baseChangeMap hb θ (sliceId y) = sliceId (baseChangeObj hb θ y) := by
  apply slice_pullback_cancel hb θ
  rw [baseChangeMap_second]
  exact (B.mor1_id_comp _).trans (B.mor1_comp_id _).symm

private theorem baseChange_comp {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) {x y z : SliceObj B M}
    (g : SliceHom y z) (f : SliceHom x y) :
    baseChangeMap hb θ (sliceComp g f) =
      sliceComp (baseChangeMap hb θ g) (baseChangeMap hb θ f) := by
  apply slice_pullback_cancel hb θ
  rw [baseChangeMap_second]
  change B.mor1Comp (B.mor1Comp g.hom f.hom) (hb.pbPr2 θ x.proj) =
    B.mor1Comp (hb.pbPr2 θ z.proj) (B.mor1Comp (baseChangeMap hb θ g).hom (baseChangeMap hb θ f).hom)
  erw [← B.mor1_assoc (hb.pbPr2 θ z.proj), baseChangeMap_second,
    B.mor1_assoc g.hom (hb.pbPr2 θ y.proj), baseChangeMap_second, B.mor1_assoc g.hom f.hom]
  rfl

private theorem baseChange_adj {B : DoubleCat} (hb : HasVertPullbacks B)
    {N M : B.Obj1} (θ : B.Mor1 N M) (x : SliceObj B N) (y : SliceObj B M) :
    ∃ (toAdj : SliceHom (postCompObj θ x) y → SliceHom x (baseChangeObj hb θ y))
      (invAdj : SliceHom x (baseChangeObj hb θ y) → SliceHom (postCompObj θ x) y),
      (∀ f, invAdj (toAdj f) = f) ∧ (∀ g, toAdj (invAdj g) = g) := by
  let lift (f : SliceHom (postCompObj θ x) y) :=
    (hb.pbSpec θ y.proj).2 x.proj f.hom f.comm.symm
  let toAdj (f : SliceHom (postCompObj θ x) y) : SliceHom x (baseChangeObj hb θ y) :=
    ⟨Classical.choose (lift f), (Classical.choose_spec (lift f)).1⟩
  let invAdj (g : SliceHom x (baseChangeObj hb θ y)) : SliceHom (postCompObj θ x) y :=
    ⟨B.mor1Comp (hb.pbPr2 θ y.proj) g.hom, by
      change B.mor1Comp y.proj (B.mor1Comp (hb.pbPr2 θ y.proj) g.hom) = B.mor1Comp θ x.proj
      erw [← B.mor1_assoc, ← (hb.pbSpec θ y.proj).1, B.mor1_assoc]
      exact congrArg (B.mor1Comp θ) g.comm⟩
  have fac (f : SliceHom (postCompObj θ x) y) :
      B.mor1Comp (hb.pbPr2 θ y.proj) (toAdj f).hom = f.hom :=
    (Classical.choose_spec (lift f)).2.1
  exact ⟨toAdj, invAdj, fun f => sliceHom_ext (fac f),
    fun g => slice_pullback_cancel hb θ (fac (invAdj g))⟩

private def squarePullback {N M X : sqDoubleCat.Obj1}
    (θ : sqDoubleCat.Mor1 N M) (p : sqDoubleCat.Mor1 X M) : sqDoubleCat.Obj1 :=
  ⟨{a : N.1 × X.1 // θ.val.1 a.1 = p.val.1 a.2},
    {b : N.2.1 × X.2.1 // θ.val.2 b.1 = p.val.2 b.2},
    fun a => ⟨(N.2.2 a.val.1, X.2.2 a.val.2),
      (θ.property a.val.1).symm.trans ((congrArg M.2.2 a.property).trans (p.property a.val.2))⟩⟩

private def squarePr1 {N M X : sqDoubleCat.Obj1}
    (θ : sqDoubleCat.Mor1 N M) (p : sqDoubleCat.Mor1 X M) :
    sqDoubleCat.Mor1 (squarePullback θ p) N :=
  ⟨(fun a => a.val.1, fun b => b.val.1), fun _ => rfl⟩

private def squarePr2 {N M X : sqDoubleCat.Obj1}
    (θ : sqDoubleCat.Mor1 N M) (p : sqDoubleCat.Mor1 X M) :
    sqDoubleCat.Mor1 (squarePullback θ p) X :=
  ⟨(fun a => a.val.2, fun b => b.val.2), fun _ => rfl⟩

private theorem squarePullback_spec {N M X : sqDoubleCat.Obj1}
    (θ : sqDoubleCat.Mor1 N M) (p : sqDoubleCat.Mor1 X M) :
    IsVertPullback sqDoubleCat θ p (squarePr1 θ p) (squarePr2 θ p) := by
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · funext a
      exact a.property
    · funext b
      exact b.property
  · intro W q₁ q₂ h
    have hs (a : W.1) : θ.val.1 (q₁.val.1 a) = p.val.1 (q₂.val.1 a) :=
      congrArg (fun k : sqDoubleCat.Mor1 W M => k.val.1 a) h
    have ht (b : W.2.1) : θ.val.2 (q₁.val.2 b) = p.val.2 (q₂.val.2 b) :=
      congrArg (fun k : sqDoubleCat.Mor1 W M => k.val.2 b) h
    let u : sqDoubleCat.Mor1 W (squarePullback θ p) :=
      ⟨(fun a => ⟨(q₁.val.1 a, q₂.val.1 a), hs a⟩,
        fun b => ⟨(q₁.val.2 b, q₂.val.2 b), ht b⟩), fun a =>
        Subtype.ext (Prod.ext (q₁.property a) (q₂.property a))⟩
    refine ⟨u, Subtype.ext rfl, Subtype.ext rfl, ?_⟩
    intro v h₁ h₂
    apply Subtype.ext
    apply Prod.ext
    · funext a
      exact Subtype.ext (Prod.ext
        (congrArg (fun k : sqDoubleCat.Mor1 W N => k.val.1 a) h₁)
        (congrArg (fun k : sqDoubleCat.Mor1 W X => k.val.1 a) h₂))
    · funext b
      exact Subtype.ext (Prod.ext
        (congrArg (fun k : sqDoubleCat.Mor1 W N => k.val.2 b) h₁)
        (congrArg (fun k : sqDoubleCat.Mor1 W X => k.val.2 b) h₂))

private def squarePullbacks : HasVertPullbacks sqDoubleCat where
  pbObj := squarePullback
  pbPr1 := squarePr1
  pbPr2 := squarePr2
  pbSpec := squarePullback_spec

private theorem boundary_cartesian_cast {B : DoubleCat} {N N' M : B.Obj1}
    (h : N = N') (θ : B.Mor1 N M) (hcart : IsBoundaryCartesian B θ) :
    IsBoundaryCartesian B (h ▸ θ : B.Mor1 N' M) := by
  cases h
  exact hcart

theorem OMA.solution : type_of% @OMA.S_mo_507738.main := by
  refine ⟨?_, ⟨squarePullbacks⟩, ?_, ?_, ?_⟩
  · intro B hb N M θ
    refine ⟨baseChange_id hb θ, ?_, baseChange_adj hb θ⟩
    intro y₁ y₂ y₃ g f
    exact baseChange_comp hb θ g f
  · intro E B F
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro N M θ x
      exact reindex_id F θ x
    · intro N M θ x y z g f
      exact reindex_comp F θ g f
    · intro M x
      exact reindex_id_iso F x
    · intro L N M θ₂ θ₁ x
      exact reindex_comp_iso F θ₂ θ₁ x
    · intro N M θ x e' hover φ hφ hcart
      exact compare_cartesian (z := x) θ hφ (reindexLift_map F θ x)
        hcart (reindexLift_cart F θ x)
  · intro B N M X P θ p π₁ π₂
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro K W r α ψ hh
      exact h.2 (B.mor1Comp α r) ψ ((B.mor1_assoc θ α r).symm.trans hh)
    · intro h
      refine ⟨h.1, ?_⟩
      intro W q₁ q₂ hh
      have hcomp : B.mor1Comp (B.mor1Comp θ q₁) (B.mor1Id W) = B.mor1Comp p q₂ :=
        (B.mor1_comp_id _).trans hh
      simpa only [B.mor1_comp_id] using h.2 (B.mor1Id W) q₁ q₂ hcomp
  · intro E B F fb e A' B' f g
    let θ := fb.resCell (F.F1 e) f g
    let φ := F.lift1Mor θ
    have hcart : IsCartesian1 F.toStrictDoubleFunctor φ := F.lift1Cart θ
    refine ⟨F.lift1Obj θ, φ, F.lift1Over θ, hcart, ?_,
      F.src_preserves_cart φ hcart, F.tgt_preserves_cart φ hcart⟩
    change IsBoundaryCartesian B (F.F1Map (F.lift1Mor θ))
    rw [F.lift1Map]
    exact boundary_cartesian_cast (F.lift1Over θ).symm θ (fb.resCart (F.F1 e) f g)
