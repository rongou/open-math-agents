import OMAStatements.S_mo_473137

namespace OMA.P_mo_473137

open OMA.S_mo_473137

/-! ## Part 1: Inverse Categories `J = P × P` and `X` and Copresheaf Isomorphisms -/

section Part1

private theorem ndrec_fun_apply {α : Type} {O1 O2 : α → Type} (h : O1 = O2) (p : α) (v : O1 p) :
    Eq.ndrec (motive := fun O => O p) v h = cast (congrFun h p) v := by
  cases h
  rfl

private theorem copresheaf_ext {C : SmallCat} {F G : Copresheaf C}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : C.Obj} (f : C.Hom x y) (a : F.obj x),
      Eq.ndrec (motive := fun (O : C.Obj → Type) => O y) (F.map f a) hobj =
        G.map f (Eq.ndrec (motive := fun (O : C.Obj → Type) => O x) a hobj)) :
    F = G := by
  cases F with
  | mk o1 m1 _ _ =>
    cases G with
    | mk o2 m2 _ _ =>
      dsimp at hobj
      subst hobj
      have hm : @m1 = @m2 := by
        funext x y f a
        exact hmap f a
      subst hm
      rfl

private theorem copresheafHom_ext {C : SmallCat} {F G : Copresheaf C}
    {α β : CopresheafHom F G} (h : ∀ x a, α.app x a = β.app x a) : α = β := by
  cases α with
  | mk a1 _ =>
    cases β with
    | mk a2 _ =>
      have ha : a1 = a2 := by funext x a; exact h x a
      subst ha
      rfl

private theorem dblGraphHom_ext {X Y : DblGraph} {f g : DblGraphHom X Y}
    (ho : ∀ x, f.onObj x = g.onObj x)
    (hh : ∀ h, f.onH h = g.onH h)
    (hv : ∀ v, f.onV v = g.onV v)
    (hs : ∀ s, f.onSq s = g.onSq s) : f = g := by
  cases f; cases g
  have h1 : _ = _ := funext ho
  have h2 : _ = _ := funext hh
  have h3 : _ = _ := funext hv
  have h4 : _ = _ := funext hs
  dsimp at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4
  rfl

private theorem vdblGraphHom_ext {X Y : VDblGraph} {f g : VDblGraphHom X Y}
    (ho : ∀ x, f.onObj x = g.onObj x)
    (hv : ∀ v, f.onV v = g.onV v)
    (hh : ∀ h, f.onH h = g.onH h)
    (hc : ∀ {n} (c : X.cell n), f.onCell c = g.onCell c) : f = g := by
  cases f with
  | mk o1 v1 h1 c1 _ _ _ _ _ _ _ _ _ =>
    cases g with
    | mk o2 v2 h2 c2 _ _ _ _ _ _ _ _ _ =>
      have e1 : o1 = o2 := funext ho
      have e2 : v1 = v2 := funext hv
      have e3 : h1 = h2 := funext hh
      have e4 : @c1 = @c2 := by funext n c; exact hc c
      subst e1; subst e2; subst e3; subst e4
      rfl

private def parDeg : ParObj → Nat
  | ParObj.zero => 0
  | ParObj.one => 1

private theorem jCat_isInverse : IsInverseCat JCat := by
  refine ⟨fun p => parDeg p.1 + parDeg p.2, ?_⟩
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f1, f2⟩
  cases f1 <;> cases f2
  · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact Nat.lt_succ_self 0
  · right; exact Nat.lt_succ_self 0
  · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.lt_succ_self 0
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.zero_lt_succ 1
  · right; exact Nat.zero_lt_succ 1
  · right; exact Nat.lt_succ_self 0
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.zero_lt_succ 1
  · right; exact Nat.zero_lt_succ 1

private def copresheafJToDblGraph (F : Copresheaf JCat) : DblGraph where
  obj := F.obj (ParObj.zero, ParObj.zero)
  hArr := F.obj (ParObj.one, ParObj.zero)
  vArr := F.obj (ParObj.zero, ParObj.one)
  sq := F.obj (ParObj.one, ParObj.one)
  hSrc := F.map (x := (ParObj.one, ParObj.zero)) (y := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0)
  hTgt := F.map (x := (ParObj.one, ParObj.zero)) (y := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0)
  vSrc := F.map (x := (ParObj.zero, ParObj.one)) (y := (ParObj.zero, ParObj.zero)) (ParHom.id0, ParHom.src)
  vTgt := F.map (x := (ParObj.zero, ParObj.one)) (y := (ParObj.zero, ParObj.zero)) (ParHom.id0, ParHom.tgt)
  sqTop := F.map (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (ParHom.id1, ParHom.src)
  sqBot := F.map (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (ParHom.id1, ParHom.tgt)
  sqLeft := F.map (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (ParHom.src, ParHom.id1)
  sqRight := F.map (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (ParHom.tgt, ParHom.id1)
  tl_compat α :=
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.src) α).symm.trans
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.id0, ParHom.src) (ParHom.src, ParHom.id1) α)
  tr_compat α :=
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.src) α).symm.trans
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.id0, ParHom.src) (ParHom.tgt, ParHom.id1) α)
  bl_compat α :=
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.tgt) α).symm.trans
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.id0, ParHom.tgt) (ParHom.src, ParHom.id1) α)
  br_compat α :=
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.tgt) α).symm.trans
    (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (z := (ParObj.zero, ParObj.zero))
      (ParHom.id0, ParHom.tgt) (ParHom.tgt, ParHom.id1) α)

private def dblGraphToCopresheafJ (G : DblGraph) : Copresheaf JCat where
  obj
    | (ParObj.zero, ParObj.zero) => G.obj
    | (ParObj.one, ParObj.zero) => G.hArr
    | (ParObj.zero, ParObj.one) => G.vArr
    | (ParObj.one, ParObj.one) => G.sq
  map := fun {x y} f a =>
    match x, y, f, a with
    | (ParObj.zero, ParObj.zero), (ParObj.zero, ParObj.zero), (ParHom.id0, ParHom.id0), a => a
    | (ParObj.one, ParObj.zero), (ParObj.one, ParObj.zero), (ParHom.id1, ParHom.id0), a => a
    | (ParObj.zero, ParObj.one), (ParObj.zero, ParObj.one), (ParHom.id0, ParHom.id1), a => a
    | (ParObj.one, ParObj.one), (ParObj.one, ParObj.one), (ParHom.id1, ParHom.id1), a => a
    | (ParObj.one, ParObj.zero), (ParObj.zero, ParObj.zero), (ParHom.src, ParHom.id0), a => G.hSrc a
    | (ParObj.one, ParObj.zero), (ParObj.zero, ParObj.zero), (ParHom.tgt, ParHom.id0), a => G.hTgt a
    | (ParObj.zero, ParObj.one), (ParObj.zero, ParObj.zero), (ParHom.id0, ParHom.src), a => G.vSrc a
    | (ParObj.zero, ParObj.one), (ParObj.zero, ParObj.zero), (ParHom.id0, ParHom.tgt), a => G.vTgt a
    | (ParObj.one, ParObj.one), (ParObj.one, ParObj.zero), (ParHom.id1, ParHom.src), a => G.sqTop a
    | (ParObj.one, ParObj.one), (ParObj.one, ParObj.zero), (ParHom.id1, ParHom.tgt), a => G.sqBot a
    | (ParObj.one, ParObj.one), (ParObj.zero, ParObj.one), (ParHom.src, ParHom.id1), a => G.sqLeft a
    | (ParObj.one, ParObj.one), (ParObj.zero, ParObj.one), (ParHom.tgt, ParHom.id1), a => G.sqRight a
    | (ParObj.one, ParObj.one), (ParObj.zero, ParObj.zero), (ParHom.src, ParHom.src), a => G.hSrc (G.sqTop a)
    | (ParObj.one, ParObj.one), (ParObj.zero, ParObj.zero), (ParHom.tgt, ParHom.src), a => G.hTgt (G.sqTop a)
    | (ParObj.one, ParObj.one), (ParObj.zero, ParObj.zero), (ParHom.src, ParHom.tgt), a => G.hSrc (G.sqBot a)
    | (ParObj.one, ParObj.one), (ParObj.zero, ParObj.zero), (ParHom.tgt, ParHom.tgt), a => G.hTgt (G.sqBot a)
  map_id := by
    rintro ⟨x1, x2⟩ a
    cases x1 <;> cases x2 <;> rfl
  map_comp := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ ⟨g1, g2⟩ ⟨f1, f2⟩ a
    cases g1 <;> cases f1 <;> cases g2 <;> cases f2 <;>
      first | rfl | exact G.tl_compat a | exact G.tr_compat a | exact G.bl_compat a | exact G.br_compat a

private theorem copresheafJ_iso_dblGraph :
    ∃ (toG : Copresheaf JCat → DblGraph) (ofG : DblGraph → Copresheaf JCat),
      (∀ F, ofG (toG F) = F) ∧ (∀ G, toG (ofG G) = G) ∧
      (∀ F1 F2 : Copresheaf JCat,
        ∃ (toH : CopresheafHom F1 F2 → DblGraphHom (toG F1) (toG F2))
          (ofH : DblGraphHom (toG F1) (toG F2) → CopresheafHom F1 F2),
          (∀ α, ofH (toH α) = α) ∧ (∀ β, toH (ofH β) = β)) := by
  refine ⟨copresheafJToDblGraph, dblGraphToCopresheafJ, ?_, ?_, ?_⟩
  · intro F
    have hobj : (dblGraphToCopresheafJ (copresheafJToDblGraph F)).obj = F.obj := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    apply copresheaf_ext hobj
    intro x y f a
    rw [ndrec_fun_apply, ndrec_fun_apply]
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    rcases f with ⟨f1, f2⟩
    cases f1 <;> cases f2 <;>
      refine (cast_eq _ _).trans (Eq.trans ?_ (congrArg (F.map _) (cast_eq _ _).symm))
    · exact (F.map_id (ParObj.zero, ParObj.zero) a).symm
    · exact (F.map_id (ParObj.zero, ParObj.one) a).symm
    · rfl
    · rfl
    · exact (F.map_id (ParObj.one, ParObj.zero) a).symm
    · exact (F.map_id (ParObj.one, ParObj.one) a).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero))
        (z := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.src) a).symm
    · exact (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero))
        (z := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.tgt) a).symm
    · rfl
    · rfl
    · exact (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero))
        (z := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.src) a).symm
    · exact (F.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero))
        (z := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.tgt) a).symm
  · intro G
    cases G
    rfl
  · intro F1 F2
    let toH : CopresheafHom F1 F2 → DblGraphHom (copresheafJToDblGraph F1) (copresheafJToDblGraph F2) :=
      fun α => {
        onObj := α.app (ParObj.zero, ParObj.zero)
        onH := α.app (ParObj.one, ParObj.zero)
        onV := α.app (ParObj.zero, ParObj.one)
        onSq := α.app (ParObj.one, ParObj.one)
        map_hSrc := fun f => (α.naturality (x := (ParObj.one, ParObj.zero)) (y := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0) f).symm
        map_hTgt := fun f => (α.naturality (x := (ParObj.one, ParObj.zero)) (y := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0) f).symm
        map_vSrc := fun u => (α.naturality (x := (ParObj.zero, ParObj.one)) (y := (ParObj.zero, ParObj.zero)) (ParHom.id0, ParHom.src) u).symm
        map_vTgt := fun u => (α.naturality (x := (ParObj.zero, ParObj.one)) (y := (ParObj.zero, ParObj.zero)) (ParHom.id0, ParHom.tgt) u).symm
        map_sqTop := fun s => (α.naturality (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (ParHom.id1, ParHom.src) s).symm
        map_sqBot := fun s => (α.naturality (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (ParHom.id1, ParHom.tgt) s).symm
        map_sqLeft := fun s => (α.naturality (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (ParHom.src, ParHom.id1) s).symm
        map_sqRight := fun s => (α.naturality (x := (ParObj.one, ParObj.one)) (y := (ParObj.zero, ParObj.one)) (ParHom.tgt, ParHom.id1) s).symm
      }
    let ofH : DblGraphHom (copresheafJToDblGraph F1) (copresheafJToDblGraph F2) → CopresheafHom F1 F2 :=
      fun β => {
        app := fun x =>
          match x with
          | (ParObj.zero, ParObj.zero) => β.onObj
          | (ParObj.one, ParObj.zero) => β.onH
          | (ParObj.zero, ParObj.one) => β.onV
          | (ParObj.one, ParObj.one) => β.onSq
        naturality := by
          rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f1, f2⟩ a
          cases f1 <;> cases f2
          · exact (congrArg β.onObj (F1.map_id (ParObj.zero, ParObj.zero) a)).trans (F2.map_id (ParObj.zero, ParObj.zero) (β.onObj a)).symm
          · exact (congrArg β.onV (F1.map_id (ParObj.zero, ParObj.one) a)).trans (F2.map_id (ParObj.zero, ParObj.one) (β.onV a)).symm
          · exact (β.map_vSrc a).symm
          · exact (β.map_vTgt a).symm
          · exact (congrArg β.onH (F1.map_id (ParObj.one, ParObj.zero) a)).trans (F2.map_id (ParObj.one, ParObj.zero) (β.onH a)).symm
          · exact (congrArg β.onSq (F1.map_id (ParObj.one, ParObj.one) a)).trans (F2.map_id (ParObj.one, ParObj.one) (β.onSq a)).symm
          · exact (β.map_sqTop a).symm
          · exact (β.map_sqBot a).symm
          · exact (β.map_hSrc a).symm
          · exact (β.map_sqLeft a).symm
          · exact (congrArg β.onObj (F1.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.src) a)).trans
              (((β.map_hSrc _).symm.trans (congrArg _ (β.map_sqTop a).symm)).trans
                (F2.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.src) (β.onSq a)).symm)
          · exact (congrArg β.onObj (F1.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.tgt) a)).trans
              (((β.map_hSrc _).symm.trans (congrArg _ (β.map_sqBot a).symm)).trans
                (F2.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.src, ParHom.id0) (ParHom.id1, ParHom.tgt) (β.onSq a)).symm)
          · exact (β.map_hTgt a).symm
          · exact (β.map_sqRight a).symm
          · exact (congrArg β.onObj (F1.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.src) a)).trans
              (((β.map_hTgt _).symm.trans (congrArg _ (β.map_sqTop a).symm)).trans
                (F2.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.src) (β.onSq a)).symm)
          · exact (congrArg β.onObj (F1.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.tgt) a)).trans
              (((β.map_hTgt _).symm.trans (congrArg _ (β.map_sqBot a).symm)).trans
                (F2.map_comp (x := (ParObj.one, ParObj.one)) (y := (ParObj.one, ParObj.zero)) (z := (ParObj.zero, ParObj.zero)) (ParHom.tgt, ParHom.id0) (ParHom.id1, ParHom.tgt) (β.onSq a)).symm)
      }
    refine ⟨toH, ofH, ?_, ?_⟩
    · intro α
      apply copresheafHom_ext
      rintro ⟨x1, x2⟩ a
      cases x1 <;> cases x2 <;> rfl
    · intro β
      apply dblGraphHom_ext <;> intro _ <;> rfl

private def xDeg : XObj → Nat
  | XObj.obj => 0
  | XObj.vArr => 1
  | XObj.hArr => 1
  | XObj.cell _ => 2

private theorem xCat_isInverse : IsInverseCat XCat := by
  refine ⟨xDeg, ?_⟩
  intro x y f
  cases f
  · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact Nat.lt_succ_self 0
  · right; exact Nat.lt_succ_self 0
  · right; exact Nat.lt_succ_self 0
  · right; exact Nat.lt_succ_self 0
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.lt_succ_self 1
  · right; exact Nat.zero_lt_succ 1
  · right; exact Nat.zero_lt_succ 1
  · right; exact Nat.zero_lt_succ 1

private def copresheafXToVDblGraph (F : Copresheaf XCat) : VDblGraph where
  obj := F.obj XObj.obj
  vArr := F.obj XObj.vArr
  hArr := F.obj XObj.hArr
  cell n := F.obj (XObj.cell n)
  vSrc := F.map (x := XObj.vArr) (y := XObj.obj) XHom.vSrc
  vTgt := F.map (x := XObj.vArr) (y := XObj.obj) XHom.vTgt
  hSrc := F.map (x := XObj.hArr) (y := XObj.obj) XHom.hSrc
  hTgt := F.map (x := XObj.hArr) (y := XObj.obj) XHom.hTgt
  cLeft {n} := F.map (x := XObj.cell n) (y := XObj.vArr) (XHom.cLeft n)
  cRight {n} := F.map (x := XObj.cell n) (y := XObj.vArr) (XHom.cRight n)
  cBot {n} := F.map (x := XObj.cell n) (y := XObj.hArr) (XHom.cBot n)
  cTopH {n} c i := F.map (x := XObj.cell n) (y := XObj.hArr) (XHom.cTopH n i) c
  cTopObj {n} c j := F.map (x := XObj.cell n) (y := XObj.obj) (XHom.cTopObj n j) c
  cLeft_src {n} c := (F.map_comp (x := XObj.cell n) (y := XObj.vArr) (z := XObj.obj) XHom.vSrc (XHom.cLeft n) c).symm
  cRight_src {n} c := (F.map_comp (x := XObj.cell n) (y := XObj.vArr) (z := XObj.obj) XHom.vSrc (XHom.cRight n) c).symm
  cLeft_tgt {n} c :=
    (F.map_comp (x := XObj.cell n) (y := XObj.vArr) (z := XObj.obj) XHom.vTgt (XHom.cLeft n) c).symm.trans
    (F.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hSrc (XHom.cBot n) c)
  cRight_tgt {n} c :=
    (F.map_comp (x := XObj.cell n) (y := XObj.vArr) (z := XObj.obj) XHom.vTgt (XHom.cRight n) c).symm.trans
    (F.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hTgt (XHom.cBot n) c)
  cTopH_src {n} c i := (F.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hSrc (XHom.cTopH n i) c).symm
  cTopH_tgt {n} c i := (F.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hTgt (XHom.cTopH n i) c).symm

private def vdblGraphToCopresheafX (G : VDblGraph) : Copresheaf XCat where
  obj
    | XObj.obj => G.obj
    | XObj.vArr => G.vArr
    | XObj.hArr => G.hArr
    | XObj.cell n => G.cell n
  map := fun {x y} f a =>
    match x, y, f, a with
    | XObj.obj, XObj.obj, XHom.idObj, a => a
    | XObj.vArr, XObj.vArr, XHom.idV, a => a
    | XObj.hArr, XObj.hArr, XHom.idH, a => a
    | XObj.cell _, XObj.cell _, XHom.idCell _, a => a
    | XObj.vArr, XObj.obj, XHom.vSrc, a => G.vSrc a
    | XObj.vArr, XObj.obj, XHom.vTgt, a => G.vTgt a
    | XObj.hArr, XObj.obj, XHom.hSrc, a => G.hSrc a
    | XObj.hArr, XObj.obj, XHom.hTgt, a => G.hTgt a
    | XObj.cell _, XObj.vArr, XHom.cLeft _, a => G.cLeft a
    | XObj.cell _, XObj.vArr, XHom.cRight _, a => G.cRight a
    | XObj.cell _, XObj.hArr, XHom.cBot _, a => G.cBot a
    | XObj.cell _, XObj.hArr, XHom.cTopH _ i, a => G.cTopH a i
    | XObj.cell _, XObj.obj, XHom.cTopObj _ j, a => G.cTopObj a j
    | XObj.cell _, XObj.obj, XHom.cBotSrc _, a => G.hSrc (G.cBot a)
    | XObj.cell _, XObj.obj, XHom.cBotTgt _, a => G.hTgt (G.cBot a)
  map_id := by
    intro x a
    cases x <;> rfl
  map_comp := by
    intro x y z g f a
    cases g <;> cases f <;>
      first
      | rfl
      | exact (G.cLeft_src a).symm
      | exact (G.cRight_src a).symm
      | exact (G.cLeft_tgt a).symm
      | exact (G.cRight_tgt a).symm
      | exact (G.cTopH_src a _).symm
      | exact (G.cTopH_tgt a _).symm

private theorem copresheafX_iso_vdblGraph :
    ∃ (toVG : Copresheaf XCat → VDblGraph) (ofVG : VDblGraph → Copresheaf XCat),
      (∀ F, ofVG (toVG F) = F) ∧ (∀ G, toVG (ofVG G) = G) ∧
      (∀ F1 F2 : Copresheaf XCat,
        ∃ (toH : CopresheafHom F1 F2 → VDblGraphHom (toVG F1) (toVG F2))
          (ofH : VDblGraphHom (toVG F1) (toVG F2) → CopresheafHom F1 F2),
          (∀ α, ofH (toH α) = α) ∧ (∀ β, toH (ofH β) = β)) := by
  refine ⟨copresheafXToVDblGraph, vdblGraphToCopresheafX, ?_, ?_, ?_⟩
  · intro F
    have hobj : (vdblGraphToCopresheafX (copresheafXToVDblGraph F)).obj = F.obj := by
      funext x
      cases x <;> rfl
    apply copresheaf_ext hobj
    intro x y f a
    rw [ndrec_fun_apply, ndrec_fun_apply]
    cases f <;>
      refine (cast_eq _ _).trans (Eq.trans ?_ (congrArg (F.map _) (cast_eq _ _).symm))
    · exact (F.map_id XObj.obj a).symm
    · exact (F.map_id XObj.vArr a).symm
    · exact (F.map_id XObj.hArr a).symm
    · rename_i n; exact (F.map_id (XObj.cell n) a).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rename_i n
      exact (F.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hSrc (XHom.cBot n) a).symm
    · rename_i n
      exact (F.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hTgt (XHom.cBot n) a).symm
  · intro G
    cases G
    rfl
  · intro F1 F2
    let toH : CopresheafHom F1 F2 → VDblGraphHom (copresheafXToVDblGraph F1) (copresheafXToVDblGraph F2) :=
      fun α => {
        onObj := α.app XObj.obj
        onV := α.app XObj.vArr
        onH := α.app XObj.hArr
        onCell := fun {n} => α.app (XObj.cell n)
        map_vSrc := fun u => (α.naturality (x := XObj.vArr) (y := XObj.obj) XHom.vSrc u).symm
        map_vTgt := fun u => (α.naturality (x := XObj.vArr) (y := XObj.obj) XHom.vTgt u).symm
        map_hSrc := fun f => (α.naturality (x := XObj.hArr) (y := XObj.obj) XHom.hSrc f).symm
        map_hTgt := fun f => (α.naturality (x := XObj.hArr) (y := XObj.obj) XHom.hTgt f).symm
        map_cLeft := fun {n} c => (α.naturality (x := XObj.cell n) (y := XObj.vArr) (XHom.cLeft n) c).symm
        map_cRight := fun {n} c => (α.naturality (x := XObj.cell n) (y := XObj.vArr) (XHom.cRight n) c).symm
        map_cBot := fun {n} c => (α.naturality (x := XObj.cell n) (y := XObj.hArr) (XHom.cBot n) c).symm
        map_cTopH := fun {n} c i => (α.naturality (x := XObj.cell n) (y := XObj.hArr) (XHom.cTopH n i) c).symm
        map_cTopObj := fun {n} c j => (α.naturality (x := XObj.cell n) (y := XObj.obj) (XHom.cTopObj n j) c).symm
      }
    let ofH : VDblGraphHom (copresheafXToVDblGraph F1) (copresheafXToVDblGraph F2) → CopresheafHom F1 F2 :=
      fun β => {
        app := fun x =>
          match x with
          | XObj.obj => β.onObj
          | XObj.vArr => β.onV
          | XObj.hArr => β.onH
          | XObj.cell _ => β.onCell
        naturality := by
          intro x y f a
          cases f
          · exact (congrArg β.onObj (F1.map_id XObj.obj a)).trans (F2.map_id XObj.obj (β.onObj a)).symm
          · exact (congrArg β.onV (F1.map_id XObj.vArr a)).trans (F2.map_id XObj.vArr (β.onV a)).symm
          · exact (congrArg β.onH (F1.map_id XObj.hArr a)).trans (F2.map_id XObj.hArr (β.onH a)).symm
          · rename_i n
            exact (congrArg β.onCell (F1.map_id (XObj.cell n) a)).trans (F2.map_id (XObj.cell n) (β.onCell a)).symm
          · exact (β.map_vSrc a).symm
          · exact (β.map_vTgt a).symm
          · exact (β.map_hSrc a).symm
          · exact (β.map_hTgt a).symm
          · exact (β.map_cLeft a).symm
          · exact (β.map_cRight a).symm
          · exact (β.map_cBot a).symm
          · rename_i n i; exact (β.map_cTopH a i).symm
          · rename_i n j; exact (β.map_cTopObj a j).symm
          · rename_i n
            exact (congrArg β.onObj (F1.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hSrc (XHom.cBot n) a)).trans
              (((β.map_hSrc _).symm.trans (congrArg _ (β.map_cBot a).symm)).trans
                (F2.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hSrc (XHom.cBot n) (β.onCell a)).symm)
          · rename_i n
            exact (congrArg β.onObj (F1.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hTgt (XHom.cBot n) a)).trans
              (((β.map_hTgt _).symm.trans (congrArg _ (β.map_cBot a).symm)).trans
                (F2.map_comp (x := XObj.cell n) (y := XObj.hArr) (z := XObj.obj) XHom.hTgt (XHom.cBot n) (β.onCell a)).symm)
      }
    refine ⟨toH, ofH, ?_, ?_⟩
    · intro α
      apply copresheafHom_ext
      intro x a
      cases x <;> rfl
    · intro β
      apply vdblGraphHom_ext
      · intro _; rfl
      · intro _; rfl
      · intro _; rfl
      · intro _ _; rfl

end Part1

/-! ## Part 2: Free Strict Double Category Monad and Monadicity over `DblGraph` -/

section Part2

/-! ### Free Category on a Directed Graph (reused for horizontal and vertical arrows) -/

/-- A directed graph (quiver). -/
private structure Quiver where
  V : Type
  E : Type
  src : E → V
  tgt : E → V

/-- A directed path in a quiver `Q` from `s` to `t`, stored as a list of edges
    in composition order (head is the last/outermost edge, tail is first). -/
private def QChain (Q : Quiver) : Q.V → Q.V → List Q.E → Prop
  | s, t, [] => s = t
  | s, t, e :: es => Q.tgt e = t ∧ QChain Q s (Q.src e) es

private structure QPath (Q : Quiver) where
  src : Q.V
  tgt : Q.V
  edges : List Q.E
  ok : QChain Q src tgt edges

private theorem qPath_ext {Q : Quiver} {p q : QPath Q}
    (hs : p.src = q.src) (ht : p.tgt = q.tgt) (he : p.edges = q.edges) : p = q := by
  cases p; cases q
  dsimp at hs ht he
  subst hs; subst ht; subst he
  rfl

private def qPathId (Q : Quiver) (x : Q.V) : QPath Q :=
  ⟨x, x, [], rfl⟩

private def qPathSingle (Q : Quiver) (e : Q.E) : QPath Q :=
  ⟨Q.src e, Q.tgt e, [e], ⟨rfl, rfl⟩⟩

private theorem qChain_append {Q : Quiver} :
    ∀ (l2 l1 : List Q.E) {x y z : Q.V},
      QChain Q y z l2 → QChain Q x y l1 → QChain Q x z (l2 ++ l1)
  | [], _, _, _, _, h2, h1 => by dsimp [QChain] at h2; subst h2; exact h1
  | e :: es, l1, _, _, _, ⟨ht, hrest⟩, h1 => ⟨ht, qChain_append es l1 hrest h1⟩

private def qPathComp {Q : Quiver} (q p : QPath Q) (h : q.src = p.tgt) : QPath Q :=
  ⟨p.src, q.tgt, q.edges ++ p.edges, qChain_append q.edges p.edges q.ok (h ▸ p.ok)⟩

private theorem qPath_id_comp {Q : Quiver} (p : QPath Q) :
    qPathComp (qPathId Q p.tgt) p rfl = p :=
  qPath_ext rfl rfl rfl

private theorem qPath_comp_id {Q : Quiver} (p : QPath Q) :
    qPathComp p (qPathId Q p.src) rfl = p :=
  qPath_ext rfl rfl (List.append_nil _)

private theorem qPath_comp_assoc {Q : Quiver} (r q p : QPath Q)
    (hrq : r.src = q.tgt) (hqp : q.src = p.tgt) :
    qPathComp (qPathComp r q hrq) p hqp = qPathComp r (qPathComp q p hqp) hrq :=
  qPath_ext rfl rfl (List.append_assoc _ _ _)

private def hQuiver (X : DblGraph) : Quiver := ⟨X.obj, X.hArr, X.hSrc, X.hTgt⟩
private def vQuiver (X : DblGraph) : Quiver := ⟨X.obj, X.vArr, X.vSrc, X.vTgt⟩

private abbrev FreeH (X : DblGraph) := QPath (hQuiver X)
private abbrev FreeV (X : DblGraph) := QPath (vQuiver X)

/-! ### Free Squares via `Quot` of Valid Square Terms -/

private inductive SqTerm (X : DblGraph) : Type where
  | gen (α : X.sq)
  | hId (u : FreeV X)
  | vId (f : FreeH X)
  | hComp (β α : SqTerm X) (t b : FreeH X) (l r : FreeV X)
  | vComp (β α : SqTerm X) (t b : FreeH X) (l r : FreeV X)

private def sqTermTop {X : DblGraph} : SqTerm X → FreeH X
  | .gen α => qPathSingle (hQuiver X) (X.sqTop α)
  | .hId u => qPathId (hQuiver X) u.src
  | .vId f => f
  | .hComp _ _ t _ _ _ => t
  | .vComp _ _ t _ _ _ => t

private def sqTermBot {X : DblGraph} : SqTerm X → FreeH X
  | .gen α => qPathSingle (hQuiver X) (X.sqBot α)
  | .hId u => qPathId (hQuiver X) u.tgt
  | .vId f => f
  | .hComp _ _ _ b _ _ => b
  | .vComp _ _ _ b _ _ => b

private def sqTermLeft {X : DblGraph} : SqTerm X → FreeV X
  | .gen α => qPathSingle (vQuiver X) (X.sqLeft α)
  | .hId u => u
  | .vId f => qPathId (vQuiver X) f.src
  | .hComp _ _ _ _ l _ => l
  | .vComp _ _ _ _ l _ => l

private def sqTermRight {X : DblGraph} : SqTerm X → FreeV X
  | .gen α => qPathSingle (vQuiver X) (X.sqRight α)
  | .hId u => u
  | .vId f => qPathId (vQuiver X) f.tgt
  | .hComp _ _ _ _ _ r => r
  | .vComp _ _ _ _ _ r => r

private def ValidSqTerm {X : DblGraph} : SqTerm X → Prop
  | .gen _ => True
  | .hId _ => True
  | .vId _ => True
  | .hComp β α t b l r =>
    ValidSqTerm β ∧ ValidSqTerm α ∧
    sqTermLeft β = sqTermRight α ∧
    (∃ ht : (sqTermTop β).src = (sqTermTop α).tgt, t = qPathComp (sqTermTop β) (sqTermTop α) ht) ∧
    (∃ hb : (sqTermBot β).src = (sqTermBot α).tgt, b = qPathComp (sqTermBot β) (sqTermBot α) hb) ∧
    l = sqTermLeft α ∧ r = sqTermRight β
  | .vComp β α t b l r =>
    ValidSqTerm β ∧ ValidSqTerm α ∧
    sqTermTop β = sqTermBot α ∧
    t = sqTermTop α ∧ b = sqTermBot β ∧
    (∃ hl : (sqTermLeft β).src = (sqTermLeft α).tgt, l = qPathComp (sqTermLeft β) (sqTermLeft α) hl) ∧
    (∃ hr : (sqTermRight β).src = (sqTermRight α).tgt, r = qPathComp (sqTermRight β) (sqTermRight α) hr)

private abbrev VSq (X : DblGraph) := { e : SqTerm X // ValidSqTerm e }

private theorem vSq_corners {X : DblGraph} (e : SqTerm X) (he : ValidSqTerm e) :
    (sqTermTop e).src = (sqTermLeft e).src ∧
    (sqTermTop e).tgt = (sqTermRight e).src ∧
    (sqTermBot e).src = (sqTermLeft e).tgt ∧
    (sqTermBot e).tgt = (sqTermRight e).tgt := by
  induction e with
  | gen α => exact ⟨X.tl_compat α, X.tr_compat α, X.bl_compat α, X.br_compat α⟩
  | hId u => exact ⟨rfl, rfl, rfl, rfl⟩
  | vId f => exact ⟨rfl, rfl, rfl, rfl⟩
  | hComp β α t b l r ihβ ihα =>
    rcases he with ⟨hβ, hα, _, ⟨ht, rfl⟩, ⟨hb, rfl⟩, rfl, rfl⟩
    rcases ihβ hβ with ⟨_, hβtr, _, hβbr⟩
    rcases ihα hα with ⟨hαtl, _, hαbl, _⟩
    exact ⟨hαtl, hβtr, hαbl, hβbr⟩
  | vComp β α t b l r ihβ ihα =>
    rcases he with ⟨hβ, hα, _, rfl, rfl, ⟨hl, rfl⟩, ⟨hr, rfl⟩⟩
    rcases ihβ hβ with ⟨_, _, hβbl, hβbr⟩
    rcases ihα hα with ⟨hαtl, hαtr, _, _⟩
    exact ⟨hαtl, hαtr, hβbl, hβbr⟩

private def vSqGen {X : DblGraph} (α : X.sq) : VSq X := ⟨.gen α, trivial⟩
private def vSqHId {X : DblGraph} (u : FreeV X) : VSq X := ⟨.hId u, trivial⟩
private def vSqVId {X : DblGraph} (f : FreeH X) : VSq X := ⟨.vId f, trivial⟩

private def vSqHComp {X : DblGraph} (β α : VSq X) (h : sqTermLeft β.1 = sqTermRight α.1) : VSq X :=
  let cβ := vSq_corners β.1 β.2
  let cα := vSq_corners α.1 α.2
  let ht : (sqTermTop β.1).src = (sqTermTop α.1).tgt := cβ.1.trans ((congrArg QPath.src h).trans cα.2.1.symm)
  let hb : (sqTermBot β.1).src = (sqTermBot α.1).tgt := cβ.2.2.1.trans ((congrArg QPath.tgt h).trans cα.2.2.2.symm)
  ⟨.hComp β.1 α.1 (qPathComp (sqTermTop β.1) (sqTermTop α.1) ht)
      (qPathComp (sqTermBot β.1) (sqTermBot α.1) hb) (sqTermLeft α.1) (sqTermRight β.1),
    ⟨β.2, α.2, h, ⟨ht, rfl⟩, ⟨hb, rfl⟩, rfl, rfl⟩⟩

private def vSqVComp {X : DblGraph} (β α : VSq X) (h : sqTermTop β.1 = sqTermBot α.1) : VSq X :=
  let cβ := vSq_corners β.1 β.2
  let cα := vSq_corners α.1 α.2
  let hl : (sqTermLeft β.1).src = (sqTermLeft α.1).tgt := cβ.1.symm.trans ((congrArg QPath.src h).trans cα.2.2.1)
  let hr : (sqTermRight β.1).src = (sqTermRight α.1).tgt := cβ.2.1.symm.trans ((congrArg QPath.tgt h).trans cα.2.2.2)
  ⟨.vComp β.1 α.1 (sqTermTop α.1) (sqTermBot β.1)
      (qPathComp (sqTermLeft β.1) (sqTermLeft α.1) hl)
      (qPathComp (sqTermRight β.1) (sqTermRight α.1) hr),
    ⟨β.2, α.2, h, rfl, rfl, ⟨hl, rfl⟩, ⟨hr, rfl⟩⟩⟩

private inductive SqRel (X : DblGraph) : VSq X → VSq X → Prop where
  | hComp_left {β1 β2 α : VSq X} (h1 : sqTermLeft β1.1 = sqTermRight α.1)
      (h2 : sqTermLeft β2.1 = sqTermRight α.1) (hr : SqRel X β1 β2) :
      SqRel X (vSqHComp β1 α h1) (vSqHComp β2 α h2)
  | hComp_right {β α1 α2 : VSq X} (h1 : sqTermLeft β.1 = sqTermRight α1.1)
      (h2 : sqTermLeft β.1 = sqTermRight α2.1) (hr : SqRel X α1 α2) :
      SqRel X (vSqHComp β α1 h1) (vSqHComp β α2 h2)
  | vComp_left {β1 β2 α : VSq X} (h1 : sqTermTop β1.1 = sqTermBot α.1)
      (h2 : sqTermTop β2.1 = sqTermBot α.1) (hr : SqRel X β1 β2) :
      SqRel X (vSqVComp β1 α h1) (vSqVComp β2 α h2)
  | vComp_right {β α1 α2 : VSq X} (h1 : sqTermTop β.1 = sqTermBot α1.1)
      (h2 : sqTermTop β.1 = sqTermBot α2.1) (hr : SqRel X α1 α2) :
      SqRel X (vSqVComp β α1 h1) (vSqVComp β α2 h2)
  | hId_comp (α : VSq X) : SqRel X (vSqHComp (vSqHId (sqTermRight α.1)) α rfl) α
  | hComp_id (α : VSq X) : SqRel X (vSqHComp α (vSqHId (sqTermLeft α.1)) rfl) α
  | hComp_assoc (γ β α : VSq X) (hγβ : sqTermLeft γ.1 = sqTermRight β.1)
      (hβα : sqTermLeft β.1 = sqTermRight α.1) :
      SqRel X (vSqHComp (vSqHComp γ β hγβ) α hβα) (vSqHComp γ (vSqHComp β α hβα) hγβ)
  | vId_comp (α : VSq X) : SqRel X (vSqVComp (vSqVId (sqTermBot α.1)) α rfl) α
  | vComp_id (α : VSq X) : SqRel X (vSqVComp α (vSqVId (sqTermTop α.1)) rfl) α
  | vComp_assoc (γ β α : VSq X) (hγβ : sqTermTop γ.1 = sqTermBot β.1)
      (hβα : sqTermTop β.1 = sqTermBot α.1) :
      SqRel X (vSqVComp (vSqVComp γ β hγβ) α hβα) (vSqVComp γ (vSqVComp β α hβα) hγβ)
  | hId_vId (x : X.obj) : SqRel X (vSqHId (qPathId (vQuiver X) x)) (vSqVId (qPathId (hQuiver X) x))
  | hId_vComp (v u : FreeV X) (h : v.src = u.tgt) :
      SqRel X (vSqHId (qPathComp v u h))
        (vSqVComp (vSqHId v) (vSqHId u) (congrArg (qPathId (hQuiver X)) h))
  | vId_hComp (g f : FreeH X) (h : g.src = f.tgt) :
      SqRel X (vSqVId (qPathComp g f h))
        (vSqHComp (vSqVId g) (vSqVId f) (congrArg (qPathId (vQuiver X)) h))
  | interchange (α11 α12 α21 α22 : VSq X)
      (h1 : sqTermLeft α12.1 = sqTermRight α11.1)
      (h2 : sqTermLeft α22.1 = sqTermRight α21.1)
      (v1 : sqTermTop α21.1 = sqTermBot α11.1)
      (v2 : sqTermTop α22.1 = sqTermBot α12.1)
      (hv : sqTermTop (vSqHComp α22 α21 h2).1 = sqTermBot (vSqHComp α12 α11 h1).1)
      (hh : sqTermLeft (vSqVComp α22 α12 v2).1 = sqTermRight (vSqVComp α21 α11 v1).1) :
      SqRel X (vSqVComp (vSqHComp α22 α21 h2) (vSqHComp α12 α11 h1) hv)
              (vSqHComp (vSqVComp α22 α12 v2) (vSqVComp α21 α11 v1) hh)

private theorem qPathComp_congr {Q : Quiver} {q1 q2 p1 p2 : QPath Q}
    (hq : q1 = q2) (hp : p1 = p2) {h1 : q1.src = p1.tgt} {h2 : q2.src = p2.tgt} :
    qPathComp q1 p1 h1 = qPathComp q2 p2 h2 := by
  subst hq; subst hp; rfl

private theorem sqRel_bounds {X : DblGraph} {a b : VSq X} (hr : SqRel X a b) :
    sqTermTop a.1 = sqTermTop b.1 ∧ sqTermBot a.1 = sqTermBot b.1 ∧
    sqTermLeft a.1 = sqTermLeft b.1 ∧ sqTermRight a.1 = sqTermRight b.1 := by
  induction hr with
  | hComp_left _ _ _ ih =>
    rcases ih with ⟨ht, hb, _, hr⟩
    dsimp [vSqHComp, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨qPathComp_congr ht rfl, qPathComp_congr hb rfl, rfl, hr⟩
  | hComp_right _ _ _ ih =>
    rcases ih with ⟨ht, hb, hl, _⟩
    dsimp [vSqHComp, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨qPathComp_congr rfl ht, qPathComp_congr rfl hb, hl, rfl⟩
  | vComp_left _ _ _ ih =>
    rcases ih with ⟨_, hb, hl, hr⟩
    dsimp [vSqVComp, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨rfl, hb, qPathComp_congr hl rfl, qPathComp_congr hr rfl⟩
  | vComp_right _ _ _ ih =>
    rcases ih with ⟨ht, _, hl, hr⟩
    dsimp [vSqVComp, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨ht, rfl, qPathComp_congr rfl hl, qPathComp_congr rfl hr⟩
  | hId_comp α =>
    rcases vSq_corners α.1 α.2 with ⟨_, htr, _, hbr⟩
    dsimp [vSqHComp, vSqHId, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨qPath_ext rfl htr.symm rfl, qPath_ext rfl hbr.symm rfl, rfl, rfl⟩
  | hComp_id α =>
    rcases vSq_corners α.1 α.2 with ⟨htl, _, hbl, _⟩
    dsimp [vSqHComp, vSqHId, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨qPath_ext htl.symm rfl (List.append_nil _), qPath_ext hbl.symm rfl (List.append_nil _), rfl, rfl⟩
  | hComp_assoc _ _ _ _ _ =>
    dsimp [vSqHComp, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨qPath_comp_assoc _ _ _ _ _, qPath_comp_assoc _ _ _ _ _, rfl, rfl⟩
  | vId_comp α =>
    rcases vSq_corners α.1 α.2 with ⟨_, _, hbl, hbr⟩
    dsimp [vSqVComp, vSqVId, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨rfl, rfl, qPath_ext rfl hbl rfl, qPath_ext rfl hbr rfl⟩
  | vComp_id α =>
    rcases vSq_corners α.1 α.2 with ⟨htl, htr, _, _⟩
    dsimp [vSqVComp, vSqVId, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨rfl, rfl, qPath_ext htl rfl (List.append_nil _), qPath_ext htr rfl (List.append_nil _)⟩
  | vComp_assoc _ _ _ _ _ =>
    dsimp [vSqVComp, sqTermTop, sqTermBot, sqTermLeft, sqTermRight]
    exact ⟨rfl, rfl, qPath_comp_assoc _ _ _ _ _, qPath_comp_assoc _ _ _ _ _⟩
  | hId_vId _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | hId_vComp _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | vId_hComp _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | interchange _ _ _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩

private def quotLiftDep {α : Type} {r : α → α → Prop} {β : Type}
    (P : Quot r → Prop)
    (f : (a : α) → P (Quot.mk r a) → β)
    (hresp : ∀ (a b : α) (_ : r a b) (h1 : P (Quot.mk r a)) (h2 : P (Quot.mk r b)),
      f a h1 = f b h2)
    (q : Quot r) (hq : P q) : β :=
  @Quot.rec α r (fun q => P q → β) f (fun a b hr => by
    have heq : Quot.mk r a = Quot.mk r b := Quot.sound hr
    funext hb
    have hstep : ∀ {q1 q2 : Quot r} (e : q1 = q2) (g : P q1 → β) (h2 : P q2),
        (Eq.ndrec (motive := fun q => P q → β) g e) h2 = g (e ▸ h2) := by
      intro q1 q2 e g h2; cases e; rfl
    exact (hstep heq (f a) hb).trans (hresp a b hr (heq ▸ hb) hb)) q hq

private def quotLiftDep2 {α : Type} {r : α → α → Prop} {β : Type}
    (P : Quot r → Quot r → Prop)
    (f : (a b : α) → P (Quot.mk r a) (Quot.mk r b) → β)
    (hleft : ∀ a1 a2 b (_ : r a1 a2) h1 h2, f a1 b h1 = f a2 b h2)
    (hright : ∀ a b1 b2 (_ : r b1 b2) h1 h2, f a b1 h1 = f a b2 h2)
    (q1 q2 : Quot r) (hq : P q1 q2) : β :=
  @Quot.rec α r (fun q1 => (q2 : Quot r) → P q1 q2 → β)
    (fun a => quotLiftDep (P (Quot.mk r a)) (f a) (fun b1 b2 hr h1 h2 => hright a b1 b2 hr h1 h2))
    (fun a1 a2 hr => by
      have heq : Quot.mk r a1 = Quot.mk r a2 := Quot.sound hr
      funext q2 h2
      have hstep : ∀ {x1 x2 : Quot r} (e : x1 = x2)
          (g : (q2 : Quot r) → P x1 q2 → β) (q2 : Quot r) (h2 : P x2 q2),
          (Eq.ndrec (motive := fun x => (q2 : Quot r) → P x q2 → β) g e) q2 h2 =
            g q2 (e ▸ h2) := by
        intro x1 x2 e g q2 h2; cases e; rfl
      refine (hstep heq _ q2 h2).trans ?_
      exact @Quot.ind α r (fun q2 => ∀ (h2 : P (Quot.mk r a2) q2),
        quotLiftDep (P (Quot.mk r a1)) (f a1) (fun b1 b2 hr h1 h2 => hright a1 b1 b2 hr h1 h2) q2 (heq ▸ h2) =
          quotLiftDep (P (Quot.mk r a2)) (f a2) (fun b1 b2 hr h1 h2 => hright a2 b1 b2 hr h1 h2) q2 h2)
        (fun b h2 => hleft a1 a2 b hr _ h2) q2 h2)
    q1 q2 hq

private abbrev FreeSq (X : DblGraph) := Quot (SqRel X)

private def freeSqTop {X : DblGraph} : FreeSq X → FreeH X :=
  Quot.lift (fun a => sqTermTop a.1) (fun _ _ hr => (sqRel_bounds hr).1)

private def freeSqBot {X : DblGraph} : FreeSq X → FreeH X :=
  Quot.lift (fun a => sqTermBot a.1) (fun _ _ hr => (sqRel_bounds hr).2.1)

private def freeSqLeft {X : DblGraph} : FreeSq X → FreeV X :=
  Quot.lift (fun a => sqTermLeft a.1) (fun _ _ hr => (sqRel_bounds hr).2.2.1)

private def freeSqRight {X : DblGraph} : FreeSq X → FreeV X :=
  Quot.lift (fun a => sqTermRight a.1) (fun _ _ hr => (sqRel_bounds hr).2.2.2)

private def freeDblGraph (X : DblGraph) : DblGraph where
  obj := X.obj
  hArr := FreeH X
  vArr := FreeV X
  sq := FreeSq X
  hSrc := QPath.src
  hTgt := QPath.tgt
  vSrc := QPath.src
  vTgt := QPath.tgt
  sqTop := freeSqTop
  sqBot := freeSqBot
  sqLeft := freeSqLeft
  sqRight := freeSqRight
  tl_compat := Quot.ind fun a => (vSq_corners a.1 a.2).1
  tr_compat := Quot.ind fun a => (vSq_corners a.1 a.2).2.1
  bl_compat := Quot.ind fun a => (vSq_corners a.1 a.2).2.2.1
  br_compat := Quot.ind fun a => (vSq_corners a.1 a.2).2.2.2

private def freeSqHComp {X : DblGraph} :
    (β α : FreeSq X) → freeSqLeft β = freeSqRight α → FreeSq X :=
  quotLiftDep2 (fun β α => freeSqLeft β = freeSqRight α)
    (fun b a h => Quot.mk _ (vSqHComp b a h))
    (fun _ _ _ hr h1 h2 => Quot.sound (SqRel.hComp_left h1 h2 hr))
    (fun _ _ _ hr h1 h2 => Quot.sound (SqRel.hComp_right h1 h2 hr))

private def freeSqVComp {X : DblGraph} :
    (β α : FreeSq X) → freeSqTop β = freeSqBot α → FreeSq X :=
  quotLiftDep2 (fun β α => freeSqTop β = freeSqBot α)
    (fun b a h => Quot.mk _ (vSqVComp b a h))
    (fun _ _ _ hr h1 h2 => Quot.sound (SqRel.vComp_left h1 h2 hr))
    (fun _ _ _ hr h1 h2 => Quot.sound (SqRel.vComp_right h1 h2 hr))

private def freeStrictDblCat (X : DblGraph) : StrictDblCat where
  graph := freeDblGraph X
  hId := qPathId (hQuiver X)
  hComp := qPathComp
  vId := qPathId (vQuiver X)
  vComp := qPathComp
  sqHId u := Quot.mk _ (vSqHId u)
  sqVId f := Quot.mk _ (vSqVId f)
  sqHComp := freeSqHComp
  sqVComp := freeSqVComp
  hId_src _ := rfl
  hId_tgt _ := rfl
  hComp_src _ _ _ := rfl
  hComp_tgt _ _ _ := rfl
  hId_comp := qPath_id_comp
  hComp_id := qPath_comp_id
  hComp_assoc := qPath_comp_assoc
  vId_src _ := rfl
  vId_tgt _ := rfl
  vComp_src _ _ _ := rfl
  vComp_tgt _ _ _ := rfl
  vId_comp := qPath_id_comp
  vComp_id := qPath_comp_id
  vComp_assoc := qPath_comp_assoc
  sqHId_top _ := rfl
  sqHId_bot _ := rfl
  sqHId_left _ := rfl
  sqHId_right _ := rfl
  sqVId_top _ := rfl
  sqVId_bot _ := rfl
  sqVId_left _ := rfl
  sqVId_right _ := rfl
  sqHComp_top := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqHComp_bot := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqHComp_left := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqHComp_right := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqVComp_top := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqVComp_bot := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqVComp_left := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqVComp_right := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  sqHId_comp := Quot.ind fun a => Quot.sound (SqRel.hId_comp a)
  sqHComp_id := Quot.ind fun a => Quot.sound (SqRel.hComp_id a)
  sqHComp_assoc := Quot.ind fun c => Quot.ind fun b => Quot.ind fun a hcb hba =>
    Quot.sound (SqRel.hComp_assoc c b a hcb hba)
  sqVId_comp := Quot.ind fun a => Quot.sound (SqRel.vId_comp a)
  sqVComp_id := Quot.ind fun a => Quot.sound (SqRel.vComp_id a)
  sqVComp_assoc := Quot.ind fun c => Quot.ind fun b => Quot.ind fun a hcb hba =>
    Quot.sound (SqRel.vComp_assoc c b a hcb hba)
  sqHId_vId x := Quot.sound (SqRel.hId_vId (X := X) x)
  sqHId_vComp v u h := Quot.sound (SqRel.hId_vComp v u h)
  sqVId_hComp g f h := Quot.sound (SqRel.vId_hComp g f h)
  interchange := Quot.ind fun a11 => Quot.ind fun a12 => Quot.ind fun a21 => Quot.ind fun a22 =>
    fun h1 h2 v1 v2 hv hh => Quot.sound (SqRel.interchange a11 a12 a21 a22 h1 h2 v1 v2 hv hh)

private def freeDblEta (X : DblGraph) : DblGraphHom X (freeStrictDblCat X).graph where
  onObj x := x
  onH f := qPathSingle (hQuiver X) f
  onV u := qPathSingle (vQuiver X) u
  onSq α := Quot.mk _ (vSqGen α)
  map_hSrc _ := rfl
  map_hTgt _ := rfl
  map_vSrc _ := rfl
  map_vTgt _ := rfl
  map_sqTop _ := rfl
  map_sqBot _ := rfl
  map_sqLeft _ := rfl
  map_sqRight _ := rfl

/-! ### Universal Property of `freeStrictDblCat` -/

private def evalHChainAux {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    ∀ (es : List X.hArr) (s t : X.obj), QChain (hQuiver X) s t es →
      { f : D.graph.hArr // D.graph.hSrc f = φ.onObj s ∧ D.graph.hTgt f = φ.onObj t }
  | [], s, _, h =>
    ⟨D.hId (φ.onObj s), D.hId_src _, (D.hId_tgt _).trans (congrArg φ.onObj h)⟩
  | e :: es, s, _, h =>
    let rest := evalHChainAux φ es s (X.hSrc e) h.2
    ⟨D.hComp (φ.onH e) rest.1 ((φ.map_hSrc e).trans rest.2.2.symm),
      (D.hComp_src _ _ _).trans rest.2.1,
      (D.hComp_tgt _ _ _).trans ((φ.map_hTgt e).trans (congrArg φ.onObj h.1))⟩

private def evalHChain {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (es : List X.hArr) (s t : X.obj) (hc : QChain (hQuiver X) s t es) : D.graph.hArr :=
  (evalHChainAux φ es s t hc).1

private theorem evalHChain_src {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (es : List X.hArr) (s t : X.obj) (hc : QChain (hQuiver X) s t es) :
    D.graph.hSrc (evalHChain φ es s t hc) = φ.onObj s :=
  (evalHChainAux φ es s t hc).2.1

private theorem evalHChain_tgt {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (es : List X.hArr) (s t : X.obj) (hc : QChain (hQuiver X) s t es) :
    D.graph.hTgt (evalHChain φ es s t hc) = φ.onObj t :=
  (evalHChainAux φ es s t hc).2.2

private theorem hComp_congr {D : StrictDblCat} {g1 g2 f1 f2 : D.graph.hArr}
    (hg : g1 = g2) (hf : f1 = f2) {h1 : D.graph.hSrc g1 = D.graph.hTgt f1}
    {h2 : D.graph.hSrc g2 = D.graph.hTgt f2} :
    D.hComp g1 f1 h1 = D.hComp g2 f2 h2 := by
  subst hg; subst hf; rfl

private theorem vComp_congr {D : StrictDblCat} {g1 g2 f1 f2 : D.graph.vArr}
    (hg : g1 = g2) (hf : f1 = f2) {h1 : D.graph.vSrc g1 = D.graph.vTgt f1}
    {h2 : D.graph.vSrc g2 = D.graph.vTgt f2} :
    D.vComp g1 f1 h1 = D.vComp g2 f2 h2 := by
  subst hg; subst hf; rfl

private theorem evalHChain_append {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    ∀ (l2 l1 : List X.hArr) (x y z : X.obj)
      (h2 : QChain (hQuiver X) y z l2) (h1 : QChain (hQuiver X) x y l1),
      evalHChain φ (l2 ++ l1) x z (qChain_append (Q := hQuiver X) l2 l1 h2 h1) =
        D.hComp (evalHChain φ l2 y z h2) (evalHChain φ l1 x y h1)
          ((evalHChain_src φ l2 y z h2).trans (evalHChain_tgt φ l1 x y h1).symm)
  | [], l1, x, y, _, h2, h1 => by
    dsimp [QChain] at h2; subst h2
    exact (D.hId_comp (evalHChain φ l1 x y h1)).symm.trans
      (hComp_congr (congrArg D.hId (evalHChain_tgt φ l1 x y h1)) rfl)
  | e :: es, l1, x, y, _, ⟨_, hrest⟩, h1 => by
    dsimp only [evalHChain, evalHChainAux, List.cons_append]
    exact (hComp_congr rfl (evalHChain_append φ es l1 x y (X.hSrc e) hrest h1)).trans
      (D.hComp_assoc _ _ _ _ _).symm

private def evalVChainAux {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    ∀ (es : List X.vArr) (s t : X.obj), QChain (vQuiver X) s t es →
      { u : D.graph.vArr // D.graph.vSrc u = φ.onObj s ∧ D.graph.vTgt u = φ.onObj t }
  | [], s, _, h =>
    ⟨D.vId (φ.onObj s), D.vId_src _, (D.vId_tgt _).trans (congrArg φ.onObj h)⟩
  | e :: es, s, _, h =>
    let rest := evalVChainAux φ es s (X.vSrc e) h.2
    ⟨D.vComp (φ.onV e) rest.1 ((φ.map_vSrc e).trans rest.2.2.symm),
      (D.vComp_src _ _ _).trans rest.2.1,
      (D.vComp_tgt _ _ _).trans ((φ.map_vTgt e).trans (congrArg φ.onObj h.1))⟩

private def evalVChain {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (es : List X.vArr) (s t : X.obj) (hc : QChain (vQuiver X) s t es) : D.graph.vArr :=
  (evalVChainAux φ es s t hc).1

private theorem evalVChain_src {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (es : List X.vArr) (s t : X.obj) (hc : QChain (vQuiver X) s t es) :
    D.graph.vSrc (evalVChain φ es s t hc) = φ.onObj s :=
  (evalVChainAux φ es s t hc).2.1

private theorem evalVChain_tgt {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (es : List X.vArr) (s t : X.obj) (hc : QChain (vQuiver X) s t es) :
    D.graph.vTgt (evalVChain φ es s t hc) = φ.onObj t :=
  (evalVChainAux φ es s t hc).2.2

private theorem evalVChain_append {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    ∀ (l2 l1 : List X.vArr) (x y z : X.obj)
      (h2 : QChain (vQuiver X) y z l2) (h1 : QChain (vQuiver X) x y l1),
      evalVChain φ (l2 ++ l1) x z (qChain_append (Q := vQuiver X) l2 l1 h2 h1) =
        D.vComp (evalVChain φ l2 y z h2) (evalVChain φ l1 x y h1)
          ((evalVChain_src φ l2 y z h2).trans (evalVChain_tgt φ l1 x y h1).symm)
  | [], l1, x, y, _, h2, h1 => by
    dsimp [QChain] at h2; subst h2
    exact (D.vId_comp (evalVChain φ l1 x y h1)).symm.trans
      (vComp_congr (congrArg D.vId (evalVChain_tgt φ l1 x y h1)) rfl)
  | e :: es, l1, x, y, _, ⟨_, hrest⟩, h1 => by
    dsimp only [evalVChain, evalVChainAux, List.cons_append]
    exact (vComp_congr rfl (evalVChain_append φ es l1 x y (X.vSrc e) hrest h1)).trans
      (D.vComp_assoc _ _ _ _ _).symm

private def evalH {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) (p : FreeH X) : D.graph.hArr :=
  evalHChain φ p.edges p.src p.tgt p.ok

private def evalV {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) (p : FreeV X) : D.graph.vArr :=
  evalVChain φ p.edges p.src p.tgt p.ok

private theorem evalH_single {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) (f : X.hArr) :
    evalH φ (qPathSingle (hQuiver X) f) = φ.onH f := by
  dsimp only [evalH, evalHChain, evalHChainAux, qPathSingle]
  exact (hComp_congr rfl (congrArg D.hId (φ.map_hSrc f).symm)).trans (D.hComp_id (φ.onH f))

private theorem evalV_single {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) (u : X.vArr) :
    evalV φ (qPathSingle (vQuiver X) u) = φ.onV u := by
  dsimp only [evalV, evalVChain, evalVChainAux, qPathSingle]
  exact (vComp_congr rfl (congrArg D.vId (φ.map_vSrc u).symm)).trans (D.vComp_id (φ.onV u))

private theorem evalH_comp {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (q p : FreeH X) (h : q.src = p.tgt) :
    evalH φ (qPathComp q p h) =
      D.hComp (evalH φ q) (evalH φ p)
        ((evalHChain_src φ _ _ _ _).trans ((congrArg φ.onObj h).trans (evalHChain_tgt φ _ _ _ _).symm)) := by
  cases q with
  | mk qs qt qe qok =>
    cases p with
    | mk ps pt pe pok =>
      dsimp at h
      subst h
      exact evalHChain_append φ qe pe ps qs qt qok pok

private theorem evalV_comp {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    (q p : FreeV X) (h : q.src = p.tgt) :
    evalV φ (qPathComp q p h) =
      D.vComp (evalV φ q) (evalV φ p)
        ((evalVChain_src φ _ _ _ _).trans ((congrArg φ.onObj h).trans (evalVChain_tgt φ _ _ _ _).symm)) := by
  cases q with
  | mk qs qt qe qok =>
    cases p with
    | mk ps pt pe pok =>
      dsimp at h
      subst h
      exact evalVChain_append φ qe pe ps qs qt qok pok

private def evalSqTerm {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    ∀ (e : SqTerm X), ValidSqTerm e →
      { s : D.graph.sq //
        D.graph.sqTop s = evalH φ (sqTermTop e) ∧
        D.graph.sqBot s = evalH φ (sqTermBot e) ∧
        D.graph.sqLeft s = evalV φ (sqTermLeft e) ∧
        D.graph.sqRight s = evalV φ (sqTermRight e) }
  | .gen α, _ =>
    ⟨φ.onSq α,
      (φ.map_sqTop α).trans (evalH_single φ (X.sqTop α)).symm,
      (φ.map_sqBot α).trans (evalH_single φ (X.sqBot α)).symm,
      (φ.map_sqLeft α).trans (evalV_single φ (X.sqLeft α)).symm,
      (φ.map_sqRight α).trans (evalV_single φ (X.sqRight α)).symm⟩
  | .hId u, _ =>
    ⟨D.sqHId (evalV φ u),
      (D.sqHId_top _).trans (congrArg D.hId (evalVChain_src φ _ _ _ _)),
      (D.sqHId_bot _).trans (congrArg D.hId (evalVChain_tgt φ _ _ _ _)),
      D.sqHId_left _,
      D.sqHId_right _⟩
  | .vId f, _ =>
    ⟨D.sqVId (evalH φ f),
      D.sqVId_top _,
      D.sqVId_bot _,
      (D.sqVId_left _).trans (congrArg D.vId (evalHChain_src φ _ _ _ _)),
      (D.sqVId_right _).trans (congrArg D.vId (evalHChain_tgt φ _ _ _ _))⟩
  | .hComp β α t b l r, h =>
    let rβ := evalSqTerm φ β h.1
    let rα := evalSqTerm φ α h.2.1
    have hcomp : D.graph.sqLeft rβ.1 = D.graph.sqRight rα.1 :=
      rβ.2.2.2.1.trans ((congrArg (evalV φ) h.2.2.1).trans rα.2.2.2.2.symm)
    ⟨D.sqHComp rβ.1 rα.1 hcomp,
      by
        rcases h.2.2.2.1 with ⟨ht, hteq⟩
        rw [D.sqHComp_top, sqTermTop, hteq, evalH_comp φ _ _ ht]
        congr 1
        · exact rβ.2.1
        · exact rα.2.1,
      by
        rcases h.2.2.2.2.1 with ⟨hb, hbeq⟩
        rw [D.sqHComp_bot, sqTermBot, hbeq, evalH_comp φ _ _ hb]
        congr 1
        · exact rβ.2.2.1
        · exact rα.2.2.1,
      (D.sqHComp_left _ _ _).trans (rα.2.2.2.1.trans (congrArg (evalV φ) h.2.2.2.2.2.1.symm)),
      (D.sqHComp_right _ _ _).trans (rβ.2.2.2.2.trans (congrArg (evalV φ) h.2.2.2.2.2.2.symm))⟩
  | .vComp β α t b l r, h =>
    let rβ := evalSqTerm φ β h.1
    let rα := evalSqTerm φ α h.2.1
    have hcomp : D.graph.sqTop rβ.1 = D.graph.sqBot rα.1 :=
      rβ.2.1.trans ((congrArg (evalH φ) h.2.2.1).trans rα.2.2.1.symm)
    ⟨D.sqVComp rβ.1 rα.1 hcomp,
      (D.sqVComp_top _ _ _).trans (rα.2.1.trans (congrArg (evalH φ) h.2.2.2.1.symm)),
      (D.sqVComp_bot _ _ _).trans (rβ.2.2.1.trans (congrArg (evalH φ) h.2.2.2.2.1.symm)),
      by
        rcases h.2.2.2.2.2.1 with ⟨hl, hleq⟩
        rw [D.sqVComp_left, sqTermLeft, hleq, evalV_comp φ _ _ hl]
        congr 1
        · exact rβ.2.2.2.1
        · exact rα.2.2.2.1,
      by
        rcases h.2.2.2.2.2.2 with ⟨hr, hreq⟩
        rw [D.sqVComp_right, sqTermRight, hreq, evalV_comp φ _ _ hr]
        congr 1
        · exact rβ.2.2.2.2
        · exact rα.2.2.2.2⟩

private theorem sqHComp_congr {D : StrictDblCat} {b1 b2 a1 a2 : D.graph.sq}
    (hb : b1 = b2) (ha : a1 = a2) (h1 : D.graph.sqLeft b1 = D.graph.sqRight a1)
    (h2 : D.graph.sqLeft b2 = D.graph.sqRight a2) :
    D.sqHComp b1 a1 h1 = D.sqHComp b2 a2 h2 := by
  subst hb; subst ha; rfl

private theorem sqVComp_congr {D : StrictDblCat} {b1 b2 a1 a2 : D.graph.sq}
    (hb : b1 = b2) (ha : a1 = a2) (h1 : D.graph.sqTop b1 = D.graph.sqBot a1)
    (h2 : D.graph.sqTop b2 = D.graph.sqBot a2) :
    D.sqVComp b1 a1 h1 = D.sqVComp b2 a2 h2 := by
  subst hb; subst ha; rfl

private theorem evalSqTerm_rel {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph)
    {a b : VSq X} (hr : SqRel X a b) :
    (evalSqTerm φ a.1 a.2).1 = (evalSqTerm φ b.1 b.2).1 := by
  induction hr with
  | hComp_left _ _ _ ih => exact sqHComp_congr ih rfl _ _
  | hComp_right _ _ _ ih => exact sqHComp_congr rfl ih _ _
  | vComp_left _ _ _ ih => exact sqVComp_congr ih rfl _ _
  | vComp_right _ _ _ ih => exact sqVComp_congr rfl ih _ _
  | hId_comp α =>
    exact (sqHComp_congr (congrArg D.sqHId (evalSqTerm φ α.1 α.2).2.2.2.2.symm) rfl _ _).trans
      (D.sqHId_comp _)
  | hComp_id α =>
    exact (sqHComp_congr rfl (congrArg D.sqHId (evalSqTerm φ α.1 α.2).2.2.2.1.symm) _ _).trans
      (D.sqHComp_id _)
  | hComp_assoc _ _ _ _ _ => exact D.sqHComp_assoc _ _ _ _ _
  | vId_comp α =>
    exact (sqVComp_congr (congrArg D.sqVId (evalSqTerm φ α.1 α.2).2.2.1.symm) rfl _ _).trans
      (D.sqVId_comp _)
  | vComp_id α =>
    exact (sqVComp_congr rfl (congrArg D.sqVId (evalSqTerm φ α.1 α.2).2.1.symm) _ _).trans
      (D.sqVComp_id _)
  | vComp_assoc _ _ _ _ _ => exact D.sqVComp_assoc _ _ _ _ _
  | hId_vId x => exact D.sqHId_vId (φ.onObj x)
  | hId_vComp v u h =>
    dsimp [vSqHId, vSqVComp, evalSqTerm]
    rw [evalV_comp]
    exact D.sqHId_vComp _ _ _
  | vId_hComp g f h =>
    dsimp [vSqVId, vSqHComp, evalSqTerm]
    rw [evalH_comp]
    exact D.sqVId_hComp _ _ _
  | interchange _ _ _ _ _ _ _ _ _ _ => exact D.interchange _ _ _ _ _ _ _ _ _ _

private def evalSq {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    FreeSq X → D.graph.sq :=
  Quot.lift (fun a => (evalSqTerm φ a.1 a.2).1) (fun _ _ hr => evalSqTerm_rel φ hr)

private def freeDblExt {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    StrictDblFunctor (freeStrictDblCat X) D where
  hom := {
    onObj := φ.onObj
    onH := evalH φ
    onV := evalV φ
    onSq := evalSq φ
    map_hSrc := fun p => evalHChain_src φ p.edges p.src p.tgt p.ok
    map_hTgt := fun p => evalHChain_tgt φ p.edges p.src p.tgt p.ok
    map_vSrc := fun p => evalVChain_src φ p.edges p.src p.tgt p.ok
    map_vTgt := fun p => evalVChain_tgt φ p.edges p.src p.tgt p.ok
    map_sqTop := Quot.ind fun a => (evalSqTerm φ a.1 a.2).2.1
    map_sqBot := Quot.ind fun a => (evalSqTerm φ a.1 a.2).2.2.1
    map_sqLeft := Quot.ind fun a => (evalSqTerm φ a.1 a.2).2.2.2.1
    map_sqRight := Quot.ind fun a => (evalSqTerm φ a.1 a.2).2.2.2.2
  }
  map_hId _ := rfl
  map_hComp g f h := evalH_comp φ g f h
  map_vId _ := rfl
  map_vComp v u h := evalV_comp φ v u h
  map_sqHId _ := rfl
  map_sqVId _ := rfl
  map_sqHComp := Quot.ind fun _ => Quot.ind fun _ _ => rfl
  map_sqVComp := Quot.ind fun _ => Quot.ind fun _ _ => rfl

private theorem freeDblExt_comp_eta {X : DblGraph} {D : StrictDblCat} (φ : DblGraphHom X D.graph) :
    DblGraphHom.comp (freeDblExt φ).hom (freeDblEta X) = φ := by
  apply dblGraphHom_ext
  · intro _; rfl
  · intro f; exact evalH_single φ f
  · intro u; exact evalV_single φ u
  · intro _; rfl

private theorem strictDblFunctor_ext {D E : StrictDblCat} {F G : StrictDblFunctor D E}
    (h : F.hom = G.hom) : F = G := by
  cases F; cases G; dsimp at h; subst h; rfl

private theorem freeDblExt_unique {X : DblGraph} {D : StrictDblCat}
    (H : StrictDblFunctor (freeStrictDblCat X) D) :
    H = freeDblExt (DblGraphHom.comp H.hom (freeDblEta X)) := by
  apply strictDblFunctor_ext
  let φ := DblGraphHom.comp H.hom (freeDblEta X)
  have hH : ∀ p : FreeH X, H.hom.onH p = evalH φ p := by
    rintro ⟨s, t, es, hok⟩
    induction es generalizing t with
    | nil =>
      dsimp [QChain] at hok; subst hok
      exact H.map_hId s
    | cons e es ih =>
      rcases hok with ⟨ht, hrest⟩
      subst ht
      have hm := H.map_hComp (qPathSingle (hQuiver X) e) ⟨s, X.hSrc e, es, hrest⟩ rfl
      dsimp only [evalH, evalHChain, evalHChainAux]
      exact hm.trans (hComp_congr rfl (ih (X.hSrc e) hrest))
  have hV : ∀ p : FreeV X, H.hom.onV p = evalV φ p := by
    rintro ⟨s, t, es, hok⟩
    induction es generalizing t with
    | nil =>
      dsimp [QChain] at hok; subst hok
      exact H.map_vId s
    | cons e es ih =>
      rcases hok with ⟨ht, hrest⟩
      subst ht
      have hm := H.map_vComp (qPathSingle (vQuiver X) e) ⟨s, X.vSrc e, es, hrest⟩ rfl
      dsimp only [evalV, evalVChain, evalVChainAux]
      exact hm.trans (vComp_congr rfl (ih (X.vSrc e) hrest))
  apply dblGraphHom_ext
  · intro _; rfl
  · exact hH
  · exact hV
  · apply Quot.ind
    rintro ⟨e, he⟩
    induction e with
    | gen α => rfl
    | hId u => exact (H.map_sqHId u).trans (congrArg D.sqHId (hV u))
    | vId f => exact (H.map_sqVId f).trans (congrArg D.sqVId (hH f))
    | hComp β α t b l r ihβ ihα =>
      rcases he with ⟨hβ, hα, hlr, ⟨ht, rfl⟩, ⟨hb, rfl⟩, rfl, rfl⟩
      have hm := H.map_sqHComp (Quot.mk (SqRel X) ⟨β, hβ⟩) (Quot.mk (SqRel X) ⟨α, hα⟩) hlr
      exact hm.trans (sqHComp_congr (ihβ hβ) (ihα hα) _ _)
    | vComp β α t b l r ihβ ihα =>
      rcases he with ⟨hβ, hα, htb, rfl, rfl, ⟨hl, rfl⟩, ⟨hr, rfl⟩⟩
      have hm := H.map_sqVComp (Quot.mk (SqRel X) ⟨β, hβ⟩) (Quot.mk (SqRel X) ⟨α, hα⟩) htb
      exact hm.trans (sqVComp_congr (ihβ hβ) (ihα hα) _ _)

private def strictDblFunctorId (D : StrictDblCat) : StrictDblFunctor D D where
  hom := DblGraphHom.id D.graph
  map_hId _ := rfl
  map_hComp _ _ _ := rfl
  map_vId _ := rfl
  map_vComp _ _ _ := rfl
  map_sqHId _ := rfl
  map_sqVId _ := rfl
  map_sqHComp _ _ _ := rfl
  map_sqVComp _ _ _ := rfl

private def strictDblFunctorComp {D E F : StrictDblCat}
    (G : StrictDblFunctor E F) (H : StrictDblFunctor D E) : StrictDblFunctor D F where
  hom := DblGraphHom.comp G.hom H.hom
  map_hId x := (congrArg G.hom.onH (H.map_hId x)).trans (G.map_hId _)
  map_hComp g f h := (congrArg G.hom.onH (H.map_hComp g f h)).trans (G.map_hComp _ _ _)
  map_vId x := (congrArg G.hom.onV (H.map_vId x)).trans (G.map_vId _)
  map_vComp v u h := (congrArg G.hom.onV (H.map_vComp v u h)).trans (G.map_vComp _ _ _)
  map_sqHId u := (congrArg G.hom.onSq (H.map_sqHId u)).trans (G.map_sqHId _)
  map_sqVId f := (congrArg G.hom.onSq (H.map_sqVId f)).trans (G.map_sqVId _)
  map_sqHComp β α h := (congrArg G.hom.onSq (H.map_sqHComp β α h)).trans (G.map_sqHComp _ _ _)
  map_sqVComp β α h := (congrArg G.hom.onSq (H.map_sqVComp β α h)).trans (G.map_sqVComp _ _ _)

private theorem dblGraphHom_comp_id {X Y : DblGraph} (f : DblGraphHom X Y) :
    DblGraphHom.comp f (DblGraphHom.id X) = f := by
  apply dblGraphHom_ext <;> intro _ <;> rfl

private theorem dblGraphHom_id_comp {X Y : DblGraph} (f : DblGraphHom X Y) :
    DblGraphHom.comp (DblGraphHom.id Y) f = f := by
  apply dblGraphHom_ext <;> intro _ <;> rfl

private theorem dblGraphHom_comp_assoc {W X Y Z : DblGraph}
    (h : DblGraphHom Y Z) (g : DblGraphHom X Y) (f : DblGraphHom W X) :
    DblGraphHom.comp (DblGraphHom.comp h g) f = DblGraphHom.comp h (DblGraphHom.comp g f) := by
  apply dblGraphHom_ext <;> intro _ <;> rfl

private theorem freeDblExt_comp {X : DblGraph} {D E : StrictDblCat}
    (G : StrictDblFunctor D E) (φ : DblGraphHom X D.graph) :
    strictDblFunctorComp G (freeDblExt φ) = freeDblExt (DblGraphHom.comp G.hom φ) := by
  rw [freeDblExt_unique (strictDblFunctorComp G (freeDblExt φ))]
  congr 1
  change DblGraphHom.comp (DblGraphHom.comp G.hom (freeDblExt φ).hom) (freeDblEta X) = _
  rw [dblGraphHom_comp_assoc, freeDblExt_comp_eta]

private def freeDblMonad : DblMonad where
  T X := (freeStrictDblCat X).graph
  map f := (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) f)).hom
  eta := freeDblEta
  mu X := (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph)).hom
  map_id X := by
    have h := freeDblExt_unique (strictDblFunctorId (freeStrictDblCat X))
    have h1 : DblGraphHom.comp (strictDblFunctorId (freeStrictDblCat X)).hom (freeDblEta X) =
        DblGraphHom.comp (freeDblEta X) (DblGraphHom.id X) := by
      exact (dblGraphHom_id_comp (freeDblEta X)).trans (dblGraphHom_comp_id (freeDblEta X)).symm
    rw [h1] at h
    exact (congrArg StrictDblFunctor.hom h).symm
  map_comp g f := by
    have h := freeDblExt_comp (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) g))
      (DblGraphHom.comp (freeDblEta _) f)
    have h1 : DblGraphHom.comp (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) g)).hom
        (DblGraphHom.comp (freeDblEta _) f) =
        DblGraphHom.comp (freeDblEta _) (DblGraphHom.comp g f) := by
      rw [← dblGraphHom_comp_assoc, freeDblExt_comp_eta, dblGraphHom_comp_assoc]
    rw [h1] at h
    exact (congrArg StrictDblFunctor.hom h).symm
  eta_nat f := freeDblExt_comp_eta (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) f)
  mu_nat f := by
    have hL := freeDblExt_comp (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) f))
      (DblGraphHom.id (freeStrictDblCat _).graph)
    have hR := freeDblExt_comp (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.id (freeStrictDblCat _).graph))
      (DblGraphHom.comp (freeDblEta _) (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) f)).hom)
    have heq : DblGraphHom.comp (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) f)).hom
        (DblGraphHom.id (freeStrictDblCat _).graph) =
        DblGraphHom.comp (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.id (freeStrictDblCat _).graph)).hom
          (DblGraphHom.comp (freeDblEta _) (freeDblExt (D := freeStrictDblCat _) (DblGraphHom.comp (freeDblEta _) f)).hom) := by
      rw [dblGraphHom_comp_id, ← dblGraphHom_comp_assoc, freeDblExt_comp_eta, dblGraphHom_id_comp]
    rw [heq] at hL
    exact (congrArg StrictDblFunctor.hom (hL.trans hR.symm))
  mu_eta X := freeDblExt_comp_eta (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph)
  mu_map_eta X := by
    have h := freeDblExt_comp (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph))
      (DblGraphHom.comp (freeDblEta (freeStrictDblCat X).graph) (freeDblEta X))
    have h1 : DblGraphHom.comp (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph)).hom
        (DblGraphHom.comp (freeDblEta (freeStrictDblCat X).graph) (freeDblEta X)) = freeDblEta X := by
      rw [← dblGraphHom_comp_assoc, freeDblExt_comp_eta, dblGraphHom_id_comp]
    rw [h1] at h
    have hid := freeDblExt_unique (strictDblFunctorId (freeStrictDblCat X))
    have hid1 : DblGraphHom.comp (strictDblFunctorId (freeStrictDblCat X)).hom (freeDblEta X) = freeDblEta X :=
      dblGraphHom_id_comp (freeDblEta X)
    rw [hid1] at hid
    exact congrArg StrictDblFunctor.hom (h.trans hid.symm)
  mu_assoc X := by
    have hL := freeDblExt_comp (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph))
      (DblGraphHom.id (freeStrictDblCat (freeStrictDblCat X).graph).graph)
    have hR := freeDblExt_comp (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph))
      (DblGraphHom.comp (freeDblEta (freeStrictDblCat X).graph)
        (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph)).hom)
    have heq : DblGraphHom.comp (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph)).hom
        (DblGraphHom.id (freeStrictDblCat (freeStrictDblCat X).graph).graph) =
        DblGraphHom.comp (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph)).hom
          (DblGraphHom.comp (freeDblEta (freeStrictDblCat X).graph)
            (freeDblExt (D := freeStrictDblCat X) (DblGraphHom.id (freeStrictDblCat X).graph)).hom) := by
      rw [dblGraphHom_comp_id, ← dblGraphHom_comp_assoc, freeDblExt_comp_eta, dblGraphHom_id_comp]
    rw [heq] at hL
    exact congrArg StrictDblFunctor.hom (hL.trans hR.symm)

/-! ### Monadicity of `StrictDblCat` for `freeDblMonad` -/

private def strictDblCatToAlg (D : StrictDblCat) : DblMonadAlg freeDblMonad where
  carrier := D.graph
  act := (freeDblExt (DblGraphHom.id D.graph)).hom
  act_eta := freeDblExt_comp_eta (DblGraphHom.id D.graph)
  act_mu := by
    have hL := freeDblExt_comp (freeDblExt (DblGraphHom.id D.graph))
      (DblGraphHom.id (freeStrictDblCat D.graph).graph)
    have hR := freeDblExt_comp (freeDblExt (DblGraphHom.id D.graph))
      (DblGraphHom.comp (freeDblEta D.graph) (freeDblExt (DblGraphHom.id D.graph)).hom)
    have heq : DblGraphHom.comp (freeDblExt (DblGraphHom.id D.graph)).hom (DblGraphHom.id (freeStrictDblCat D.graph).graph) =
        DblGraphHom.comp (freeDblExt (DblGraphHom.id D.graph)).hom
          (DblGraphHom.comp (freeDblEta D.graph) (freeDblExt (DblGraphHom.id D.graph)).hom) := by
      rw [dblGraphHom_comp_id, ← dblGraphHom_comp_assoc, freeDblExt_comp_eta, dblGraphHom_id_comp]
    rw [heq] at hL
    exact congrArg StrictDblFunctor.hom (hL.trans hR.symm)

private theorem alg_onObj (A : DblMonadAlg freeDblMonad) (x : A.carrier.obj) :
    A.act.onObj x = x :=
  congrFun (congrArg DblGraphHom.onObj A.act_eta) x

private theorem alg_onH_single (A : DblMonadAlg freeDblMonad) (f : A.carrier.hArr) :
    A.act.onH (qPathSingle (hQuiver A.carrier) f) = f :=
  congrFun (congrArg DblGraphHom.onH A.act_eta) f

private theorem alg_onV_single (A : DblMonadAlg freeDblMonad) (u : A.carrier.vArr) :
    A.act.onV (qPathSingle (vQuiver A.carrier) u) = u :=
  congrFun (congrArg DblGraphHom.onV A.act_eta) u

private theorem alg_onSq_gen (A : DblMonadAlg freeDblMonad) (α : A.carrier.sq) :
    A.act.onSq (Quot.mk _ (vSqGen α)) = α :=
  congrFun (congrArg DblGraphHom.onSq A.act_eta) α

private theorem alg_hComp_compat (A : DblMonadAlg freeDblMonad)
    (q p : FreeH A.carrier) (h : q.src = p.tgt) :
    A.act.onH (qPathComp q p h) =
      A.act.onH (qPathComp (qPathSingle (hQuiver A.carrier) (A.act.onH q))
        (qPathSingle (hQuiver A.carrier) (A.act.onH p))
        ((A.act.map_hSrc q).trans ((congrArg A.act.onObj h).trans (A.act.map_hTgt p).symm))) := by
  let x : FreeH (freeStrictDblCat A.carrier).graph :=
    qPathComp (qPathSingle (hQuiver (freeStrictDblCat A.carrier).graph) q)
      (qPathSingle (hQuiver (freeStrictDblCat A.carrier).graph) p) h
  have hmu := congrFun (congrArg DblGraphHom.onH A.act_mu) x
  have hL : (freeDblMonad.mu A.carrier).onH x = qPathComp q p h := by
    refine (evalH_comp (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) _ _ h).trans ?_
    dsimp only [freeStrictDblCat]
    exact qPathComp_congr
      (evalH_single (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) q)
      (evalH_single (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) p)
  have hR : (freeDblMonad.map A.act).onH x =
      qPathComp (qPathSingle (hQuiver A.carrier) (A.act.onH q))
        (qPathSingle (hQuiver A.carrier) (A.act.onH p))
        ((A.act.map_hSrc q).trans ((congrArg A.act.onObj h).trans (A.act.map_hTgt p).symm)) := by
    refine (evalH_comp (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) _ _ h).trans ?_
    dsimp only [freeStrictDblCat]
    exact qPathComp_congr
      (evalH_single (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) q)
      (evalH_single (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) p)
  exact (congrArg A.act.onH hL.symm).trans (hmu.trans (congrArg A.act.onH hR))

private theorem alg_vComp_compat (A : DblMonadAlg freeDblMonad)
    (q p : FreeV A.carrier) (h : q.src = p.tgt) :
    A.act.onV (qPathComp q p h) =
      A.act.onV (qPathComp (qPathSingle (vQuiver A.carrier) (A.act.onV q))
        (qPathSingle (vQuiver A.carrier) (A.act.onV p))
        ((A.act.map_vSrc q).trans ((congrArg A.act.onObj h).trans (A.act.map_vTgt p).symm))) := by
  let x : FreeV (freeStrictDblCat A.carrier).graph :=
    qPathComp (qPathSingle (vQuiver (freeStrictDblCat A.carrier).graph) q)
      (qPathSingle (vQuiver (freeStrictDblCat A.carrier).graph) p) h
  have hmu := congrFun (congrArg DblGraphHom.onV A.act_mu) x
  have hL : (freeDblMonad.mu A.carrier).onV x = qPathComp q p h := by
    refine (evalV_comp (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) _ _ h).trans ?_
    dsimp only [freeStrictDblCat]
    exact qPathComp_congr
      (evalV_single (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) q)
      (evalV_single (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) p)
  have hR : (freeDblMonad.map A.act).onV x =
      qPathComp (qPathSingle (vQuiver A.carrier) (A.act.onV q))
        (qPathSingle (vQuiver A.carrier) (A.act.onV p))
        ((A.act.map_vSrc q).trans ((congrArg A.act.onObj h).trans (A.act.map_vTgt p).symm)) := by
    refine (evalV_comp (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) _ _ h).trans ?_
    dsimp only [freeStrictDblCat]
    exact qPathComp_congr
      (evalV_single (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) q)
      (evalV_single (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) p)
  exact (congrArg A.act.onV hL.symm).trans (hmu.trans (congrArg A.act.onV hR))

private theorem alg_sqHComp_compat (A : DblMonadAlg freeDblMonad)
    (β α : FreeSq A.carrier) (h : freeSqLeft β = freeSqRight α) :
    A.act.onSq (freeSqHComp β α h) =
      A.act.onSq (freeSqHComp (Quot.mk _ (vSqGen (A.act.onSq β))) (Quot.mk _ (vSqGen (A.act.onSq α)))
        (congrArg (qPathSingle (vQuiver A.carrier))
          ((A.act.map_sqLeft β).trans ((congrArg A.act.onV h).trans (A.act.map_sqRight α).symm)))) := by
  let x : FreeSq (freeStrictDblCat A.carrier).graph :=
    freeSqHComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α))
      (congrArg (qPathSingle (vQuiver (freeStrictDblCat A.carrier).graph)) h)
  exact congrFun (congrArg DblGraphHom.onSq A.act_mu) x

private theorem alg_sqVComp_compat (A : DblMonadAlg freeDblMonad)
    (β α : FreeSq A.carrier) (h : freeSqTop β = freeSqBot α) :
    A.act.onSq (freeSqVComp β α h) =
      A.act.onSq (freeSqVComp (Quot.mk _ (vSqGen (A.act.onSq β))) (Quot.mk _ (vSqGen (A.act.onSq α)))
        (congrArg (qPathSingle (hQuiver A.carrier))
          ((A.act.map_sqTop β).trans ((congrArg A.act.onH h).trans (A.act.map_sqBot α).symm)))) := by
  let x : FreeSq (freeStrictDblCat A.carrier).graph :=
    freeSqVComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α))
      (congrArg (qPathSingle (hQuiver (freeStrictDblCat A.carrier).graph)) h)
  exact congrFun (congrArg DblGraphHom.onSq A.act_mu) x

private theorem alg_sqHId_compat (A : DblMonadAlg freeDblMonad) (u : FreeV A.carrier) :
    A.act.onSq (Quot.mk _ (vSqHId u)) =
      A.act.onSq (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) (A.act.onV u)))) := by
  let x : FreeSq (freeStrictDblCat A.carrier).graph :=
    Quot.mk _ (vSqHId (qPathSingle (vQuiver (freeStrictDblCat A.carrier).graph) u))
  have hmu := congrFun (congrArg DblGraphHom.onSq A.act_mu) x
  have hL : (freeDblMonad.mu A.carrier).onSq x = Quot.mk _ (vSqHId u) :=
    congrArg (fun v => Quot.mk (SqRel A.carrier) (vSqHId v))
      (evalV_single (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) u)
  have hR : (freeDblMonad.map A.act).onSq x =
      Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) (A.act.onV u))) :=
    congrArg (fun v => Quot.mk (SqRel A.carrier) (vSqHId v))
      (evalV_single (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) u)
  exact (congrArg A.act.onSq hL.symm).trans (hmu.trans (congrArg A.act.onSq hR))

private theorem alg_sqVId_compat (A : DblMonadAlg freeDblMonad) (f : FreeH A.carrier) :
    A.act.onSq (Quot.mk _ (vSqVId f)) =
      A.act.onSq (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) (A.act.onH f)))) := by
  let x : FreeSq (freeStrictDblCat A.carrier).graph :=
    Quot.mk _ (vSqVId (qPathSingle (hQuiver (freeStrictDblCat A.carrier).graph) f))
  have hmu := congrFun (congrArg DblGraphHom.onSq A.act_mu) x
  have hL : (freeDblMonad.mu A.carrier).onSq x = Quot.mk _ (vSqVId f) :=
    congrArg (fun g => Quot.mk (SqRel A.carrier) (vSqVId g))
      (evalH_single (D := freeStrictDblCat A.carrier) (DblGraphHom.id (freeStrictDblCat A.carrier).graph) f)
  have hR : (freeDblMonad.map A.act).onSq x =
      Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) (A.act.onH f))) :=
    congrArg (fun g => Quot.mk (SqRel A.carrier) (vSqVId g))
      (evalH_single (D := freeStrictDblCat A.carrier) (DblGraphHom.comp (freeDblEta A.carrier) A.act) f)
  exact (congrArg A.act.onSq hL.symm).trans (hmu.trans (congrArg A.act.onSq hR))

private theorem freeSqHComp_congr {X : DblGraph} {b1 b2 a1 a2 : FreeSq X}
    (hb : b1 = b2) (ha : a1 = a2) {h1 : freeSqLeft b1 = freeSqRight a1} {h2 : freeSqLeft b2 = freeSqRight a2} :
    freeSqHComp b1 a1 h1 = freeSqHComp b2 a2 h2 := by
  subst hb; subst ha; rfl

private theorem freeSqVComp_congr {X : DblGraph} {b1 b2 a1 a2 : FreeSq X}
    (hb : b1 = b2) (ha : a1 = a2) {h1 : freeSqTop b1 = freeSqBot a1} {h2 : freeSqTop b2 = freeSqBot a2} :
    freeSqVComp b1 a1 h1 = freeSqVComp b2 a2 h2 := by
  subst hb; subst ha; rfl

private def algToStrictDblCat (A : DblMonadAlg freeDblMonad) : StrictDblCat where
  graph := A.carrier
  hId x := A.act.onH (qPathId (hQuiver A.carrier) x)
  hComp g f h := A.act.onH (qPathComp (qPathSingle (hQuiver A.carrier) g) (qPathSingle (hQuiver A.carrier) f) h)
  vId x := A.act.onV (qPathId (vQuiver A.carrier) x)
  vComp v u h := A.act.onV (qPathComp (qPathSingle (vQuiver A.carrier) v) (qPathSingle (vQuiver A.carrier) u) h)
  sqHId u := A.act.onSq (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) u)))
  sqVId f := A.act.onSq (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) f)))
  sqHComp β α h := A.act.onSq (freeSqHComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (vQuiver A.carrier)) h))
  sqVComp β α h := A.act.onSq (freeSqVComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (hQuiver A.carrier)) h))
  hId_src x := (A.act.map_hSrc _).trans (alg_onObj A x)
  hId_tgt x := (A.act.map_hTgt _).trans (alg_onObj A x)
  hComp_src g f h := (A.act.map_hSrc _).trans (alg_onObj A _)
  hComp_tgt g f h := (A.act.map_hTgt _).trans (alg_onObj A _)
  hId_comp f :=
    (congrArg A.act.onH (qPathComp_congr rfl (congrArg (qPathSingle (hQuiver A.carrier)) (alg_onH_single A f).symm))).trans
      ((alg_hComp_compat A (qPathId (hQuiver A.carrier) (A.carrier.hTgt f)) (qPathSingle (hQuiver A.carrier) f) rfl).symm.trans
        ((congrArg A.act.onH (qPath_id_comp (qPathSingle (hQuiver A.carrier) f))).trans (alg_onH_single A f)))
  hComp_id f :=
    (congrArg A.act.onH (qPathComp_congr (congrArg (qPathSingle (hQuiver A.carrier)) (alg_onH_single A f).symm) rfl)).trans
      ((alg_hComp_compat A (qPathSingle (hQuiver A.carrier) f) (qPathId (hQuiver A.carrier) (A.carrier.hSrc f)) rfl).symm.trans
        ((congrArg A.act.onH (qPath_comp_id (qPathSingle (hQuiver A.carrier) f))).trans (alg_onH_single A f)))
  hComp_assoc k g f hkg hgf := by
    have hL := alg_hComp_compat A
      (qPathComp (qPathSingle (hQuiver A.carrier) k) (qPathSingle (hQuiver A.carrier) g) hkg)
      (qPathSingle (hQuiver A.carrier) f) hgf
    have hR := alg_hComp_compat A
      (qPathSingle (hQuiver A.carrier) k)
      (qPathComp (qPathSingle (hQuiver A.carrier) g) (qPathSingle (hQuiver A.carrier) f) hgf) hkg
    refine Eq.trans ?_ (hL.symm.trans ((congrArg A.act.onH (qPath_comp_assoc _ _ _ hkg hgf)).trans (hR.trans ?_)))
    · exact congrArg A.act.onH (qPathComp_congr rfl (congrArg (qPathSingle (hQuiver A.carrier)) (alg_onH_single A f).symm))
    · exact congrArg A.act.onH (qPathComp_congr (congrArg (qPathSingle (hQuiver A.carrier)) (alg_onH_single A k)) rfl)
  vId_src x := (A.act.map_vSrc _).trans (alg_onObj A x)
  vId_tgt x := (A.act.map_vTgt _).trans (alg_onObj A x)
  vComp_src v u h := (A.act.map_vSrc _).trans (alg_onObj A _)
  vComp_tgt v u h := (A.act.map_vTgt _).trans (alg_onObj A _)
  vId_comp u :=
    (congrArg A.act.onV (qPathComp_congr rfl (congrArg (qPathSingle (vQuiver A.carrier)) (alg_onV_single A u).symm))).trans
      ((alg_vComp_compat A (qPathId (vQuiver A.carrier) (A.carrier.vTgt u)) (qPathSingle (vQuiver A.carrier) u) rfl).symm.trans
        ((congrArg A.act.onV (qPath_id_comp (qPathSingle (vQuiver A.carrier) u))).trans (alg_onV_single A u)))
  vComp_id u :=
    (congrArg A.act.onV (qPathComp_congr (congrArg (qPathSingle (vQuiver A.carrier)) (alg_onV_single A u).symm) rfl)).trans
      ((alg_vComp_compat A (qPathSingle (vQuiver A.carrier) u) (qPathId (vQuiver A.carrier) (A.carrier.vSrc u)) rfl).symm.trans
        ((congrArg A.act.onV (qPath_comp_id (qPathSingle (vQuiver A.carrier) u))).trans (alg_onV_single A u)))
  vComp_assoc w v u hwv hvu := by
    have hL := alg_vComp_compat A
      (qPathComp (qPathSingle (vQuiver A.carrier) w) (qPathSingle (vQuiver A.carrier) v) hwv)
      (qPathSingle (vQuiver A.carrier) u) hvu
    have hR := alg_vComp_compat A
      (qPathSingle (vQuiver A.carrier) w)
      (qPathComp (qPathSingle (vQuiver A.carrier) v) (qPathSingle (vQuiver A.carrier) u) hvu) hwv
    refine Eq.trans ?_ (hL.symm.trans ((congrArg A.act.onV (qPath_comp_assoc _ _ _ hwv hvu)).trans (hR.trans ?_)))
    · exact congrArg A.act.onV (qPathComp_congr rfl (congrArg (qPathSingle (vQuiver A.carrier)) (alg_onV_single A u).symm))
    · exact congrArg A.act.onV (qPathComp_congr (congrArg (qPathSingle (vQuiver A.carrier)) (alg_onV_single A w)) rfl)
  sqHId_top u := A.act.map_sqTop _
  sqHId_bot u := A.act.map_sqBot _
  sqHId_left u := (A.act.map_sqLeft _).trans (alg_onV_single A u)
  sqHId_right u := (A.act.map_sqRight _).trans (alg_onV_single A u)
  sqVId_top f := (A.act.map_sqTop _).trans (alg_onH_single A f)
  sqVId_bot f := (A.act.map_sqBot _).trans (alg_onH_single A f)
  sqVId_left f := A.act.map_sqLeft _
  sqVId_right f := A.act.map_sqRight _
  sqHComp_top β α h := A.act.map_sqTop _
  sqHComp_bot β α h := A.act.map_sqBot _
  sqHComp_left β α h := (A.act.map_sqLeft _).trans (alg_onV_single A _)
  sqHComp_right β α h := (A.act.map_sqRight _).trans (alg_onV_single A _)
  sqVComp_top β α h := (A.act.map_sqTop _).trans (alg_onH_single A _)
  sqVComp_bot β α h := (A.act.map_sqBot _).trans (alg_onH_single A _)
  sqVComp_left β α h := A.act.map_sqLeft _
  sqVComp_right β α h := A.act.map_sqRight _
  sqHId_comp α := by
    have hc := alg_sqHComp_compat A (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) (A.carrier.sqRight α))))
      (Quot.mk _ (vSqGen α)) rfl
    refine Eq.trans ?_ (hc.symm.trans ((congrArg A.act.onSq (Quot.sound (SqRel.hId_comp (vSqGen α)))).trans (alg_onSq_gen A α)))
    exact congrArg A.act.onSq (freeSqHComp_congr rfl (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A α).symm))
  sqHComp_id α := by
    have hc := alg_sqHComp_compat A (Quot.mk _ (vSqGen α))
      (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) (A.carrier.sqLeft α)))) rfl
    refine Eq.trans ?_ (hc.symm.trans ((congrArg A.act.onSq (Quot.sound (SqRel.hComp_id (vSqGen α)))).trans (alg_onSq_gen A α)))
    exact congrArg A.act.onSq (freeSqHComp_congr (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A α).symm) rfl)
  sqHComp_assoc γ β α hγβ hβα := by
    have hL := alg_sqHComp_compat A
      (freeSqHComp (Quot.mk _ (vSqGen γ)) (Quot.mk _ (vSqGen β)) (congrArg (qPathSingle (vQuiver A.carrier)) hγβ))
      (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (vQuiver A.carrier)) hβα)
    have hR := alg_sqHComp_compat A
      (Quot.mk _ (vSqGen γ))
      (freeSqHComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (vQuiver A.carrier)) hβα))
      (congrArg (qPathSingle (vQuiver A.carrier)) hγβ)
    refine Eq.trans ?_ (hL.symm.trans ((congrArg A.act.onSq (Quot.sound (SqRel.hComp_assoc (vSqGen γ) (vSqGen β) (vSqGen α)
      (congrArg (qPathSingle (vQuiver A.carrier)) hγβ) (congrArg (qPathSingle (vQuiver A.carrier)) hβα)))).trans (hR.trans ?_)))
    · exact congrArg A.act.onSq (freeSqHComp_congr rfl (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A α).symm))
    · exact congrArg A.act.onSq (freeSqHComp_congr (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A γ)) rfl)
  sqVId_comp α := by
    have hc := alg_sqVComp_compat A (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) (A.carrier.sqBot α))))
      (Quot.mk _ (vSqGen α)) rfl
    refine Eq.trans ?_ (hc.symm.trans ((congrArg A.act.onSq (Quot.sound (SqRel.vId_comp (vSqGen α)))).trans (alg_onSq_gen A α)))
    exact congrArg A.act.onSq (freeSqVComp_congr rfl (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A α).symm))
  sqVComp_id α := by
    have hc := alg_sqVComp_compat A (Quot.mk _ (vSqGen α))
      (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) (A.carrier.sqTop α)))) rfl
    refine Eq.trans ?_ (hc.symm.trans ((congrArg A.act.onSq (Quot.sound (SqRel.vComp_id (vSqGen α)))).trans (alg_onSq_gen A α)))
    exact congrArg A.act.onSq (freeSqVComp_congr (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A α).symm) rfl)
  sqVComp_assoc γ β α hγβ hβα := by
    have hL := alg_sqVComp_compat A
      (freeSqVComp (Quot.mk _ (vSqGen γ)) (Quot.mk _ (vSqGen β)) (congrArg (qPathSingle (hQuiver A.carrier)) hγβ))
      (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (hQuiver A.carrier)) hβα)
    have hR := alg_sqVComp_compat A
      (Quot.mk _ (vSqGen γ))
      (freeSqVComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (hQuiver A.carrier)) hβα))
      (congrArg (qPathSingle (hQuiver A.carrier)) hγβ)
    refine Eq.trans ?_ (hL.symm.trans ((congrArg A.act.onSq (Quot.sound (SqRel.vComp_assoc (vSqGen γ) (vSqGen β) (vSqGen α)
      (congrArg (qPathSingle (hQuiver A.carrier)) hγβ) (congrArg (qPathSingle (hQuiver A.carrier)) hβα)))).trans (hR.trans ?_)))
    · exact congrArg A.act.onSq (freeSqVComp_congr rfl (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A α).symm))
    · exact congrArg A.act.onSq (freeSqVComp_congr (congrArg (fun s => Quot.mk (SqRel A.carrier) (vSqGen s)) (alg_onSq_gen A γ)) rfl)
  sqHId_vId x :=
    (alg_sqHId_compat A (qPathId (vQuiver A.carrier) x)).symm.trans
      ((congrArg A.act.onSq (Quot.sound (SqRel.hId_vId x))).trans
        (alg_sqVId_compat A (qPathId (hQuiver A.carrier) x)))
  sqHId_vComp v u h :=
    (alg_sqHId_compat A (qPathComp (qPathSingle (vQuiver A.carrier) v) (qPathSingle (vQuiver A.carrier) u) h)).symm.trans
      ((congrArg A.act.onSq (Quot.sound (SqRel.hId_vComp (qPathSingle (vQuiver A.carrier) v) (qPathSingle (vQuiver A.carrier) u) h))).trans
        (alg_sqVComp_compat A (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) v)))
          (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) u)))
          (congrArg (qPathId (hQuiver A.carrier)) h)))
  sqVId_hComp g f h :=
    (alg_sqVId_compat A (qPathComp (qPathSingle (hQuiver A.carrier) g) (qPathSingle (hQuiver A.carrier) f) h)).symm.trans
      ((congrArg A.act.onSq (Quot.sound (SqRel.vId_hComp (qPathSingle (hQuiver A.carrier) g) (qPathSingle (hQuiver A.carrier) f) h))).trans
        (alg_sqHComp_compat A (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) g)))
          (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) f)))
          (congrArg (qPathId (vQuiver A.carrier)) h)))
  interchange α11 α12 α21 α22 h1 h2 v1 v2 hv hh := by
    have hv' : freeSqTop (freeSqHComp (Quot.mk _ (vSqGen α22)) (Quot.mk _ (vSqGen α21)) (congrArg (qPathSingle (vQuiver A.carrier)) h2)) =
        freeSqBot (freeSqHComp (Quot.mk _ (vSqGen α12)) (Quot.mk _ (vSqGen α11)) (congrArg (qPathSingle (vQuiver A.carrier)) h1)) := by
      dsimp [freeSqTop, freeSqBot, freeSqHComp, sqTermTop, sqTermBot]
      exact qPathComp_congr (congrArg (qPathSingle (hQuiver A.carrier)) v2) (congrArg (qPathSingle (hQuiver A.carrier)) v1)
    have hh' : freeSqLeft (freeSqVComp (Quot.mk _ (vSqGen α22)) (Quot.mk _ (vSqGen α12)) (congrArg (qPathSingle (hQuiver A.carrier)) v2)) =
        freeSqRight (freeSqVComp (Quot.mk _ (vSqGen α21)) (Quot.mk _ (vSqGen α11)) (congrArg (qPathSingle (hQuiver A.carrier)) v1)) := by
      dsimp [freeSqLeft, freeSqRight, freeSqVComp, sqTermLeft, sqTermRight]
      exact qPathComp_congr (congrArg (qPathSingle (vQuiver A.carrier)) h2) (congrArg (qPathSingle (vQuiver A.carrier)) h1)
    have hL := alg_sqVComp_compat A
      (freeSqHComp (Quot.mk _ (vSqGen α22)) (Quot.mk _ (vSqGen α21)) (congrArg (qPathSingle (vQuiver A.carrier)) h2))
      (freeSqHComp (Quot.mk _ (vSqGen α12)) (Quot.mk _ (vSqGen α11)) (congrArg (qPathSingle (vQuiver A.carrier)) h1)) hv'
    have hR := alg_sqHComp_compat A
      (freeSqVComp (Quot.mk _ (vSqGen α22)) (Quot.mk _ (vSqGen α12)) (congrArg (qPathSingle (hQuiver A.carrier)) v2))
      (freeSqVComp (Quot.mk _ (vSqGen α21)) (Quot.mk _ (vSqGen α11)) (congrArg (qPathSingle (hQuiver A.carrier)) v1)) hh'
    refine Eq.trans ?_ (hL.symm.trans ((congrArg A.act.onSq (Quot.sound (SqRel.interchange (vSqGen α11) (vSqGen α12) (vSqGen α21) (vSqGen α22)
      (congrArg (qPathSingle (vQuiver A.carrier)) h1) (congrArg (qPathSingle (vQuiver A.carrier)) h2)
      (congrArg (qPathSingle (hQuiver A.carrier)) v1) (congrArg (qPathSingle (hQuiver A.carrier)) v2) hv' hh'))).trans (hR.trans ?_)))
    · exact congrArg A.act.onSq (freeSqVComp_congr rfl rfl)
    · exact congrArg A.act.onSq (freeSqHComp_congr rfl rfl)

private theorem alg_roundtrip (A : DblMonadAlg freeDblMonad) :
    strictDblCatToAlg (algToStrictDblCat A) = A := by
  let F : StrictDblFunctor (freeStrictDblCat A.carrier) (algToStrictDblCat A) := {
    hom := A.act
    map_hId := fun x => congrArg A.act.onH (congrArg (qPathId (hQuiver A.carrier)) (alg_onObj A x).symm)
    map_hComp := fun g f h => alg_hComp_compat A g f h
    map_vId := fun x => congrArg A.act.onV (congrArg (qPathId (vQuiver A.carrier)) (alg_onObj A x).symm)
    map_vComp := fun v u h => alg_vComp_compat A v u h
    map_sqHId := fun u => alg_sqHId_compat A u
    map_sqVId := fun f => alg_sqVId_compat A f
    map_sqHComp := fun β α h => alg_sqHComp_compat A β α h
    map_sqVComp := fun β α h => alg_sqVComp_compat A β α h
  }
  have huniq := freeDblExt_unique F
  have hcomp : DblGraphHom.comp F.hom (freeDblEta A.carrier) = DblGraphHom.id A.carrier := A.act_eta
  rw [hcomp] at huniq
  have hact : (freeDblExt (D := algToStrictDblCat A) (DblGraphHom.id A.carrier)).hom = A.act :=
    (congrArg StrictDblFunctor.hom huniq).symm
  cases A with
  | mk car act aeta amu =>
    dsimp [strictDblCatToAlg, algToStrictDblCat] at hact ⊢
    congr 1

private theorem dblCat_roundtrip (D : StrictDblCat) :
    algToStrictDblCat (strictDblCatToAlg D) = D := by
  have h2 : (algToStrictDblCat (strictDblCatToAlg D)).hComp = D.hComp := by
    funext g f h
    exact (evalH_comp (D := D) (DblGraphHom.id D.graph) _ _ h).trans
      (hComp_congr (evalH_single (D := D) (DblGraphHom.id D.graph) g)
        (evalH_single (D := D) (DblGraphHom.id D.graph) f))
  have h4 : (algToStrictDblCat (strictDblCatToAlg D)).vComp = D.vComp := by
    funext v u h
    exact (evalV_comp (D := D) (DblGraphHom.id D.graph) _ _ h).trans
      (vComp_congr (evalV_single (D := D) (DblGraphHom.id D.graph) v)
        (evalV_single (D := D) (DblGraphHom.id D.graph) u))
  have h5 : (algToStrictDblCat (strictDblCatToAlg D)).sqHId = D.sqHId := by
    funext u
    exact congrArg D.sqHId (evalV_single (D := D) (DblGraphHom.id D.graph) u)
  have h6 : (algToStrictDblCat (strictDblCatToAlg D)).sqVId = D.sqVId := by
    funext f
    exact congrArg D.sqVId (evalH_single (D := D) (DblGraphHom.id D.graph) f)
  cases D with
  | mk graph hId hComp vId vComp sqHId sqVId sqHComp sqVComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp [algToStrictDblCat, strictDblCatToAlg] at h2 h4 h5 h6 ⊢
    congr 1

private theorem dblAlgHom_ext {M : DblMonad} {A B : DblMonadAlg M} {f g : DblAlgHom A B}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

private theorem part2 :
    ∃ (M : DblMonad)
      (toCat : DblMonadAlg M → StrictDblCat)
      (ofCat : StrictDblCat → DblMonadAlg M),
      (∀ A, (toCat A).graph = A.carrier) ∧
      (∀ A, ofCat (toCat A) = A) ∧
      (∀ D, toCat (ofCat D) = D) ∧
      (∀ A B : DblMonadAlg M,
        ∃ (toF : DblAlgHom A B → StrictDblFunctor (toCat A) (toCat B))
          (ofF : StrictDblFunctor (toCat A) (toCat B) → DblAlgHom A B),
          (∀ f, ofF (toF f) = f) ∧ (∀ F, toF (ofF F) = F)) := by
  refine ⟨freeDblMonad, algToStrictDblCat, strictDblCatToAlg,
          fun _ => rfl, alg_roundtrip, dblCat_roundtrip, ?_⟩
  intro A B
  let toF : DblAlgHom A B → StrictDblFunctor (algToStrictDblCat A) (algToStrictDblCat B) :=
    fun f => {
      hom := f.hom
      map_hId := fun x => congrFun (congrArg DblGraphHom.onH f.comm) (qPathId (hQuiver A.carrier) x)
      map_hComp := fun g f1 h => by
        have hc := congrFun (congrArg DblGraphHom.onH f.comm)
          (qPathComp (qPathSingle (hQuiver A.carrier) g) (qPathSingle (hQuiver A.carrier) f1) h)
        have hR : (freeDblMonad.map f.hom).onH
            (qPathComp (qPathSingle (hQuiver A.carrier) g) (qPathSingle (hQuiver A.carrier) f1) h) =
            qPathComp (qPathSingle (hQuiver B.carrier) (f.hom.onH g)) (qPathSingle (hQuiver B.carrier) (f.hom.onH f1))
              ((f.hom.map_hSrc g).trans ((congrArg f.hom.onObj h).trans (f.hom.map_hTgt f1).symm)) := by
          refine (evalH_comp (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) _ _ h).trans ?_
          dsimp only [freeStrictDblCat]
          exact qPathComp_congr
            (evalH_single (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) g)
            (evalH_single (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) f1)
        exact hc.trans (congrArg B.act.onH hR)
      map_vId := fun x => congrFun (congrArg DblGraphHom.onV f.comm) (qPathId (vQuiver A.carrier) x)
      map_vComp := fun v u h => by
        have hc := congrFun (congrArg DblGraphHom.onV f.comm)
          (qPathComp (qPathSingle (vQuiver A.carrier) v) (qPathSingle (vQuiver A.carrier) u) h)
        have hR : (freeDblMonad.map f.hom).onV
            (qPathComp (qPathSingle (vQuiver A.carrier) v) (qPathSingle (vQuiver A.carrier) u) h) =
            qPathComp (qPathSingle (vQuiver B.carrier) (f.hom.onV v)) (qPathSingle (vQuiver B.carrier) (f.hom.onV u))
              ((f.hom.map_vSrc v).trans ((congrArg f.hom.onObj h).trans (f.hom.map_vTgt u).symm)) := by
          refine (evalV_comp (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) _ _ h).trans ?_
          dsimp only [freeStrictDblCat]
          exact qPathComp_congr
            (evalV_single (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) v)
            (evalV_single (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) u)
        exact hc.trans (congrArg B.act.onV hR)
      map_sqHId := fun u => by
        have hc := congrFun (congrArg DblGraphHom.onSq f.comm)
          (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) u)))
        have hR : (freeDblMonad.map f.hom).onSq (Quot.mk _ (vSqHId (qPathSingle (vQuiver A.carrier) u))) =
            Quot.mk _ (vSqHId (qPathSingle (vQuiver B.carrier) (f.hom.onV u))) :=
          congrArg (fun v => Quot.mk (SqRel B.carrier) (vSqHId v))
            (evalV_single (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) u)
        exact hc.trans (congrArg B.act.onSq hR)
      map_sqVId := fun g => by
        have hc := congrFun (congrArg DblGraphHom.onSq f.comm)
          (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) g)))
        have hR : (freeDblMonad.map f.hom).onSq (Quot.mk _ (vSqVId (qPathSingle (hQuiver A.carrier) g))) =
            Quot.mk _ (vSqVId (qPathSingle (hQuiver B.carrier) (f.hom.onH g))) :=
          congrArg (fun h => Quot.mk (SqRel B.carrier) (vSqVId h))
            (evalH_single (D := freeStrictDblCat B.carrier) (DblGraphHom.comp (freeDblEta B.carrier) f.hom) g)
        exact hc.trans (congrArg B.act.onSq hR)
      map_sqHComp := fun β α h =>
        congrFun (congrArg DblGraphHom.onSq f.comm)
          (freeSqHComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (vQuiver A.carrier)) h))
      map_sqVComp := fun β α h =>
        congrFun (congrArg DblGraphHom.onSq f.comm)
          (freeSqVComp (Quot.mk _ (vSqGen β)) (Quot.mk _ (vSqGen α)) (congrArg (qPathSingle (hQuiver A.carrier)) h))
    }
  let ofF : StrictDblFunctor (algToStrictDblCat A) (algToStrictDblCat B) → DblAlgHom A B :=
    fun F => {
      hom := F.hom
      comm := by
        have hact_eq : ∀ {X Y : DblMonadAlg freeDblMonad} (_ : X = Y), HEq X.act Y.act := fun h => by subst h; exact HEq.rfl
        have hA : (strictDblCatToAlg (algToStrictDblCat A)).act = A.act := eq_of_heq (hact_eq (alg_roundtrip A))
        have hB : (strictDblCatToAlg (algToStrictDblCat B)).act = B.act := eq_of_heq (hact_eq (alg_roundtrip B))
        rw [← hA, ← hB]
        have h1 := freeDblExt_comp F (DblGraphHom.id A.carrier)
        have h2 := freeDblExt_comp (freeDblExt (D := algToStrictDblCat B) (DblGraphHom.id B.carrier))
          (DblGraphHom.comp (freeDblEta B.carrier) F.hom)
        have heq : DblGraphHom.comp F.hom (DblGraphHom.id A.carrier) =
            DblGraphHom.comp (freeDblExt (D := algToStrictDblCat B) (DblGraphHom.id B.carrier)).hom
              (DblGraphHom.comp (freeDblEta B.carrier) F.hom) := by
          let fh : DblGraphHom A.carrier B.carrier := F.hom
          change DblGraphHom.comp fh (DblGraphHom.id A.carrier) =
            DblGraphHom.comp (freeDblExt (D := algToStrictDblCat B) (DblGraphHom.id B.carrier)).hom
              (DblGraphHom.comp (freeDblEta B.carrier) fh)
          rw [dblGraphHom_comp_id, ← dblGraphHom_comp_assoc]
          have hce : DblGraphHom.comp (freeDblExt (D := algToStrictDblCat B) (DblGraphHom.id B.carrier)).hom
              (freeDblEta B.carrier) = DblGraphHom.id B.carrier :=
            freeDblExt_comp_eta (D := algToStrictDblCat B) (DblGraphHom.id B.carrier)
          rw [hce]
          exact dblGraphHom_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rw [heq] at h1
        exact congrArg StrictDblFunctor.hom (h1.trans h2.symm)
    }
  exact ⟨toF, ofF, fun _ => dblAlgHom_ext rfl, fun _ => strictDblFunctor_ext rfl⟩

end Part2

/-! ## Part 3: Free Virtual Double Category Monad and Monadicity over `VDblGraph` -/

section Part3

private def vdVQuiver (Y : VDblGraph) : Quiver := ⟨Y.obj, Y.vArr, Y.vSrc, Y.vTgt⟩

private abbrev FreeVP (Y : VDblGraph) := QPath (vdVQuiver Y)

/-- Constructive lifting of a list of quotient elements to a quotient of lists
    modulo `ListRel r` (when `r` is reflexive). -/
private inductive ListRel {α : Type} (r : α → α → Prop) : List α → List α → Prop where
  | nil : ListRel r [] []
  | cons {a b : α} {l1 l2 : List α} : r a b → ListRel r l1 l2 → ListRel r (a :: l1) (b :: l2)

private theorem listRel_refl {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) :
    ∀ l : List α, ListRel r l l
  | [] => .nil
  | a :: l => .cons (hr a) (listRel_refl hr l)

private def quotList {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) :
    List (Quot r) → Quot (ListRel r)
  | [] => Quot.mk _ []
  | x :: xs =>
    Quot.lift
      (fun a =>
        Quot.lift
          (fun l => Quot.mk (ListRel r) (a :: l))
          (fun _ _ hl => Quot.sound (ListRel.cons (hr a) hl))
          (quotList hr xs))
      (fun a b ha =>
        @Quot.ind (List α) (ListRel r)
          (fun q =>
            Quot.lift (fun l => Quot.mk (ListRel r) (a :: l))
              (fun _ _ hl => Quot.sound (ListRel.cons (hr a) hl)) q =
            Quot.lift (fun l => Quot.mk (ListRel r) (b :: l))
              (fun _ _ hl => Quot.sound (ListRel.cons (hr b) hl)) q)
          (fun l => Quot.sound (ListRel.cons ha (listRel_refl hr l)))
          (quotList hr xs))
      x

private theorem quotList_map_mk {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) :
    ∀ l : List α, quotList hr (l.map (Quot.mk r)) = Quot.mk (ListRel r) l
  | [] => rfl
  | a :: l => by
    change Quot.lift (fun l' => Quot.mk (ListRel r) (a :: l')) _ (quotList hr (l.map (Quot.mk r))) = _
    rw [quotList_map_mk hr l]

private def quotListProj {α : Type} {r : α → α → Prop} : Quot (ListRel r) → List (Quot r) :=
  Quot.lift (List.map (Quot.mk r)) (fun _ _ h => by
    induction h with
    | nil => rfl
    | cons hab _ ih => exact congrArg₂ List.cons (Quot.sound hab) ih)

private theorem quotListProj_quotList {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) :
    ∀ l : List (Quot r), quotListProj (quotList hr l) = l
  | [] => rfl
  | x :: xs =>
    @Quot.ind α r (fun x => quotListProj (quotList hr (x :: xs)) = x :: xs)
      (fun a =>
        @Quot.ind (List α) (ListRel r)
          (fun q => quotListProj q = xs →
            quotListProj (Quot.lift (fun l => Quot.mk (ListRel r) (a :: l))
              (fun _ _ hl => Quot.sound (ListRel.cons (hr a) hl)) q) = Quot.mk r a :: xs)
          (fun _ ih => congrArg (Quot.mk r a :: ·) ih)
          (quotList hr xs) (quotListProj_quotList hr xs))
      x

private def chainTopObj (Y : VDblGraph) (x0 : Y.obj) (hs : List Y.hArr)
    (j : Fin (hs.length + 1)) : Y.obj :=
  match j with
  | ⟨0, _⟩ => x0
  | ⟨i + 1, h⟩ => Y.hTgt (hs[i]'(Nat.lt_of_succ_lt_succ h))

private def HChainObj (Y : VDblGraph) (x0 x1 : Y.obj) (hs : List Y.hArr) : Prop :=
  (hs = [] → x0 = x1) ∧
  (∀ (i : Nat) (hi : i < hs.length),
    Y.hSrc (hs[i]'hi) = chainTopObj Y x0 hs ⟨i, Nat.lt_succ_of_lt hi⟩) ∧
  (hs ≠ [] → chainTopObj Y x0 hs ⟨hs.length, Nat.lt_succ_self hs.length⟩ = x1)

private theorem hChainObj_anyCell {Y : VDblGraph} (c : AnyCell Y) :
    HChainObj Y (anyCellTopLeft c) (Y.cTopObj c.2 ⟨c.1, Nat.lt_succ_self c.1⟩) (anyCellTopList c) := by
  have hlen : (anyCellTopList c).length = c.1 := List.length_ofFn
  have hobj : ∀ (j : Fin ((anyCellTopList c).length + 1)),
      chainTopObj Y (anyCellTopLeft c) (anyCellTopList c) j =
        Y.cTopObj c.2 ⟨j.1, hlen ▸ j.2⟩ := by
    rintro ⟨j, hj⟩
    cases j with
    | zero => rfl
    | succ i =>
      dsimp [chainTopObj, anyCellTopList]
      rw [List.getElem_ofFn]
      exact Y.cTopH_tgt c.2 ⟨i, Nat.lt_of_succ_lt_succ (hlen ▸ hj)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    have hc0 : c.1 = 0 := by rw [← hlen, hnil]; rfl
    cases c with
    | mk n cn =>
      dsimp at hc0
      subst hc0
      rfl
  · intro i hi
    rw [hobj ⟨i, Nat.lt_succ_of_lt hi⟩]
    dsimp [anyCellTopList] at hi ⊢
    rw [List.getElem_ofFn]
    exact Y.cTopH_src c.2 ⟨i, hlen ▸ hi⟩
  · intro _
    rw [hobj ⟨(anyCellTopList c).length, Nat.lt_succ_self _⟩]
    cases c with
    | mk n cn =>
      dsimp [anyCellTopList] at hlen ⊢
      congr 1
      apply Fin.ext
      exact hlen

private theorem hChainObj_single {Y : VDblGraph} (f : Y.hArr) :
    HChainObj Y (Y.hSrc f) (Y.hTgt f) [f] := by
  refine ⟨(fun h => by cases h), ?_, fun _ => rfl⟩
  intro i hi
  cases i with
  | zero => rfl
  | succ k => cases Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hi)

private theorem hChainObj_append {Y : VDblGraph} {x y z : Y.obj} {l1 l2 : List Y.hArr}
    (h1 : HChainObj Y x y l1) (h2 : HChainObj Y y z l2) :
    HChainObj Y x z (l1 ++ l2) := by
  rcases h1 with ⟨h1e, h1s, h1t⟩
  rcases h2 with ⟨h2e, h2s, h2t⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    rcases List.append_eq_nil_iff.mp hnil with ⟨hl1, hl2⟩
    exact (h1e hl1).trans (h2e hl2)
  · intro i hi
    by_cases hlt : i < l1.length
    · rw [List.getElem_append_left hlt]
      have hs := h1s i hlt
      cases i with
      | zero => exact hs
      | succ k =>
        dsimp [chainTopObj] at hs ⊢
        rw [List.getElem_append_left (Nat.lt_trans (Nat.lt_succ_self k) hlt)]
        exact hs
    · have hge : l1.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hi2 : i - l1.length < l2.length := by
        rw [List.length_append] at hi
        exact Nat.sub_lt_left_of_lt_add hge hi
      have hs := h2s (i - l1.length) hi2
      by_cases heq : i = l1.length
      · subst heq
        have hsub0 : l1.length - l1.length = 0 := Nat.sub_self _
        have hs0 : Y.hSrc (l2[l1.length - l1.length]'hi2) = y := by
          refine hs.trans ?_
          have hfin : (⟨l1.length - l1.length, Nat.lt_succ_of_lt hi2⟩ : Fin (l2.length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
            Fin.ext hsub0
          rw [hfin]; rfl
        cases l1 with
        | nil =>
          dsimp [chainTopObj]
          exact hs0.trans (h1e rfl).symm
        | cons a as =>
          have ht := h1t (fun h => by cases h)
          dsimp [chainTopObj] at ht ⊢
          have hget : (a :: (as ++ l2))[as.length]'(by rw [List.length_cons, List.length_append]; omega) =
              (a :: as)[as.length]'(Nat.lt_succ_self as.length) :=
            List.getElem_append_left (as := a :: as) (bs := l2) (Nat.lt_succ_self as.length)
          rw [hget]
          exact hs0.trans ht.symm
      · cases i with
        | zero => omega
        | succ m =>
          dsimp [chainTopObj]
          have hge' : l1.length ≤ m := by omega
          rw [List.getElem_append_right hge']
          have hsub : m + 1 - l1.length = (m - l1.length) + 1 := by omega
          have hfin : (⟨m + 1 - l1.length, Nat.lt_succ_of_lt hi2⟩ : Fin (l2.length + 1)) =
              ⟨(m - l1.length) + 1, by omega⟩ := Fin.ext hsub
          rw [hfin] at hs
          exact hs
  · intro hne
    cases hl2 : l2 with
    | nil =>
      rw [List.append_nil]
      have hne1 : l1 ≠ [] := by rw [hl2, List.append_nil] at hne; exact hne
      exact (h1t hne1).trans (h2e hl2)
    | cons b bs =>
      have hne2 : l2 ≠ [] := by rw [hl2]; intro h; cases h
      have ht := h2t hne2
      rw [hl2] at ht
      dsimp [chainTopObj] at ht ⊢
      have hge : l1.length ≤ l1.length + bs.length := Nat.le_add_right _ _
      have hsub : (l1 ++ b :: bs)[l1.length + bs.length]'(by rw [List.length_append]; exact Nat.lt_succ_self _) =
          (b :: bs)[bs.length]'(Nat.lt_succ_self _) := by
        rw [List.getElem_append_right hge]
        have : l1.length + bs.length - l1.length = bs.length := Nat.add_sub_cancel_left _ _
        simp only [this]
      have hlen : (l1 ++ b :: bs).length = (l1.length + bs.length) + 1 := by
        rw [List.length_append, List.length_cons]; omega
      have hfin : (⟨(l1 ++ b :: bs).length, Nat.lt_succ_self _⟩ : Fin ((l1 ++ b :: bs).length + 1)) =
          ⟨(l1.length + bs.length) + 1, by omega⟩ := Fin.ext hlen
      rw [hfin]
      exact (congrArg Y.hTgt hsub).trans ht

/-! ### Free Cell Terms and Quotient -/

private inductive CellTerm (Y : VDblGraph) : Type where
  | gen (c : AnyCell Y)
  | cId (f : Y.hArr)
  | cComp (c : CellTerm Y) (w : FreeVP Y) (ds : List (CellTerm Y))
      (topL : List Y.hArr) (bot : Y.hArr) (left right : FreeVP Y)

private def cTermTopL {Y : VDblGraph} : CellTerm Y → List Y.hArr
  | .gen c => anyCellTopList c
  | .cId f => [f]
  | .cComp _ _ _ topL _ _ _ => topL

private def cTermBot {Y : VDblGraph} : CellTerm Y → Y.hArr
  | .gen c => Y.cBot c.2
  | .cId f => f
  | .cComp _ _ _ _ bot _ _ => bot

private def cTermLeft {Y : VDblGraph} : CellTerm Y → FreeVP Y
  | .gen c => qPathSingle (vdVQuiver Y) (Y.cLeft c.2)
  | .cId f => qPathId (vdVQuiver Y) (Y.hSrc f)
  | .cComp _ _ _ _ _ left _ => left

private def cTermRight {Y : VDblGraph} : CellTerm Y → FreeVP Y
  | .gen c => qPathSingle (vdVQuiver Y) (Y.cRight c.2)
  | .cId f => qPathId (vdVQuiver Y) (Y.hTgt f)
  | .cComp _ _ _ _ _ _ right => right

private def termLastVert {Y : VDblGraph} (w : FreeVP Y) : List (CellTerm Y) → FreeVP Y
  | [] => w
  | [d] => cTermRight d
  | _ :: d2 :: ds => termLastVert (cTermLeft d2) (d2 :: ds)

private theorem termLastVert_cons_nonempty {Y : VDblGraph} (w1 w2 : FreeVP Y) (a : CellTerm Y) (l : List (CellTerm Y)) :
    termLastVert w1 (a :: l) = termLastVert w2 (a :: l) := by
  cases l <;> rfl

private theorem termLastVert_append {Y : VDblGraph} (w : FreeVP Y) (l1 l2 : List (CellTerm Y)) :
    termLastVert (termLastVert w l1) l2 = termLastVert w (l1 ++ l2) := by
  induction l1 generalizing w with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b bs =>
        dsimp [termLastVert]
        exact termLastVert_cons_nonempty _ _ b bs
    | cons a2 as2 =>
      dsimp [termLastVert]
      exact ih (cTermLeft a2)

private inductive ValidCellTerm {Y : VDblGraph} : CellTerm Y → Prop where
  | gen (c : AnyCell Y) : ValidCellTerm (.gen c)
  | cId (f : Y.hArr) : ValidCellTerm (.cId f)
  | cComp (c : CellTerm Y) (w : FreeVP Y) (ds : List (CellTerm Y))
      (topL : List Y.hArr) (bot : Y.hArr) (left right : FreeVP Y)
      (hc : ValidCellTerm c)
      (hds : ∀ d ∈ ds, ValidCellTerm d)
      (hwt : w.tgt = (cTermLeft c).src)
      (hbots : ds.map cTermBot = cTermTopL c)
      (hhead : ∀ d ds', ds = d :: ds' → cTermLeft d = w)
      (hadj : ∀ (i : Nat) (h1 : i < ds.length) (h2 : i + 1 < ds.length),
        cTermRight (ds[i]'h1) = cTermLeft (ds[i + 1]'h2))
      (htop : topL = ds.flatMap cTermTopL)
      (hbot : bot = cTermBot c)
      (hleft : ∃ hl : (cTermLeft c).src = w.tgt, left = qPathComp (cTermLeft c) w hl)
      (hright : ∃ hr : (cTermRight c).src = (termLastVert w ds).tgt,
        right = qPathComp (cTermRight c) (termLastVert w ds) hr) :
      ValidCellTerm (.cComp c w ds topL bot left right)

private abbrev VCell (Y : VDblGraph) := { e : CellTerm Y // ValidCellTerm e }

private theorem vCell_bounds {Y : VDblGraph} :
    ∀ {e : CellTerm Y}, ValidCellTerm e →
      (cTermLeft e).tgt = Y.hSrc (cTermBot e) ∧
      (cTermRight e).tgt = Y.hTgt (cTermBot e) ∧
      HChainObj Y (cTermLeft e).src (cTermRight e).src (cTermTopL e) := by
  intro e hv
  induction hv with
  | gen c =>
    refine ⟨Y.cLeft_tgt c.2, Y.cRight_tgt c.2, ?_⟩
    have h := hChainObj_anyCell c
    have hl : (cTermLeft (CellTerm.gen c)).src = anyCellTopLeft c := Y.cLeft_src c.2
    have hr : (cTermRight (CellTerm.gen c)).src = Y.cTopObj c.2 ⟨c.1, Nat.lt_succ_self c.1⟩ := Y.cRight_src c.2
    rw [hl, hr]
    exact h
  | cId f => exact ⟨rfl, rfl, hChainObj_single f⟩
  | cComp c w ds topL bot left right _ _ _ _ hhead hadj htop hbot hleft hright ihc ihds =>
    subst htop; subst hbot
    rcases hleft with ⟨hl, rfl⟩
    rcases hright with ⟨hr, rfl⟩
    have hchain : HChainObj Y w.src (termLastVert w ds).src (ds.flatMap cTermTopL) := by
      have aux : ∀ (l : List (CellTerm Y)) (w0 : FreeVP Y),
          (∀ d ∈ l, (cTermLeft d).tgt = Y.hSrc (cTermBot d) ∧
            (cTermRight d).tgt = Y.hTgt (cTermBot d) ∧
            HChainObj Y (cTermLeft d).src (cTermRight d).src (cTermTopL d)) →
          (∀ d l', l = d :: l' → cTermLeft d = w0) →
          (∀ i (h1 : i < l.length) (h2 : i + 1 < l.length),
            cTermRight (l[i]'h1) = cTermLeft (l[i + 1]'h2)) →
          HChainObj Y w0.src (termLastVert w0 l).src (l.flatMap cTermTopL) := by
        intro l
        induction l with
        | nil =>
          intro w0 _ _ _
          exact ⟨fun _ => rfl, (fun _ hi => by cases hi), fun h => by cases h rfl⟩
        | cons d rest ih =>
          intro w0 hdl hhd had
          have ihd := hdl d (List.Mem.head _)
          have hleft' : cTermLeft d = w0 := hhd d rest rfl
          cases rest with
          | nil =>
            rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            dsimp [termLastVert]
            rw [← hleft']
            exact ihd.2.2
          | cons d2 rest2 =>
            have hlink : cTermRight d = cTermLeft d2 :=
              had 0 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
            have ih2 := ih (cTermLeft d2)
              (fun x hx => hdl x (List.Mem.tail _ hx))
              (fun a b hab => by cases hab; rfl)
              (fun i h1 h2 => had (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
            rw [List.flatMap_cons]
            dsimp [termLastVert]
            rw [← hleft']
            exact hChainObj_append (hlink ▸ ihd.2.2) ih2
      exact aux ds w ihds hhead hadj
    exact ⟨ihc.1, ihc.2.1, hchain⟩

private theorem termLastVert_tgt {Y : VDblGraph} :
    ∀ (c : VCell Y) (w : FreeVP Y) (ds : List (VCell Y)),
      w.tgt = (cTermLeft c.1).src →
      ds.map (fun d => cTermBot d.1) = cTermTopL c.1 →
      (cTermRight c.1).src = (termLastVert w (ds.map Subtype.val)).tgt := by
  intro c w ds hwt hbots
  have hbc := vCell_bounds c.2
  rcases hbc.2.2 with ⟨hce, _, hct⟩
  cases ds with
  | nil =>
    dsimp [List.map, termLastVert]
    rw [hwt]
    have hnil : cTermTopL c.1 = [] := hbots.symm
    exact (hce hnil).symm
  | cons d rest =>
    have hne : cTermTopL c.1 ≠ [] := by rw [← hbots]; intro h; cases h
    have ht := hct hne
    have hlast : ∀ (l : List (VCell Y)) (w0 : FreeVP Y) (hl : l ≠ []),
        (termLastVert w0 (l.map Subtype.val)).tgt =
          Y.hTgt (cTermBot (l.getLast hl).1) := by
      intro l
      induction l with
      | nil => intro _ hl; cases hl rfl
      | cons a bs ih =>
        intro w0 _
        cases bs with
        | nil =>
          dsimp [termLastVert]
          exact (vCell_bounds a.2).2.1
        | cons b bs2 =>
          dsimp [termLastVert]
          exact ih (cTermLeft b.1) (by intro h; cases h)
    rw [hlast (d :: rest) w (by intro h; cases h)]
    have hpos : 0 < (cTermTopL c.1).length := by
      cases hl : cTermTopL c.1 with
      | nil => exact absurd hl hne
      | cons _ _ => exact Nat.zero_lt_succ _
    have hget : (cTermTopL c.1)[(cTermTopL c.1).length - 1]'(Nat.sub_lt hpos (Nat.zero_lt_succ 0)) =
        cTermBot ((d :: rest).getLast (by intro h; cases h)).1 := by
      have heq := List.getLast_eq_getElem (l := cTermTopL c.1) hne
      have heq2 : (cTermTopL c.1).getLast hne = ((d :: rest).map (fun x => cTermBot x.1)).getLast (by intro h; cases h) := by
        congr 1; exact hbots.symm
      rw [List.getLast_map] at heq2
      rw [← heq, heq2]
    rw [← hget]
    have hfin : (⟨(cTermTopL c.1).length, Nat.lt_succ_self _⟩ : Fin ((cTermTopL c.1).length + 1)) =
        ⟨((cTermTopL c.1).length - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin] at ht
    exact ht.symm

private def vCellGen {Y : VDblGraph} (c : AnyCell Y) : VCell Y := ⟨.gen c, .gen c⟩
private def vCellId {Y : VDblGraph} (f : Y.hArr) : VCell Y := ⟨.cId f, .cId f⟩

private def ValidVCellComp {Y : VDblGraph} (c : VCell Y) (w : FreeVP Y) (ds : List (VCell Y)) : Prop :=
  w.tgt = (cTermLeft c.1).src ∧
  ds.map (fun d => cTermBot d.1) = cTermTopL c.1 ∧
  (∀ d ds', ds = d :: ds' → cTermLeft d.1 = w) ∧
  (∀ (i : Nat) (h1 : i < ds.length) (h2 : i + 1 < ds.length),
    cTermRight (ds[i]'h1).1 = cTermLeft (ds[i + 1]'h2).1)

private def vCellComp {Y : VDblGraph} (c : VCell Y) (w : FreeVP Y) (ds : List (VCell Y))
    (hv : ValidVCellComp c w ds) : VCell Y :=
  let hl : (cTermLeft c.1).src = w.tgt := hv.1.symm
  let hr : (cTermRight c.1).src = (termLastVert w (ds.map Subtype.val)).tgt :=
    termLastVert_tgt c w ds hv.1 hv.2.1
  ⟨.cComp c.1 w (ds.map Subtype.val)
      ((ds.map Subtype.val).flatMap cTermTopL)
      (cTermBot c.1)
      (qPathComp (cTermLeft c.1) w hl)
      (qPathComp (cTermRight c.1) (termLastVert w (ds.map Subtype.val)) hr),
    ValidCellTerm.cComp c.1 w (ds.map Subtype.val)
      ((ds.map Subtype.val).flatMap cTermTopL) (cTermBot c.1)
      (qPathComp (cTermLeft c.1) w hl) (qPathComp (cTermRight c.1) (termLastVert w (ds.map Subtype.val)) hr)
      c.2
      (fun d hd => by
        rcases List.mem_map.mp hd with ⟨x, _, rfl⟩
        exact x.2)
      hv.1
      (by rw [List.map_map]; exact hv.2.1)
      (fun d ds' heq => by
        cases ds with
        | nil => cases heq
        | cons a as =>
          cases heq
          exact hv.2.2.1 a as rfl)
      (fun i h1 h2 => by
        rw [List.length_map] at h1 h2
        rw [List.getElem_map, List.getElem_map]
        exact hv.2.2.2 i h1 h2)
      rfl rfl ⟨hl, rfl⟩ ⟨hr, rfl⟩⟩

private def splitVCell {Y : VDblGraph} :
    List (VCell Y) → FreeVP Y → List (VCell Y) → List (VCell Y × FreeVP Y × List (VCell Y))
  | [], _, _ => []
  | d :: ds, w, es =>
    let sub := es.take (cTermTopL d.1).length
    let rest := es.drop (cTermTopL d.1).length
    let nextW := termLastVert w (sub.map Subtype.val)
    (d, w, sub) :: splitVCell ds nextW rest

private inductive CellRel (Y : VDblGraph) : VCell Y → VCell Y → Prop where
  | refl (a : VCell Y) : CellRel Y a a
  | cComp_congr_c {c1 c2 : VCell Y} {w : FreeVP Y} {ds : List (VCell Y)}
      (hv1 : ValidVCellComp c1 w ds) (hv2 : ValidVCellComp c2 w ds)
      (hc : CellRel Y c1 c2) :
      CellRel Y (vCellComp c1 w ds hv1) (vCellComp c2 w ds hv2)
  | cComp_congr_d {c : VCell Y} {w : FreeVP Y} {pre post : List (VCell Y)} {d1 d2 : VCell Y}
      (hv1 : ValidVCellComp c w (pre ++ d1 :: post))
      (hv2 : ValidVCellComp c w (pre ++ d2 :: post))
      (hd : CellRel Y d1 d2) :
      CellRel Y (vCellComp c w (pre ++ d1 :: post) hv1) (vCellComp c w (pre ++ d2 :: post) hv2)
  | left_unit (c : VCell Y)
      (hv : ValidVCellComp c (qPathId (vdVQuiver Y) (cTermLeft c.1).src) ((cTermTopL c.1).map vCellId)) :
      CellRel Y (vCellComp c (qPathId (vdVQuiver Y) (cTermLeft c.1).src) ((cTermTopL c.1).map vCellId) hv) c
  | right_unit (d : VCell Y)
      (hv : ValidVCellComp (vCellId (cTermBot d.1)) (cTermLeft d.1) [d]) :
      CellRel Y (vCellComp (vCellId (cTermBot d.1)) (cTermLeft d.1) [d] hv) d
  | assoc (c : VCell Y) (w1 : FreeVP Y) (ds : List (VCell Y)) (hv1 : ValidVCellComp c w1 ds)
      (w2 : FreeVP Y) (es : List (VCell Y)) (hv2 : ValidVCellComp (vCellComp c w1 ds hv1) w2 es)
      (hw12 : w1.src = w2.tgt)
      (ds' : List (VCell Y))
      (_ : ds'.length = ds.length ∧
        ∀ (i : Nat) (h1 : i < ds'.length) (h2 : i < (splitVCell ds w2 es).length),
          let p := (splitVCell ds w2 es)[i]'h2
          ∃ hvp : ValidVCellComp p.1 p.2.1 p.2.2,
            ds'[i]'h1 = vCellComp p.1 p.2.1 p.2.2 hvp)
      (hv3 : ValidVCellComp c (qPathComp w1 w2 hw12) ds') :
      CellRel Y (vCellComp (vCellComp c w1 ds hv1) w2 es hv2)
                (vCellComp c (qPathComp w1 w2 hw12) ds' hv3)

private theorem termLastVert_congr {Y : VDblGraph} :
    ∀ {l1 l2 : List (CellTerm Y)} (w : FreeVP Y),
      ListRel (fun a b => cTermLeft a = cTermLeft b ∧ cTermRight a = cTermRight b) l1 l2 →
      termLastVert w l1 = termLastVert w l2
  | [], [], _, .nil => rfl
  | [a], [b], _, .cons ⟨_, hr⟩ .nil => hr
  | _ :: a2 :: as, _ :: b2 :: bs, _, .cons _ (.cons ⟨hl2, hr2⟩ hrest) => by
    dsimp [termLastVert]
    rw [hl2]
    exact termLastVert_congr (cTermLeft b2) (.cons ⟨hl2, hr2⟩ hrest)

private theorem splitVCell_flatMap {Y : VDblGraph} :
    ∀ (ds : List (VCell Y)) (w : FreeVP Y) (es : List (VCell Y)) (ds' : List (VCell Y)),
      es.length = (ds.flatMap (fun d => cTermTopL d.1)).length →
      ds'.length = ds.length →
      (∀ (i : Nat) (h1 : i < ds'.length) (h2 : i < (splitVCell ds w es).length),
        let p := (splitVCell ds w es)[i]'h2
        cTermTopL (ds'[i]'h1).1 = p.2.2.flatMap (fun e => cTermTopL e.1)) →
      ds'.flatMap (fun d => cTermTopL d.1) = es.flatMap (fun e => cTermTopL e.1)
  | [], _, es, [], hlen, _, _ => by
    have hes : es = [] := List.eq_nil_of_length_eq_zero hlen
    subst hes; rfl
  | d :: ds, w, es, d' :: ds', hlen, hlen', hstep => by
    have hd' : cTermTopL d'.1 = (es.take (cTermTopL d.1).length).flatMap (fun e => cTermTopL e.1) :=
      hstep 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest_len : (es.drop (cTermTopL d.1).length).length = (ds.flatMap (fun x => cTermTopL x.1)).length := by
      rw [List.length_drop, hlen, List.flatMap_cons, List.length_append, Nat.add_sub_cancel_left]
    have ih := splitVCell_flatMap ds (termLastVert w ((es.take (cTermTopL d.1).length).map Subtype.val))
      (es.drop (cTermTopL d.1).length) ds' hrest_len (Nat.succ.inj hlen')
      (fun i h1 h2 => hstep (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    rw [List.flatMap_cons, hd', ih, ← List.flatMap_append, List.take_append_drop]

private theorem splitVCell_lastVert {Y : VDblGraph} :
    ∀ (ds : List (VCell Y)) (w1 w2 : FreeVP Y) (es ds' : List (VCell Y)) (hw12 : w1.src = w2.tgt),
      es.length = (ds.flatMap (fun d => cTermTopL d.1)).length →
      ds'.length = ds.length →
      (∀ (i : Nat) (h1 : i < ds'.length) (h2 : i < (splitVCell ds w2 es).length),
        let p := (splitVCell ds w2 es)[i]'h2
        ∃ hvp : ValidVCellComp p.1 p.2.1 p.2.2,
          ds'[i]'h1 = vCellComp p.1 p.2.1 p.2.2 hvp) →
      ∃ hr : (termLastVert w1 (ds.map Subtype.val)).src = (termLastVert w2 (es.map Subtype.val)).tgt,
        termLastVert (qPathComp w1 w2 hw12) (ds'.map Subtype.val) =
          qPathComp (termLastVert w1 (ds.map Subtype.val)) (termLastVert w2 (es.map Subtype.val)) hr
  | [], w1, w2, es, [], hw12, hlen, _, _ => by
    have hes : es = [] := List.eq_nil_of_length_eq_zero hlen
    subst hes
    exact ⟨hw12, rfl⟩
  | [d], w1, w2, es, [d'], _, hlen, _, hstep => by
    rcases hstep 0 (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) with ⟨hvp, hd'⟩
    have htake : es.take (cTermTopL d.1).length = es := by
      apply List.take_of_length_le
      rw [hlen, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact Nat.le_refl _
    dsimp [splitVCell] at hd' hvp
    have hcr : cTermRight d'.1 =
        qPathComp (cTermRight d.1) (termLastVert w2 ((es.take (cTermTopL d.1).length).map Subtype.val))
          (termLastVert_tgt d w2 (es.take (cTermTopL d.1).length) hvp.1 hvp.2.1) := by
      rw [hd']; rfl
    refine ⟨htake ▸ termLastVert_tgt d w2 (es.take (cTermTopL d.1).length) hvp.1 hvp.2.1, ?_⟩
    exact hcr.trans (qPathComp_congr rfl (congrArg (fun l => termLastVert w2 (l.map Subtype.val)) htake))
  | d1 :: d2 :: ds, w1, w2, es, d1' :: d2' :: ds', _, hlen, hlen', hstep => by
    let k1 := (cTermTopL d1.1).length
    let sub1 := es.take k1
    let rest := es.drop k1
    let nextW := termLastVert w2 (sub1.map Subtype.val)
    have hrest_len : rest.length = ((d2 :: ds).flatMap (fun x => cTermTopL x.1)).length := by
      rw [List.length_drop, hlen, List.flatMap_cons, List.length_append, Nat.add_sub_cancel_left]
    rcases hstep 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (Nat.succ_lt_succ (Nat.zero_lt_succ _)) with ⟨hvp2, hd2'⟩
    have h2src : (cTermLeft d2.1).src = nextW.tgt := hvp2.1.symm
    rcases splitVCell_lastVert (d2 :: ds) (cTermLeft d2.1) nextW rest (d2' :: ds') h2src hrest_len (Nat.succ.inj hlen')
      (fun i h1 h2 => hstep (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) with ⟨hr, hrec⟩
    have htv : termLastVert nextW (rest.map Subtype.val) = termLastVert w2 (es.map Subtype.val) := by
      dsimp [nextW, sub1, rest]
      rw [termLastVert_append, ← List.map_append, List.take_append_drop]
    dsimp [splitVCell] at hd2' hvp2
    have hl2 : cTermLeft d2'.1 = qPathComp (cTermLeft d2.1) nextW h2src := by
      rw [hd2']; rfl
    refine ⟨htv ▸ hr, ?_⟩
    change termLastVert (cTermLeft d2'.1) ((d2' :: ds').map Subtype.val) = _
    rw [hl2, hrec]
    exact qPathComp_congr rfl htv

private theorem cellRel_bounds {Y : VDblGraph} {a b : VCell Y} (hr : CellRel Y a b) :
    cTermTopL a.1 = cTermTopL b.1 ∧ cTermBot a.1 = cTermBot b.1 ∧
    cTermLeft a.1 = cTermLeft b.1 ∧ cTermRight a.1 = cTermRight b.1 := by
  induction hr with
  | refl _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | @cComp_congr_c c1 c2 w ds hv1 hv2 _ ihc =>
    rcases ihc with ⟨_, hbot, hleft, hright⟩
    dsimp [vCellComp, cTermTopL, cTermBot, cTermLeft, cTermRight]
    exact ⟨rfl, hbot, qPathComp_congr hleft rfl, qPathComp_congr hright rfl⟩
  | @cComp_congr_d c w pre post d1 d2 hv1 hv2 _ ihd =>
    rcases ihd with ⟨htop, _, hleft, hright⟩
    dsimp [vCellComp, cTermTopL, cTermBot, cTermLeft, cTermRight]
    have hflat : ((pre ++ d1 :: post).map Subtype.val).flatMap cTermTopL =
        ((pre ++ d2 :: post).map Subtype.val).flatMap cTermTopL := by
      rw [List.map_append, List.map_append, List.flatMap_append, List.flatMap_append,
        List.map_cons, List.map_cons, List.flatMap_cons, List.flatMap_cons, htop]
    have hlast : termLastVert w ((pre ++ d1 :: post).map Subtype.val) =
        termLastVert w ((pre ++ d2 :: post).map Subtype.val) := by
      rw [List.map_append, List.map_append, ← termLastVert_append, ← termLastVert_append]
      apply termLastVert_congr
      exact .cons ⟨hleft, hright⟩ (listRel_refl (fun _ => ⟨rfl, rfl⟩) _)
    exact ⟨hflat, rfl, rfl, qPathComp_congr rfl hlast⟩
  | left_unit c hv =>
    have hflat : (((cTermTopL c.1).map vCellId).map Subtype.val).flatMap cTermTopL = cTermTopL c.1 := by
      induction cTermTopL c.1 with
      | nil => rfl
      | cons f fs ih =>
        dsimp [List.map, List.flatMap, vCellId, cTermTopL]
        exact congrArg (f :: ·) ih
    have hlast : termLastVert (qPathId (vdVQuiver Y) (cTermLeft c.1).src)
        (((cTermTopL c.1).map vCellId).map Subtype.val) =
        qPathId (vdVQuiver Y) (cTermRight c.1).src := by
      have hbc := (vCell_bounds c.2).2.2
      cases htl : cTermTopL c.1 with
      | nil =>
        exact congrArg (qPathId (vdVQuiver Y)) (hbc.1 htl)
      | cons f fs =>
        have hne : cTermTopL c.1 ≠ [] := by rw [htl]; intro h; cases h
        have ht := hbc.2.2 hne
        have haux : ∀ (w0 : FreeVP Y) (a : Y.hArr) (l : List Y.hArr),
            termLastVert w0 (((a :: l).map vCellId).map Subtype.val) =
              qPathId (vdVQuiver Y) (Y.hTgt ((a :: l).getLast (by intro h; cases h))) := by
          intro w0 a l
          induction l generalizing w0 a with
          | nil => rfl
          | cons b bs ih =>
            exact ih _ b
        rw [haux]
        have heq : Y.hTgt ((f :: fs).getLast (by intro h; cases h)) = (cTermRight c.1).src := by
          rw [htl] at ht
          have hget := List.getLast_eq_getElem (l := f :: fs) (by intro h; cases h)
          rw [hget]
          exact ht
        rw [heq]
    refine ⟨hflat, rfl, qPath_comp_id _, ?_⟩
    dsimp [vCellComp, cTermRight]
    exact (qPathComp_congr rfl hlast).trans (qPath_comp_id _)
  | right_unit d hv =>
    dsimp [vCellComp, cTermTopL, cTermBot, cTermLeft, cTermRight, vCellId, termLastVert]
    exact ⟨List.append_nil _, rfl,
      (qPathComp_congr (congrArg (qPathId (vdVQuiver Y)) (vCell_bounds d.2).1.symm) rfl).trans (qPath_id_comp _),
      (qPathComp_congr (congrArg (qPathId (vdVQuiver Y)) (vCell_bounds d.2).2.1.symm) rfl).trans (qPath_id_comp _)⟩
  | assoc c w1 ds hv1 w2 es hv2 hw12 ds' hds' hv3 =>
    have heslen : es.length = (ds.flatMap (fun d => cTermTopL d.1)).length := by
      have h1 := congrArg List.length hv2.2.1
      rw [List.length_map] at h1
      have h2 : (cTermTopL (vCellComp c w1 ds hv1).1).length = (ds.flatMap (fun d => cTermTopL d.1)).length := by
        dsimp [vCellComp, cTermTopL]
        rw [List.flatMap_map]; rfl
      exact h1.trans h2
    have htop : (es.map Subtype.val).flatMap cTermTopL = (ds'.map Subtype.val).flatMap cTermTopL := by
      rw [List.flatMap_map, List.flatMap_map]
      symm
      apply splitVCell_flatMap ds w2 es ds' heslen hds'.1
      intro i h1 h2
      rcases hds'.2 i h1 h2 with ⟨hvp, hdi⟩
      rw [hdi]
      dsimp [vCellComp, cTermTopL]
      rw [List.flatMap_map]; rfl
    rcases splitVCell_lastVert ds w1 w2 es ds' hw12 heslen hds'.1 hds'.2 with ⟨hr, hlast⟩
    refine ⟨htop, rfl, qPath_comp_assoc _ _ _ hv1.1.symm hw12, ?_⟩
    dsimp [vCellComp, cTermRight]
    exact (qPath_comp_assoc _ _ _ (termLastVert_tgt c w1 ds hv1.1 hv1.2.1) hr).trans (qPathComp_congr rfl hlast.symm)

private theorem validVCellComp_replace_d {Y : VDblGraph} {c : VCell Y} {w : FreeVP Y}
    (pre post : List (VCell Y)) {d1 d2 : VCell Y}
    (hv : ValidVCellComp c w (pre ++ d1 :: post)) (hd : CellRel Y d1 d2) :
    ValidVCellComp c w (pre ++ d2 :: post) := by
  rcases cellRel_bounds hd with ⟨_, hbot, hleft, hright⟩
  rcases hv with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_cons, ← hbot]
    rw [List.map_append, List.map_cons] at h2
    exact h2
  · intro d ds' heq
    cases pre with
    | nil =>
      cases heq; exact hleft.symm.trans (h3 d1 post rfl)
    | cons a as =>
      cases heq; exact h3 d (as ++ d1 :: post) rfl
  · intro i hi1 hi2
    have hlen : (pre ++ d2 :: post).length = (pre ++ d1 :: post).length := by
      rw [List.length_append, List.length_append, List.length_cons, List.length_cons]
    have h4' := h4 i (hlen ▸ hi1) (hlen ▸ hi2)
    have hget : ∀ (k : Nat) (hk1 : k < (pre ++ d1 :: post).length) (hk2 : k < (pre ++ d2 :: post).length),
        cTermLeft ((pre ++ d1 :: post)[k]'hk1).1 = cTermLeft ((pre ++ d2 :: post)[k]'hk2).1 ∧
        cTermRight ((pre ++ d1 :: post)[k]'hk1).1 = cTermRight ((pre ++ d2 :: post)[k]'hk2).1 := by
      intro k hk1 hk2
      by_cases hlt : k < pre.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]; exact ⟨rfl, rfl⟩
      · have hge : pre.length ≤ k := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hge, List.getElem_append_right hge]
        by_cases heq : k = pre.length
        · subst heq
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hleft, hright⟩
        · rcases (⟨k - pre.length - 1, by omega⟩ : ∃ m, k - pre.length = m + 1) with ⟨m, hm⟩
          simp only [hm, List.getElem_cons_succ]
          exact ⟨trivial, trivial⟩
    exact (hget i (hlen ▸ hi1) hi1).2.symm.trans (h4'.trans (hget (i + 1) (hlen ▸ hi2) hi2).1)

private theorem cellRel_cComp_congr_ds {Y : VDblGraph} {c : VCell Y} {w : FreeVP Y} :
    ∀ (pre : List (VCell Y)) {ds1 ds2 : List (VCell Y)}
      (hv1 : ValidVCellComp c w (pre ++ ds1))
      (hv2 : ValidVCellComp c w (pre ++ ds2)),
      ListRel (CellRel Y) ds1 ds2 →
      Quot.mk (CellRel Y) (vCellComp c w (pre ++ ds1) hv1) =
        Quot.mk (CellRel Y) (vCellComp c w (pre ++ ds2) hv2)
  | _, _, _, _, _, .nil => rfl
  | pre, d1 :: t1, d2 :: t2, hv1, hv2, .cons hd ht => by
    have hmid : ValidVCellComp c w (pre ++ d2 :: t1) := validVCellComp_replace_d pre t1 hv1 hd
    have hstep1 : Quot.mk (CellRel Y) (vCellComp c w (pre ++ d1 :: t1) hv1) =
        Quot.mk (CellRel Y) (vCellComp c w (pre ++ d2 :: t1) hmid) :=
      Quot.sound (CellRel.cComp_congr_d hv1 hmid hd)
    have hassoc1 : (pre ++ [d2]) ++ t1 = pre ++ d2 :: t1 := by rw [List.append_assoc]; rfl
    have hassoc2 : (pre ++ [d2]) ++ t2 = pre ++ d2 :: t2 := by rw [List.append_assoc]; rfl
    have hv1' : ValidVCellComp c w ((pre ++ [d2]) ++ t1) := hassoc1.symm ▸ hmid
    have hv2' : ValidVCellComp c w ((pre ++ [d2]) ++ t2) := hassoc2.symm ▸ hv2
    have hstep2 := cellRel_cComp_congr_ds (pre ++ [d2]) hv1' hv2' ht
    have hcast : ∀ {l1 l2 : List (VCell Y)} (he : l1 = l2) (h1 : ValidVCellComp c w l1) (h2 : ValidVCellComp c w l2),
        vCellComp c w l1 h1 = vCellComp c w l2 h2 := by
      intro l1 l2 he h1 h2; subst he; rfl
    exact hstep1.trans ((congrArg (Quot.mk (CellRel Y)) (hcast hassoc1.symm hmid hv1')).trans
      (hstep2.trans (congrArg (Quot.mk (CellRel Y)) (hcast hassoc2 hv2' hv2))))

private theorem cellRel_cComp_congr {Y : VDblGraph} {c1 c2 : VCell Y} {w : FreeVP Y}
    {ds1 ds2 : List (VCell Y)}
    (hv1 : ValidVCellComp c1 w ds1) (hv2 : ValidVCellComp c2 w ds2)
    (hc : CellRel Y c1 c2) (hds : ListRel (CellRel Y) ds1 ds2) :
    Quot.mk (CellRel Y) (vCellComp c1 w ds1 hv1) = Quot.mk (CellRel Y) (vCellComp c2 w ds2 hv2) := by
  rcases cellRel_bounds hc with ⟨htop, _, hleft, _⟩
  have hmid : ValidVCellComp c2 w ds1 :=
    ⟨hv1.1.trans (congrArg QPath.src hleft), hv1.2.1.trans htop, hv1.2.2.1, hv1.2.2.2⟩
  exact (Quot.sound (CellRel.cComp_congr_c hv1 hmid hc)).trans
    (cellRel_cComp_congr_ds [] hmid hv2 hds)

private abbrev FreeCell (Y : VDblGraph) := Quot (CellRel Y)

private def freeCellTopL {Y : VDblGraph} : FreeCell Y → List Y.hArr :=
  Quot.lift (fun a => cTermTopL a.1) (fun _ _ hr => (cellRel_bounds hr).1)

private def freeCellBot {Y : VDblGraph} : FreeCell Y → Y.hArr :=
  Quot.lift (fun a => cTermBot a.1) (fun _ _ hr => (cellRel_bounds hr).2.1)

private def freeCellLeft {Y : VDblGraph} : FreeCell Y → FreeVP Y :=
  Quot.lift (fun a => cTermLeft a.1) (fun _ _ hr => (cellRel_bounds hr).2.2.1)

private def freeCellRight {Y : VDblGraph} : FreeCell Y → FreeVP Y :=
  Quot.lift (fun a => cTermRight a.1) (fun _ _ hr => (cellRel_bounds hr).2.2.2)

private def freeVDblGraph (Y : VDblGraph) : VDblGraph where
  obj := Y.obj
  vArr := FreeVP Y
  hArr := Y.hArr
  cell n := { x : FreeCell Y // (freeCellTopL x).length = n }
  vSrc := QPath.src
  vTgt := QPath.tgt
  hSrc := Y.hSrc
  hTgt := Y.hTgt
  cLeft x := freeCellLeft x.1
  cRight x := freeCellRight x.1
  cBot x := freeCellBot x.1
  cTopH {n} x i := (freeCellTopL x.1)[i.1]'(x.2.symm ▸ i.2)
  cTopObj {n} x j := chainTopObj Y (freeCellLeft x.1).src (freeCellTopL x.1) ⟨j.1, x.2.symm ▸ j.2⟩
  cLeft_src _ := rfl
  cRight_src {n} x := by
    rcases x with ⟨x, hx⟩
    exact @Quot.ind (VCell Y) (CellRel Y)
      (fun q => ∀ (ha : (freeCellTopL q).length = n),
        (freeCellRight q).src = chainTopObj Y (freeCellLeft q).src (freeCellTopL q) ⟨n, ha.symm ▸ Nat.lt_succ_self n⟩)
      (fun a ha => by
        have hb := (vCell_bounds a.2).2.2
        cases htl : cTermTopL a.1 with
        | nil =>
          have hn0 : n = 0 := by rw [← ha]; dsimp [freeCellTopL]; rw [htl]; rfl
          subst hn0
          dsimp [freeCellLeft, freeCellRight, freeCellTopL, chainTopObj]
          exact (hb.1 htl).symm
        | cons f fs =>
          have hne : cTermTopL a.1 ≠ [] := by rw [htl]; intro h; cases h
          have ht := hb.2.2 hne
          dsimp [freeCellLeft, freeCellRight, freeCellTopL] at ha ⊢
          have hfin : (⟨n, ha.symm ▸ Nat.lt_succ_self n⟩ : Fin ((cTermTopL a.1).length + 1)) =
              ⟨(cTermTopL a.1).length, Nat.lt_succ_self _⟩ := Fin.ext ha.symm
          rw [hfin]
          exact ht.symm)
      x hx
  cLeft_tgt x := @Quot.ind (VCell Y) (CellRel Y) (fun q => (freeCellLeft q).tgt = Y.hSrc (freeCellBot q))
    (fun a => (vCell_bounds a.2).1) x.1
  cRight_tgt x := @Quot.ind (VCell Y) (CellRel Y) (fun q => (freeCellRight q).tgt = Y.hTgt (freeCellBot q))
    (fun a => (vCell_bounds a.2).2.1) x.1
  cTopH_src {n} x i := by
    rcases x with ⟨x, hx⟩
    exact @Quot.ind (VCell Y) (CellRel Y)
      (fun q => ∀ (ha : (freeCellTopL q).length = n) (i : Fin n),
        Y.hSrc ((freeCellTopL q)[i.1]'(ha.symm ▸ i.2)) =
          chainTopObj Y (freeCellLeft q).src (freeCellTopL q) ⟨i.1, ha.symm ▸ Nat.lt_succ_of_lt i.2⟩)
      (fun a ha i => (vCell_bounds a.2).2.2.2.1 i.1 (ha.symm ▸ i.2))
      x hx i
  cTopH_tgt {n} x i := by
    rcases x with ⟨x, hx⟩
    rfl

private def anyCellToFreeCell {Y : VDblGraph} (c : AnyCell (freeVDblGraph Y)) : FreeCell Y := c.2.1

private def freeCellToAnyCell {Y : VDblGraph} (x : FreeCell Y) : AnyCell (freeVDblGraph Y) :=
  ⟨(freeCellTopL x).length, x, rfl⟩

private theorem freeCellToAnyCell_topList {Y : VDblGraph} (x : FreeCell Y) :
    anyCellTopList (freeCellToAnyCell x) = freeCellTopL x := by
  apply List.ext_getElem
  · dsimp [anyCellTopList, freeCellToAnyCell]; exact List.length_ofFn
  · intro i h1 h2
    exact List.getElem_ofFn (f := fun j : Fin (freeCellTopL x).length => (freeCellTopL x)[j.1]'j.2) (h := h1)

private theorem anyCell_free_ext {Y : VDblGraph} {c1 c2 : AnyCell (freeVDblGraph Y)}
    (h : c1.2.1 = c2.2.1) : c1 = c2 := by
  rcases c1 with ⟨n1, x1, hx1⟩
  rcases c2 with ⟨n2, x2, hx2⟩
  dsimp at h
  subst h
  have hn : n1 = n2 := hx1.symm.trans hx2
  subst hn
  rfl

private theorem validCellComp_iff_vCell {Y : VDblGraph} (c : VCell Y) (w : FreeVP Y) (ds : List (VCell Y)) :
    ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c)) w (ds.map (fun d => freeCellToAnyCell (Quot.mk _ d))) ↔
      ValidVCellComp c w ds := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [List.map_map, freeCellToAnyCell_topList] at h2
      exact h2
    · intro d ds' heq
      rw [heq] at h3
      exact h3 (freeCellToAnyCell (Quot.mk _ d)) (ds'.map (fun x => freeCellToAnyCell (Quot.mk _ x))) rfl
    · intro i hi1 hi2
      have h4' := h4 i (by rw [List.length_map]; exact hi1) (by rw [List.length_map]; exact hi2)
      rw [List.getElem_map, List.getElem_map] at h4'
      exact h4'
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [List.map_map, freeCellToAnyCell_topList]
      exact h2
    · intro d ds' heq
      cases ds with
      | nil => cases heq
      | cons a as =>
        cases heq
        exact h3 a as rfl
    · intro i hi1 hi2
      rw [List.length_map] at hi1 hi2
      rw [List.getElem_map, List.getElem_map]
      exact h4 i hi1 hi2

private def freeCellCompAux {Y : VDblGraph} (w : FreeVP Y)
    (c : FreeCell Y) (qds : Quot (ListRel (CellRel Y)))
    (hv : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell c) w ((quotListProj qds).map freeCellToAnyCell)) :
    FreeCell Y :=
  quotLiftDep
    (fun c => ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell c) w ((quotListProj qds).map freeCellToAnyCell))
    (fun c0 hc0 =>
      quotLiftDep
        (fun q => ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c0)) w ((quotListProj q).map freeCellToAnyCell))
        (fun ds0 hds0 =>
          Quot.mk (CellRel Y) (vCellComp c0 w ds0
            ((validCellComp_iff_vCell c0 w ds0).mp (by dsimp only [quotListProj] at hds0; rw [List.map_map] at hds0; exact hds0))))
        (fun ds1 ds2 hds h1 h2 =>
          cellRel_cComp_congr
            ((validCellComp_iff_vCell c0 w ds1).mp (by dsimp only [quotListProj] at h1; rw [List.map_map] at h1; exact h1))
            ((validCellComp_iff_vCell c0 w ds2).mp (by dsimp only [quotListProj] at h2; rw [List.map_map] at h2; exact h2))
            (CellRel.refl c0) hds)
        qds hc0)
    (fun c1 c2 hc h1 h2 =>
      @Quot.ind _ _ (fun q =>
        ∀ (h1 : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c1)) w ((quotListProj q).map freeCellToAnyCell))
          (h2 : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c2)) w ((quotListProj q).map freeCellToAnyCell)),
        quotLiftDep
          (fun q => ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c1)) w ((quotListProj q).map freeCellToAnyCell))
          (fun ds0 hds0 =>
            Quot.mk (CellRel Y) (vCellComp c1 w ds0
              ((validCellComp_iff_vCell c1 w ds0).mp (by dsimp only [quotListProj] at hds0; rw [List.map_map] at hds0; exact hds0))))
          (fun ds1 ds2 hds h1 h2 =>
            cellRel_cComp_congr
              ((validCellComp_iff_vCell c1 w ds1).mp (by dsimp only [quotListProj] at h1; rw [List.map_map] at h1; exact h1))
              ((validCellComp_iff_vCell c1 w ds2).mp (by dsimp only [quotListProj] at h2; rw [List.map_map] at h2; exact h2))
              (CellRel.refl c1) hds)
          q h1 =
        quotLiftDep
          (fun q => ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c2)) w ((quotListProj q).map freeCellToAnyCell))
          (fun ds0 hds0 =>
            Quot.mk (CellRel Y) (vCellComp c2 w ds0
              ((validCellComp_iff_vCell c2 w ds0).mp (by dsimp only [quotListProj] at hds0; rw [List.map_map] at hds0; exact hds0))))
          (fun ds1 ds2 hds h1 h2 =>
            cellRel_cComp_congr
              ((validCellComp_iff_vCell c2 w ds1).mp (by dsimp only [quotListProj] at h1; rw [List.map_map] at h1; exact h1))
              ((validCellComp_iff_vCell c2 w ds2).mp (by dsimp only [quotListProj] at h2; rw [List.map_map] at h2; exact h2))
              (CellRel.refl c2) hds)
          q h2)
        (fun ds0 h1 h2 =>
          cellRel_cComp_congr
            ((validCellComp_iff_vCell c1 w ds0).mp (by dsimp only [quotListProj] at h1; rw [List.map_map] at h1; exact h1))
            ((validCellComp_iff_vCell c2 w ds0).mp (by dsimp only [quotListProj] at h2; rw [List.map_map] at h2; exact h2))
            hc (listRel_refl CellRel.refl ds0))
        qds h1 h2)
    c hv

private def freeCellCompRaw {Y : VDblGraph} (c : FreeCell Y) (w : FreeVP Y)
    (ds : List (FreeCell Y))
    (hv : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell c) w (ds.map freeCellToAnyCell)) :
    FreeCell Y :=
  freeCellCompAux w c (quotList CellRel.refl ds) (by rw [quotListProj_quotList]; exact hv)

private theorem freeCellCompAux_congr_q {Y : VDblGraph} {w : FreeVP Y} {c : FreeCell Y}
    {q1 q2 : Quot (ListRel (CellRel Y))} (hq : q1 = q2)
    {h1 : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell c) w ((quotListProj q1).map freeCellToAnyCell)}
    {h2 : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell c) w ((quotListProj q2).map freeCellToAnyCell)} :
    freeCellCompAux w c q1 h1 = freeCellCompAux w c q2 h2 := by
  subst hq; rfl

private theorem freeCellCompRaw_mk {Y : VDblGraph} (c : VCell Y) (w : FreeVP Y) (ds : List (VCell Y))
    (hv : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c)) w ((ds.map (Quot.mk _)).map freeCellToAnyCell)) :
    freeCellCompRaw (Quot.mk _ c) w (ds.map (Quot.mk _)) hv =
      Quot.mk (CellRel Y) (vCellComp c w ds ((validCellComp_iff_vCell c w ds).mp (by rw [List.map_map] at hv; exact hv))) :=
  freeCellCompAux_congr_q (h2 := hv) (quotList_map_mk CellRel.refl ds)

private def freeCellComp {Y : VDblGraph} (c : AnyCell (freeVDblGraph Y)) (w : FreeVP Y)
    (ds : List (AnyCell (freeVDblGraph Y)))
    (hv : ValidCellComp (freeVDblGraph Y) c w ds) : AnyCell (freeVDblGraph Y) :=
  freeCellToAnyCell (freeCellCompRaw c.2.1 w (ds.map anyCellToFreeCell) (by
    have hc : freeCellToAnyCell c.2.1 = c := anyCell_free_ext rfl
    have hds : (ds.map anyCellToFreeCell).map freeCellToAnyCell = ds := by
      rw [List.map_map]
      have hid : freeCellToAnyCell ∘ anyCellToFreeCell = (id : AnyCell (freeVDblGraph Y) → AnyCell (freeVDblGraph Y)) :=
        funext (fun _ => anyCell_free_ext rfl)
      rw [hid, List.map_id]
    rw [hc, hds]
    exact hv))

private theorem freeCell_list_ind {Y : VDblGraph} (P : List (AnyCell (freeVDblGraph Y)) → Prop)
    (h : ∀ ds : List (VCell Y), P (ds.map (fun d => freeCellToAnyCell (Quot.mk _ d)))) :
    ∀ ds : List (AnyCell (freeVDblGraph Y)), P ds := by
  intro ds
  have h1 : ∃ l : List (VCell Y), ds = l.map (fun d => freeCellToAnyCell (Quot.mk _ d)) := by
    induction ds with
    | nil => exact ⟨[], rfl⟩
    | cons d rest ih =>
      rcases ih with ⟨l, hl⟩
      rcases d with ⟨n, x, hx⟩
      exact @Quot.ind (VCell Y) (CellRel Y)
        (fun q => ∀ (ha : (freeCellTopL q).length = n),
          ∃ l' : List (VCell Y),
            (⟨n, q, ha⟩ : AnyCell (freeVDblGraph Y)) :: rest =
              l'.map (fun d => freeCellToAnyCell (Quot.mk _ d)))
        (fun a ha => by subst ha; exact ⟨a :: l, by rw [hl]; rfl⟩)
        x hx
  rcases h1 with ⟨l, rfl⟩
  exact h l

private theorem freeLastVert_eq {Y : VDblGraph} (w : FreeVP Y) :
    ∀ ds : List (VCell Y),
      lastVert (Y := freeVDblGraph Y) w (ds.map (fun d => freeCellToAnyCell (Quot.mk _ d))) =
        termLastVert w (ds.map Subtype.val)
  | [] => rfl
  | [_] => rfl
  | _ :: d2 :: ds => freeLastVert_eq (cTermLeft d2.1) (d2 :: ds)

private theorem freeCellCompRaw_congr {Y : VDblGraph} {c1 c2 : FreeCell Y} {w1 w2 : FreeVP Y}
    {ds1 ds2 : List (FreeCell Y)} (hc : c1 = c2) (hw : w1 = w2) (hds : ds1 = ds2)
    {h1 : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell c1) w1 (ds1.map freeCellToAnyCell)}
    {h2 : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell c2) w2 (ds2.map freeCellToAnyCell)} :
    freeCellCompRaw c1 w1 ds1 h1 = freeCellCompRaw c2 w2 ds2 h2 := by
  subst hc; subst hw; subst hds; rfl

private theorem freeCellComp_mk {Y : VDblGraph} (c : VCell Y) (w : FreeVP Y) (ds : List (VCell Y))
    (hv : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c)) w
      (ds.map (fun d => freeCellToAnyCell (Quot.mk _ d)))) :
    freeCellComp (freeCellToAnyCell (Quot.mk _ c)) w (ds.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hv =
      freeCellToAnyCell (Quot.mk (CellRel Y) (vCellComp c w ds ((validCellComp_iff_vCell c w ds).mp hv))) := by
  dsimp [freeCellComp]
  refine congrArg freeCellToAnyCell ?_
  have hds : (ds.map (fun d => freeCellToAnyCell (Quot.mk _ d))).map anyCellToFreeCell = ds.map (Quot.mk _) := by
    rw [List.map_map]; rfl
  have hv' : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c)) w
      ((ds.map (Quot.mk _)).map freeCellToAnyCell) := by
    rw [List.map_map]; exact hv
  exact (freeCellCompRaw_congr rfl rfl hds (h2 := hv')).trans (freeCellCompRaw_mk c w ds hv')

private theorem vdVComp_congr {D : VirtualDblCat} {g1 g2 f1 f2 : D.graph.vArr}
    (hg : g1 = g2) (hf : f1 = f2) {h1 : D.graph.vSrc g1 = D.graph.vTgt f1}
    {h2 : D.graph.vSrc g2 = D.graph.vTgt f2} :
    D.vComp g1 f1 h1 = D.vComp g2 f2 h2 := by
  subst hg; subst hf; rfl

private theorem cComp_congr {D : VirtualDblCat} {c1 c2 : AnyCell D.graph} {w1 w2 : D.graph.vArr}
    {ds1 ds2 : List (AnyCell D.graph)} (hc : c1 = c2) (hw : w1 = w2) (hds : ds1 = ds2)
    {h1 : ValidCellComp D.graph c1 w1 ds1} {h2 : ValidCellComp D.graph c2 w2 ds2} :
    D.cComp c1 w1 ds1 h1 = D.cComp c2 w2 ds2 h2 := by
  subst hc; subst hw; subst hds; rfl

private theorem freeCell_ind {Y : VDblGraph} (P : AnyCell (freeVDblGraph Y) → Prop)
    (h : ∀ c : VCell Y, P (freeCellToAnyCell (Quot.mk _ c))) :
    ∀ c : AnyCell (freeVDblGraph Y), P c := by
  rintro ⟨n, x, hx⟩
  exact @Quot.ind (VCell Y) (CellRel Y)
    (fun q => ∀ (ha : (freeCellTopL q).length = n), P ⟨n, q, ha⟩)
    (fun c ha => by subst ha; exact h c) x hx

private theorem freeCell_list_exists {Y : VDblGraph} (ds : List (AnyCell (freeVDblGraph Y))) :
    ∃ ds0 : List (VCell Y), ds = ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d)) := by
  induction ds with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    rcases ih with ⟨as0, rfl⟩
    refine freeCell_ind (fun x => ∃ ds0 : List (VCell Y),
      x :: as0.map (fun d => freeCellToAnyCell (Quot.mk _ d)) =
        ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d)))
      (fun a0 => ⟨a0 :: as0, rfl⟩) a

private def freeVirtualDblCat (Y : VDblGraph) : VirtualDblCat where
  graph := freeVDblGraph Y
  vId := qPathId (vdVQuiver Y)
  vComp := qPathComp
  cId f := freeCellToAnyCell (Quot.mk _ (vCellId f))
  cComp := freeCellComp
  vId_src _ := rfl
  vId_tgt _ := rfl
  vComp_src _ _ _ := rfl
  vComp_tgt _ _ _ := rfl
  vId_comp := qPath_id_comp
  vComp_id := qPath_comp_id
  vComp_assoc := qPath_comp_assoc
  cId_arity _ := rfl
  cId_topList _ := rfl
  cId_bot _ := rfl
  cId_left _ := rfl
  cId_right _ := rfl
  cComp_topList := by
    apply freeCell_ind
    intro c w ds hv
    rcases freeCell_list_exists ds with ⟨ds0, rfl⟩
    rw [freeCellComp_mk c w ds0 hv, freeCellToAnyCell_topList]
    dsimp [freeCellTopL, vCellComp, cTermTopL]
    rw [List.flatMap_map, List.flatMap_map]
    congr 1
    funext d
    exact (freeCellToAnyCell_topList (Quot.mk _ d)).symm
  cComp_bot := by
    apply freeCell_ind
    intro c w ds hv
    rcases freeCell_list_exists ds with ⟨ds0, rfl⟩
    rw [freeCellComp_mk c w ds0 hv]; rfl
  cComp_left := by
    apply freeCell_ind
    intro c w ds hv
    rcases freeCell_list_exists ds with ⟨ds0, rfl⟩
    rw [freeCellComp_mk c w ds0 hv]; rfl
  cComp_right := by
    apply freeCell_ind
    intro c w ds hv hr
    rcases freeCell_list_exists ds with ⟨ds0, rfl⟩
    rw [freeCellComp_mk c w ds0 hv]
    exact qPathComp_congr (h1 := hr.trans (congrArg QPath.tgt (freeLastVert_eq w ds0))) rfl (freeLastVert_eq w ds0).symm
  cComp_left_unit := by
    apply freeCell_ind
    intro c hv
    apply anyCell_free_ext
    dsimp [freeCellComp, freeCellToAnyCell]
    have htl : anyCellTopList (⟨(freeCellTopL (Quot.mk _ c)).length, Quot.mk _ c, rfl⟩ : AnyCell (freeVDblGraph Y)) =
        cTermTopL c.1 := freeCellToAnyCell_topList (Quot.mk _ c)
    have heq : (((cTermTopL c.1).map vCellId).map (Quot.mk _)).map freeCellToAnyCell =
        (anyCellTopList (⟨(freeCellTopL (Quot.mk _ c)).length, Quot.mk _ c, rfl⟩ : AnyCell (freeVDblGraph Y))).map
          (fun (f : Y.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := Y) f))) := by
      rw [htl, List.map_map, List.map_map]; rfl
    have hds_eq : ((anyCellTopList (⟨(freeCellTopL (Quot.mk _ c)).length, Quot.mk _ c, rfl⟩ : AnyCell (freeVDblGraph Y))).map
          (fun (f : Y.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := Y) f)))).map anyCellToFreeCell =
        ((cTermTopL c.1).map vCellId).map (Quot.mk _) := by
      rw [htl, List.map_map, List.map_map]; rfl
    have hv' : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c))
        (qPathId (vdVQuiver Y) (cTermLeft c.1).src)
        ((((cTermTopL c.1).map vCellId).map (Quot.mk _)).map freeCellToAnyCell) := heq ▸ hv
    exact (freeCellCompRaw_congr rfl rfl hds_eq (h2 := hv')).trans
      ((freeCellCompRaw_mk c (qPathId (vdVQuiver Y) (cTermLeft c.1).src) ((cTermTopL c.1).map vCellId) hv').trans
        (Quot.sound (CellRel.left_unit c _)))
  cComp_right_unit := by
    apply freeCell_ind
    intro d hv
    apply anyCell_free_ext
    dsimp [freeCellComp, freeCellToAnyCell]
    have hraw := freeCellCompRaw_mk (vCellId (cTermBot d.1)) (cTermLeft d.1) [d] hv
    exact hraw.trans (Quot.sound (CellRel.right_unit d _))
  cComp_assoc := by
    apply freeCell_ind
    intro c w1 ds hv1 w2 es hv2 hw12 ds' hds' hv3
    rcases freeCell_list_exists ds with ⟨ds0, rfl⟩
    rcases freeCell_list_exists es with ⟨es0, rfl⟩
    rcases freeCell_list_exists ds' with ⟨ds0', rfl⟩
    apply anyCell_free_ext
    have hhv1 : ValidVCellComp c w1 ds0 := (validCellComp_iff_vCell c w1 ds0).mp hv1
    have hcomp1 : freeCellComp (freeCellToAnyCell (Quot.mk _ c)) w1
        (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hv1 =
        freeCellToAnyCell (Quot.mk _ (vCellComp c w1 ds0 hhv1)) :=
      freeCellComp_mk c w1 ds0 hv1
    have hhv2 : ValidVCellComp (vCellComp c w1 ds0 hhv1) w2 es0 := by
      rw [hcomp1] at hv2
      exact (validCellComp_iff_vCell (vCellComp c w1 ds0 hhv1) w2 es0).mp hv2
    have hsplit : ∀ (l : List (VCell Y)) (w0 : FreeVP Y) (e0 : List (VCell Y)),
        splitForComp (Y := freeVDblGraph Y)
          (l.map (fun d => freeCellToAnyCell (Quot.mk _ d))) w0
          (e0.map (fun e => freeCellToAnyCell (Quot.mk _ e))) =
        (splitVCell l w0 e0).map (fun p =>
          (freeCellToAnyCell (Quot.mk _ p.1), p.2.1, p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ e)))) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons d rest ih =>
        intro w0 e0
        dsimp only [List.map, splitForComp, splitVCell]
        rw [← List.map_take, ← List.map_drop, freeLastVert_eq]
        exact congrArg _ (ih _ _)
    have hlen : ds0'.length = ds0.length := by
      have h := hds'.1
      rw [List.length_map, List.length_map] at h
      exact h
    have hex : ∃ ds1' : List (VCell Y),
        (ds1'.length = ds0.length ∧
          ∀ (i : Nat) (h1 : i < ds1'.length) (h2 : i < (splitVCell ds0 w2 es0).length),
            let p := (splitVCell ds0 w2 es0)[i]'h2
            ∃ hvp : ValidVCellComp p.1 p.2.1 p.2.2,
              ds1'[i]'h1 = vCellComp p.1 p.2.1 p.2.2 hvp) ∧
        ds1'.map (Quot.mk (CellRel Y)) = ds0'.map (Quot.mk (CellRel Y)) := by
      have hsplit_len_aux : ∀ (l : List (VCell Y)) (w0 : FreeVP Y) (e0 : List (VCell Y)),
          (splitVCell l w0 e0).length = l.length := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons _ _ ih => intro _ _; exact congrArg Nat.succ (ih _ _)
      have hsplit_len : (splitVCell ds0 w2 es0).length = ds0.length := hsplit_len_aux ds0 w2 es0
      have hbuild : ∀ (k : Nat) (hk : k ≤ ds0.length),
          ∃ (pref : List (VCell Y)) (hplen : pref.length = k),
            (∀ (i : Nat) (h1 : i < k),
              let p := (splitVCell ds0 w2 es0)[i]'(by omega)
              ∃ hvp : ValidVCellComp p.1 p.2.1 p.2.2,
                pref[i]'(hplen.symm ▸ h1) = vCellComp p.1 p.2.1 p.2.2 hvp) ∧
            (∀ (i : Nat) (h1 : i < k),
              Quot.mk (CellRel Y) (pref[i]'(hplen.symm ▸ h1)) = Quot.mk (CellRel Y) (ds0'[i]'(by omega))) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ m ih =>
          intro hle
          rcases ih (Nat.le_of_succ_le hle) with ⟨pref, hplen, hpref, hpeq⟩
          have h1 : m < (ds0'.map (fun d => freeCellToAnyCell (Quot.mk _ d))).length := by
            rw [List.length_map]; omega
          have h2 : m < (splitForComp (Y := freeVDblGraph Y)
              (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) w2
              (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e)))).length := by
            have h2eq : (splitForComp (Y := freeVDblGraph Y)
                (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) w2
                (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e)))).length = ds0.length :=
              (congrArg List.length (hsplit ds0 w2 es0)).trans ((List.length_map _).trans hsplit_len)
            omega
          rcases hds'.2 m h1 h2 with ⟨hvp, hmeq⟩
          have hmget : (splitForComp (Y := freeVDblGraph Y)
              (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) w2
              (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e))))[m]'h2 =
              let p := (splitVCell ds0 w2 es0)[m]'(by omega)
              (freeCellToAnyCell (Quot.mk _ p.1), p.2.1, p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ e))) := by
            have hs := hsplit ds0 w2 es0
            have h2' : m < ((splitVCell ds0 w2 es0).map (fun p =>
                (freeCellToAnyCell (Quot.mk _ p.1), p.2.1, p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ e))))).length :=
              hs ▸ h2
            have he1 : (splitForComp (Y := freeVDblGraph Y)
                (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) w2
                (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e))))[m]'h2 =
                ((splitVCell ds0 w2 es0).map (fun p =>
                  (freeCellToAnyCell (Quot.mk _ p.1), p.2.1, p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ e)))))[m]'h2' := by
              generalize splitForComp (Y := freeVDblGraph Y)
                (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) w2
                (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e))) = s at hs h2 ⊢
              subst hs; rfl
            exact he1.trans (List.getElem_map _)
          let p := (splitVCell ds0 w2 es0)[m]'(by omega)
          have hvp' : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ p.1)) p.2.1
              (p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ e))) := by
            rw [hmget] at hvp; exact hvp
          have hvpm : ValidVCellComp p.1 p.2.1 p.2.2 :=
            (validCellComp_iff_vCell p.1 p.2.1 p.2.2).mp hvp'
          let elem := vCellComp p.1 p.2.1 p.2.2 hvpm
          have helem_eq : Quot.mk (CellRel Y) elem = Quot.mk (CellRel Y) (ds0'[m]'(by omega)) := by
            rw [List.getElem_map] at hmeq
            have hqeq : (freeCellToAnyCell (Quot.mk _ (ds0'[m]'(by omega)))).2.1 =
                (freeCellComp (freeCellToAnyCell (Quot.mk _ p.1)) p.2.1
                  (p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ e))) hvp').2.1 := by
              have hcon := congrArg anyCellToFreeCell hmeq
              dsimp [anyCellToFreeCell] at hcon
              rw [hcon]
              clear hcon hmeq
              generalize (splitForComp (Y := freeVDblGraph Y)
                (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) w2
                (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e))))[m]'h2 = q at hmget hvp ⊢
              subst hmget
              rfl
            have harg : (freeCellComp (freeCellToAnyCell (Quot.mk _ p.1)) p.2.1
                (p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ e))) hvp').2.1 =
                Quot.mk (CellRel Y) elem :=
              congrArg anyCellToFreeCell (freeCellComp_mk p.1 p.2.1 p.2.2 hvp')
            exact (hqeq.trans harg).symm
          refine ⟨pref ++ [elem], by rw [List.length_append, hplen]; rfl, ?_, ?_⟩
          · intro i hi
            by_cases hlt : i < m
            · have hi' : i < pref.length := by omega
              rw [List.getElem_append_left hi']
              exact hpref i hlt
            · have hieq : i = m := by omega
              subst hieq
              have hge : pref.length ≤ i := by omega
              rw [List.getElem_append_right hge]
              have h0 : i - pref.length = 0 := by omega
              simp only [h0, List.getElem_cons_zero]
              exact ⟨hvpm, rfl⟩
          · intro i hi
            by_cases hlt : i < m
            · have hi' : i < pref.length := by omega
              rw [List.getElem_append_left hi']
              exact hpeq i hlt
            · have hieq : i = m := by omega
              subst hieq
              have hge : pref.length ≤ i := by omega
              rw [List.getElem_append_right hge]
              have h0 : i - pref.length = 0 := by omega
              simp only [h0, List.getElem_cons_zero]
              exact helem_eq
      rcases hbuild ds0.length (Nat.le_refl _) with ⟨ds1', h1len, h1step, h1eq⟩
      refine ⟨ds1', ⟨h1len, fun i hi1 hi2 => h1step i (by omega)⟩, ?_⟩
      apply List.ext_getElem
      · rw [List.length_map, List.length_map, h1len, hlen]
      · intro i hi1 hi2
        rw [List.getElem_map, List.getElem_map]
        exact h1eq i (by rw [List.length_map] at hi1; omega)
    rcases hex with ⟨ds1', hds1', hmap_eq⟩
    have hhv3' : ValidVCellComp c (qPathComp w1 w2 hw12) ds1' := by
      have heq : ds1'.map (fun d => freeCellToAnyCell (Quot.mk _ d)) =
          ds0'.map (fun d => freeCellToAnyCell (Quot.mk _ d)) := by
        have h1 : ds1'.map (fun d => freeCellToAnyCell (Quot.mk _ d)) =
            (ds1'.map (Quot.mk _)).map freeCellToAnyCell := by rw [List.map_map]; rfl
        have h2 : ds0'.map (fun d => freeCellToAnyCell (Quot.mk _ d)) =
            (ds0'.map (Quot.mk _)).map freeCellToAnyCell := by rw [List.map_map]; rfl
        rw [h1, h2, hmap_eq]
      exact (validCellComp_iff_vCell c (qPathComp w1 w2 hw12) ds1').mp (heq ▸ hv3)
    have hL : (freeCellComp (freeCellComp (freeCellToAnyCell (Quot.mk _ c)) w1
        (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hv1) w2
        (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e))) hv2).2.1 =
        Quot.mk (CellRel Y) (vCellComp (vCellComp c w1 ds0 hhv1) w2 es0 hhv2) := by
      have hstep : (freeCellComp (freeCellComp (freeCellToAnyCell (Quot.mk _ c)) w1
          (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hv1) w2
          (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e))) hv2).2.1 =
          (freeCellComp (freeCellToAnyCell (Quot.mk _ (vCellComp c w1 ds0 hhv1))) w2
          (es0.map (fun e => freeCellToAnyCell (Quot.mk _ e))) (hcomp1 ▸ hv2)).2.1 := by
        generalize freeCellComp (freeCellToAnyCell (Quot.mk _ c)) w1
          (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hv1 = z at hcomp1 hv2 ⊢
        subst hcomp1
        rfl
      exact hstep.trans (congrArg anyCellToFreeCell (freeCellComp_mk (vCellComp c w1 ds0 hhv1) w2 es0 (hcomp1 ▸ hv2)))
    have hR : (freeCellComp (freeCellToAnyCell (Quot.mk _ c)) (qPathComp w1 w2 hw12)
        (ds0'.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hv3).2.1 =
        Quot.mk (CellRel Y) (vCellComp c (qPathComp w1 w2 hw12) ds1' hhv3') := by
      dsimp [freeCellComp, freeCellToAnyCell]
      have hds_eq : (ds0'.map (fun d => freeCellToAnyCell (Quot.mk _ d))).map anyCellToFreeCell =
          ds1'.map (Quot.mk _) := by
        rw [List.map_map]; exact hmap_eq.symm
      have hv3' : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ c))
          (qPathComp w1 w2 hw12) ((ds1'.map (Quot.mk _)).map freeCellToAnyCell) := by
        rw [hmap_eq, List.map_map]; exact hv3
      exact (freeCellCompRaw_congr rfl rfl hds_eq (h2 := hv3')).trans
        (freeCellCompRaw_mk c (qPathComp w1 w2 hw12) ds1' hv3')
    rw [hL, hR]
    exact Quot.sound (CellRel.assoc c w1 ds0 hhv1 w2 es0 hhv2 hw12 ds1' hds1' hhv3')

private def freeVDblEta (Y : VDblGraph) : VDblGraphHom Y (freeVirtualDblCat Y).graph where
  onObj x := x
  onV u := qPathSingle (vdVQuiver Y) u
  onH f := f
  onCell {n} c := ⟨Quot.mk _ (vCellGen ⟨n, c⟩), List.length_ofFn⟩
  map_vSrc _ := rfl
  map_vTgt _ := rfl
  map_hSrc _ := rfl
  map_hTgt _ := rfl
  map_cLeft _ := rfl
  map_cRight _ := rfl
  map_cBot _ := rfl
  map_cTopH {n} c i :=
    List.getElem_ofFn (f := Y.cTopH c) (h := List.length_ofFn.symm ▸ i.2)
  map_cTopObj {n} c j := by
    rcases j with ⟨j, hj⟩
    cases j with
    | zero => exact Y.cLeft_src c
    | succ i =>
      exact (congrArg Y.hTgt (List.getElem_ofFn (f := Y.cTopH c)
        (h := Nat.lt_of_succ_lt_succ (List.length_ofFn.symm ▸ hj)))).trans
        (Y.cTopH_tgt c ⟨i, Nat.lt_of_succ_lt_succ hj⟩)

/-! ### Universal Property of `freeVirtualDblCat` -/

private def evalVDVChainAux {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) :
    ∀ (es : List Y.vArr) (s t : Y.obj), QChain (vdVQuiver Y) s t es →
      { u : D.graph.vArr // D.graph.vSrc u = φ.onObj s ∧ D.graph.vTgt u = φ.onObj t }
  | [], s, _, h =>
    ⟨D.vId (φ.onObj s), D.vId_src _, (D.vId_tgt _).trans (congrArg φ.onObj h)⟩
  | e :: es, s, _, h =>
    let rest := evalVDVChainAux φ es s (Y.vSrc e) h.2
    ⟨D.vComp (φ.onV e) rest.1 ((φ.map_vSrc e).trans rest.2.2.symm),
      (D.vComp_src _ _ _).trans rest.2.1,
      (D.vComp_tgt _ _ _).trans ((φ.map_vTgt e).trans (congrArg φ.onObj h.1))⟩

private def evalVDVChain {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (es : List Y.vArr) (s t : Y.obj) (hc : QChain (vdVQuiver Y) s t es) : D.graph.vArr :=
  (evalVDVChainAux φ es s t hc).1

private theorem evalVDVChain_src {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (es : List Y.vArr) (s t : Y.obj) (hc : QChain (vdVQuiver Y) s t es) :
    D.graph.vSrc (evalVDVChain φ es s t hc) = φ.onObj s :=
  (evalVDVChainAux φ es s t hc).2.1

private theorem evalVDVChain_tgt {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (es : List Y.vArr) (s t : Y.obj) (hc : QChain (vdVQuiver Y) s t es) :
    D.graph.vTgt (evalVDVChain φ es s t hc) = φ.onObj t :=
  (evalVDVChainAux φ es s t hc).2.2

private theorem evalVDVChain_append {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) :
    ∀ (l2 l1 : List Y.vArr) (x y z : Y.obj)
      (h2 : QChain (vdVQuiver Y) y z l2) (h1 : QChain (vdVQuiver Y) x y l1),
      evalVDVChain φ (l2 ++ l1) x z (qChain_append (Q := vdVQuiver Y) l2 l1 h2 h1) =
        D.vComp (evalVDVChain φ l2 y z h2) (evalVDVChain φ l1 x y h1)
          ((evalVDVChain_src φ l2 y z h2).trans (evalVDVChain_tgt φ l1 x y h1).symm)
  | [], l1, x, y, _, h2, h1 => by
    dsimp [QChain] at h2; subst h2
    exact (D.vId_comp (evalVDVChain φ l1 x y h1)).symm.trans
      (vdVComp_congr (congrArg D.vId (evalVDVChain_tgt φ l1 x y h1)) rfl)
  | e :: es, l1, x, y, _, ⟨_, hrest⟩, h1 => by
    dsimp only [evalVDVChain, evalVDVChainAux, List.cons_append]
    exact (vdVComp_congr rfl (evalVDVChain_append φ es l1 x y (Y.vSrc e) hrest h1)).trans
      (D.vComp_assoc _ _ _ _ _).symm

private def evalVDV {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) (p : FreeVP Y) : D.graph.vArr :=
  evalVDVChain φ p.edges p.src p.tgt p.ok

private theorem evalVDV_single {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) (u : Y.vArr) :
    evalVDV φ (qPathSingle (vdVQuiver Y) u) = φ.onV u := by
  dsimp only [evalVDV, evalVDVChain, evalVDVChainAux, qPathSingle]
  exact (vdVComp_congr rfl (congrArg D.vId (φ.map_vSrc u).symm)).trans (D.vComp_id (φ.onV u))

private theorem evalVDV_comp {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (q p : FreeVP Y) (h : q.src = p.tgt) :
    evalVDV φ (qPathComp q p h) =
      D.vComp (evalVDV φ q) (evalVDV φ p)
        ((evalVDVChain_src φ _ _ _ _).trans ((congrArg φ.onObj h).trans (evalVDVChain_tgt φ _ _ _ _).symm)) := by
  cases q with
  | mk qs qt qe qok =>
    cases p with
    | mk ps pt pe pok =>
      dsimp at h; subst h
      exact evalVDVChain_append φ qe pe ps qs qt qok pok

private def EvalCellRes {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) (e : CellTerm Y) : Type :=
  { d : AnyCell D.graph //
    anyCellTopList d = (cTermTopL e).map φ.onH ∧
    D.graph.cBot d.2 = φ.onH (cTermBot e) ∧
    D.graph.cLeft d.2 = evalVDV φ (cTermLeft e) ∧
    D.graph.cRight d.2 = evalVDV φ (cTermRight e) }

private theorem mapAnyCell_topList {X Y : VDblGraph} (f : VDblGraphHom X Y) (c : AnyCell X) :
    anyCellTopList (mapAnyCell f c) = (anyCellTopList c).map f.onH := by
  apply List.ext_getElem
  · rw [List.length_map, anyCellTopList, anyCellTopList, List.length_ofFn, List.length_ofFn]; rfl
  · intro i h1 h2
    dsimp [anyCellTopList, mapAnyCell] at h1 h2 ⊢
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
    exact f.map_cTopH c.2 _

private theorem validCellTerm_cComp_inv {Y : VDblGraph}
    {c : CellTerm Y} {w : FreeVP Y} {ds : List (CellTerm Y)}
    {topL : List Y.hArr} {bot : Y.hArr} {left right : FreeVP Y} :
    ValidCellTerm (.cComp c w ds topL bot left right) →
      ValidCellTerm c ∧
      (∀ d ∈ ds, ValidCellTerm d) ∧
      w.tgt = (cTermLeft c).src ∧
      ds.map cTermBot = cTermTopL c ∧
      (∀ d ds', ds = d :: ds' → cTermLeft d = w) ∧
      (∀ (i : Nat) (h1 : i < ds.length) (h2 : i + 1 < ds.length),
        cTermRight (ds[i]'h1) = cTermLeft (ds[i + 1]'h2)) ∧
      topL = ds.flatMap cTermTopL ∧
      bot = cTermBot c ∧
      (∃ hl : (cTermLeft c).src = w.tgt, left = qPathComp (cTermLeft c) w hl) ∧
      (∃ hr : (cTermRight c).src = (termLastVert w ds).tgt,
        right = qPathComp (cTermRight c) (termLastVert w ds) hr)
  | .cComp _ _ _ _ _ _ _ hc hds hwt hbots hhead hadj htop hbot hleft hright =>
    ⟨hc, hds, hwt, hbots, hhead, hadj, htop, hbot, hleft, hright⟩

private def evalCellTerm_mk {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (c : CellTerm Y) (w : FreeVP Y) (ds : List (CellTerm Y))
    (topL : List Y.hArr) (bot : Y.hArr) (left right : FreeVP Y)
    (hwt : w.tgt = (cTermLeft c).src)
    (hbots : ds.map cTermBot = cTermTopL c)
    (hhead : ∀ d ds', ds = d :: ds' → cTermLeft d = w)
    (hadj : ∀ (i : Nat) (h1 : i < ds.length) (h2 : i + 1 < ds.length),
      cTermRight (ds[i]'h1) = cTermLeft (ds[i + 1]'h2))
    (htop : topL = ds.flatMap cTermTopL)
    (hbot : bot = cTermBot c)
    (hleft : ∃ hl, left = qPathComp (cTermLeft c) w hl)
    (hright : ∃ hr, right = qPathComp (cTermRight c) (termLastVert w ds) hr)
    (rc : EvalCellRes φ c)
    (rds : List { p : CellTerm Y × AnyCell D.graph //
        anyCellTopList p.2 = (cTermTopL p.1).map φ.onH ∧
        D.graph.cBot p.2.2 = φ.onH (cTermBot p.1) ∧
        D.graph.cLeft p.2.2 = evalVDV φ (cTermLeft p.1) ∧
        D.graph.cRight p.2.2 = evalVDV φ (cTermRight p.1) })
    (hrds_len : rds.length = ds.length)
    (hrds_fst : ∀ (i : Nat) (hi : i < ds.length), (rds[i]'(hrds_len.symm ▸ hi)).1.1 = ds[i]'hi) :
    EvalCellRes φ (.cComp c w ds topL bot left right) :=
  let dsEval : List (AnyCell D.graph) := rds.map (fun x => x.1.2)
  have hdsEval_len : dsEval.length = ds.length := by rw [List.length_map, hrds_len]
  have hdsEval_get : ∀ (i : Nat) (hi : i < ds.length),
      dsEval[i]'(hdsEval_len.symm ▸ hi) = (rds[i]'(hrds_len.symm ▸ hi)).1.2 := by
    intro i hi; dsimp only [dsEval]; rw [List.getElem_map]
  have hvalid : ValidCellComp D.graph rc.1 (evalVDV φ w) dsEval := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := evalVDVChain_tgt φ w.edges w.src w.tgt w.ok
      have h2 := D.graph.cLeft_src rc.1.2
      have h3 := evalVDVChain_src φ (cTermLeft c).edges (cTermLeft c).src (cTermLeft c).tgt (cTermLeft c).ok
      exact h1.trans ((congrArg φ.onObj hwt).trans (h3.symm.trans ((congrArg D.graph.vSrc rc.2.2.2.1.symm).trans h2)))
    · rw [rc.2.1, ← hbots]
      apply List.ext_getElem
      · rw [List.length_map, hdsEval_len, List.length_map, List.length_map]
      · intro i h1 h2
        have hi : i < ds.length := by rw [List.length_map, List.length_map] at h2; exact h2
        rw [List.getElem_map (f := fun (d : AnyCell D.graph) => D.graph.cBot d.2),
          List.getElem_map (f := φ.onH), List.getElem_map (f := cTermBot)]
        rw [hdsEval_get i hi]
        have hb := (rds[i]'(hrds_len.symm ▸ hi)).2.2.1
        rw [hrds_fst i hi] at hb
        exact hb
    · intro d ds' heq
      cases hds_eq : ds with
      | nil =>
        have hlen0 := congrArg List.length heq
        rw [hdsEval_len, hds_eq] at hlen0
        cases hlen0
      | cons a as =>
        have h0pos : 0 < ds.length := by rw [hds_eq]; exact Nat.zero_lt_succ _
        have h0 : dsEval[0]'(hdsEval_len.symm ▸ h0pos) = d := by
          simp only [heq, List.getElem_cons_zero]
        rw [← h0, hdsEval_get 0 h0pos]
        have hl0 := (rds[0]'(hrds_len.symm ▸ h0pos)).2.2.2.1
        rw [hrds_fst 0 h0pos] at hl0
        have hds0 : ds[0]'h0pos = a := by simp only [hds_eq, List.getElem_cons_zero]
        rw [hds0] at hl0
        exact hl0.trans (congrArg (evalVDV φ) (hhead a as hds_eq))
    · intro i hi1 hi2
      have h1 : i < ds.length := hdsEval_len ▸ hi1
      have h2 : i + 1 < ds.length := hdsEval_len ▸ hi2
      rw [hdsEval_get i h1, hdsEval_get (i + 1) h2]
      have hr1 := (rds[i]'(hrds_len.symm ▸ h1)).2.2.2.2
      have hl2 := (rds[i + 1]'(hrds_len.symm ▸ h2)).2.2.2.1
      rw [hrds_fst i h1] at hr1
      rw [hrds_fst (i + 1) h2] at hl2
      exact hr1.trans ((congrArg (evalVDV φ) (hadj i h1 h2)).trans hl2.symm)
  have hlast : lastVert (Y := D.graph) (evalVDV φ w) dsEval = evalVDV φ (termLastVert w ds) := by
    cases hds_eq : ds with
    | nil =>
      have hnil : dsEval = [] := List.eq_nil_of_length_eq_zero (hdsEval_len.trans (by rw [hds_eq]; rfl))
      rw [hnil]; rfl
    | cons a as =>
      have hne : dsEval ≠ [] := by
        intro hnil
        have h0 := congrArg List.length hnil
        rw [hdsEval_len, hds_eq] at h0
        cases h0
      have hlv : ∀ (w0 : D.graph.vArr) (l : List (AnyCell D.graph)) (hl : l ≠ []),
          lastVert (Y := D.graph) w0 l = D.graph.cRight (l.getLast hl).2 := by
        intro w0 l
        induction l generalizing w0 with
        | nil => intro hl; cases hl rfl
        | cons b bs ih =>
          intro _
          cases bs with
          | nil => rfl
          | cons b2 bs2 => exact ih _ (by intro h; cases h)
      have htv : ∀ (w0 : FreeVP Y) (l : List (CellTerm Y)) (hl : l ≠ []),
          termLastVert w0 l = cTermRight (l.getLast hl) := by
        intro w0 l
        induction l generalizing w0 with
        | nil => intro hl; cases hl rfl
        | cons b bs ih =>
          intro _
          cases bs with
          | nil => rfl
          | cons b2 bs2 => exact ih _ (by intro h; cases h)
      have hne_a : a :: as ≠ [] := fun h => by cases h
      rw [hlv _ _ hne, htv _ _ hne_a]
      rw [List.getLast_eq_getElem hne, List.getLast_eq_getElem hne_a]
      have hi : dsEval.length - 1 < ds.length := by rw [hdsEval_len, hds_eq]; exact Nat.sub_lt (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      rw [hdsEval_get (dsEval.length - 1) hi]
      have hr_last := (rds[dsEval.length - 1]'(hrds_len.symm ▸ hi)).2.2.2.2
      have hfst := hrds_fst (dsEval.length - 1) hi
      rw [hfst] at hr_last
      have hidx : dsEval.length - 1 = (a :: as).length - 1 := by rw [hdsEval_len, hds_eq]
      have hcongr : ds[dsEval.length - 1]'hi = (a :: as)[(a :: as).length - 1]'(Nat.sub_lt (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) := by
        subst hds_eq; congr 1
      rw [hcongr] at hr_last
      exact hr_last
  ⟨D.cComp rc.1 (evalVDV φ w) dsEval hvalid,
    by
      dsimp only [cTermTopL]
      rw [htop, D.cComp_topList]
      dsimp only [dsEval]
      rw [List.flatMap_map]
      have hmap : (ds.flatMap cTermTopL).map φ.onH = ds.flatMap (fun d => (cTermTopL d).map φ.onH) :=
        List.map_flatMap
      rw [hmap]
      have haux : rds.flatMap (fun x => anyCellTopList x.1.2) =
          rds.flatMap (fun x => (cTermTopL x.1.1).map φ.onH) := by
        congr 1; funext x; exact x.2.1
      rw [haux]
      have hmap_rds : rds.map (fun x => x.1.1) = ds := by
        apply List.ext_getElem
        · rw [List.length_map, hrds_len]
        · intro i h1 h2
          rw [List.getElem_map]
          exact hrds_fst i h2
      exact (List.flatMap_map (f := fun x => x.1.1) (g := fun d => (cTermTopL d).map φ.onH) (l := rds)).symm.trans
        (congrArg (List.flatMap (fun d => (cTermTopL d).map φ.onH)) hmap_rds),
    by dsimp only [cTermBot]; rw [hbot]; exact (D.cComp_bot _ _ _ _).trans rc.2.2.1,
    by
      dsimp only [cTermLeft]
      rcases hleft with ⟨hl, hleft_eq⟩
      rw [hleft_eq]
      exact (D.cComp_left _ _ _ _).trans ((vdVComp_congr rc.2.2.2.1 rfl).trans (evalVDV_comp φ (cTermLeft c) w hl).symm),
    by
      dsimp only [cTermRight]
      rcases hright with ⟨hr, hright_eq⟩
      rw [hright_eq]
      have hr_src : D.graph.vSrc (D.graph.cRight rc.1.2) = D.graph.vTgt (lastVert (Y := D.graph) (evalVDV φ w) dsEval) := by
        rw [rc.2.2.2.2, hlast]
        exact (evalVDVChain_src φ _ _ _ _).trans ((congrArg φ.onObj hr).trans (evalVDVChain_tgt φ _ _ _ _).symm)
      exact (D.cComp_right _ _ _ _ hr_src).trans
        ((vdVComp_congr rc.2.2.2.2 hlast).trans (evalVDV_comp φ (cTermRight c) (termLastVert w ds) hr).symm)⟩

private def evalCellTerm {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) :
    (e : CellTerm Y) → ValidCellTerm e → EvalCellRes φ e
  | .gen c, _ =>
    ⟨mapAnyCell φ c,
      mapAnyCell_topList φ c,
      φ.map_cBot c.2,
      (φ.map_cLeft c.2).trans (evalVDV_single φ (Y.cLeft c.2)).symm,
      (φ.map_cRight c.2).trans (evalVDV_single φ (Y.cRight c.2)).symm⟩
  | .cId f, _ =>
    ⟨D.cId (φ.onH f),
      D.cId_topList (φ.onH f),
      D.cId_bot (φ.onH f),
      (D.cId_left (φ.onH f)).trans (congrArg D.vId (φ.map_hSrc f)),
      (D.cId_right (φ.onH f)).trans (congrArg D.vId (φ.map_hTgt f))⟩
  | .cComp c w ds topL bot left right, hv =>
    let hinv := validCellTerm_cComp_inv hv
    evalCellTerm_mk φ c w ds topL bot left right
      hinv.2.2.1 hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2.1
      hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2
      (evalCellTerm φ c hinv.1)
      (ds.attach.map fun ⟨d, hd⟩ =>
        let rd := evalCellTerm φ d (hinv.2.1 d hd)
        ⟨(d, rd.1), rd.2⟩)
      (by rw [List.length_map, List.length_attach])
      (fun i hi => by rw [List.getElem_map, List.getElem_attach])
termination_by e _ => sizeOf e
decreasing_by
  all_goals
    simp_wf
    first | omega | (have hm := List.sizeOf_lt_of_mem hd; omega)

private theorem evalCellTerm_gen {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (c : AnyCell Y) (hv : ValidCellTerm (.gen c)) :
    (evalCellTerm φ (.gen c) hv).1 = mapAnyCell φ c := by
  conv => lhs; rw [evalCellTerm.eq_def]

private theorem evalCellTerm_cId {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (f : Y.hArr) (hv : ValidCellTerm (.cId f)) :
    (evalCellTerm φ (.cId f) hv).1 = D.cId (φ.onH f) := by
  conv => lhs; rw [evalCellTerm.eq_def]

private theorem evalCellTerm_cComp_raw {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (c : CellTerm Y) (w : FreeVP Y) (ds : List (CellTerm Y)) (topL : List Y.hArr) (bot : Y.hArr)
    (left right : FreeVP Y) (hv : ValidCellTerm (.cComp c w ds topL bot left right)) :
    ∃ hv0, (evalCellTerm φ (.cComp c w ds topL bot left right) hv).1 =
      D.cComp (evalCellTerm φ c (validCellTerm_cComp_inv hv).1).1 (evalVDV φ w)
        ((ds.attach.map fun ⟨d, hd⟩ =>
          let rd := evalCellTerm φ d ((validCellTerm_cComp_inv hv).2.1 d hd)
          (⟨(d, rd.1), rd.2⟩ :
            { p : CellTerm Y × AnyCell D.graph //
              anyCellTopList p.2 = (cTermTopL p.1).map φ.onH ∧
              D.graph.cBot p.2.2 = φ.onH (cTermBot p.1) ∧
              D.graph.cLeft p.2.2 = evalVDV φ (cTermLeft p.1) ∧
              D.graph.cRight p.2.2 = evalVDV φ (cTermRight p.1) })).map (fun x => x.1.2)) hv0 := by
  have heq : (evalCellTerm φ (.cComp c w ds topL bot left right) hv).1 =
      (let hinv := validCellTerm_cComp_inv hv
       evalCellTerm_mk φ c w ds topL bot left right
         hinv.2.2.1 hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2.1
         hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2
         (evalCellTerm φ c hinv.1)
         (ds.attach.map fun ⟨d, hd⟩ =>
           let rd := evalCellTerm φ d (hinv.2.1 d hd)
           ⟨(d, rd.1), rd.2⟩)
         (by rw [List.length_map, List.length_attach])
         (fun i hi => by rw [List.getElem_map, List.getElem_attach])).1 := by
    conv => lhs; rw [evalCellTerm.eq_def]
  dsimp only [evalCellTerm_mk] at heq
  exact ⟨_, heq⟩

private theorem evalCellTerm_cComp {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (c : VCell Y) (w : FreeVP Y) (ds : List (VCell Y)) (hv : ValidVCellComp c w ds) :
    ∃ hvD : ValidCellComp D.graph (evalCellTerm φ c.1 c.2).1 (evalVDV φ w)
        (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)),
      (evalCellTerm φ (vCellComp c w ds hv).1 (vCellComp c w ds hv).2).1 =
        D.cComp (evalCellTerm φ c.1 c.2).1 (evalVDV φ w)
          (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)) hvD := by
  have haux : ((ds.map Subtype.val).attach.map fun (x : { d : CellTerm Y // d ∈ ds.map Subtype.val }) =>
      let rd := evalCellTerm φ x.1 (by rcases List.mem_map.mp x.2 with ⟨y, _, hy⟩; exact hy ▸ y.2)
      (⟨(x.1, rd.1), rd.2⟩ :
        { p : CellTerm Y × AnyCell D.graph //
          anyCellTopList p.2 = (cTermTopL p.1).map φ.onH ∧
          D.graph.cBot p.2.2 = φ.onH (cTermBot p.1) ∧
          D.graph.cLeft p.2.2 = evalVDV φ (cTermLeft p.1) ∧
          D.graph.cRight p.2.2 = evalVDV φ (cTermRight p.1) })).map (fun x => x.1.2) =
      ds.map (fun y => (evalCellTerm φ y.1 y.2).1) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_attach, List.length_map, List.length_map]
    · intro i h1 h2
      have hi : i < ds.length := by rw [List.length_map] at h2; exact h2
      have h1a : i < (ds.map Subtype.val).length := by rw [List.length_map]; exact hi
      have hL : (((ds.map Subtype.val).attach.map fun (x : { d : CellTerm Y // d ∈ ds.map Subtype.val }) =>
          let rd := evalCellTerm φ x.1 (by rcases List.mem_map.mp x.2 with ⟨y, _, hy⟩; exact hy ▸ y.2)
          (⟨(x.1, rd.1), rd.2⟩ :
            { p : CellTerm Y × AnyCell D.graph //
              anyCellTopList p.2 = (cTermTopL p.1).map φ.onH ∧
              D.graph.cBot p.2.2 = φ.onH (cTermBot p.1) ∧
              D.graph.cLeft p.2.2 = evalVDV φ (cTermLeft p.1) ∧
              D.graph.cRight p.2.2 = evalVDV φ (cTermRight p.1) })).map (fun x => x.1.2))[i]'h1 =
          (evalCellTerm φ ((ds.map Subtype.val)[i]'h1a)
            (by rcases List.mem_map.mp (List.getElem_mem h1a) with ⟨y, _, hy⟩; exact hy ▸ y.2)).1 := by
        rw [List.getElem_map, List.getElem_map, List.getElem_attach]
      have hR : (ds.map (fun y => (evalCellTerm φ y.1 y.2).1))[i]'h2 =
          (evalCellTerm φ (ds[i]'hi).1 (ds[i]'hi).2).1 :=
        List.getElem_map (f := fun y : VCell Y => (evalCellTerm φ y.1 y.2).1)
      have hsub : (ds.map Subtype.val)[i]'h1a = (ds[i]'hi).1 :=
        List.getElem_map (f := Subtype.val)
      have hsub_v : (⟨(ds.map Subtype.val)[i]'h1a,
          by rcases List.mem_map.mp (List.getElem_mem h1a) with ⟨y, _, hy⟩; exact hy ▸ y.2⟩ : VCell Y) = ds[i]'hi :=
        Subtype.ext hsub
      exact hL.trans ((congrArg (fun (z : VCell Y) => (evalCellTerm φ z.1 z.2).1) hsub_v).trans hR.symm)
  rcases evalCellTerm_cComp_raw φ c.1 w (ds.map Subtype.val) _ _ _ _ (vCellComp c w ds hv).2 with ⟨hv0, hstep⟩
  exact ⟨haux ▸ hv0, hstep.trans (cComp_congr rfl rfl haux)⟩

private theorem evalCellTerm_rel {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    {a b : VCell Y} (hr : CellRel Y a b) :
    (evalCellTerm φ a.1 a.2).1 = (evalCellTerm φ b.1 b.2).1 := by
  induction hr with
  | refl _ => rfl
  | @cComp_congr_c c1 c2 w ds hv1 hv2 _ ihc =>
    rcases evalCellTerm_cComp φ c1 w ds hv1 with ⟨_, h1⟩
    rcases evalCellTerm_cComp φ c2 w ds hv2 with ⟨_, h2⟩
    exact h1.trans ((cComp_congr ihc rfl rfl).trans h2.symm)
  | @cComp_congr_d c w pre post d1 d2 hv1 hv2 _ ihd =>
    rcases evalCellTerm_cComp φ c w (pre ++ d1 :: post) hv1 with ⟨_, h1⟩
    rcases evalCellTerm_cComp φ c w (pre ++ d2 :: post) hv2 with ⟨_, h2⟩
    have hds : (pre ++ d1 :: post).map (fun y => (evalCellTerm φ y.1 y.2).1) =
        (pre ++ d2 :: post).map (fun y => (evalCellTerm φ y.1 y.2).1) := by
      simp only [List.map_append, List.map_cons, ihd]
    exact h1.trans ((cComp_congr rfl rfl hds).trans h2.symm)
  | left_unit c hv =>
    rcases evalCellTerm_cComp φ c (qPathId (vdVQuiver Y) (cTermLeft c.1).src)
      ((cTermTopL c.1).map vCellId) hv with ⟨hvD, h1⟩
    rw [h1]
    have hlist : ((cTermTopL c.1).map vCellId).map (fun y => (evalCellTerm φ y.1 y.2).1) =
        (anyCellTopList (evalCellTerm φ c.1 c.2).1).map D.cId := by
      rw [(evalCellTerm φ c.1 c.2).2.1, List.map_map, List.map_map]
      congr 1; funext f; exact evalCellTerm_cId φ f (vCellId f).2
    have hw : evalVDV φ (qPathId (vdVQuiver Y) (cTermLeft c.1).src) =
        D.vId (anyCellTopLeft (evalCellTerm φ c.1 c.2).1) := by
      have hsrc := D.graph.cLeft_src (evalCellTerm φ c.1 c.2).1.2
      have hcl := (evalCellTerm φ c.1 c.2).2.2.2.1
      have hvs := evalVDVChain_src φ (cTermLeft c.1).edges (cTermLeft c.1).src (cTermLeft c.1).tgt (cTermLeft c.1).ok
      have hobj : anyCellTopLeft (evalCellTerm φ c.1 c.2).1 = φ.onObj (cTermLeft c.1).src :=
        hsrc.symm.trans ((congrArg D.graph.vSrc hcl).trans hvs)
      exact (congrArg D.vId hobj).symm
    have hv' : ValidCellComp D.graph (evalCellTerm φ c.1 c.2).1
        (D.vId (anyCellTopLeft (evalCellTerm φ c.1 c.2).1))
        ((anyCellTopList (evalCellTerm φ c.1 c.2).1).map D.cId) := hw ▸ hlist ▸ hvD
    exact (cComp_congr rfl hw hlist (h2 := hv')).trans (D.cComp_left_unit _ hv')
  | right_unit d hv =>
    rcases evalCellTerm_cComp φ (vCellId (cTermBot d.1)) (cTermLeft d.1) [d] hv with ⟨hvD, h1⟩
    rw [h1]
    have hc : (evalCellTerm φ (vCellId (cTermBot d.1)).1 (vCellId (cTermBot d.1)).2).1 =
        D.cId (D.graph.cBot (evalCellTerm φ d.1 d.2).1.2) := by
      exact (evalCellTerm_cId φ (cTermBot d.1) (vCellId (cTermBot d.1)).2).trans (congrArg D.cId (evalCellTerm φ d.1 d.2).2.2.1.symm)
    have hw : evalVDV φ (cTermLeft d.1) = D.graph.cLeft (evalCellTerm φ d.1 d.2).1.2 :=
      (evalCellTerm φ d.1 d.2).2.2.2.1.symm
    have hv' : ValidCellComp D.graph (D.cId (D.graph.cBot (evalCellTerm φ d.1 d.2).1.2))
        (D.graph.cLeft (evalCellTerm φ d.1 d.2).1.2) [(evalCellTerm φ d.1 d.2).1] :=
      hc ▸ hw ▸ hvD
    exact (cComp_congr hc hw rfl (h2 := hv')).trans (D.cComp_right_unit _ hv')
  | assoc c w1 ds hv1 w2 es hv2 hw12 ds' hds' hv3 =>
    rcases evalCellTerm_cComp φ c w1 ds hv1 with ⟨hvD1, heq1⟩
    rcases evalCellTerm_cComp φ (vCellComp c w1 ds hv1) w2 es hv2 with ⟨hvD2, heq2⟩
    rcases evalCellTerm_cComp φ c (qPathComp w1 w2 hw12) ds' hv3 with ⟨hvD3, heq3⟩
    have hw12D : evalVDV φ (qPathComp w1 w2 hw12) =
        D.vComp (evalVDV φ w1) (evalVDV φ w2)
          ((evalVDVChain_src φ _ _ _ _).trans ((congrArg φ.onObj hw12).trans (evalVDVChain_tgt φ _ _ _ _).symm)) :=
      evalVDV_comp φ w1 w2 hw12
    have hsplitD : ∀ (l : List (VCell Y)) (w0 : FreeVP Y) (e0 : List (VCell Y)),
        splitForComp (Y := D.graph)
          (l.map (fun y => (evalCellTerm φ y.1 y.2).1)) (evalVDV φ w0)
          (e0.map (fun y => (evalCellTerm φ y.1 y.2).1)) =
        (splitVCell l w0 e0).map (fun p =>
          ((evalCellTerm φ p.1.1 p.1.2).1, evalVDV φ p.2.1, p.2.2.map (fun y => (evalCellTerm φ y.1 y.2).1))) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons d rest ih =>
        intro w0 e0
        dsimp only [List.map, splitForComp, splitVCell]
        have har : (evalCellTerm φ d.1 d.2).1.1 = (cTermTopL d.1).length := by
          have h1 := congrArg List.length (evalCellTerm φ d.1 d.2).2.1
          rw [anyCellTopList, List.length_ofFn, List.length_map] at h1
          exact h1
        rw [har, ← List.map_take, ← List.map_drop]
        have hlv : ∀ (w' : FreeVP Y) (s : List (VCell Y)),
            lastVert (Y := D.graph) (evalVDV φ w') (s.map (fun y => (evalCellTerm φ y.1 y.2).1)) =
              evalVDV φ (termLastVert w' (s.map Subtype.val)) := by
          intro w' s
          induction s generalizing w' with
          | nil => rfl
          | cons a bs ihs =>
            cases bs with
            | nil => exact (evalCellTerm φ a.1 a.2).2.2.2.2
            | cons b bs2 =>
              dsimp [List.map, lastVert, termLastVert]
              rw [(evalCellTerm φ b.1 b.2).2.2.2.1]
              exact ihs (cTermLeft b.1)
        rw [hlv]
        exact congrArg _ (ih _ _)
    rw [heq2, heq3]
    have hvD2' : ValidCellComp D.graph
        (D.cComp (evalCellTerm φ c.1 c.2).1 (evalVDV φ w1) (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)) hvD1)
        (evalVDV φ w2) (es.map (fun y => (evalCellTerm φ y.1 y.2).1)) := heq1 ▸ hvD2
    have hvD3' : ValidCellComp D.graph (evalCellTerm φ c.1 c.2).1
        (D.vComp (evalVDV φ w1) (evalVDV φ w2)
          ((evalVDVChain_src φ _ _ _ _).trans ((congrArg φ.onObj hw12).trans (evalVDVChain_tgt φ _ _ _ _).symm)))
        (ds'.map (fun y => (evalCellTerm φ y.1 y.2).1)) := hw12D ▸ hvD3
    have hds'_D : (ds'.map (fun y => (evalCellTerm φ y.1 y.2).1)).length = (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)).length ∧
        ∀ (i : Nat) (h1 : i < (ds'.map (fun y => (evalCellTerm φ y.1 y.2).1)).length)
          (h2 : i < (splitForComp (Y := D.graph) (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)) (evalVDV φ w2)
            (es.map (fun y => (evalCellTerm φ y.1 y.2).1))).length),
          let p := (splitForComp (Y := D.graph) (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)) (evalVDV φ w2)
            (es.map (fun y => (evalCellTerm φ y.1 y.2).1)))[i]'h2
          ∃ hvp, (ds'.map (fun y => (evalCellTerm φ y.1 y.2).1))[i]'h1 = D.cComp p.1 p.2.1 p.2.2 hvp := by
      refine ⟨by rw [List.length_map, List.length_map]; exact hds'.1, ?_⟩
      intro i h1 h2
      rw [List.length_map] at h1
      have h2' : i < (splitVCell ds w2 es).length := by
        rw [hsplitD, List.length_map] at h2; exact h2
      rcases hds'.2 i h1 h2' with ⟨hvp, hdi⟩
      rcases evalCellTerm_cComp φ ((splitVCell ds w2 es)[i]'h2').1 ((splitVCell ds w2 es)[i]'h2').2.1
        ((splitVCell ds w2 es)[i]'h2').2.2 hvp with ⟨hvDp, heqp⟩
      have hmget : (splitForComp (Y := D.graph)
          (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)) (evalVDV φ w2)
          (es.map (fun y => (evalCellTerm φ y.1 y.2).1)))[i]'h2 =
          let p := (splitVCell ds w2 es)[i]'h2'
          ((evalCellTerm φ p.1.1 p.1.2).1, evalVDV φ p.2.1, p.2.2.map (fun y => (evalCellTerm φ y.1 y.2).1)) := by
        simp only [hsplitD, List.getElem_map]
      rw [hmget]
      refine ⟨hvDp, ?_⟩
      rw [List.getElem_map]
      have heq_di : (evalCellTerm φ (ds'[i]'h1).1 (ds'[i]'h1).2).1 =
          (evalCellTerm φ (vCellComp ((splitVCell ds w2 es)[i]'h2').1
            ((splitVCell ds w2 es)[i]'h2').2.1 ((splitVCell ds w2 es)[i]'h2').2.2 hvp).1
            (vCellComp ((splitVCell ds w2 es)[i]'h2').1
            ((splitVCell ds w2 es)[i]'h2').2.1 ((splitVCell ds w2 es)[i]'h2').2.2 hvp).2).1 := by
        rw [hdi]
      exact heq_di.trans heqp
    have hassoc := D.cComp_assoc (evalCellTerm φ c.1 c.2).1 (evalVDV φ w1)
      (ds.map (fun y => (evalCellTerm φ y.1 y.2).1)) hvD1 (evalVDV φ w2)
      (es.map (fun y => (evalCellTerm φ y.1 y.2).1)) hvD2' _
      (ds'.map (fun y => (evalCellTerm φ y.1 y.2).1)) hds'_D hvD3'
    exact (cComp_congr heq1 rfl rfl (h2 := hvD2')).trans (hassoc.trans (cComp_congr rfl hw12D rfl (h2 := hvD3')).symm)

private def evalFreeCell {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) :
    FreeCell Y → AnyCell D.graph :=
  Quot.lift (fun a => (evalCellTerm φ a.1 a.2).1) (fun _ _ hr => evalCellTerm_rel φ hr)

private theorem evalFreeCell_topList {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (x : FreeCell Y) : anyCellTopList (evalFreeCell φ x) = (freeCellTopL x).map φ.onH :=
  @Quot.ind (VCell Y) (CellRel Y) (fun q => anyCellTopList (evalFreeCell φ q) = (freeCellTopL q).map φ.onH)
    (fun a => (evalCellTerm φ a.1 a.2).2.1) x

private theorem evalFreeCell_arity {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (x : FreeCell Y) : (evalFreeCell φ x).1 = (freeCellTopL x).length := by
  have h := congrArg List.length (evalFreeCell_topList φ x)
  rw [anyCellTopList, List.length_ofFn, List.length_map] at h
  exact h

private theorem evalFreeCell_bot {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (x : FreeCell Y) : D.graph.cBot (evalFreeCell φ x).2 = φ.onH (freeCellBot x) :=
  @Quot.ind (VCell Y) (CellRel Y) (fun q => D.graph.cBot (evalFreeCell φ q).2 = φ.onH (freeCellBot q))
    (fun a => (evalCellTerm φ a.1 a.2).2.2.1) x

private theorem evalFreeCell_left {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (x : FreeCell Y) : D.graph.cLeft (evalFreeCell φ x).2 = evalVDV φ (freeCellLeft x) :=
  @Quot.ind (VCell Y) (CellRel Y) (fun q => D.graph.cLeft (evalFreeCell φ q).2 = evalVDV φ (freeCellLeft q))
    (fun a => (evalCellTerm φ a.1 a.2).2.2.2.1) x

private theorem evalFreeCell_right {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (x : FreeCell Y) : D.graph.cRight (evalFreeCell φ x).2 = evalVDV φ (freeCellRight x) :=
  @Quot.ind (VCell Y) (CellRel Y) (fun q => D.graph.cRight (evalFreeCell φ q).2 = evalVDV φ (freeCellRight q))
    (fun a => (evalCellTerm φ a.1 a.2).2.2.2.2) x

private theorem ndrec_cLeft {G : VDblGraph} {m n : Nat} (h : m = n) (c : G.cell m) :
    G.cLeft (Eq.ndrec (motive := G.cell) c h) = G.cLeft c := by cases h; rfl

private theorem ndrec_cRight {G : VDblGraph} {m n : Nat} (h : m = n) (c : G.cell m) :
    G.cRight (Eq.ndrec (motive := G.cell) c h) = G.cRight c := by cases h; rfl

private theorem ndrec_cBot {Y : VDblGraph} (c : AnyCell Y) {n : Nat} (h : c.1 = n) :
    Y.cBot (Eq.ndrec (motive := Y.cell) c.2 h) = Y.cBot c.2 := by
  rcases c with ⟨m, cm⟩; subst h; rfl

private theorem ndrec_cTopH {Y : VDblGraph} (c : AnyCell Y) {n : Nat} (h : c.1 = n) (i : Fin n) :
    Y.cTopH (Eq.ndrec (motive := Y.cell) c.2 h) i = Y.cTopH c.2 ⟨i.1, h.symm ▸ i.2⟩ := by
  rcases c with ⟨m, cm⟩; subst h; rfl

private theorem ndrec_cTopObj {Y : VDblGraph} (c : AnyCell Y) {n : Nat} (h : c.1 = n) (j : Fin (n + 1)) :
    Y.cTopObj (Eq.ndrec (motive := Y.cell) c.2 h) j = Y.cTopObj c.2 ⟨j.1, h.symm ▸ j.2⟩ := by
  rcases c with ⟨m, cm⟩; subst h; rfl

private def freeVDblExtHom {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) :
    VDblGraphHom (freeVDblGraph Y) D.graph where
  onObj := φ.onObj
  onV := evalVDV φ
  onH := φ.onH
  onCell := fun {n} x =>
    Eq.ndrec (motive := D.graph.cell) (evalFreeCell φ x.1).2 ((evalFreeCell_arity φ x.1).trans x.2)
  map_vSrc p := evalVDVChain_src φ p.edges p.src p.tgt p.ok
  map_vTgt p := evalVDVChain_tgt φ p.edges p.src p.tgt p.ok
  map_hSrc := φ.map_hSrc
  map_hTgt := φ.map_hTgt
  map_cLeft x := (ndrec_cLeft ((evalFreeCell_arity φ x.1).trans x.2) (evalFreeCell φ x.1).2).trans (evalFreeCell_left φ x.1)
  map_cRight x := (ndrec_cRight ((evalFreeCell_arity φ x.1).trans x.2) (evalFreeCell φ x.1).2).trans (evalFreeCell_right φ x.1)
  map_cBot x := (ndrec_cBot (evalFreeCell φ x.1) ((evalFreeCell_arity φ x.1).trans x.2)).trans (evalFreeCell_bot φ x.1)
  map_cTopH := fun {n} x i => by
    rw [ndrec_cTopH (evalFreeCell φ x.1) ((evalFreeCell_arity φ x.1).trans x.2) i]
    have htl := evalFreeCell_topList φ x.1
    have hi : i.1 < (anyCellTopList (evalFreeCell φ x.1)).length := by
      rw [anyCellTopList, List.length_ofFn]; exact ((evalFreeCell_arity φ x.1).trans x.2).symm ▸ i.2
    have hget : (anyCellTopList (evalFreeCell φ x.1))[i.1]'hi =
        ((freeCellTopL x.1).map φ.onH)[i.1]'(htl ▸ hi) := by
      generalize anyCellTopList (evalFreeCell φ x.1) = l at htl hi ⊢
      subst htl; rfl
    exact (List.getElem_ofFn (h := hi)).symm.trans (hget.trans (List.getElem_map (f := φ.onH)))
  map_cTopObj := fun {n} x j => by
    rw [ndrec_cTopObj (evalFreeCell φ x.1) ((evalFreeCell_arity φ x.1).trans x.2) j]
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      have hls := D.graph.cLeft_src (evalFreeCell φ x.1).2
      have hcl := evalFreeCell_left φ x.1
      have hvs := evalVDVChain_src φ (freeCellLeft x.1).edges (freeCellLeft x.1).src (freeCellLeft x.1).tgt (freeCellLeft x.1).ok
      exact hls.symm.trans ((congrArg D.graph.vSrc hcl).trans hvs)
    | succ i =>
      have hi_lt : i < (evalFreeCell φ x.1).1 :=
        Nat.lt_of_succ_lt_succ (((evalFreeCell_arity φ x.1).trans x.2).symm ▸ hj)
      have htg := D.graph.cTopH_tgt (evalFreeCell φ x.1).2 ⟨i, hi_lt⟩
      have htl := evalFreeCell_topList φ x.1
      have hi : i < (anyCellTopList (evalFreeCell φ x.1)).length := by
        rw [anyCellTopList, List.length_ofFn]; exact hi_lt
      have hget : (anyCellTopList (evalFreeCell φ x.1))[i]'hi =
          ((freeCellTopL x.1).map φ.onH)[i]'(htl ▸ hi) := by
        generalize anyCellTopList (evalFreeCell φ x.1) = l at htl hi ⊢
        subst htl; rfl
      have hget' : D.graph.cTopH (evalFreeCell φ x.1).2 ⟨i, hi_lt⟩ =
          φ.onH ((freeCellTopL x.1)[i]'(x.2.symm ▸ Nat.lt_of_succ_lt_succ hj)) :=
        (List.getElem_ofFn (h := hi)).symm.trans (hget.trans (List.getElem_map (f := φ.onH)))
      exact htg.symm.trans ((congrArg D.graph.hTgt hget').trans (φ.map_hTgt _))

private theorem mapAnyCell_freeVDblExtHom {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (c : AnyCell (freeVDblGraph Y)) :
    mapAnyCell (freeVDblExtHom φ) c = evalFreeCell φ c.2.1 := by
  rcases c with ⟨n, x, hx⟩
  dsimp [mapAnyCell, freeVDblExtHom]
  exact Sigma.ext ((evalFreeCell_arity φ x).trans hx).symm (eqRec_heq _ _)

private def freeVDblExt {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) :
    VirtualDblFunctor (freeVirtualDblCat Y) D where
  hom := freeVDblExtHom φ
  map_vId _ := rfl
  map_vComp v u h := evalVDV_comp φ v u h
  map_cId f :=
    (mapAnyCell_freeVDblExtHom φ (freeCellToAnyCell (Quot.mk _ (vCellId f)))).trans
      (evalCellTerm_cId φ f (ValidCellTerm.cId (Y := Y) f))
  map_cComp := by
    apply freeCell_ind
    intro c w ds hv hv'
    rcases freeCell_list_exists ds with ⟨ds0, rfl⟩
    dsimp only [freeVirtualDblCat]
    rw [freeCellComp_mk c w ds0 hv, mapAnyCell_freeVDblExtHom φ]
    have hc_eq : mapAnyCell (freeVDblExtHom φ) (freeCellToAnyCell (Quot.mk _ c)) = (evalCellTerm φ c.1 c.2).1 :=
      mapAnyCell_freeVDblExtHom φ _
    have hds_eq : (ds0.map (fun d => freeCellToAnyCell (Quot.mk _ d))).map (mapAnyCell (freeVDblExtHom φ)) =
        ds0.map (fun d => (evalCellTerm φ d.1 d.2).1) := by
      rw [List.map_map]; congr 1; funext d; exact mapAnyCell_freeVDblExtHom φ _
    rcases evalCellTerm_cComp φ c w ds0 ((validCellComp_iff_vCell c w ds0).mp hv) with ⟨hvD, heq⟩
    exact heq.trans (cComp_congr hc_eq.symm rfl hds_eq.symm)

private theorem mapAnyCell_freeVDblExt {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph)
    (c : AnyCell (freeVDblGraph Y)) :
    mapAnyCell (freeVDblExt φ).hom c = evalFreeCell φ c.2.1 := by
  rcases c with ⟨n, x, hx⟩
  dsimp [mapAnyCell, freeVDblExt]
  exact Sigma.ext ((evalFreeCell_arity φ x).trans hx).symm (eqRec_heq _ _)

private theorem freeVDblExt_comp_eta {Y : VDblGraph} {D : VirtualDblCat} (φ : VDblGraphHom Y D.graph) :
    VDblGraphHom.comp (freeVDblExt φ).hom (freeVDblEta Y) = φ := by
  apply vdblGraphHom_ext
  · intro _; rfl
  · intro u; exact evalVDV_single φ u
  · intro _; rfl
  · intro n c
    dsimp [VDblGraphHom.comp, freeVDblExt, freeVDblEta, evalFreeCell, vCellGen]
    have hev : (evalCellTerm φ (CellTerm.gen ⟨n, c⟩) (ValidCellTerm.gen ⟨n, c⟩)).1 = mapAnyCell φ ⟨n, c⟩ :=
      evalCellTerm_gen φ ⟨n, c⟩ (ValidCellTerm.gen ⟨n, c⟩)
    exact eq_of_heq ((eqRec_heq _ _).trans (Sigma.mk.inj hev).2)

private theorem virtualDblFunctor_ext {D E : VirtualDblCat} {F G : VirtualDblFunctor D E}
    (h : F.hom = G.hom) : F = G := by
  cases F; cases G; dsimp at h; subst h; rfl

private theorem freeVDblExt_unique_v {Y : VDblGraph} {D : VirtualDblCat}
    (H : VirtualDblFunctor (freeVirtualDblCat Y) D) (p : FreeVP Y) :
    H.hom.onV p = evalVDV (VDblGraphHom.comp H.hom (freeVDblEta Y)) p := by
  rcases p with ⟨s, t, es, hok⟩
  induction es generalizing t with
  | nil =>
    dsimp [QChain] at hok; subst hok
    exact H.map_vId s
  | cons e es ih =>
    rcases hok with ⟨ht, hrest⟩
    subst ht
    have hdecomp : (⟨s, (vdVQuiver Y).tgt e, e :: es, ⟨rfl, hrest⟩⟩ : FreeVP Y) =
        qPathComp (qPathSingle (vdVQuiver Y) e) ⟨s, (vdVQuiver Y).src e, es, hrest⟩ rfl := rfl
    change H.hom.onV ⟨s, (vdVQuiver Y).tgt e, e :: es, ⟨rfl, hrest⟩⟩ =
      evalVDV (VDblGraphHom.comp H.hom (freeVDblEta Y)) ⟨s, (vdVQuiver Y).tgt e, e :: es, ⟨rfl, hrest⟩⟩
    rw [hdecomp]
    have hm := H.map_vComp (qPathSingle (vdVQuiver Y) e) ⟨s, (vdVQuiver Y).src e, es, hrest⟩ rfl
    dsimp only [freeVirtualDblCat] at hm
    rw [hm]
    have ih' := ih (Y.vSrc e) hrest
    exact vdVComp_congr rfl ih'

private theorem vCellComp_term_eq {Y : VDblGraph} {c : CellTerm Y} {w : FreeVP Y} {ds ds' : List (CellTerm Y)}
    {hl1 hl2 : (cTermLeft c).src = w.tgt}
    {hr1 : (cTermRight c).src = (termLastVert w ds).tgt}
    {hr2 : (cTermRight c).src = (termLastVert w ds').tgt}
    (hds : ds = ds') :
    CellTerm.cComp c w ds (ds.flatMap cTermTopL) (cTermBot c)
      (qPathComp (cTermLeft c) w hl1) (qPathComp (cTermRight c) (termLastVert w ds) hr1) =
    CellTerm.cComp c w ds' (ds'.flatMap cTermTopL) (cTermBot c)
      (qPathComp (cTermLeft c) w hl2) (qPathComp (cTermRight c) (termLastVert w ds') hr2) := by
  subst hds; rfl

private theorem validCellComp_map {X Y : VDblGraph} (F : VDblGraphHom X Y)
    {c : AnyCell X} {w : X.vArr} {ds : List (AnyCell X)} (hv : ValidCellComp X c w ds) :
    ValidCellComp Y (mapAnyCell F c) (F.onV w) (ds.map (mapAnyCell F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [F.map_vTgt]
    have h1 : anyCellTopLeft (mapAnyCell F c) = F.onObj (anyCellTopLeft c) := F.map_cTopObj _ _
    rw [h1]; exact congrArg F.onObj hv.1
  · rw [List.map_map, mapAnyCell_topList, ← hv.2.1, List.map_map]
    congr 1; funext d; exact F.map_cBot _
  · intro d ds' heq
    cases ds with
    | nil => cases heq
    | cons a as =>
      cases heq
      exact (F.map_cLeft _).trans (congrArg F.onV (hv.2.2.1 a as rfl))
  · intro i h1 h2
    rw [List.length_map] at h1 h2
    rw [List.getElem_map, List.getElem_map]
    exact (F.map_cRight _).trans ((congrArg F.onV (hv.2.2.2 i h1 h2)).trans (F.map_cLeft _).symm)

private theorem freeVDblExt_unique_cell {Y : VDblGraph} {D : VirtualDblCat}
    (H : VirtualDblFunctor (freeVirtualDblCat Y) D) (e : CellTerm Y) (he : ValidCellTerm e) :
    mapAnyCell H.hom (freeCellToAnyCell (Quot.mk _ ⟨e, he⟩)) =
      (evalCellTerm (VDblGraphHom.comp H.hom (freeVDblEta Y)) e he).1 := by
  let φ := VDblGraphHom.comp H.hom (freeVDblEta Y)
  induction he with
  | gen c =>
    refine (?_ : mapAnyCell H.hom (freeCellToAnyCell (Quot.mk _ (vCellGen c))) = mapAnyCell φ c).trans
      (evalCellTerm_gen φ c (ValidCellTerm.gen c)).symm
    rcases c with ⟨n, cn⟩
    have hcell : freeCellToAnyCell (Quot.mk _ (vCellGen ⟨n, cn⟩)) =
        (⟨n, (freeVDblEta Y).onCell cn⟩ : AnyCell (freeVirtualDblCat Y).graph) :=
      anyCell_free_ext rfl
    exact congrArg (mapAnyCell H.hom) hcell
  | cId f =>
    exact (H.map_cId f).trans (evalCellTerm_cId φ f (ValidCellTerm.cId f)).symm
  | @cComp c w ds topL bot left right hc hds hwt hbots hhead hadj htop hbot hleft hright ihc ihd =>
    subst htop; subst hbot
    rcases hleft with ⟨hl, rfl⟩
    rcases hright with ⟨hr, rfl⟩
    let hv : ValidCellTerm (.cComp c w ds (ds.flatMap cTermTopL) (cTermBot c)
        (qPathComp (cTermLeft c) w hl) (qPathComp (cTermRight c) (termLastVert w ds) hr)) :=
      ValidCellTerm.cComp c w ds (ds.flatMap cTermTopL) (cTermBot c)
        (qPathComp (cTermLeft c) w hl) (qPathComp (cTermRight c) (termLastVert w ds) hr)
        hc hds hwt hbots hhead hadj rfl rfl ⟨hl, rfl⟩ ⟨hr, rfl⟩
    let dsV : List (VCell Y) := ds.attach.map (fun ⟨d, hd⟩ => ⟨d, hds d hd⟩)
    have hdsV_val : dsV.map Subtype.val = ds := by
      dsimp [dsV]; rw [List.map_map]
      apply List.ext_getElem
      · rw [List.length_map, List.length_attach]
      · intro i h1 h2
        rw [List.getElem_map, List.getElem_attach]; rfl
    have hvalidV : ValidVCellComp ⟨c, hc⟩ w dsV := by
      refine ⟨hwt, ?_, ?_, ?_⟩
      · have hm : dsV.map (fun d : VCell Y => cTermBot d.1) = (dsV.map Subtype.val).map cTermBot := (List.map_map (f := Subtype.val) (g := cTermBot)).symm
        rw [hm, hdsV_val]; exact hbots
      · intro d ds' heq
        have h0 : ds = d.1 :: ds'.map Subtype.val := by rw [← hdsV_val, heq]; rfl
        exact hhead d.1 (ds'.map Subtype.val) h0
      · intro i h1 h2
        have h1' : i < ds.length := by rw [← hdsV_val, List.length_map]; exact h1
        have h2' : i + 1 < ds.length := by rw [← hdsV_val, List.length_map]; exact h2
        have hg1 : (dsV[i]'h1).1 = ds[i]'h1' := by
          have := List.getElem_map (f := Subtype.val) (l := dsV) (i := i) (h := by rw [List.length_map]; exact h1)
          rw [← this]; simp only [hdsV_val]
        have hg2 : (dsV[i + 1]'h2).1 = ds[i + 1]'h2' := by
          have := List.getElem_map (f := Subtype.val) (l := dsV) (i := i + 1) (h := by rw [List.length_map]; exact h2)
          rw [← this]; simp only [hdsV_val]
        rw [hg1, hg2]
        exact hadj i h1' h2'
    have heq_vcell : (⟨.cComp c w ds (ds.flatMap cTermTopL) (cTermBot c)
        (qPathComp (cTermLeft c) w hl) (qPathComp (cTermRight c) (termLastVert w ds) hr), hv⟩ : VCell Y) =
        vCellComp ⟨c, hc⟩ w dsV hvalidV :=
      Subtype.ext (vCellComp_term_eq hdsV_val.symm)
    have hvFree : ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ ⟨c, hc⟩)) w
        (dsV.map (fun d => freeCellToAnyCell (Quot.mk _ d))) :=
      (validCellComp_iff_vCell ⟨c, hc⟩ w dsV).mpr hvalidV
    have hcomp_eq : freeCellToAnyCell (Quot.mk _ (⟨.cComp c w ds (ds.flatMap cTermTopL) (cTermBot c)
        (qPathComp (cTermLeft c) w hl) (qPathComp (cTermRight c) (termLastVert w ds) hr), hv⟩ : VCell Y)) =
        (freeVirtualDblCat Y).cComp (freeCellToAnyCell (Quot.mk _ ⟨c, hc⟩)) w
          (dsV.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hvFree := by
      rw [heq_vcell]
      exact (freeCellComp_mk ⟨c, hc⟩ w dsV hvFree).symm
    have hvD : ValidCellComp D.graph (mapAnyCell H.hom (freeCellToAnyCell (Quot.mk _ ⟨c, hc⟩)))
        (H.hom.onV w) ((dsV.map (fun d => freeCellToAnyCell (Quot.mk _ d))).map (mapAnyCell H.hom)) :=
      validCellComp_map H.hom hvFree
    rw [hcomp_eq]
    rw [H.map_cComp (freeCellToAnyCell (Quot.mk _ ⟨c, hc⟩)) w (dsV.map (fun d => freeCellToAnyCell (Quot.mk _ d))) hvFree hvD]
    have ihds : (dsV.map (fun d => freeCellToAnyCell (Quot.mk _ d))).map (mapAnyCell H.hom) =
        dsV.map (fun d => (evalCellTerm φ d.1 d.2).1) := by
      have hlen_v : dsV.length = ds.length := by
        dsimp [dsV]; rw [List.length_map, List.length_attach]
      apply List.ext_getElem
      · exact (List.length_map (f := mapAnyCell H.hom)).trans
          ((List.length_map (f := fun d : VCell Y => freeCellToAnyCell (Quot.mk _ d))).trans
            (List.length_map (f := fun d : VCell Y => (evalCellTerm φ d.1 d.2).1)).symm)
      · intro i h1 h2
        have hi_v : i < dsV.length := by
          rw [List.length_map (f := fun d : VCell Y => (evalCellTerm φ d.1 d.2).1)] at h2; exact h2
        have hi : i < ds.length := hlen_v ▸ hi_v
        have hL1 : ((dsV.map (fun d => freeCellToAnyCell (Quot.mk _ d))).map (mapAnyCell H.hom))[i]'h1 =
            mapAnyCell H.hom (freeCellToAnyCell (Quot.mk _ (dsV[i]'hi_v))) :=
          (List.getElem_map (f := mapAnyCell H.hom)).trans
            (congrArg (mapAnyCell H.hom) (List.getElem_map (f := fun d : VCell Y => freeCellToAnyCell (Quot.mk _ d))))
        have hR1 : (dsV.map (fun d : VCell Y => (evalCellTerm φ d.1 d.2).1))[i]'h2 =
            (evalCellTerm φ (dsV[i]'hi_v).1 (dsV[i]'hi_v).2).1 :=
          List.getElem_map (f := fun d : VCell Y => (evalCellTerm φ d.1 d.2).1)
        have hmem : (dsV[i]'hi_v).1 ∈ ds := by
          dsimp [dsV]; rw [List.getElem_map, List.getElem_attach]; exact List.getElem_mem hi
        exact hL1.trans ((ihd (dsV[i]'hi_v).1 hmem).trans hR1.symm)
    have ihw := freeVDblExt_unique_v H w
    rcases evalCellTerm_cComp φ ⟨c, hc⟩ w dsV hvalidV with ⟨hvD', heq'⟩
    have hrhs : (evalCellTerm φ (.cComp c w ds (ds.flatMap cTermTopL) (cTermBot c)
        (qPathComp (cTermLeft c) w hl) (qPathComp (cTermRight c) (termLastVert w ds) hr)) hv).1 =
        (evalCellTerm φ (vCellComp ⟨c, hc⟩ w dsV hvalidV).1 (vCellComp ⟨c, hc⟩ w dsV hvalidV).2).1 :=
      congrArg (fun (z : VCell Y) => (evalCellTerm φ z.1 z.2).1) heq_vcell
    rw [hrhs, heq']
    exact cComp_congr ihc ihw ihds

private theorem freeVDblExt_unique {Y : VDblGraph} {D : VirtualDblCat}
    (H : VirtualDblFunctor (freeVirtualDblCat Y) D) :
    H = freeVDblExt (VDblGraphHom.comp H.hom (freeVDblEta Y)) := by
  apply virtualDblFunctor_ext
  apply vdblGraphHom_ext
  · intro _; rfl
  · exact freeVDblExt_unique_v H
  · intro _; rfl
  · intro n x
    rcases x with ⟨x, hx⟩
    refine @Quot.ind (VCell Y) (CellRel Y)
      (fun q => ∀ ha : (freeCellTopL q).length = n, H.hom.onCell ⟨q, ha⟩ = (freeVDblExt (VDblGraphHom.comp H.hom (freeVDblEta Y))).hom.onCell ⟨q, ha⟩)
      (fun a ha => ?_) x hx
    have h1 := freeVDblExt_unique_cell H a.1 a.2
    have h2 := mapAnyCell_freeVDblExt (VDblGraphHom.comp H.hom (freeVDblEta Y)) (freeCellToAnyCell (Quot.mk _ a))
    have h3 : mapAnyCell H.hom (freeCellToAnyCell (Quot.mk _ a)) =
        mapAnyCell (freeVDblExt (VDblGraphHom.comp H.hom (freeVDblEta Y))).hom (freeCellToAnyCell (Quot.mk _ a)) :=
      h1.trans h2.symm
    subst ha
    exact eq_of_heq (Sigma.mk.inj h3).2

private def virtualDblFunctorId (D : VirtualDblCat) : VirtualDblFunctor D D where
  hom := VDblGraphHom.id D.graph
  map_vId _ := rfl
  map_vComp _ _ _ := rfl
  map_cId _ := rfl
  map_cComp c w ds hv hv' := by
    have hid : mapAnyCell (VDblGraphHom.id D.graph) = id := funext (fun _ => rfl)
    have hds : ds.map (mapAnyCell (VDblGraphHom.id D.graph)) = ds := by rw [hid, List.map_id]
    generalize ds.map (mapAnyCell (VDblGraphHom.id D.graph)) = z at hds hv' ⊢
    subst hds; rfl

private def virtualDblFunctorComp {D E F : VirtualDblCat}
    (G : VirtualDblFunctor E F) (H : VirtualDblFunctor D E) : VirtualDblFunctor D F where
  hom := VDblGraphHom.comp G.hom H.hom
  map_vId x := (congrArg G.hom.onV (H.map_vId x)).trans (G.map_vId _)
  map_vComp v u h := (congrArg G.hom.onV (H.map_vComp v u h)).trans (G.map_vComp _ _ _)
  map_cId f := by
    have h1 : mapAnyCell (VDblGraphHom.comp G.hom H.hom) (D.cId f) =
        mapAnyCell G.hom (mapAnyCell H.hom (D.cId f)) := rfl
    rw [h1, H.map_cId, G.map_cId]; rfl
  map_cComp c w ds hv hv' := by
    have hvE : ValidCellComp E.graph (mapAnyCell H.hom c) (H.hom.onV w) (ds.map (mapAnyCell H.hom)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [H.hom.map_vTgt]
        have h1 : anyCellTopLeft (mapAnyCell H.hom c) = H.hom.onObj (anyCellTopLeft c) := H.hom.map_cTopObj _ _
        rw [h1]; exact congrArg H.hom.onObj hv.1
      · rw [List.map_map, mapAnyCell_topList, ← hv.2.1, List.map_map]
        congr 1; funext d; exact H.hom.map_cBot _
      · intro d ds' heq
        cases ds with
        | nil => cases heq
        | cons a as =>
          cases heq
          exact (H.hom.map_cLeft _).trans (congrArg H.hom.onV (hv.2.2.1 a as rfl))
      · intro i h1 h2
        rw [List.length_map] at h1 h2
        rw [List.getElem_map, List.getElem_map]
        exact (H.hom.map_cRight _).trans ((congrArg H.hom.onV (hv.2.2.2 i h1 h2)).trans (H.hom.map_cLeft _).symm)
    have h1 : mapAnyCell (VDblGraphHom.comp G.hom H.hom) (D.cComp c w ds hv) =
        mapAnyCell G.hom (mapAnyCell H.hom (D.cComp c w ds hv)) := rfl
    rw [h1, H.map_cComp c w ds hv hvE]
    have hds : ds.map (mapAnyCell (VDblGraphHom.comp G.hom H.hom)) =
        (ds.map (mapAnyCell H.hom)).map (mapAnyCell G.hom) := by rw [List.map_map]; rfl
    have hc : mapAnyCell (VDblGraphHom.comp G.hom H.hom) c = mapAnyCell G.hom (mapAnyCell H.hom c) := rfl
    have h2 := G.map_cComp (mapAnyCell H.hom c) (H.hom.onV w) (ds.map (mapAnyCell H.hom)) hvE (by rw [← hds, ← hc]; exact hv')
    rw [h2]
    generalize (ds.map (mapAnyCell H.hom)).map (mapAnyCell G.hom) = z at hds ⊢
    subst hds; rfl

private theorem vdblGraphHom_comp_id {X Y : VDblGraph} (f : VDblGraphHom X Y) :
    VDblGraphHom.comp f (VDblGraphHom.id X) = f := by
  apply vdblGraphHom_ext <;> intros <;> rfl

private theorem vdblGraphHom_id_comp {X Y : VDblGraph} (f : VDblGraphHom X Y) :
    VDblGraphHom.comp (VDblGraphHom.id Y) f = f := by
  apply vdblGraphHom_ext <;> intros <;> rfl

private theorem vdblGraphHom_comp_assoc {W X Y Z : VDblGraph}
    (h : VDblGraphHom Y Z) (g : VDblGraphHom X Y) (f : VDblGraphHom W X) :
    VDblGraphHom.comp (VDblGraphHom.comp h g) f = VDblGraphHom.comp h (VDblGraphHom.comp g f) := by
  apply vdblGraphHom_ext <;> intros <;> rfl

private theorem freeVDblExt_comp {Y : VDblGraph} {D E : VirtualDblCat}
    (G : VirtualDblFunctor D E) (φ : VDblGraphHom Y D.graph) :
    virtualDblFunctorComp G (freeVDblExt φ) = freeVDblExt (VDblGraphHom.comp G.hom φ) := by
  rw [freeVDblExt_unique (virtualDblFunctorComp G (freeVDblExt φ))]
  congr 1
  change VDblGraphHom.comp (VDblGraphHom.comp G.hom (freeVDblExt φ).hom) (freeVDblEta Y) = _
  rw [vdblGraphHom_comp_assoc, freeVDblExt_comp_eta]

private def freeVDblMonad : VDblMonad where
  T Y := (freeVirtualDblCat Y).graph
  map f := (freeVDblExt (VDblGraphHom.comp (freeVDblEta _) f)).hom
  eta := freeVDblEta
  mu Y := (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph)).hom
  map_id Y := by
    have h := freeVDblExt_unique (virtualDblFunctorId (freeVirtualDblCat Y))
    have h1 : VDblGraphHom.comp (VDblGraphHom.id (freeVirtualDblCat Y).graph) (freeVDblEta Y) =
        VDblGraphHom.comp (freeVDblEta Y) (VDblGraphHom.id Y) := by
      rw [vdblGraphHom_id_comp, vdblGraphHom_comp_id]
    change virtualDblFunctorId (freeVirtualDblCat Y) =
      freeVDblExt (VDblGraphHom.comp (VDblGraphHom.id (freeVirtualDblCat Y).graph) (freeVDblEta Y)) at h
    rw [h1] at h
    exact (congrArg VirtualDblFunctor.hom h).symm
  map_comp g f := by
    have h := freeVDblExt_comp (freeVDblExt (VDblGraphHom.comp (freeVDblEta _) g))
      (VDblGraphHom.comp (freeVDblEta _) f)
    have h1 : VDblGraphHom.comp (freeVDblExt (VDblGraphHom.comp (freeVDblEta _) g)).hom
        (VDblGraphHom.comp (freeVDblEta _) f) =
        VDblGraphHom.comp (freeVDblEta _) (VDblGraphHom.comp g f) := by
      rw [← vdblGraphHom_comp_assoc, freeVDblExt_comp_eta, vdblGraphHom_comp_assoc]
    rw [h1] at h
    exact (congrArg VirtualDblFunctor.hom h).symm
  eta_nat f := freeVDblExt_comp_eta (VDblGraphHom.comp (freeVDblEta _) f)
  mu_nat f := by
    have hL := freeVDblExt_comp (freeVDblExt (VDblGraphHom.comp (freeVDblEta _) f))
      (VDblGraphHom.id (freeVirtualDblCat _).graph)
    have hR := freeVDblExt_comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat _).graph))
      (VDblGraphHom.comp (freeVDblEta _) (freeVDblExt (VDblGraphHom.comp (freeVDblEta _) f)).hom)
    have heq : VDblGraphHom.comp (freeVDblExt (VDblGraphHom.comp (freeVDblEta _) f)).hom
        (VDblGraphHom.id (freeVirtualDblCat _).graph) =
        VDblGraphHom.comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat _).graph)).hom
          (VDblGraphHom.comp (freeVDblEta _) (freeVDblExt (VDblGraphHom.comp (freeVDblEta _) f)).hom) := by
      rw [vdblGraphHom_comp_id, ← vdblGraphHom_comp_assoc, freeVDblExt_comp_eta, vdblGraphHom_id_comp]
    rw [heq] at hL
    exact congrArg VirtualDblFunctor.hom (hL.trans hR.symm)
  mu_eta Y := freeVDblExt_comp_eta (VDblGraphHom.id (freeVirtualDblCat Y).graph)
  mu_map_eta Y := by
    have h := freeVDblExt_comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph))
      (VDblGraphHom.comp (freeVDblEta (freeVirtualDblCat Y).graph) (freeVDblEta Y))
    have h1 : VDblGraphHom.comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph)).hom
        (VDblGraphHom.comp (freeVDblEta (freeVirtualDblCat Y).graph) (freeVDblEta Y)) = freeVDblEta Y := by
      rw [← vdblGraphHom_comp_assoc, freeVDblExt_comp_eta, vdblGraphHom_id_comp]
    rw [h1] at h
    have hid := freeVDblExt_unique (virtualDblFunctorId (freeVirtualDblCat Y))
    change virtualDblFunctorId (freeVirtualDblCat Y) =
      freeVDblExt (VDblGraphHom.comp (VDblGraphHom.id (freeVirtualDblCat Y).graph) (freeVDblEta Y)) at hid
    rw [vdblGraphHom_id_comp] at hid
    exact congrArg VirtualDblFunctor.hom (h.trans hid.symm)
  mu_assoc Y := by
    have hL := freeVDblExt_comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph))
      (VDblGraphHom.id (freeVirtualDblCat (freeVirtualDblCat Y).graph).graph)
    have hR := freeVDblExt_comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph))
      (VDblGraphHom.comp (freeVDblEta (freeVirtualDblCat Y).graph)
        (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph)).hom)
    have heq : VDblGraphHom.comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph)).hom
        (VDblGraphHom.id (freeVirtualDblCat (freeVirtualDblCat Y).graph).graph) =
        VDblGraphHom.comp (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph)).hom
          (VDblGraphHom.comp (freeVDblEta (freeVirtualDblCat Y).graph)
            (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat Y).graph)).hom) := by
      rw [vdblGraphHom_comp_id, ← vdblGraphHom_comp_assoc, freeVDblExt_comp_eta, vdblGraphHom_id_comp]
    rw [heq] at hL
    exact congrArg VirtualDblFunctor.hom (hL.trans hR.symm)

private def virtualDblCatToAlg (D : VirtualDblCat) : VDblMonadAlg freeVDblMonad where
  carrier := D.graph
  act := (freeVDblExt (VDblGraphHom.id D.graph)).hom
  act_eta := freeVDblExt_comp_eta (VDblGraphHom.id D.graph)
  act_mu := by
    have hL := freeVDblExt_comp (freeVDblExt (VDblGraphHom.id D.graph))
      (VDblGraphHom.id (freeVirtualDblCat D.graph).graph)
    have hR := freeVDblExt_comp (freeVDblExt (VDblGraphHom.id D.graph))
      (VDblGraphHom.comp (freeVDblEta D.graph) (freeVDblExt (VDblGraphHom.id D.graph)).hom)
    have heq : VDblGraphHom.comp (freeVDblExt (VDblGraphHom.id D.graph)).hom (VDblGraphHom.id (freeVirtualDblCat D.graph).graph) =
        VDblGraphHom.comp (freeVDblExt (VDblGraphHom.id D.graph)).hom
          (VDblGraphHom.comp (freeVDblEta D.graph) (freeVDblExt (VDblGraphHom.id D.graph)).hom) := by
      rw [vdblGraphHom_comp_id, ← vdblGraphHom_comp_assoc, freeVDblExt_comp_eta, vdblGraphHom_id_comp]
    rw [heq] at hL
    exact congrArg VirtualDblFunctor.hom (hL.trans hR.symm)

private theorem valg_onObj (A : VDblMonadAlg freeVDblMonad) (x : A.carrier.obj) :
    A.act.onObj x = x :=
  congrFun (congrArg VDblGraphHom.onObj A.act_eta) x

private theorem valg_onH (A : VDblMonadAlg freeVDblMonad) (f : A.carrier.hArr) :
    A.act.onH f = f :=
  congrFun (congrArg VDblGraphHom.onH A.act_eta) f

private theorem valg_onV_single (A : VDblMonadAlg freeVDblMonad) (u : A.carrier.vArr) :
    A.act.onV (qPathSingle (vdVQuiver A.carrier) u) = u :=
  congrFun (congrArg VDblGraphHom.onV A.act_eta) u

private theorem valg_onCell_gen (A : VDblMonadAlg freeVDblMonad) (c : AnyCell A.carrier) :
    mapAnyCell A.act (freeCellToAnyCell (Quot.mk _ (vCellGen c))) = c := by
  rcases c with ⟨n, cn⟩
  have hcell : freeCellToAnyCell (Quot.mk _ (vCellGen ⟨n, cn⟩)) =
      (⟨n, (freeVDblEta A.carrier).onCell cn⟩ : AnyCell (freeVirtualDblCat A.carrier).graph) :=
    anyCell_free_ext rfl
  rw [hcell]
  have h := congrFun (congrArg (fun f : VDblGraphHom A.carrier A.carrier => @f.onCell n) A.act_eta) cn
  exact Sigma.ext rfl (heq_of_eq h)

private theorem valg_vComp_compat (A : VDblMonadAlg freeVDblMonad)
    (q p : FreeVP A.carrier) (h : q.src = p.tgt) :
    A.act.onV (qPathComp q p h) =
      A.act.onV (qPathComp (qPathSingle (vdVQuiver A.carrier) (A.act.onV q))
        (qPathSingle (vdVQuiver A.carrier) (A.act.onV p))
        ((A.act.map_vSrc q).trans ((congrArg A.act.onObj h).trans (A.act.map_vTgt p).symm))) := by
  let x : FreeVP (freeVirtualDblCat A.carrier).graph :=
    qPathComp (qPathSingle (vdVQuiver (freeVirtualDblCat A.carrier).graph) q)
      (qPathSingle (vdVQuiver (freeVirtualDblCat A.carrier).graph) p) h
  have hmu := congrFun (congrArg VDblGraphHom.onV A.act_mu) x
  have hL : (freeVDblMonad.mu A.carrier).onV x = qPathComp q p h := by
    refine (evalVDV_comp (D := freeVirtualDblCat A.carrier) (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph) _ _ h).trans ?_
    dsimp only [freeVirtualDblCat]
    exact qPathComp_congr
      (evalVDV_single (D := freeVirtualDblCat A.carrier) (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph) q)
      (evalVDV_single (D := freeVirtualDblCat A.carrier) (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph) p)
  have hR : (freeVDblMonad.map A.act).onV x =
      qPathComp (qPathSingle (vdVQuiver A.carrier) (A.act.onV q))
        (qPathSingle (vdVQuiver A.carrier) (A.act.onV p))
        ((A.act.map_vSrc q).trans ((congrArg A.act.onObj h).trans (A.act.map_vTgt p).symm)) := by
    refine (evalVDV_comp (D := freeVirtualDblCat A.carrier) (VDblGraphHom.comp (freeVDblEta A.carrier) A.act) _ _ h).trans ?_
    dsimp only [freeVirtualDblCat]
    exact qPathComp_congr
      (evalVDV_single (D := freeVirtualDblCat A.carrier) (VDblGraphHom.comp (freeVDblEta A.carrier) A.act) q)
      (evalVDV_single (D := freeVirtualDblCat A.carrier) (VDblGraphHom.comp (freeVDblEta A.carrier) A.act) p)
  dsimp [VDblGraphHom.comp] at hmu
  rw [hL, hR] at hmu
  exact hmu

private theorem valg_cComp_compat (A : VDblMonadAlg freeVDblMonad)
    (c : AnyCell (freeVDblGraph A.carrier)) (w : FreeVP A.carrier)
    (ds : List (AnyCell (freeVDblGraph A.carrier)))
    (hv : ValidCellComp (freeVDblGraph A.carrier) c w ds)
    (hv' : ValidCellComp (freeVDblGraph A.carrier)
      (freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act c))))
      (qPathSingle (vdVQuiver A.carrier) (A.act.onV w))
      (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))))) :
    mapAnyCell A.act (freeCellComp c w ds hv) =
      mapAnyCell A.act (freeCellComp
        (freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act c))))
        (qPathSingle (vdVQuiver A.carrier) (A.act.onV w))
        (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d))))) hv') := by
  let c2 : AnyCell (freeVDblGraph (freeVDblGraph A.carrier)) :=
    freeCellToAnyCell (Quot.mk _ (vCellGen c))
  let w2 : FreeVP (freeVirtualDblCat A.carrier).graph := qPathSingle (vdVQuiver (freeVirtualDblCat A.carrier).graph) w
  let ds2 : List (AnyCell (freeVDblGraph (freeVDblGraph A.carrier))) :=
    ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))
  have hv2 : ValidCellComp (freeVDblGraph (freeVDblGraph A.carrier)) c2 w2 ds2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [c2, w2, anyCellTopLeft, freeVDblGraph, freeCellLeft, vCellGen, cTermLeft, qPathSingle, chainTopObj]
      exact hv.1.trans ((freeVDblGraph A.carrier).cLeft_src c.2).symm
    · rw [List.map_map, freeCellToAnyCell_topList]
      exact hv.2.1
    · intro d ds' heq
      dsimp only [ds2] at heq
      cases ds with
      | nil => cases heq
      | cons a as =>
        cases heq
        exact congrArg (qPathSingle (vdVQuiver (freeVDblGraph A.carrier))) (hv.2.2.1 a as rfl)
    · intro i h1 h2
      dsimp only [ds2] at h1 h2 ⊢
      rw [List.length_map] at h1 h2
      rw [List.getElem_map, List.getElem_map]
      exact congrArg (qPathSingle (vdVQuiver (freeVDblGraph A.carrier))) (hv.2.2.2 i h1 h2)
  let x := freeCellComp c2 w2 ds2 hv2
  have hmu : mapAnyCell A.act (mapAnyCell (freeVDblMonad.mu A.carrier) x) =
      mapAnyCell A.act (mapAnyCell (freeVDblMonad.map A.act) x) :=
    congrArg (fun f : VDblGraphHom (freeVDblMonad.T (freeVDblMonad.T A.carrier)) A.carrier => mapAnyCell f x) A.act_mu
  have hL : mapAnyCell (freeVDblMonad.mu A.carrier) x = freeCellComp c w ds hv := by
    dsimp [freeVDblMonad, x]
    have hc : mapAnyCell (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph)).hom c2 = c :=
      (mapAnyCell_freeVDblExt _ c2).trans (evalCellTerm_gen _ c (ValidCellTerm.gen c))
    have hw : (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph)).hom.onV w2 = w :=
      evalVDV_single (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph) w
    have hds : ds2.map (mapAnyCell (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph)).hom) = ds := by
      have hds_all : ∀ (l : List (AnyCell (freeVDblGraph A.carrier))),
          (l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))).map
            (mapAnyCell (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph)).hom) = l := by
        intro l; induction l with
        | nil => rfl
        | cons d rest ih =>
          exact congrArg₂ List.cons ((mapAnyCell_freeVDblExt _ _).trans (evalCellTerm_gen _ d (ValidCellTerm.gen d))) ih
      exact hds_all ds
    have hmc := (freeVDblExt (VDblGraphHom.id (freeVirtualDblCat A.carrier).graph)).map_cComp c2 w2 ds2 hv2
      (hc.symm ▸ hw.symm ▸ hds.symm ▸ hv)
    exact hmc.trans (cComp_congr (D := freeVirtualDblCat A.carrier) hc hw hds (h2 := hv))
  have hR : mapAnyCell (freeVDblMonad.map A.act) x =
      freeCellComp
        (freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act c))))
        (qPathSingle (vdVQuiver A.carrier) (A.act.onV w))
        (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d))))) hv' := by
    dsimp [freeVDblMonad, x]
    have hc : mapAnyCell (freeVDblExt (VDblGraphHom.comp (freeVDblEta A.carrier) A.act)).hom c2 =
        freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act c))) :=
      (mapAnyCell_freeVDblExt _ c2).trans ((evalCellTerm_gen _ c (ValidCellTerm.gen c)).trans (anyCell_free_ext rfl))
    have hw : (freeVDblExt (VDblGraphHom.comp (freeVDblEta A.carrier) A.act)).hom.onV w2 =
        qPathSingle (vdVQuiver A.carrier) (A.act.onV w) :=
      evalVDV_single (VDblGraphHom.comp (freeVDblEta A.carrier) A.act) w
    have hds : ds2.map (mapAnyCell (freeVDblExt (VDblGraphHom.comp (freeVDblEta A.carrier) A.act)).hom) =
        ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) := by
      have hds_all : ∀ (l : List (AnyCell (freeVDblGraph A.carrier))),
          (l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))).map
            (mapAnyCell (freeVDblExt (VDblGraphHom.comp (freeVDblEta A.carrier) A.act)).hom) =
          l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) := by
        intro l; induction l with
        | nil => rfl
        | cons d rest ih =>
          exact congrArg₂ List.cons
            ((mapAnyCell_freeVDblExt _ _).trans ((evalCellTerm_gen _ d (ValidCellTerm.gen d)).trans (anyCell_free_ext rfl))) ih
      exact hds_all ds
    have hmc := (freeVDblExt (VDblGraphHom.comp (freeVDblEta A.carrier) A.act)).map_cComp c2 w2 ds2 hv2
      (hc.symm ▸ hw.symm ▸ hds.symm ▸ hv')
    exact hmc.trans (cComp_congr (D := freeVirtualDblCat A.carrier) hc hw hds (h2 := hv'))
  rw [hL, hR] at hmu
  exact hmu

private theorem validCellComp_toFree {Y : VDblGraph} (c : AnyCell Y) (w : Y.vArr) (ds : List (AnyCell Y))
    (hv : ValidCellComp Y c w ds) :
    ValidCellComp (freeVDblGraph Y) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
      (qPathSingle (vdVQuiver Y) w)
      (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hv.1.trans (Y.cLeft_src c.2).symm
  · rw [List.map_map, freeCellToAnyCell_topList]
    exact hv.2.1
  · intro d ds' heq
    cases ds with
    | nil => cases heq
    | cons a as =>
      cases heq
      exact congrArg (qPathSingle (vdVQuiver Y)) (hv.2.2.1 a as rfl)
  · intro i h1 h2
    rw [List.length_map] at h1 h2
    rw [List.getElem_map, List.getElem_map]
    exact congrArg (qPathSingle (vdVQuiver Y)) (hv.2.2.2 i h1 h2)

private def algToVirtualDblCat (A : VDblMonadAlg freeVDblMonad) : VirtualDblCat where
  graph := A.carrier
  vId x := A.act.onV (qPathId (vdVQuiver A.carrier) x)
  vComp v u h := A.act.onV (qPathComp (qPathSingle (vdVQuiver A.carrier) v) (qPathSingle (vdVQuiver A.carrier) u) h)
  cId f := mapAnyCell A.act (freeCellToAnyCell (Quot.mk _ (vCellId f)))
  cComp c w ds hv :=
    mapAnyCell A.act (freeCellComp (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
      (qPathSingle (vdVQuiver A.carrier) w)
      (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))))
      (validCellComp_toFree c w ds hv))
  vId_src x := (A.act.map_vSrc _).trans (valg_onObj A x)
  vId_tgt x := (A.act.map_vTgt _).trans (valg_onObj A x)
  vComp_src v u h := (A.act.map_vSrc _).trans (valg_onObj A _)
  vComp_tgt v u h := (A.act.map_vTgt _).trans (valg_onObj A _)
  vId_comp u := by
    have hc := valg_vComp_compat A (qPathId (vdVQuiver A.carrier) (A.carrier.vTgt u))
      (qPathSingle (vdVQuiver A.carrier) u) rfl
    have h1 : A.act.onV (qPathComp (qPathId (vdVQuiver A.carrier) (A.carrier.vTgt u))
        (qPathSingle (vdVQuiver A.carrier) u) rfl) = u :=
      (congrArg A.act.onV (qPath_id_comp _)).trans (valg_onV_single A u)
    refine Eq.trans ?_ (hc.symm.trans h1)
    exact congrArg A.act.onV (qPathComp_congr rfl (congrArg (qPathSingle (vdVQuiver A.carrier)) (valg_onV_single A u).symm))
  vComp_id u := by
    have hc := valg_vComp_compat A (qPathSingle (vdVQuiver A.carrier) u)
      (qPathId (vdVQuiver A.carrier) (A.carrier.vSrc u)) rfl
    have h1 : A.act.onV (qPathComp (qPathSingle (vdVQuiver A.carrier) u)
        (qPathId (vdVQuiver A.carrier) (A.carrier.vSrc u)) rfl) = u :=
      (congrArg A.act.onV (qPath_comp_id _)).trans (valg_onV_single A u)
    refine Eq.trans ?_ (hc.symm.trans h1)
    exact congrArg A.act.onV (qPathComp_congr (congrArg (qPathSingle (vdVQuiver A.carrier)) (valg_onV_single A u).symm) rfl)
  vComp_assoc w v u hwv hvu := by
    have hL := valg_vComp_compat A
      (qPathComp (qPathSingle (vdVQuiver A.carrier) w) (qPathSingle (vdVQuiver A.carrier) v) hwv)
      (qPathSingle (vdVQuiver A.carrier) u) hvu
    have hR := valg_vComp_compat A
      (qPathSingle (vdVQuiver A.carrier) w)
      (qPathComp (qPathSingle (vdVQuiver A.carrier) v) (qPathSingle (vdVQuiver A.carrier) u) hvu) hwv
    refine Eq.trans ?_ (hL.symm.trans ((congrArg A.act.onV (qPath_comp_assoc _ _ _ hwv hvu)).trans (hR.trans ?_)))
    · exact congrArg A.act.onV (qPathComp_congr rfl (congrArg (qPathSingle (vdVQuiver A.carrier)) (valg_onV_single A u).symm))
    · exact congrArg A.act.onV (qPathComp_congr (congrArg (qPathSingle (vdVQuiver A.carrier)) (valg_onV_single A w)) rfl)
  cId_arity _ := rfl
  cId_topList f := (mapAnyCell_topList A.act _).trans
    ((congrArg (List.map A.act.onH) (freeCellToAnyCell_topList (Quot.mk (CellRel A.carrier) (vCellId f)))).trans
      (congrArg (· :: []) (valg_onH A f)))
  cId_bot f := (A.act.map_cBot _).trans (valg_onH A f)
  cId_left f := A.act.map_cLeft _
  cId_right f := A.act.map_cRight _
  cComp_topList c w ds hv := by
    have h1 := mapAnyCell_topList A.act (freeCellComp (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
      (qPathSingle (vdVQuiver A.carrier) w) (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))))
      (validCellComp_toFree c w ds hv))
    have h2 := (freeVirtualDblCat A.carrier).cComp_topList (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
      (qPathSingle (vdVQuiver A.carrier) w) (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))))
      (validCellComp_toFree c w ds hv)
    dsimp only [freeVirtualDblCat] at h2
    refine h1.trans ((congrArg (List.map A.act.onH) h2).trans ?_)
    have hflat : ∀ (l : List (AnyCell A.carrier)),
        ((l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))).flatMap anyCellTopList).map A.act.onH =
        l.flatMap anyCellTopList := by
      intro l; induction l with
      | nil => rfl
      | cons d rest ih =>
        have hma : ∀ (a b : List (freeVDblGraph A.carrier).hArr),
            (a ++ b).map A.act.onH = a.map A.act.onH ++ b.map A.act.onH :=
          fun a b => List.map_append
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, hma, freeCellToAnyCell_topList]
        have hmap_id : ∀ (l : List A.carrier.hArr), l.map A.act.onH = l := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ihx => exact congrArg₂ List.cons (valg_onH A x) ihx
        rw [hmap_id, ih]; rfl
    exact hflat ds
  cComp_bot c w ds hv := (A.act.map_cBot _).trans ((congrArg A.act.onH ((freeVirtualDblCat A.carrier).cComp_bot _ _ _ (validCellComp_toFree c w ds hv))).trans (valg_onH A _))
  cComp_left c w ds hv := (A.act.map_cLeft _).trans (congrArg A.act.onV ((freeVirtualDblCat A.carrier).cComp_left _ _ _ (validCellComp_toFree c w ds hv)))
  cComp_right c w ds hv hr := by
    have hlv_all : ∀ (w0 : A.carrier.vArr) (l : List (AnyCell A.carrier)),
        lastVert (Y := freeVDblGraph A.carrier) (qPathSingle (vdVQuiver A.carrier) w0)
          (l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))) =
        qPathSingle (vdVQuiver A.carrier) (lastVert (Y := A.carrier) w0 l) := by
      intro w0 l
      induction l generalizing w0 with
      | nil => rfl
      | cons a bs ih =>
        cases bs with
        | nil => rfl
        | cons b bs2 => exact ih (A.carrier.cLeft b.2)
    have hlv := hlv_all w ds
    have hr' : (freeVDblGraph A.carrier).vSrc ((freeVDblGraph A.carrier).cRight (freeCellToAnyCell (Quot.mk _ (vCellGen c))).2) =
        (freeVDblGraph A.carrier).vTgt (lastVert (Y := freeVDblGraph A.carrier) (qPathSingle (vdVQuiver A.carrier) w)
          (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))))) := by
      rw [hlv]
      exact hr
    have hcr := (freeVirtualDblCat A.carrier).cComp_right (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
      (qPathSingle (vdVQuiver A.carrier) w) (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))))
      (validCellComp_toFree c w ds hv) hr'
    dsimp only [freeVirtualDblCat] at hcr
    have h1 := (A.act.map_cRight (freeCellComp (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
      (qPathSingle (vdVQuiver A.carrier) w) (ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))))
      (validCellComp_toFree c w ds hv)).2).trans (congrArg A.act.onV hcr)
    refine h1.trans (congrArg A.act.onV ?_)
    exact qPathComp_congr rfl hlv
  cComp_left_unit c hv := by
    have hvFree : ValidCellComp (freeVDblGraph A.carrier)
        (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
        (qPathId (vdVQuiver A.carrier) (anyCellTopLeft (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))))
        ((anyCellTopList (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))) := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [freeCellToAnyCell_topList]
        have hbot : ∀ (l : List A.carrier.hArr),
            (l.map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))).map
              (fun d => (freeVDblGraph A.carrier).cBot d.2) = l := by
          intro l; induction l with
          | nil => rfl
          | cons f fs ih => exact congrArg (List.cons f) ih
        exact hbot (anyCellTopList c)
      · intro d ds' heq
        cases htl : anyCellTopList (freeCellToAnyCell (Quot.mk _ (vCellGen c))) with
        | nil => rw [htl] at heq; cases heq
        | cons f fs =>
          rw [htl] at heq; cases heq
          have hsrc := (freeVDblGraph A.carrier).cTopH_src (freeCellToAnyCell (Quot.mk _ (vCellGen c))).2
            ⟨0, by have h := congrArg List.length htl; rw [anyCellTopList, List.length_ofFn] at h; rw [h]; exact Nat.zero_lt_succ _⟩
          have hf : (freeVDblGraph A.carrier).cTopH (freeCellToAnyCell (Quot.mk _ (vCellGen c))).2
              ⟨0, by have h := congrArg List.length htl; rw [anyCellTopList, List.length_ofFn] at h; rw [h]; exact Nat.zero_lt_succ _⟩ = f := by
            have hget := congrArg (fun l => l[0]?) htl
            rw [anyCellTopList] at hget
            have h0lt : 0 < (List.ofFn ((freeVDblGraph A.carrier).cTopH (freeCellToAnyCell (Quot.mk _ (vCellGen c))).2)).length := by
              have h := congrArg List.length htl; rw [anyCellTopList] at h; rw [h]; exact Nat.zero_lt_succ _
            rw [List.getElem?_eq_getElem h0lt, List.getElem_ofFn] at hget
            exact Option.some.inj hget
          rw [← hf]
          exact congrArg (qPathId (vdVQuiver A.carrier)) hsrc
      · intro i h1 h2
        have htl : anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c))) = anyCellTopList c :=
          freeCellToAnyCell_topList (Quot.mk _ (vCellGen c))
        have hlm : (List.map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))
            (anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c))))).length =
            (anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).length :=
          List.length_map _
        rw [hlm] at h1 h2
        have hlen : (anyCellTopList c).length = c.1 := List.length_ofFn
        have hget : ∀ (j : Nat) (hj : j < (anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).length),
            ((anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).map
              (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f))))[j]'(by rw [hlm]; exact hj) =
            freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) (A.carrier.cTopH c.2 ⟨j, hlen ▸ (htl ▸ hj)⟩))) := by
          intro j hj
          have hgm : ∀ (l : List A.carrier.hArr) (k : Nat) (hk : k < l.length),
              (l.map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f))))[k]'(by rw [List.length_map]; exact hk) =
              freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) (l[k]'hk))) :=
            fun l k hk => List.getElem_map _
          rw [hgm (anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))) j hj]
          congr 1; congr 1; congr 1
          have hidx : ∀ (l1 l2 : List A.carrier.hArr) (hl : l1 = l2) (k : Nat) (hk : k < l1.length),
              l1[k]'hk = l2[k]'(hl ▸ hk) := fun l1 l2 hl k hk => by subst hl; rfl
          rw [hidx _ _ htl j hj]
          exact List.getElem_ofFn _
        rw [hget i h1, hget (i + 1) h2]
        exact congrArg (qPathId (vdVQuiver A.carrier))
          ((A.carrier.cTopH_tgt c.2 ⟨i, hlen ▸ (htl ▸ h1)⟩).trans (A.carrier.cTopH_src c.2 ⟨i + 1, hlen ▸ (htl ▸ h2)⟩).symm)
    have hcompat := valg_cComp_compat A (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
      (qPathId (vdVQuiver A.carrier) (anyCellTopLeft (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))))
      ((anyCellTopList (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f))))
      hvFree (by
        have hsrc : anyCellTopLeft (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c))) = anyCellTopLeft c := A.carrier.cLeft_src c.2
        have hml : ((anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).map
            (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))).map
            (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
            ((anyCellTopList c).map (fun f => mapAnyCell A.act (freeCellToAnyCell (Quot.mk _ (vCellId f))))).map
            (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))) := by
          rw [freeCellToAnyCell_topList]
          have hm : ∀ (l : List A.carrier.hArr),
              (l.map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))).map
                (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
              (l.map (fun f => mapAnyCell A.act (freeCellToAnyCell (Quot.mk _ (vCellId f))))).map
                (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))) := by
            intro l; induction l with
            | nil => rfl
            | cons f fs ih => exact congrArg (List.cons _) ih
          exact hm (anyCellTopList c)
        rw [valg_onCell_gen, hsrc, hml]
        exact validCellComp_toFree c _ _ hv)
    have hlu := (freeVirtualDblCat A.carrier).cComp_left_unit (freeCellToAnyCell (Quot.mk _ (vCellGen c))) hvFree
    dsimp only [freeVirtualDblCat] at hlu
    have hL : mapAnyCell A.act (freeCellComp (freeCellToAnyCell (Quot.mk _ (vCellGen c)))
        (qPathId (vdVQuiver A.carrier) (anyCellTopLeft (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))))
        ((anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))) hvFree) = c :=
      (congrArg (mapAnyCell A.act) hlu).trans (valg_onCell_gen A c)
    rw [hL] at hcompat
    have hsrc : anyCellTopLeft (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c))) = anyCellTopLeft c := A.carrier.cLeft_src c.2
    have h2 : ((anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c)))).map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))).map
        (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
        ((anyCellTopList c).map (fun f => mapAnyCell A.act (freeCellToAnyCell (Quot.mk _ (vCellId f))))).map
        (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))) := by
      rw [freeCellToAnyCell_topList]
      have hm : ∀ (l : List A.carrier.hArr),
          (l.map (fun (f : A.carrier.hArr) => freeCellToAnyCell (Quot.mk _ (vCellId (Y := A.carrier) f)))).map
            (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
          (l.map (fun f => mapAnyCell A.act (freeCellToAnyCell (Quot.mk _ (vCellId f))))).map
            (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))) := by
        intro l; induction l with
        | nil => rfl
        | cons f fs ih => exact congrArg (List.cons _) ih
      exact hm (anyCellTopList c)
    have hcc := cComp_congr (D := freeVirtualDblCat A.carrier)
      (congrArg (fun z => freeCellToAnyCell (Quot.mk _ (vCellGen z))) (valg_onCell_gen A c))
      (congrArg (fun z => qPathSingle (vdVQuiver A.carrier) (A.act.onV (qPathId (vdVQuiver A.carrier) z))) hsrc) h2
      (h1 := by rw [valg_onCell_gen, hsrc, h2]; exact validCellComp_toFree c _ _ hv)
      (h2 := validCellComp_toFree c _ _ hv)
    dsimp only [freeVirtualDblCat] at hcc
    exact ((congrArg (mapAnyCell A.act) hcc).symm).trans hcompat.symm
  cComp_right_unit d hv := by
    have hvFree : ValidCellComp (freeVDblGraph A.carrier)
        (freeCellToAnyCell (Quot.mk _ (vCellId (A.carrier.cBot d.2))))
        (qPathSingle (vdVQuiver A.carrier) (A.carrier.cLeft d.2))
        [freeCellToAnyCell (Quot.mk _ (vCellGen d))] := by
      refine ⟨A.carrier.cLeft_tgt d.2, rfl, fun _ _ h => by cases h; rfl, fun _ _ h2 => by dsimp at h2; omega⟩
    have hcompat := valg_cComp_compat A
      (freeCellToAnyCell (Quot.mk _ (vCellId (A.carrier.cBot d.2))))
      (qPathSingle (vdVQuiver A.carrier) (A.carrier.cLeft d.2))
      [freeCellToAnyCell (Quot.mk _ (vCellGen d))]
      hvFree (by
        dsimp only [List.map]
        rw [valg_onV_single, valg_onCell_gen]
        exact validCellComp_toFree _ _ _ hv)
    have hru := (freeVirtualDblCat A.carrier).cComp_right_unit (freeCellToAnyCell (Quot.mk _ (vCellGen d))) hvFree
    dsimp only [freeVirtualDblCat] at hru
    have hL : mapAnyCell A.act (freeCellComp _ _ _ hvFree) = d :=
      (congrArg (mapAnyCell A.act) hru).trans (valg_onCell_gen A d)
    rw [hL] at hcompat
    have hds_eq : ([freeCellToAnyCell (Quot.mk _ (vCellGen d))].map
        (fun x => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act x))))) =
        [freeCellToAnyCell (Quot.mk _ (vCellGen d))] := by
      dsimp only [List.map]; rw [valg_onCell_gen A d]
    have hcc := cComp_congr (D := freeVirtualDblCat A.carrier) rfl
      (congrArg (qPathSingle (vdVQuiver A.carrier)) (valg_onV_single A (A.carrier.cLeft d.2)))
      hds_eq
      (h1 := by rw [valg_onV_single, hds_eq]; exact validCellComp_toFree _ _ _ hv)
      (h2 := validCellComp_toFree _ _ _ hv)
    dsimp only [freeVirtualDblCat] at hcc
    exact ((congrArg (mapAnyCell A.act) hcc).symm).trans hcompat.symm
  cComp_assoc c w1 ds hv1 w2 es hv2 hw12 ds' hds' hv3 := by
    let cF := freeCellToAnyCell (Quot.mk _ (vCellGen c))
    let w1F := qPathSingle (vdVQuiver A.carrier) w1
    let dsF := ds.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))
    let hv1F := validCellComp_toFree c w1 ds hv1
    let comp1F := freeCellComp cF w1F dsF hv1F
    let w2F := qPathSingle (vdVQuiver A.carrier) w2
    let esF := es.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))
    have hv2F : ValidCellComp (freeVDblGraph A.carrier) comp1F w2F esF := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := (freeVirtualDblCat A.carrier).cComp_left cF w1F dsF hv1F
        dsimp only [freeVirtualDblCat] at h1
        have h2 : anyCellTopLeft (Y := freeVDblGraph A.carrier) comp1F = ((freeVDblGraph A.carrier).cLeft comp1F.2).src := rfl
        rw [h2, h1]; exact hw12.symm
      · have htop := (freeVirtualDblCat A.carrier).cComp_topList cF w1F dsF hv1F
        dsimp only [freeVirtualDblCat] at htop
        rw [htop]
        have htl : anyCellTopList (mapAnyCell A.act comp1F) = ds.flatMap anyCellTopList := by
          have h1 := mapAnyCell_topList A.act comp1F
          refine h1.trans ((congrArg (List.map A.act.onH) htop).trans ?_)
          have hflat : ∀ (l : List (AnyCell A.carrier)),
              ((l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))).flatMap anyCellTopList).map A.act.onH =
              l.flatMap anyCellTopList := by
            intro l; induction l with
            | nil => rfl
            | cons d rest ih =>
              have hma : ∀ (a b : List (freeVDblGraph A.carrier).hArr),
                  (a ++ b).map A.act.onH = a.map A.act.onH ++ b.map A.act.onH :=
                fun a b => List.map_append
              rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, hma, freeCellToAnyCell_topList]
              have hmap_id : ∀ (l : List A.carrier.hArr), l.map A.act.onH = l := by
                intro l; induction l with
                | nil => rfl
                | cons x xs ihx => exact congrArg₂ List.cons (valg_onH A x) ihx
              rw [hmap_id, ih]; rfl
          exact hflat ds
        have hbot_es : esF.map (fun d => (freeVDblGraph A.carrier).cBot d.2) = es.map (fun d => A.carrier.cBot d.2) := by
          have hb : ∀ (l : List (AnyCell A.carrier)),
              (l.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))).map (fun d => (freeVDblGraph A.carrier).cBot d.2) =
              l.map (fun d => A.carrier.cBot d.2) := by
            intro l; induction l with
            | nil => rfl
            | cons e rest ih => exact congrArg (List.cons _) ih
          exact hb es
        have htop_ds : dsF.flatMap anyCellTopList = ds.flatMap anyCellTopList := by
          have hd : ∀ (l : List (AnyCell A.carrier)),
              (l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))).flatMap anyCellTopList =
              l.flatMap anyCellTopList := by
            intro l; induction l with
            | nil => rfl
            | cons d rest ih =>
              rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, freeCellToAnyCell_topList, ih]; rfl
          exact hd ds
        rw [hbot_es, htop_ds]
        have h2 := hv2.2.1
        rw [htl] at h2
        exact h2
      · intro d ds' heq
        dsimp only [esF] at heq
        cases es with
        | nil => cases heq
        | cons a as =>
          cases heq
          exact congrArg (qPathSingle (vdVQuiver A.carrier)) (hv2.2.2.1 a as rfl)
      · intro i h1 h2
        rw [List.length_map] at h1 h2
        rw [List.getElem_map, List.getElem_map]
        exact congrArg (qPathSingle (vdVQuiver A.carrier)) (hv2.2.2.2 i h1 h2)
    have hLcompat := valg_cComp_compat A comp1F w2F esF hv2F (by
      have hmap : esF.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) = esF := by
        have hm : ∀ (l : List (AnyCell A.carrier)),
            (l.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))).map
              (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
            l.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))) := by
          intro l; induction l with
          | nil => rfl
          | cons e rest ih =>
            exact congrArg₂ List.cons (congrArg (fun z => freeCellToAnyCell (Quot.mk _ (vCellGen z))) (valg_onCell_gen A e)) ih
        exact hm es
      rw [valg_onV_single, hmap]
      exact validCellComp_toFree _ _ _ hv2)
    have hsplitF : ∀ (l : List (AnyCell A.carrier)) (w0 : A.carrier.vArr) (e0 : List (AnyCell A.carrier)),
        splitForComp (Y := freeVDblGraph A.carrier)
          (l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))) (qPathSingle (vdVQuiver A.carrier) w0)
          (e0.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))) =
        (splitForComp (Y := A.carrier) l w0 e0).map (fun p =>
          (freeCellToAnyCell (Quot.mk _ (vCellGen p.1)),
           qPathSingle (vdVQuiver A.carrier) p.2.1,
           p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons d rest ih =>
        intro w0 e0
        dsimp only [List.map, splitForComp]
        have har : (freeCellToAnyCell (Quot.mk _ (vCellGen d))).1 = d.1 := List.length_ofFn
        rw [har, ← List.map_take, ← List.map_drop]
        have hlv : ∀ (w' : A.carrier.vArr) (s : List (AnyCell A.carrier)),
            lastVert (Y := freeVDblGraph A.carrier) (qPathSingle (vdVQuiver A.carrier) w')
              (s.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))) =
              qPathSingle (vdVQuiver A.carrier) (lastVert (Y := A.carrier) w' s) := by
          intro w' s
          induction s generalizing w' with
          | nil => rfl
          | cons a bs ihs =>
            cases bs with
            | nil => rfl
            | cons b bs2 => exact ihs (A.carrier.cLeft b.2)
        rw [hlv]
        exact congrArg _ (ih _ _)
    have hexF : ∃ ds1F : List (AnyCell (freeVDblGraph A.carrier)),
        (ds1F.length = dsF.length ∧
          ∀ (i : Nat) (h1 : i < ds1F.length) (h2 : i < (splitForComp (Y := freeVDblGraph A.carrier) dsF w2F esF).length),
            let p := (splitForComp (Y := freeVDblGraph A.carrier) dsF w2F esF)[i]'h2
            ∃ hvp : ValidCellComp (freeVDblGraph A.carrier) p.1 p.2.1 p.2.2,
              ds1F[i]'h1 = (freeVirtualDblCat A.carrier).cComp p.1 p.2.1 p.2.2 hvp) ∧
        ds1F.map (mapAnyCell A.act) = ds' ∧
        ValidCellComp (freeVDblGraph A.carrier) cF (qPathComp w1F w2F hw12) ds1F := by
      have hsplit_len_all : ∀ (l : List (AnyCell A.carrier)) (w0 : A.carrier.vArr) (e0 : List (AnyCell A.carrier)),
          (splitForComp (Y := A.carrier) l w0 e0).length = l.length := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons _ rest ih => intro _ _; exact congrArg Nat.succ (ih _ _)
      have hsplit_len : (splitForComp (Y := A.carrier) ds w2 es).length = ds.length := hsplit_len_all ds w2 es
      have hbuild : ∀ (k : Nat) (hk : k ≤ ds.length),
          ∃ pref : List (AnyCell (freeVDblGraph A.carrier)),
            ∃ hplen : pref.length = k,
            (∀ (i : Nat) (h1 : i < k),
              let p := (splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)
              ∃ hvp : ValidCellComp A.carrier p.1 p.2.1 p.2.2,
                pref[i]'(by omega) = freeCellComp (freeCellToAnyCell (Quot.mk _ (vCellGen p.1)))
                  (qPathSingle (vdVQuiver A.carrier) p.2.1)
                  (p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))
                  (validCellComp_toFree p.1 p.2.1 p.2.2 hvp)) ∧
            (∀ (i : Nat) (h1 : i < k),
              mapAnyCell A.act (pref[i]'(by omega)) = ds'[i]'(by have := hds'.1; omega)) := by
        intro k
        induction k with
        | zero => intro _; exact ⟨[], rfl, ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
        | succ m ih =>
          intro hle
          rcases ih (Nat.le_of_succ_le hle) with ⟨pref, hplen, hpref, hpeq⟩
          have h1 : m < ds'.length := by have := hds'.1; omega
          have h2 : m < (splitForComp (Y := A.carrier) ds w2 es).length := by omega
          rcases hds'.2 m h1 h2 with ⟨hvp, hmeq⟩
          let p := (splitForComp (Y := A.carrier) ds w2 es)[m]'h2
          let elem := freeCellComp (freeCellToAnyCell (Quot.mk _ (vCellGen p.1)))
            (qPathSingle (vdVQuiver A.carrier) p.2.1)
            (p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))
            (validCellComp_toFree p.1 p.2.1 p.2.2 hvp)
          refine ⟨pref ++ [elem], by rw [List.length_append, hplen]; rfl, ?_, ?_⟩
          · intro i hi
            by_cases hlt : i < m
            · have hi' : i < pref.length := by omega
              rw [List.getElem_append_left hi']; exact hpref i hlt
            · have hieq : i = m := by omega
              subst hieq
              rw [List.getElem_append_right (by omega)]
              have h0 : i - pref.length = 0 := by omega
              simp only [h0, List.getElem_cons_zero]
              exact ⟨hvp, rfl⟩
          · intro i hi
            by_cases hlt : i < m
            · have hi' : i < pref.length := by omega
              rw [List.getElem_append_left hi']; exact hpeq i hlt
            · have hieq : i = m := by omega
              subst hieq
              rw [List.getElem_append_right (by omega)]
              have h0 : i - pref.length = 0 := by omega
              simp only [h0, List.getElem_cons_zero]
              exact hmeq.symm
      rcases hbuild ds.length (Nat.le_refl _) with ⟨ds1F, h1len, h1step, h1eq⟩
      have hmap_eq : ds1F.map (mapAnyCell A.act) = ds' := by
        dsimp only [freeVDblMonad, freeVirtualDblCat]
        apply List.ext_getElem
        · rw [List.length_map, h1len, hds'.1]
        · intro i hi1 hi2
          rw [List.getElem_map]
          exact h1eq i (by omega)
      have hv3F : ValidCellComp (freeVDblGraph A.carrier) cF (qPathComp w1F w2F hw12) ds1F := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hv1.1.trans (A.carrier.cLeft_src c.2).symm
        · apply List.ext_getElem
          · rw [List.length_map, h1len, freeCellToAnyCell_topList]
            have h := congrArg List.length hv1.2.1
            rw [List.length_map] at h
            exact h
          · intro i hi1 hi2
            rw [List.getElem_map]
            have hi : i < ds.length := by rw [List.length_map] at hi1; omega
            rcases h1step i hi with ⟨hvp, hdi⟩
            have hcb := (freeVirtualDblCat A.carrier).cComp_bot (freeCellToAnyCell (Quot.mk _ (vCellGen ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).1)))
              (qPathSingle (vdVQuiver A.carrier) ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.1)
              (((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))
              (validCellComp_toFree _ _ _ hvp)
            dsimp only [freeVirtualDblCat] at hcb
            rw [hdi, hcb]
            have hsplit_fst : ∀ (l : List (AnyCell A.carrier)) (w0 : A.carrier.vArr) (e0 : List (AnyCell A.carrier))
                (j : Nat) (hj : j < l.length) (hj' : j < (splitForComp (Y := A.carrier) l w0 e0).length),
                ((splitForComp (Y := A.carrier) l w0 e0)[j]'hj').1 = l[j]'hj := by
              intro l
              induction l with
              | nil => intro _ _ _ hj; cases hj
              | cons a bs ih =>
                intro w0 e0 j hj hj'
                cases j with
                | zero => rfl
                | succ k => exact ih _ _ k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj')
            have hf := hsplit_fst ds w2 es i hi (by omega)
            change A.carrier.cBot ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).1.2 = _
            rw [hf]
            have hget := congrArg (fun l => l[i]?) hv1.2.1
            rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi), List.getElem_map,
                List.getElem?_eq_getElem (by
                  have htlc : anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c))) = anyCellTopList c :=
                    freeCellToAnyCell_topList (Quot.mk _ (vCellGen c))
                  rw [← htlc]; exact hi2)] at hget
            have htlc : anyCellTopList (Y := freeVDblGraph A.carrier) (freeCellToAnyCell (Quot.mk _ (vCellGen c))) = anyCellTopList c :=
              freeCellToAnyCell_topList (Quot.mk _ (vCellGen c))
            have hidx : ∀ (l1 l2 : List A.carrier.hArr) (hl : l1 = l2) (k : Nat) (hk : k < l1.length),
                l1[k]'hk = l2[k]'(hl ▸ hk) := fun l1 l2 hl k hk => by subst hl; rfl
            exact (Option.some.inj hget).trans (hidx (anyCellTopList c) (anyCellTopList (Y := freeVDblGraph A.carrier) cF) htlc.symm i (by rw [← htlc]; exact hi2))
        · intro d rest heq
          cases hds0 : ds with
          | nil =>
            have h0 : ds1F.length = 0 := by rw [h1len, hds0]; rfl
            rw [heq] at h0; cases h0
          | cons a as =>
            have h0 : 0 < ds.length := by rw [hds0]; exact Nat.zero_lt_succ _
            rcases h1step 0 h0 with ⟨hvp, hd0⟩
            have hdeq : d = ds1F[0]'(by omega) := by
              simp only [heq, List.getElem_cons_zero]
            have hcl := (freeVirtualDblCat A.carrier).cComp_left (freeCellToAnyCell (Quot.mk _ (vCellGen ((splitForComp (Y := A.carrier) ds w2 es)[0]'(by omega)).1)))
              (qPathSingle (vdVQuiver A.carrier) ((splitForComp (Y := A.carrier) ds w2 es)[0]'(by omega)).2.1)
              (((splitForComp (Y := A.carrier) ds w2 es)[0]'(by omega)).2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))
              (validCellComp_toFree _ _ _ hvp)
            dsimp only [freeVirtualDblCat] at hcl
            rw [hdeq, hd0, hcl]
            have hp0 : (splitForComp (Y := A.carrier) ds w2 es)[0]'(by omega) = (a, w2, es.take a.1) := by
              simp only [hds0, splitForComp, List.getElem_cons_zero]
            have ha : A.carrier.cLeft a.2 = w1 := hv1.2.2.1 a as hds0
            have ha' : A.carrier.cLeft ((splitForComp (Y := A.carrier) ds w2 es)[0]'(by omega)).1.2 = w1 := by
              rw [hp0]; exact ha
            have hw0 : ((splitForComp (Y := A.carrier) ds w2 es)[0]'(by omega)).2.1 = w2 := by
              rw [hp0]
            apply qPath_ext
            · exact congrArg A.carrier.vSrc hw0
            · exact congrArg A.carrier.vTgt ha'
            · dsimp only [freeVDblGraph, freeCellToAnyCell, freeCellLeft, vCellGen, cTermLeft, qPathComp, qPathSingle, w1F, w2F]
              rw [ha', hw0]
        · intro i hi1 hi2
          have h1 : i < ds.length := by omega
          have h2 : i + 1 < ds.length := by omega
          rcases h1step i h1 with ⟨hvp1, hd1⟩
          rcases h1step (i + 1) h2 with ⟨hvp2, hd2⟩
          have hcl2 := (freeVirtualDblCat A.carrier).cComp_left (freeCellToAnyCell (Quot.mk _ (vCellGen ((splitForComp (Y := A.carrier) ds w2 es)[i + 1]'(by omega)).1)))
            (qPathSingle (vdVQuiver A.carrier) ((splitForComp (Y := A.carrier) ds w2 es)[i + 1]'(by omega)).2.1)
            (((splitForComp (Y := A.carrier) ds w2 es)[i + 1]'(by omega)).2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))
            (validCellComp_toFree _ _ _ hvp2)
          dsimp only [freeVirtualDblCat] at hcl2
          rw [hd1, hd2, hcl2]
          have hsplit_adj : ∀ (l : List (AnyCell A.carrier)) (w0 : A.carrier.vArr) (e0 : List (AnyCell A.carrier))
              (j : Nat) (hj1 : j < (splitForComp (Y := A.carrier) l w0 e0).length)
              (hj2 : j + 1 < (splitForComp (Y := A.carrier) l w0 e0).length),
              lastVert (Y := A.carrier) ((splitForComp (Y := A.carrier) l w0 e0)[j]'hj1).2.1
                ((splitForComp (Y := A.carrier) l w0 e0)[j]'hj1).2.2 =
              ((splitForComp (Y := A.carrier) l w0 e0)[j + 1]'hj2).2.1 := by
            intro l
            induction l with
            | nil => intro _ _ _ hj1; cases hj1
            | cons a bs ih =>
              intro w0 e0 j hj1 hj2
              cases j with
              | zero =>
                cases bs with
                | nil => dsimp [splitForComp] at hj2; omega
                | cons b bs2 => rfl
              | succ k =>
                exact ih _ _ k (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
          have hsplit_fst : ∀ (l : List (AnyCell A.carrier)) (w0 : A.carrier.vArr) (e0 : List (AnyCell A.carrier))
              (j : Nat) (hj : j < l.length) (hj' : j < (splitForComp (Y := A.carrier) l w0 e0).length),
              ((splitForComp (Y := A.carrier) l w0 e0)[j]'hj').1 = l[j]'hj := by
            intro l
            induction l with
            | nil => intro _ _ _ hj; cases hj
            | cons a bs ih =>
              intro w0 e0 j hj hj'
              cases j with
              | zero => rfl
              | succ k => exact ih _ _ k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj')
          have hadj_w := hsplit_adj ds w2 es i (by omega) (by omega)
          have hadj_v := hv1.2.2.2 i h1 h2
          rw [← hsplit_fst ds w2 es i h1 (by omega), ← hsplit_fst ds w2 es (i + 1) h2 (by omega)] at hadj_v
          have hlv : ∀ (w' : A.carrier.vArr) (s : List (AnyCell A.carrier)),
              lastVert (Y := freeVDblGraph A.carrier) (qPathSingle (vdVQuiver A.carrier) w')
                (s.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))) =
                qPathSingle (vdVQuiver A.carrier) (lastVert (Y := A.carrier) w' s) := by
            intro w' s
            induction s generalizing w' with
            | nil => rfl
            | cons a bs ihs =>
              cases bs with
              | nil => rfl
              | cons b bs2 => exact ihs (A.carrier.cLeft b.2)
          have hr_ok : (freeVDblGraph A.carrier).vSrc
              ((freeVDblGraph A.carrier).cRight (freeCellToAnyCell (Quot.mk _ (vCellGen ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).1))).2) =
              (freeVDblGraph A.carrier).vTgt (lastVert (Y := freeVDblGraph A.carrier)
                (qPathSingle (vdVQuiver A.carrier) ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.1)
                (((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))) := by
            rw [hlv]
            dsimp only [freeVDblGraph, freeCellToAnyCell, freeCellRight, vCellGen, cTermRight, qPathSingle]
            rw [hadj_w, hadj_v]
            exact (A.carrier.cLeft_src _).trans hvp2.1.symm
          have hcr1 := (freeVirtualDblCat A.carrier).cComp_right (freeCellToAnyCell (Quot.mk _ (vCellGen ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).1)))
            (qPathSingle (vdVQuiver A.carrier) ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.1)
            (((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))))
            (validCellComp_toFree _ _ _ hvp1) hr_ok
          dsimp only [freeVirtualDblCat] at hcr1
          rw [hcr1]
          exact qPathComp_congr (congrArg (qPathSingle (vdVQuiver A.carrier)) hadj_v)
            ((hlv ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.1
              ((splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)).2.2).trans
              (congrArg (qPathSingle (vdVQuiver A.carrier)) hadj_w))
      refine ⟨ds1F, ⟨by rw [h1len, List.length_map], ?_⟩, hmap_eq, hv3F⟩
      intro i hi1 hi2
      have hi : i < ds.length := by omega
      rcases h1step i hi with ⟨hvp, hdi⟩
      have hmget : (splitForComp (Y := freeVDblGraph A.carrier) dsF w2F esF)[i]'hi2 =
          let p := (splitForComp (Y := A.carrier) ds w2 es)[i]'(by omega)
          (freeCellToAnyCell (Quot.mk _ (vCellGen p.1)),
           qPathSingle (vdVQuiver A.carrier) p.2.1,
           p.2.2.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))) := by
        have hsp := hsplitF ds w2 es
        have hidx : ∀ {α : Type} {l1 l2 : List α} (hl : l1 = l2) (k : Nat) (hk : k < l1.length),
            l1[k]'hk = l2[k]'(hl ▸ hk) := fun hl k hk => by subst hl; rfl
        exact (hidx hsp i hi2).trans (List.getElem_map _)
      rw [hmget]
      exact ⟨validCellComp_toFree _ _ _ hvp, hdi⟩
    rcases hexF with ⟨ds1F, hds1F, hds1F_map, hv3F⟩
    have hassoc := (freeVirtualDblCat A.carrier).cComp_assoc cF w1F dsF hv1F w2F esF hv2F hw12 ds1F hds1F hv3F
    have hmap_ds1F : ds1F.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
        ds'.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))) := by
      rw [← hds1F_map]
      have hm : ∀ (l : List (AnyCell (freeVDblGraph A.carrier))),
          l.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
          (l.map (mapAnyCell A.act)).map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d))) := by
        intro l; induction l with
        | nil => rfl
        | cons d rest ih => exact congrArg (List.cons _) ih
      exact hm ds1F
    have hRcompat := valg_cComp_compat A cF (qPathComp w1F w2F hw12) ds1F hv3F (by
      rw [valg_onCell_gen, hmap_ds1F]
      exact validCellComp_toFree c _ ds' hv3)
    have hL2 : mapAnyCell A.act (freeCellComp comp1F w2F esF hv2F) =
        mapAnyCell A.act (freeCellComp cF (qPathComp w1F w2F hw12) ds1F hv3F) :=
      congrArg (mapAnyCell A.act) hassoc
    have hLfinal : mapAnyCell A.act (freeCellComp
        (freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act comp1F))))
        (qPathSingle (vdVQuiver A.carrier) w2) esF (validCellComp_toFree _ _ _ hv2)) =
        mapAnyCell A.act (freeCellComp comp1F w2F esF hv2F) := by
      rw [hLcompat]
      have h1 := valg_onV_single A w2
      have h2 : esF.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) = esF := by
        have hm : ∀ (l : List (AnyCell A.carrier)),
            (l.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e)))).map
              (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen (mapAnyCell A.act d)))) =
            l.map (fun e => freeCellToAnyCell (Quot.mk _ (vCellGen e))) := by
          intro l; induction l with
          | nil => rfl
          | cons e rest ih =>
            exact congrArg₂ List.cons (congrArg (fun z => freeCellToAnyCell (Quot.mk _ (vCellGen z))) (valg_onCell_gen A e)) ih
        exact hm es
      have hcc := cComp_congr (D := freeVirtualDblCat A.carrier) rfl
        (congrArg (qPathSingle (vdVQuiver A.carrier)) h1.symm) h2.symm
        (h1 := validCellComp_toFree _ _ _ hv2)
        (h2 := by rw [h1, h2]; exact validCellComp_toFree _ _ _ hv2)
      dsimp only [freeVirtualDblCat] at hcc
      exact congrArg (mapAnyCell A.act) hcc
    have hRfinal : mapAnyCell A.act (freeCellComp cF (qPathComp w1F w2F hw12) ds1F hv3F) =
        mapAnyCell A.act (freeCellComp cF
          (qPathSingle (vdVQuiver A.carrier) (A.act.onV (qPathComp w1F w2F hw12)))
          (ds'.map (fun d => freeCellToAnyCell (Quot.mk _ (vCellGen d)))) (validCellComp_toFree c _ ds' hv3)) := by
      rw [hRcompat]
      have h1 := valg_onCell_gen A c
      have h2 := hmap_ds1F
      have hcc := cComp_congr (D := freeVirtualDblCat A.carrier)
        (congrArg (fun z => freeCellToAnyCell (Quot.mk _ (vCellGen z))) h1) rfl h2
        (h1 := by rw [h1, h2]; exact validCellComp_toFree c _ ds' hv3)
        (h2 := validCellComp_toFree c _ ds' hv3)
      dsimp only [freeVirtualDblCat] at hcc
      exact congrArg (mapAnyCell A.act) hcc
    exact hLfinal.trans (hL2.trans hRfinal)

private theorem vvComp_congr {D : VirtualDblCat} {g1 g2 f1 f2 : D.graph.vArr}
    (hg : g1 = g2) (hf : f1 = f2) {h1 : D.graph.vSrc g1 = D.graph.vTgt f1}
    {h2 : D.graph.vSrc g2 = D.graph.vTgt f2} :
    D.vComp g1 f1 h1 = D.vComp g2 f2 h2 := by
  subst hg; subst hf; rfl

private theorem mapAnyCell_eta {Y : VDblGraph} (a : AnyCell Y) :
    mapAnyCell (freeVDblEta Y) a = freeCellToAnyCell (Quot.mk (CellRel Y) (vCellGen a)) := by
  rcases a with ⟨n, cell⟩
  exact anyCell_free_ext (Y := Y) rfl

private theorem mapAnyCell_freeVDblExt_gen {Y : VDblGraph} {D : VirtualDblCat}
    (φ : VDblGraphHom Y D.graph) (a : AnyCell Y) :
    mapAnyCell (freeVDblExt φ).hom (freeCellToAnyCell (Quot.mk (CellRel Y) (vCellGen a))) =
    mapAnyCell φ a :=
  (congrArg (mapAnyCell (freeVDblExt φ).hom) (mapAnyCell_eta a).symm).trans
    (congrArg (fun m => mapAnyCell m a) (freeVDblExt_comp_eta φ))

private theorem mapAnyCell_id {Y : VDblGraph} (a : AnyCell Y) :
    mapAnyCell (VDblGraphHom.id Y) a = a := by
  rcases a with ⟨n, cell⟩; rfl

private theorem valg_roundtrip_act (A : VDblMonadAlg freeVDblMonad) :
    (virtualDblCatToAlg (algToVirtualDblCat A)).act = A.act := by
  let F : VirtualDblFunctor (freeVirtualDblCat A.carrier) (algToVirtualDblCat A) := {
    hom := A.act
    map_vId := fun x => congrArg A.act.onV (congrArg (qPathId (vdVQuiver A.carrier)) (valg_onObj A x).symm)
    map_vComp := fun v u h => valg_vComp_compat A v u h
    map_cId := fun f => by
      dsimp only [algToVirtualDblCat, freeVirtualDblCat]
      exact congrArg (fun g => mapAnyCell A.act (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellId g))))
        (valg_onH A f).symm
    map_cComp := fun c w ds hv hv' => by
      have hv1 : ValidCellComp (freeVDblGraph A.carrier)
          (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen (mapAnyCell A.act c))))
          (qPathSingle (vdVQuiver A.carrier) (A.act.onV w))
          ((ds.map (mapAnyCell A.act)).map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen d)))) :=
        validCellComp_toFree (Y := A.carrier) (mapAnyCell A.act c) (A.act.onV w)
          (ds.map (mapAnyCell A.act)) hv'
      have hlist : (ds.map (mapAnyCell A.act)).map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen d))) =
          ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen (mapAnyCell A.act d)))) :=
        List.map_map
      have hv2 : ValidCellComp (freeVDblGraph A.carrier)
          (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen (mapAnyCell A.act c))))
          (qPathSingle (vdVQuiver A.carrier) (A.act.onV w))
          (ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen (mapAnyCell A.act d))))) :=
        hlist ▸ hv1
      have hcc := valg_cComp_compat A c w ds hv hv2
      have hcong : freeCellComp
          (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen (mapAnyCell A.act c))))
          (qPathSingle (vdVQuiver A.carrier) (A.act.onV w))
          (ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen (mapAnyCell A.act d)))))
          hv2 =
          freeCellComp
          (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen (mapAnyCell A.act c))))
          (qPathSingle (vdVQuiver A.carrier) (A.act.onV w))
          ((ds.map (mapAnyCell A.act)).map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen d))))
          hv1 :=
        cComp_congr (D := freeVirtualDblCat A.carrier) rfl rfl hlist.symm (h1 := hv2) (h2 := hv1)
      exact hcc.trans (congrArg (mapAnyCell A.act) hcong)
  }
  have huniq := freeVDblExt_unique F
  have hcomp : VDblGraphHom.comp F.hom (freeVDblEta A.carrier) = VDblGraphHom.id A.carrier := A.act_eta
  rw [hcomp] at huniq
  exact (congrArg VirtualDblFunctor.hom huniq).symm

private theorem valg_roundtrip (A : VDblMonadAlg freeVDblMonad) :
    virtualDblCatToAlg (algToVirtualDblCat A) = A := by
  have hact := valg_roundtrip_act A
  cases A with
  | mk car act aeta amu =>
    dsimp [virtualDblCatToAlg, algToVirtualDblCat] at hact ⊢
    congr 1

private theorem virtualDblCat_ext {D E : VirtualDblCat}
    (hg : D.graph = E.graph)
    (h1 : ∀ x, Eq.ndrec (motive := fun g => g.obj → g.vArr) D.vId hg x = E.vId x)
    (h2 : ∀ v u h, Eq.ndrec (motive := fun g => ∀ (v u : g.vArr), g.vSrc v = g.vTgt u → g.vArr) D.vComp hg v u h = E.vComp v u h)
    (h3 : ∀ f, Eq.ndrec (motive := fun g => g.hArr → AnyCell g) D.cId hg f = E.cId f)
    (h4 : ∀ c w ds hv, Eq.ndrec (motive := fun g => ∀ (c : AnyCell g) (w : g.vArr) (ds : List (AnyCell g)), ValidCellComp g c w ds → AnyCell g) D.cComp hg c w ds hv =
      E.cComp c w ds hv) :
    D = E := by
  cases D; cases E
  dsimp at hg; subst hg
  dsimp at h1 h2 h3 h4
  have e1 := funext h1
  have e2 := funext fun v => funext fun u => funext fun h => h2 v u h
  have e3 := funext h3
  have e4 := funext fun c => funext fun w => funext fun ds => funext fun hv => h4 c w ds hv
  subst e1; subst e2; subst e3; subst e4
  rfl

private theorem vdblCat_roundtrip (D : VirtualDblCat) :
    algToVirtualDblCat (virtualDblCatToAlg D) = D := by
  apply virtualDblCat_ext (D := algToVirtualDblCat (virtualDblCatToAlg D)) (E := D) rfl
  · intro _; rfl
  · intro v u h
    exact (evalVDV_comp (D := D) (VDblGraphHom.id D.graph)
        (qPathSingle (vdVQuiver D.graph) v) (qPathSingle (vdVQuiver D.graph) u) h).trans
      (vvComp_congr (D := D) (evalVDV_single (D := D) (VDblGraphHom.id D.graph) v)
        (evalVDV_single (D := D) (VDblGraphHom.id D.graph) u))
  · intro f
    exact (freeVDblExt (D := D) (VDblGraphHom.id D.graph)).map_cId f
  · intro c w ds hv
    have hgen : ∀ a : AnyCell D.graph,
        mapAnyCell (freeVDblExt (D := D) (VDblGraphHom.id D.graph)).hom
          (freeCellToAnyCell (Quot.mk (CellRel D.graph) (vCellGen a))) = a :=
      fun a => (mapAnyCell_freeVDblExt_gen (D := D) (VDblGraphHom.id D.graph) a).trans (mapAnyCell_id a)
    have hc := hgen c
    have hw : (freeVDblExt (D := D) (VDblGraphHom.id D.graph)).hom.onV (qPathSingle (vdVQuiver D.graph) w) = w :=
      evalVDV_single (D := D) (VDblGraphHom.id D.graph) w
    have hds_all : ∀ l : List (AnyCell D.graph),
        (l.map (fun d => freeCellToAnyCell (Quot.mk (CellRel D.graph) (vCellGen d)))).map
          (mapAnyCell (freeVDblExt (D := D) (VDblGraphHom.id D.graph)).hom) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons d rest ih => exact congrArg₂ List.cons (hgen d) ih
    have hds := hds_all ds
    have hv_img : ValidCellComp D.graph
        (mapAnyCell (freeVDblExt (D := D) (VDblGraphHom.id D.graph)).hom
          (freeCellToAnyCell (Quot.mk (CellRel D.graph) (vCellGen c))))
        ((freeVDblExt (D := D) (VDblGraphHom.id D.graph)).hom.onV (qPathSingle (vdVQuiver D.graph) w))
        ((ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel D.graph) (vCellGen d)))).map
          (mapAnyCell (freeVDblExt (D := D) (VDblGraphHom.id D.graph)).hom)) := by
      rw [hc, hw, hds]; exact hv
    have hmap := (freeVDblExt (D := D) (VDblGraphHom.id D.graph)).map_cComp
      (freeCellToAnyCell (Quot.mk (CellRel D.graph) (vCellGen c)))
      (qPathSingle (vdVQuiver D.graph) w)
      (ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel D.graph) (vCellGen d))))
      (validCellComp_toFree c w ds hv) hv_img
    exact hmap.trans (cComp_congr (D := D) hc hw hds)

private theorem vdblAlgHom_ext {M : VDblMonad} {A B : VDblMonadAlg M} {f g : VDblAlgHom A B}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

private theorem part3 :
    ∃ (M : VDblMonad)
      (toVCat : VDblMonadAlg M → VirtualDblCat)
      (ofVCat : VirtualDblCat → VDblMonadAlg M),
      (∀ A, (toVCat A).graph = A.carrier) ∧
      (∀ A, ofVCat (toVCat A) = A) ∧
      (∀ D, toVCat (ofVCat D) = D) ∧
      (∀ A B : VDblMonadAlg M,
        ∃ (toF : VDblAlgHom A B → VirtualDblFunctor (toVCat A) (toVCat B))
          (ofF : VirtualDblFunctor (toVCat A) (toVCat B) → VDblAlgHom A B),
          (∀ f, ofF (toF f) = f) ∧ (∀ F, toF (ofF F) = F)) := by
  refine ⟨freeVDblMonad, algToVirtualDblCat, virtualDblCatToAlg,
          fun _ => rfl, valg_roundtrip, vdblCat_roundtrip, ?_⟩
  intro A B
  let toF : VDblAlgHom A B → VirtualDblFunctor (algToVirtualDblCat A) (algToVirtualDblCat B) :=
    fun f => {
      hom := f.hom
      map_vId := fun x => congrFun (congrArg VDblGraphHom.onV f.comm) (qPathId (vdVQuiver A.carrier) x)
      map_vComp := fun v u h => by
        have hc := congrFun (congrArg VDblGraphHom.onV f.comm)
          (qPathComp (qPathSingle (vdVQuiver A.carrier) v) (qPathSingle (vdVQuiver A.carrier) u) h)
        have hR : (freeVDblMonad.map f.hom).onV
            (qPathComp (qPathSingle (vdVQuiver A.carrier) v) (qPathSingle (vdVQuiver A.carrier) u) h) =
            qPathComp (qPathSingle (vdVQuiver B.carrier) (f.hom.onV v))
              (qPathSingle (vdVQuiver B.carrier) (f.hom.onV u))
              ((f.hom.map_vSrc v).trans ((congrArg f.hom.onObj h).trans (f.hom.map_vTgt u).symm)) :=
          (evalVDV_comp (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)
              (qPathSingle (vdVQuiver A.carrier) v) (qPathSingle (vdVQuiver A.carrier) u) h).trans
            (vvComp_congr (D := freeVirtualDblCat B.carrier)
              (evalVDV_single (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom) v)
              (evalVDV_single (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom) u)
              (h2 := (f.hom.map_vSrc v).trans ((congrArg f.hom.onObj h).trans (f.hom.map_vTgt u).symm)))
        exact hc.trans (congrArg B.act.onV hR)
      map_cId := fun g => by
        have hc := congrArg (fun m => mapAnyCell m (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellId g)))) f.comm
        have hR : mapAnyCell (freeVDblMonad.map f.hom) (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellId g))) =
            freeCellToAnyCell (Quot.mk (CellRel B.carrier) (vCellId (f.hom.onH g))) :=
          (freeVDblExt (D := freeVirtualDblCat B.carrier)
            (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).map_cId g
        exact hc.trans (congrArg (mapAnyCell B.act) hR)
      map_cComp := fun c w ds hv hv' => by
        let x : AnyCell (freeVDblGraph A.carrier) :=
          freeCellComp (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen c)))
            (qPathSingle (vdVQuiver A.carrier) w)
            (ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen d))))
            (validCellComp_toFree c w ds hv)
        have hc := congrArg (fun m => mapAnyCell m x) f.comm
        have hgen : ∀ a : AnyCell A.carrier,
            mapAnyCell (freeVDblExt (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).hom
              (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen a))) =
            freeCellToAnyCell (Quot.mk (CellRel B.carrier) (vCellGen (mapAnyCell f.hom a))) :=
          fun a => (mapAnyCell_freeVDblExt_gen (D := freeVirtualDblCat B.carrier)
            (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom) a).trans (mapAnyCell_eta (mapAnyCell f.hom a))
        have h1 := hgen c
        have h2 : (freeVDblExt (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).hom.onV
            (qPathSingle (vdVQuiver A.carrier) w) = qPathSingle (vdVQuiver B.carrier) (f.hom.onV w) :=
          evalVDV_single (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom) w
        have h3_all : ∀ l : List (AnyCell A.carrier),
            (l.map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen d)))).map
              (mapAnyCell (freeVDblExt (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).hom) =
            (l.map (mapAnyCell f.hom)).map (fun d => freeCellToAnyCell (Quot.mk (CellRel B.carrier) (vCellGen d))) := by
          intro l
          induction l with
          | nil => rfl
          | cons d rest ih => exact congrArg₂ List.cons (hgen d) ih
        have h3 := h3_all ds
        have hv_img : ValidCellComp (freeVirtualDblCat B.carrier).graph
            (mapAnyCell (freeVDblExt (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).hom
              (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen c))))
            ((freeVDblExt (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).hom.onV
              (qPathSingle (vdVQuiver A.carrier) w))
            ((ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen d)))).map
              (mapAnyCell (freeVDblExt (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).hom)) := by
          rw [h1, h2, h3]
          exact validCellComp_toFree (Y := B.carrier) (mapAnyCell f.hom c) (f.hom.onV w) (ds.map (mapAnyCell f.hom)) hv'
        have hm := (freeVDblExt (D := freeVirtualDblCat B.carrier) (VDblGraphHom.comp (freeVDblEta B.carrier) f.hom)).map_cComp
          (freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen c)))
          (qPathSingle (vdVQuiver A.carrier) w)
          (ds.map (fun d => freeCellToAnyCell (Quot.mk (CellRel A.carrier) (vCellGen d))))
          (validCellComp_toFree c w ds hv) hv_img
        have hmap : mapAnyCell (freeVDblMonad.map f.hom) x =
            freeCellComp (freeCellToAnyCell (Quot.mk (CellRel B.carrier) (vCellGen (mapAnyCell f.hom c))))
              (qPathSingle (vdVQuiver B.carrier) (f.hom.onV w))
              ((ds.map (mapAnyCell f.hom)).map (fun d => freeCellToAnyCell (Quot.mk (CellRel B.carrier) (vCellGen d))))
              (validCellComp_toFree (Y := B.carrier) _ _ _ hv') :=
          hm.trans (cComp_congr (D := freeVirtualDblCat B.carrier) h1 h2 h3 (h1 := hv_img) (h2 := validCellComp_toFree (Y := B.carrier) _ _ _ hv'))
        exact hc.trans (congrArg (mapAnyCell B.act) hmap)
    }
  let ofF : VirtualDblFunctor (algToVirtualDblCat A) (algToVirtualDblCat B) → VDblAlgHom A B :=
    fun F => {
      hom := F.hom
      comm := by
        have hA : (virtualDblCatToAlg (algToVirtualDblCat A)).act = A.act := valg_roundtrip_act A
        have hB : (virtualDblCatToAlg (algToVirtualDblCat B)).act = B.act := valg_roundtrip_act B
        rw [← hA, ← hB]
        have h1 := freeVDblExt_comp F (VDblGraphHom.id A.carrier)
        have h2 := freeVDblExt_comp (freeVDblExt (D := algToVirtualDblCat B) (VDblGraphHom.id B.carrier))
          (VDblGraphHom.comp (freeVDblEta B.carrier) F.hom)
        have heq : VDblGraphHom.comp F.hom (VDblGraphHom.id A.carrier) =
            VDblGraphHom.comp (freeVDblExt (D := algToVirtualDblCat B) (VDblGraphHom.id B.carrier)).hom
              (VDblGraphHom.comp (freeVDblEta B.carrier) F.hom) :=
          (vdblGraphHom_comp_id F.hom).trans
            ((vdblGraphHom_id_comp F.hom).symm.trans
              ((congrArg (fun m => VDblGraphHom.comp m F.hom)
                (freeVDblExt_comp_eta (D := algToVirtualDblCat B) (VDblGraphHom.id B.carrier)).symm).trans
                (vdblGraphHom_comp_assoc (freeVDblExt (D := algToVirtualDblCat B) (VDblGraphHom.id B.carrier)).hom
                  (freeVDblEta B.carrier) F.hom)))
        rw [heq] at h1
        exact congrArg VirtualDblFunctor.hom (h1.trans h2.symm)
    }
  exact ⟨toF, ofF, fun _ => vdblAlgHom_ext rfl, fun _ => virtualDblFunctor_ext rfl⟩

end Part3

private theorem main_proof : type_of% @OMA.S_mo_473137.main :=
  ⟨⟨jCat_isInverse, copresheafJ_iso_dblGraph, xCat_isInverse, copresheafX_iso_vdblGraph⟩,
   part2, part3⟩

end OMA.P_mo_473137

theorem OMA.solution : type_of% @OMA.S_mo_473137.main :=
  OMA.P_mo_473137.main_proof
