import OMAStatements.S_mo_299115

namespace OMA.P_mo_299115

open OMA.S_mo_299115

/-! ### Part 0: Constructive Helper Lemmas -/

private lemma homCast_rfl {C : SmallCat} {a b : C.Obj} (u : C.Hom a b) :
    homCast rfl rfl u = u := rfl

private lemma homCast_id {C : SmallCat} {a₁ a₂ : C.Obj} (ha : a₁ = a₂) :
    homCast ha ha (C.id a₁) = C.id a₂ := by
  cases ha; rfl

private lemma homCast_trans {C : SmallCat} {a₁ a₂ a₃ b₁ b₂ b₃ : C.Obj}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
    (u : C.Hom a₁ b₁) :
    homCast ha₂ hb₂ (homCast ha₁ hb₁ u) = homCast (ha₁.trans ha₂) (hb₁.trans hb₂) u := by
  cases ha₁; cases ha₂; cases hb₁; cases hb₂; rfl

private lemma homCast_comp {C : SmallCat} {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (v : C.Hom b₁ c₁) (u : C.Hom a₁ b₁) :
    homCast ha hc (C.comp v u) = C.comp (homCast hb hc v) (homCast ha hb u) := by
  cases ha; cases hb; cases hc; rfl

private lemma homCast_map {A B : SmallCat} (F : CatFunctor A B)
    {a₁ a₂ b₁ b₂ : A.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (u : A.Hom a₁ b₁) :
    F.map (homCast ha hb u) = homCast (congrArg F.obj ha) (congrArg F.obj hb) (F.map u) := by
  cases ha; cases hb; rfl

private lemma homCast_eq_iff {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (u : C.Hom a₁ b₁) (v : C.Hom a₂ b₂) :
    homCast ha hb u = v ↔ u = homCast ha.symm hb.symm v := by
  cases ha; cases hb; exact Iff.rfl

private lemma gpd_functor_map_inv {G H : SmallGpd} (F : GpdFunctor G H)
    {a b : G.toCat.Obj} (u : G.toCat.Hom a b) :
    F.map (G.inv u) = H.inv (F.map u) := by
  have hi : H.toCat.comp (F.map (G.inv u)) (F.map u) = H.toCat.id (F.obj a) := by
    rw [← F.map_comp, G.inv_comp, F.map_id]
  calc F.map (G.inv u)
      = H.toCat.comp (F.map (G.inv u)) (H.toCat.id (F.obj b)) := (H.toCat.comp_id _).symm
    _ = H.toCat.comp (F.map (G.inv u)) (H.toCat.comp (F.map u) (H.inv (F.map u))) := by
          rw [H.comp_inv]
    _ = H.toCat.comp (H.toCat.comp (F.map (G.inv u)) (F.map u)) (H.inv (F.map u)) :=
          (H.toCat.comp_assoc _ _ _).symm
    _ = H.toCat.comp (H.toCat.id (F.obj a)) (H.inv (F.map u)) := by rw [hi]
    _ = H.inv (F.map u) := H.toCat.id_comp _

private lemma catFunctor_ext {A B : SmallCat} {F G : CatFunctor A B}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ {a b} (u : A.Hom a b), homCast (hobj a) (hobj b) (F.map u) = G.map u) :
    F = G := by
  cases F with
  | mk fo fm fmid fmc =>
    cases G with
    | mk go gm gmid gmc =>
      have ho : fo = go := funext hobj
      subst ho
      simp only [CatFunctor.mk.injEq, true_and]
      apply heq_of_eq
      funext a b u
      exact hmap u

private lemma catFunctor_id_comp {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp (CatFunctor.id B) F = F := by
  exact catFunctor_ext (fun _ => rfl) (fun _ => rfl)

private lemma catFunctor_comp_id {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp F (CatFunctor.id A) = F := by
  exact catFunctor_ext (fun _ => rfl) (fun _ => rfl)

private lemma diagramNatTrans_ext {B : SmallCat} {X Y : GpdDiagram B}
    {α β : DiagramNatTrans X Y} (h : ∀ b, α.app b = β.app b) : α = β := by
  cases α; cases β
  simp only [DiagramNatTrans.mk.injEq]
  funext b
  exact h b

private lemma diagramModif_ext {B : SmallCat} {X Y : GpdDiagram B}
    {η₁ η₂ : DiagramNatTrans X Y} {θ₁ θ₂ : DiagramModif η₁ η₂}
    (h : ∀ b x, θ₁.comp b x = θ₂.comp b x) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂
  simp only [DiagramModif.mk.injEq]
  funext b x
  exact h b x

/-! ### Part 1: Universal Right Quillen Property -/

private theorem part1 (A B : SmallCat) (f : CatFunctor A B) (E D : GpdDiagram B)
    (p : DiagramNatTrans E D) :
    (IsProjFibration p → IsProjFibration (restrictNatTrans f p)) ∧
    (IsProjTrivFibration p → IsProjTrivFibration (restrictNatTrans f p)) :=
  ⟨fun hp a => hp (f.obj a), fun hp a => hp (f.obj a)⟩

/-! ### Part 2: Counterexample to Question (1) for a Folk Cofibration -/

/-- Discrete category on Bool: objects {false, true}, only identity morphisms. -/
private inductive Disc2Hom : Bool → Bool → Type
  | refl (b : Bool) : Disc2Hom b b

private def Disc2 : SmallCat where
  Obj := Bool
  Hom := Disc2Hom
  id := Disc2Hom.refl
  comp := fun {a b c} v u =>
    match a, b, c, v, u with
    | _, _, _, .refl _, .refl x => .refl x
  id_comp := fun u => by cases u; rfl
  comp_id := fun u => by cases u; rfl
  comp_assoc := fun w v u => by cases w; cases v; cases u; rfl

/-- Walking arrow category: objects {false, true}, one non-identity arrow false -> true. -/
private inductive ArrowHom : Bool → Bool → Type
  | id (b : Bool) : ArrowHom b b
  | arr : ArrowHom false true

private def ArrowHom.comp {a b c : Bool} (v : ArrowHom b c) (u : ArrowHom a b) : ArrowHom a c :=
  match v, u with
  | .id _, u => u
  | .arr, .id false => .arr

private def ArrowCat : SmallCat where
  Obj := Bool
  Hom := ArrowHom
  id := ArrowHom.id
  comp := ArrowHom.comp
  id_comp := fun u => by cases u <;> rfl
  comp_id := fun u => by cases u <;> rfl
  comp_assoc := fun w v u => by cases w <;> cases v <;> cases u <;> rfl

/-- The identity-on-objects inclusion Disc2 -> ArrowCat (a folk cofibration). -/
private def inclFolk : CatFunctor Disc2 ArrowCat where
  obj := fun b => b
  map := fun {a b} u =>
    match a, b, u with
    | _, _, .refl x => .id x
  map_id := fun _ => rfl
  map_comp := fun v u => by cases v; cases u; rfl

private lemma inclFolk_isCofib : IsFolkCofibration inclFolk :=
  fun _ _ h => by exact h

/-- Terminal (one-object, one-morphism) groupoid. -/
private def UnitGpd : SmallGpd where
  toCat := {
    Obj := Unit
    Hom := fun _ _ => Unit
    id := fun _ => ()
    comp := fun _ _ => ()
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl
  }
  inv := fun _ => ()
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- Indiscrete (walking isomorphism) groupoid on Bool. -/
private def Indisc2Gpd : SmallGpd where
  toCat := {
    Obj := Bool
    Hom := fun _ _ => Unit
    id := fun _ => ()
    comp := fun _ _ => ()
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl
  }
  inv := fun _ => ()
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- Representable diagram X = ArrowCat(false, -) valued in discrete groupoids. -/
private def X_rep : GpdDiagram ArrowCat where
  obj := fun _ => UnitGpd
  map := fun _ => CatFunctor.id UnitGpd.toCat
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Constant diagram Y = const(Indisc2Gpd) on ArrowCat. -/
private def Y_const : GpdDiagram ArrowCat where
  obj := fun _ => Indisc2Gpd
  map := fun _ => CatFunctor.id Indisc2Gpd.toCat
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- X_rep is projective cofibrant in [ArrowCat, Gpd]. -/
private lemma X_rep_isProjCofibrant : IsProjCofibrant X_rep := by
  intro E D p hp g
  obtain ⟨e₀, he₀⟩ := (hp false).surjObj ((g.app false).obj ())
  let ℓ_false : GpdFunctor UnitGpd (E.obj false) := {
    obj := fun _ => e₀
    map := fun _ => (E.obj false).toCat.id e₀
    map_id := fun _ => rfl
    map_comp := fun _ _ => ((E.obj false).toCat.id_comp _).symm
  }
  let ℓ_true : GpdFunctor UnitGpd (E.obj true) :=
    CatFunctor.comp (E.map ArrowHom.arr) ℓ_false
  let ℓ : DiagramNatTrans X_rep E := {
    app := fun b =>
      match b with
      | false => ℓ_false
      | true => ℓ_true
    naturality := fun {b₁ b₂} u => by
      cases u with
      | id =>
        have hid : E.map (ArrowHom.id b₁) = CatFunctor.id (E.obj b₁).toCat := E.map_id b₁
        rw [hid, catFunctor_id_comp]
        exact (catFunctor_comp_id _).symm
      | arr =>
        exact (catFunctor_comp_id _).symm
  }
  refine ⟨ℓ, diagramNatTrans_ext (fun b => ?_)⟩
  have hfalse : CatFunctor.comp (p.app false) ℓ_false = g.app false := by
    apply catFunctor_ext (fun u => by cases u; exact he₀)
    intro a b' m
    cases a; cases b'; cases m
    change homCast he₀ he₀ ((p.app false).map ((E.obj false).toCat.id e₀)) =
      (g.app false).map (UnitGpd.toCat.id ())
    rw [(p.app false).map_id, homCast_id]; exact ((g.app false).map_id ()).symm
  cases b with
  | false => exact hfalse
  | true =>
    have h1 : CatFunctor.comp (p.app true) (E.map ArrowHom.arr) =
        CatFunctor.comp (D.map ArrowHom.arr) (p.app false) := (p.naturality ArrowHom.arr).symm
    have h2 : CatFunctor.comp (D.map ArrowHom.arr) (g.app false) = g.app true :=
      (g.naturality ArrowHom.arr).trans (catFunctor_comp_id (g.app true))
    exact (congrArg (fun F => CatFunctor.comp F ℓ_false) h1).trans
      ((congrArg (CatFunctor.comp (D.map ArrowHom.arr)) hfalse).trans h2)

/-- Y_const is projective cofibrant in [ArrowCat, Gpd]. -/
private lemma Y_const_isProjCofibrant : IsProjCofibrant Y_const := by
  intro E D p hp g
  obtain ⟨eF, heF⟩ := (hp false).surjObj ((g.app false).obj false)
  obtain ⟨eT, heT⟩ := (hp false).surjObj ((g.app false).obj true)
  obtain ⟨mFT, hmFT⟩ := (hp false).full eF eT
    (homCast heF.symm heT.symm ((g.app false).map ()))
  let objF : Bool → (E.obj false).toCat.Obj := fun b =>
    match b with
    | false => eF
    | true => eT
  let mapF : {a b : Bool} → Indisc2Gpd.toCat.Hom a b → (E.obj false).toCat.Hom (objF a) (objF b) :=
    fun {a b} _ =>
      match a, b with
      | false, false => (E.obj false).toCat.id eF
      | false, true => mFT
      | true, false => (E.obj false).inv mFT
      | true, true => (E.obj false).toCat.id eT
  let ℓ_false : GpdFunctor Indisc2Gpd (E.obj false) := {
    obj := objF
    map := mapF
    map_id := fun a => by cases a <;> rfl
    map_comp := fun {a b c} _ _ => by
      cases a <;> cases b <;> cases c
      · exact ((E.obj false).toCat.id_comp _).symm
      · exact ((E.obj false).toCat.comp_id _).symm
      · exact ((E.obj false).inv_comp mFT).symm
      · exact ((E.obj false).toCat.id_comp _).symm
      · exact ((E.obj false).toCat.id_comp _).symm
      · exact ((E.obj false).comp_inv mFT).symm
      · exact ((E.obj false).toCat.comp_id _).symm
      · exact ((E.obj false).toCat.id_comp _).symm
  }
  let ℓ_true : GpdFunctor Indisc2Gpd (E.obj true) :=
    CatFunctor.comp (E.map ArrowHom.arr) ℓ_false
  let ℓ : DiagramNatTrans Y_const E := {
    app := fun b =>
      match b with
      | false => ℓ_false
      | true => ℓ_true
    naturality := fun {b₁ b₂} u => by
      cases u with
      | id =>
        have hid : E.map (ArrowHom.id b₁) = CatFunctor.id (E.obj b₁).toCat := E.map_id b₁
        rw [hid, catFunctor_id_comp]
        exact (catFunctor_comp_id _).symm
      | arr =>
        exact (catFunctor_comp_id _).symm
  }
  refine ⟨ℓ, diagramNatTrans_ext (fun b => ?_)⟩
  have hobjF : ∀ a : Bool, (CatFunctor.comp (p.app false) ℓ_false).obj a = (g.app false).obj a := by
    intro a; cases a
    · exact heF
    · exact heT
  have hfalse : CatFunctor.comp (p.app false) ℓ_false = g.app false := by
    apply catFunctor_ext hobjF
    intro a c m
    cases m
    cases a <;> cases c
    · change homCast heF heF ((p.app false).map ((E.obj false).toCat.id eF)) =
        (g.app false).map (Indisc2Gpd.toCat.id false)
      rw [(p.app false).map_id, homCast_id]; exact ((g.app false).map_id _).symm
    · change homCast heF heT ((p.app false).map mFT) = (g.app false).map ()
      rw [hmFT, homCast_trans, homCast_rfl]
    · change homCast heT heF ((p.app false).map ((E.obj false).inv mFT)) =
        (g.app false).map (Indisc2Gpd.inv (a := false) (b := true) ())
      have hcastinv : ∀ {G : SmallGpd} {x₁ x₂ y₁ y₂ : G.toCat.Obj}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (w : G.toCat.Hom x₁ y₁),
          homCast hy hx (G.inv w) = G.inv (homCast hx hy w) := by
        intro G x₁ x₂ y₁ y₂ hx hy w; cases hx; cases hy; rfl
      rw [gpd_functor_map_inv (p.app false), hmFT, hcastinv heF heT, homCast_trans, homCast_rfl]
      exact (gpd_functor_map_inv (g.app false) (a := false) (b := true) ()).symm
    · change homCast heT heT ((p.app false).map ((E.obj false).toCat.id eT)) =
        (g.app false).map (Indisc2Gpd.toCat.id true)
      rw [(p.app false).map_id, homCast_id]; exact ((g.app false).map_id _).symm
  cases b with
  | false => exact hfalse
  | true =>
    have h1 : CatFunctor.comp (p.app true) (E.map ArrowHom.arr) =
        CatFunctor.comp (D.map ArrowHom.arr) (p.app false) := (p.naturality ArrowHom.arr).symm
    have h2 : CatFunctor.comp (D.map ArrowHom.arr) (g.app false) = g.app true :=
      (g.naturality ArrowHom.arr).trans (catFunctor_comp_id (g.app true))
    exact (congrArg (fun F => CatFunctor.comp F ℓ_false) h1).trans
      ((congrArg (CatFunctor.comp (D.map ArrowHom.arr)) hfalse).trans h2)

/-- Two distinct morphisms X_rep -> Y_const (sending () to false vs true). -/
private def etaConst (val : Bool) : DiagramNatTrans X_rep Y_const where
  app := fun _ => {
    obj := fun _ => val
    map := fun _ => ()
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  naturality := fun _ => rfl

private lemma etaConst_ne : etaConst false ≠ etaConst true := by
  intro h
  have h1 : ((etaConst false).app false).obj () = ((etaConst true).app false).obj () :=
    congrFun (congrArg (fun η => (η.app false).obj) h) ()
  exact Bool.false_ne_true h1

/-- Counterexample: restrictMap inclFolk X_rep Y_const is NOT an isofibration. -/
private lemma restrictMap_inclFolk_not_isofib :
    ¬ IsIsofibration (restrictMap inclFolk X_rep Y_const) := by
  intro hiso
  let y_mixed : DiagramNatTrans (restrictDiagram inclFolk X_rep) (restrictDiagram inclFolk Y_const) := {
    app := fun b => {
      obj := fun _ => b
      map := fun _ => ()
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
    }
    naturality := fun {b₁ b₂} u => by cases u; rfl
  }
  let u_modif : DiagramModif (restrictNatTrans inclFolk (etaConst false)) y_mixed := {
    comp := fun _ _ => ()
    nat_gpd := fun _ {_ _} _ => rfl
    nat_base := fun {b₁ b₂} u _ => by cases u; rfl
  }
  obtain ⟨η', hη', _, _⟩ := hiso (etaConst false) y_mixed u_modif
  have hη'' : restrictNatTrans inclFolk η' = y_mixed := hη'
  have hF : (η'.app false).obj () = false := by
    have h := congrFun (congrArg (fun α => (α.app false).obj) hη'') ()
    dsimp only [restrictNatTrans, inclFolk, y_mixed] at h
    exact h
  have hT : (η'.app true).obj () = true := by
    have h := congrFun (congrArg (fun α => (α.app true).obj) hη'') ()
    dsimp only [restrictNatTrans, inclFolk, y_mixed] at h
    exact h
  have hnat : (η'.app false).obj () = (η'.app true).obj () :=
    congrFun (congrArg CatFunctor.obj (η'.naturality ArrowHom.arr)) ()
  rw [hF, hT] at hnat
  exact Bool.false_ne_true hnat

private theorem part2 :
    ∃ (A B : SmallCat) (f : CatFunctor A B) (X Y : GpdDiagram B),
      IsFolkCofibration f ∧
      IsProjCofibrant X ∧
      IsProjCofibrant Y ∧
      (∃ η₁ η₂ : DiagramNatTrans X Y, η₁ ≠ η₂) ∧
      ¬ IsIsofibration (restrictMap f X Y) :=
  ⟨Disc2, ArrowCat, inclFolk, X_rep, Y_const,
    inclFolk_isCofib, X_rep_isProjCofibrant, Y_const_isProjCofibrant,
    ⟨etaConst false, etaConst true, etaConst_ne⟩,
    restrictMap_inclFolk_not_isofib⟩

/-! ### Part 3: General Full Sieve Theorem -/

/-- Path groupoid G^I of a small groupoid G: objects are isomorphisms in G,
    morphisms are commutative squares in G. -/
private structure PathObj (G : SmallGpd) where
  src : G.toCat.Obj
  dst : G.toCat.Obj
  iso : G.toCat.Hom src dst

private structure PathHom {G : SmallGpd} (p q : PathObj G) where
  f0 : G.toCat.Hom p.src q.src
  f1 : G.toCat.Hom p.dst q.dst
  sq : G.toCat.comp f1 p.iso = G.toCat.comp q.iso f0

private lemma pathHom_ext {G : SmallGpd} {p q : PathObj G} {m₁ m₂ : PathHom p q}
    (h0 : m₁.f0 = m₂.f0) (h1 : m₁.f1 = m₂.f1) : m₁ = m₂ := by
  cases m₁; cases m₂
  simp only [PathHom.mk.injEq]
  exact ⟨h0, h1⟩

private def PathGpd (G : SmallGpd) : SmallGpd where
  toCat := {
    Obj := PathObj G
    Hom := PathHom
    id := fun p => {
      f0 := G.toCat.id p.src
      f1 := G.toCat.id p.dst
      sq := by rw [G.toCat.id_comp, G.toCat.comp_id]
    }
    comp := fun {p q r} m₂ m₁ => {
      f0 := G.toCat.comp m₂.f0 m₁.f0
      f1 := G.toCat.comp m₂.f1 m₁.f1
      sq := by
        rw [G.toCat.comp_assoc, m₁.sq, ← G.toCat.comp_assoc, m₂.sq, G.toCat.comp_assoc]
    }
    id_comp := fun m => pathHom_ext (G.toCat.id_comp m.f0) (G.toCat.id_comp m.f1)
    comp_id := fun m => pathHom_ext (G.toCat.comp_id m.f0) (G.toCat.comp_id m.f1)
    comp_assoc := fun m₃ m₂ m₁ => pathHom_ext
      (G.toCat.comp_assoc m₃.f0 m₂.f0 m₁.f0) (G.toCat.comp_assoc m₃.f1 m₂.f1 m₁.f1)
  }
  inv := fun {p q} m => {
    f0 := G.inv m.f0
    f1 := G.inv m.f1
    sq := by
      have h1 := congrArg (fun z => G.toCat.comp (G.inv m.f1) z) m.sq
      rw [← G.toCat.comp_assoc, G.inv_comp, G.toCat.id_comp] at h1
      have h2 := congrArg (fun z => G.toCat.comp z (G.inv m.f0)) h1
      rw [G.toCat.comp_assoc, G.toCat.comp_assoc, G.comp_inv, G.toCat.comp_id] at h2
      exact h2.symm
  }
  inv_comp := fun m => pathHom_ext (G.inv_comp m.f0) (G.inv_comp m.f1)
  comp_inv := fun m => pathHom_ext (G.comp_inv m.f0) (G.comp_inv m.f1)

private def pathEv0 (G : SmallGpd) : GpdFunctor (PathGpd G) G where
  obj := fun p => p.src
  map := fun m => m.f0
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def pathEv1 (G : SmallGpd) : GpdFunctor (PathGpd G) G where
  obj := fun p => p.dst
  map := fun m => m.f1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def pathMap {G H : SmallGpd} (F : GpdFunctor G H) : GpdFunctor (PathGpd G) (PathGpd H) where
  obj := fun p => ⟨F.obj p.src, F.obj p.dst, F.map p.iso⟩
  map := fun m => {
    f0 := F.map m.f0
    f1 := F.map m.f1
    sq := by rw [← F.map_comp, m.sq, F.map_comp]
  }
  map_id := fun p => pathHom_ext (F.map_id p.src) (F.map_id p.dst)
  map_comp := fun m₂ m₁ => pathHom_ext (F.map_comp m₂.f0 m₁.f0) (F.map_comp m₂.f1 m₁.f1)

private lemma pathMap_id (G : SmallGpd) :
    pathMap (CatFunctor.id G.toCat) = CatFunctor.id (PathGpd G).toCat := by
  exact catFunctor_ext (fun _ => rfl) (fun _ => rfl)

private lemma pathMap_comp {G H K : SmallGpd} (F₂ : GpdFunctor H K) (F₁ : GpdFunctor G H) :
    pathMap (CatFunctor.comp F₂ F₁) = CatFunctor.comp (pathMap F₂) (pathMap F₁) := by
  exact catFunctor_ext (fun _ => rfl) (fun _ => rfl)

private lemma pathEv0_isTrivFib (G : SmallGpd) : IsTrivFibration (pathEv0 G) where
  surjObj := fun y => ⟨⟨y, y, G.toCat.id y⟩, rfl⟩
  full := fun p q u => by
    refine ⟨{
      f0 := u
      f1 := G.toCat.comp (G.toCat.comp q.iso u) (G.inv p.iso)
      sq :=
        (G.toCat.comp_assoc _ _ _).trans
          ((congrArg (G.toCat.comp _) (G.inv_comp p.iso)).trans (G.toCat.comp_id _))
    }, rfl⟩
  faithful := fun p q m₁ m₂ h0 => by
    apply pathHom_ext h0
    have h0' : m₁.f0 = m₂.f0 := h0
    have hsq : G.toCat.comp m₁.f1 p.iso = G.toCat.comp m₂.f1 p.iso := by
      rw [m₁.sq, h0', ← m₂.sq]
    have h2 := congrArg (fun z => G.toCat.comp z (G.inv p.iso)) hsq
    rw [G.toCat.comp_assoc, G.toCat.comp_assoc, G.comp_inv, G.toCat.comp_id, G.toCat.comp_id] at h2
    exact h2

private lemma id_isTrivFib (G : SmallGpd) : IsTrivFibration (CatFunctor.id G.toCat) where
  surjObj := fun y => ⟨y, rfl⟩
  full := fun _ _ u => ⟨u, rfl⟩
  faithful := fun _ _ _ _ h => h

private lemma homCast_pathHom {G : SmallGpd} {p₁ p₂ q₁ q₂ : PathObj G}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (m : PathHom p₁ q₁) :
    (homCast (C := (PathGpd G).toCat) hp hq m).f0 =
      homCast (congrArg PathObj.src hp) (congrArg PathObj.src hq) m.f0 ∧
    (homCast (C := (PathGpd G).toCat) hp hq m).f1 =
      homCast (congrArg PathObj.dst hp) (congrArg PathObj.dst hq) m.f1 := by
  cases hp; cases hq; exact ⟨rfl, rfl⟩

private lemma pathObj_ext {G : SmallGpd} {p q : PathObj G}
    (hs : p.src = q.src) (hd : p.dst = q.dst) (hi : homCast hs hd p.iso = q.iso) : p = q := by
  cases p; cases q; dsimp at hs hd hi; subst hs; subst hd; exact congrArg (PathObj.mk _ _) hi

private lemma pathObj_eq_iso {G : SmallGpd} {p q : PathObj G} (h : p = q) :
    homCast (congrArg PathObj.src h) (congrArg PathObj.dst h) p.iso = q.iso := by
  cases h; rfl

private lemma catFunctor_eq_map {A B : SmallCat} {F G : CatFunctor A B}
    (h : F = G) {a b : A.Obj} (u : A.Hom a b) :
    homCast (congrFun (congrArg CatFunctor.obj h) a) (congrFun (congrArg CatFunctor.obj h) b) (F.map u) =
    G.map u := by
  cases h; rfl

/-- Main Full Sieve Lifting Theorem: for any decidable sieve S of B and any
    projective cofibrant diagram X in [B, Gpd], restriction along sieveIncl S
    induces an isofibration on mapping groupoids. -/
private theorem fullSieve_isIsofib {B : SmallCat} (S : DecidableSieve B)
    (X Y : GpdDiagram B) (hX : IsProjCofibrant X) :
    IsIsofibration (restrictMap (sieveIncl S) X Y) := by
  intro η η' θ
  -- Path-valued functor on objects inside the sieve S
  let θPath : (b : B.Obj) → S.mem b = true → GpdFunctor (X.obj b) (PathGpd (Y.obj b)) :=
    fun b hb => {
      obj := fun x => ⟨(η.app b).obj x, (η'.app ⟨b, hb⟩).obj x, θ.comp ⟨b, hb⟩ x⟩
      map := fun m => {
        f0 := (η.app b).map m
        f1 := (η'.app ⟨b, hb⟩).map m
        sq := (θ.nat_gpd ⟨b, hb⟩ m).symm
      }
      map_id := fun x => pathHom_ext ((η.app b).map_id x) ((η'.app ⟨b, hb⟩).map_id x)
      map_comp := fun m₂ m₁ =>
        pathHom_ext ((η.app b).map_comp m₂ m₁) ((η'.app ⟨b, hb⟩).map_comp m₂ m₁)
    }
  have hθPath_nat : ∀ {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂)
      (h₁ : S.mem b₁ = true) (h₂ : S.mem b₂ = true),
      CatFunctor.comp (pathMap (Y.map u)) (θPath b₁ h₁) =
      CatFunctor.comp (θPath b₂ h₂) (X.map u) := by
    intro b₁ b₂ u h₁ h₂
    have hobj : ∀ x : (X.obj b₁).toCat.Obj,
        (CatFunctor.comp (pathMap (Y.map u)) (θPath b₁ h₁)).obj x =
        (CatFunctor.comp (θPath b₂ h₂) (X.map u)).obj x := by
      intro x
      have hsrc : (Y.map u).obj ((η.app b₁).obj x) = (η.app b₂).obj ((X.map u).obj x) :=
        congrFun (congrArg CatFunctor.obj (η.naturality u)) x
      have hdst : (Y.map u).obj ((η'.app ⟨b₁, h₁⟩).obj x) =
          (η'.app ⟨b₂, h₂⟩).obj ((X.map u).obj x) :=
        congrFun (congrArg CatFunctor.obj (η'.naturality (b₁ := ⟨b₁, h₁⟩) (b₂ := ⟨b₂, h₂⟩) u)) x
      have hiso : homCast hsrc hdst ((Y.map u).map (θ.comp ⟨b₁, h₁⟩ x)) =
          θ.comp ⟨b₂, h₂⟩ ((X.map u).obj x) :=
        θ.nat_base (b₁ := ⟨b₁, h₁⟩) (b₂ := ⟨b₂, h₂⟩) u x
      exact pathObj_ext hsrc hdst hiso
    apply catFunctor_ext hobj
    intro x₁ x₂ m
    have ⟨hf0, hf1⟩ := homCast_pathHom (hobj x₁) (hobj x₂)
      ((CatFunctor.comp (pathMap (Y.map u)) (θPath b₁ h₁)).map m)
    apply pathHom_ext
    · rw [hf0]
      exact catFunctor_eq_map (η.naturality u) m
    · rw [hf1]
      exact catFunctor_eq_map (η'.naturality (b₁ := ⟨b₁, h₁⟩) (b₂ := ⟨b₂, h₂⟩) u) m
  -- Cast-free glued objects parameterized by m : Bool
  let EobjM (b : B.Obj) : Bool → SmallGpd
    | true => X.obj b
    | false => PathGpd (Y.obj b)
  let DobjM (b : B.Obj) : Bool → SmallGpd
    | true => X.obj b
    | false => Y.obj b
  let EmapM {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂) :
      (m₁ m₂ : Bool) → S.mem b₁ = m₁ → S.mem b₂ = m₂ →
      GpdFunctor (EobjM b₁ m₁) (EobjM b₂ m₂)
    | true, true, _, _ => X.map u
    | true, false, h₁, _ => CatFunctor.comp (pathMap (Y.map u)) (θPath b₁ h₁)
    | false, true, h₁, h₂ => False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
    | false, false, _, _ => pathMap (Y.map u)
  let DmapM {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂) :
      (m₁ m₂ : Bool) → S.mem b₁ = m₁ → S.mem b₂ = m₂ →
      GpdFunctor (DobjM b₁ m₁) (DobjM b₂ m₂)
    | true, true, _, _ => X.map u
    | true, false, _, _ => CatFunctor.comp (Y.map u) (η.app b₁)
    | false, true, h₁, h₂ => False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
    | false, false, _, _ => Y.map u
  let E_glue : GpdDiagram B := {
    obj := fun b => EobjM b (S.mem b)
    map := fun {b₁ b₂} u => EmapM u (S.mem b₁) (S.mem b₂) rfl rfl
    map_id := fun b => by
      have hgen : ∀ (m : Bool) (hm : S.mem b = m),
          EmapM (B.id b) m m hm hm = CatFunctor.id (EobjM b m).toCat := by
        intro m hm; cases m
        · dsimp only [EmapM, EobjM]; rw [Y.map_id, pathMap_id]
        · dsimp only [EmapM, EobjM]; exact X.map_id b
      exact hgen (S.mem b) rfl
    map_comp := fun {b₁ b₂ b₃} v u => by
      have hgen : ∀ (m₁ m₂ m₃ : Bool)
          (h₁ : S.mem b₁ = m₁) (h₂ : S.mem b₂ = m₂) (h₃ : S.mem b₃ = m₃),
          EmapM (B.comp v u) m₁ m₃ h₁ h₃ =
          CatFunctor.comp (EmapM v m₂ m₃ h₂ h₃) (EmapM u m₁ m₂ h₁ h₂) := by
        intro m₁ m₂ m₃ h₁ h₂ h₃
        cases m₁ <;> cases m₂ <;> cases m₃
        · dsimp only [EmapM]; rw [Y.map_comp, pathMap_comp]
        · exact False.elim (Bool.false_ne_true (h₂.symm.trans (S.closed v h₃)))
        · exact False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
        · exact False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
        · dsimp only [EmapM]; rw [Y.map_comp, pathMap_comp]; rfl
        · exact False.elim (Bool.false_ne_true (h₂.symm.trans (S.closed v h₃)))
        · dsimp only [EmapM]
          rw [Y.map_comp, pathMap_comp]
          calc CatFunctor.comp (CatFunctor.comp (pathMap (Y.map v)) (pathMap (Y.map u))) (θPath b₁ h₁)
              = CatFunctor.comp (pathMap (Y.map v)) (CatFunctor.comp (pathMap (Y.map u)) (θPath b₁ h₁)) := rfl
            _ = CatFunctor.comp (pathMap (Y.map v)) (CatFunctor.comp (θPath b₂ h₂) (X.map u)) := by
                  rw [hθPath_nat u h₁ h₂]
            _ = CatFunctor.comp (CatFunctor.comp (pathMap (Y.map v)) (θPath b₂ h₂)) (X.map u) := rfl
        · dsimp only [EmapM]; exact X.map_comp v u
      exact hgen (S.mem b₁) (S.mem b₂) (S.mem b₃) rfl rfl rfl
  }
  let D_glue : GpdDiagram B := {
    obj := fun b => DobjM b (S.mem b)
    map := fun {b₁ b₂} u => DmapM u (S.mem b₁) (S.mem b₂) rfl rfl
    map_id := fun b => by
      have hgen : ∀ (m : Bool) (hm : S.mem b = m),
          DmapM (B.id b) m m hm hm = CatFunctor.id (DobjM b m).toCat := by
        intro m hm; cases m
        · dsimp only [DmapM, DobjM]; exact Y.map_id b
        · dsimp only [DmapM, DobjM]; exact X.map_id b
      exact hgen (S.mem b) rfl
    map_comp := fun {b₁ b₂ b₃} v u => by
      have hgen : ∀ (m₁ m₂ m₃ : Bool)
          (h₁ : S.mem b₁ = m₁) (h₂ : S.mem b₂ = m₂) (h₃ : S.mem b₃ = m₃),
          DmapM (B.comp v u) m₁ m₃ h₁ h₃ =
          CatFunctor.comp (DmapM v m₂ m₃ h₂ h₃) (DmapM u m₁ m₂ h₁ h₂) := by
        intro m₁ m₂ m₃ h₁ h₂ h₃
        cases m₁ <;> cases m₂ <;> cases m₃
        · dsimp only [DmapM]; exact Y.map_comp v u
        · exact False.elim (Bool.false_ne_true (h₂.symm.trans (S.closed v h₃)))
        · exact False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
        · exact False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
        · dsimp only [DmapM]; rw [Y.map_comp]; rfl
        · exact False.elim (Bool.false_ne_true (h₂.symm.trans (S.closed v h₃)))
        · dsimp only [DmapM]
          rw [Y.map_comp]
          calc CatFunctor.comp (CatFunctor.comp (Y.map v) (Y.map u)) (η.app b₁)
              = CatFunctor.comp (Y.map v) (CatFunctor.comp (Y.map u) (η.app b₁)) := rfl
            _ = CatFunctor.comp (Y.map v) (CatFunctor.comp (η.app b₂) (X.map u)) := by
                  rw [η.naturality u]
            _ = CatFunctor.comp (CatFunctor.comp (Y.map v) (η.app b₂)) (X.map u) := rfl
        · dsimp only [DmapM]; exact X.map_comp v u
      exact hgen (S.mem b₁) (S.mem b₂) (S.mem b₃) rfl rfl rfl
  }
  let pAppM (b : B.Obj) : (m : Bool) → GpdFunctor (EobjM b m) (DobjM b m)
    | true => CatFunctor.id (X.obj b).toCat
    | false => pathEv0 (Y.obj b)
  let p_glue : DiagramNatTrans E_glue D_glue := {
    app := fun b => pAppM b (S.mem b)
    naturality := fun {b₁ b₂} u => by
      have hgen : ∀ (m₁ m₂ : Bool) (h₁ : S.mem b₁ = m₁) (h₂ : S.mem b₂ = m₂),
          CatFunctor.comp (DmapM u m₁ m₂ h₁ h₂) (pAppM b₁ m₁) =
          CatFunctor.comp (pAppM b₂ m₂) (EmapM u m₁ m₂ h₁ h₂) := by
        intro m₁ m₂ h₁ h₂
        cases m₁ <;> cases m₂
        · rfl
        · exact False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
        · dsimp only [DmapM, EmapM, pAppM]; rw [catFunctor_comp_id]; rfl
        · dsimp only [DmapM, EmapM, pAppM]; rw [catFunctor_comp_id, catFunctor_id_comp]
      exact hgen (S.mem b₁) (S.mem b₂) rfl rfl
  }
  have hp_glue : IsProjTrivFibration p_glue := by
    intro b
    have hgen : ∀ (m : Bool), IsTrivFibration (pAppM b m) := by
      intro m; cases m
      · exact pathEv0_isTrivFib (Y.obj b)
      · exact id_isTrivFib (X.obj b)
    exact hgen (S.mem b)
  let gAppM (b : B.Obj) : (m : Bool) → GpdFunctor (X.obj b) (DobjM b m)
    | true => CatFunctor.id (X.obj b).toCat
    | false => η.app b
  let g_glue : DiagramNatTrans X D_glue := {
    app := fun b => gAppM b (S.mem b)
    naturality := fun {b₁ b₂} u => by
      have hgen : ∀ (m₁ m₂ : Bool) (h₁ : S.mem b₁ = m₁) (h₂ : S.mem b₂ = m₂),
          CatFunctor.comp (DmapM u m₁ m₂ h₁ h₂) (gAppM b₁ m₁) =
          CatFunctor.comp (gAppM b₂ m₂) (X.map u) := by
        intro m₁ m₂ h₁ h₂
        cases m₁ <;> cases m₂
        · exact η.naturality u
        · exact False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
        · dsimp only [DmapM, gAppM]; rw [catFunctor_comp_id]; exact η.naturality u
        · dsimp only [DmapM, gAppM]; rw [catFunctor_comp_id, catFunctor_id_comp]
      exact hgen (S.mem b₁) (S.mem b₂) rfl rfl
  }
  -- Apply projective cofibrancy of X to lift g_glue along p_glue
  obtain ⟨ℓ, hℓ⟩ := hX E_glue D_glue p_glue hp_glue g_glue
  -- Extract the global path-valued functor F_path : X -> PathGpd(Y)
  let F_pathM (b : B.Obj) : (m : Bool) → S.mem b = m →
      GpdFunctor (X.obj b) (EobjM b m) → GpdFunctor (X.obj b) (PathGpd (Y.obj b))
    | true, h, _ => θPath b h
    | false, _, f => f
  let F_path (b : B.Obj) : GpdFunctor (X.obj b) (PathGpd (Y.obj b)) :=
    F_pathM b (S.mem b) rfl (ℓ.app b)
  have hF_ev0 : ∀ b : B.Obj, CatFunctor.comp (pathEv0 (Y.obj b)) (F_path b) = η.app b := by
    intro b
    have hgen : ∀ (m : Bool) (hm : S.mem b = m) (f : GpdFunctor (X.obj b) (EobjM b m)),
        CatFunctor.comp (pAppM b m) f = gAppM b m →
        CatFunctor.comp (pathEv0 (Y.obj b)) (F_pathM b m hm f) = η.app b := by
      intro m hm f hpf
      cases m
      · exact hpf
      · rfl
    exact hgen (S.mem b) rfl (ℓ.app b) (congrArg (fun α => α.app b) hℓ)
  have hF_nat : ∀ {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂),
      CatFunctor.comp (pathMap (Y.map u)) (F_path b₁) =
      CatFunctor.comp (F_path b₂) (X.map u) := by
    intro b₁ b₂ u
    have hgen : ∀ (m₁ m₂ : Bool) (h₁ : S.mem b₁ = m₁) (h₂ : S.mem b₂ = m₂)
        (f₁ : GpdFunctor (X.obj b₁) (EobjM b₁ m₁))
        (f₂ : GpdFunctor (X.obj b₂) (EobjM b₂ m₂)),
        CatFunctor.comp (pAppM b₁ m₁) f₁ = gAppM b₁ m₁ →
        CatFunctor.comp (EmapM u m₁ m₂ h₁ h₂) f₁ = CatFunctor.comp f₂ (X.map u) →
        CatFunctor.comp (pathMap (Y.map u)) (F_pathM b₁ m₁ h₁ f₁) =
        CatFunctor.comp (F_pathM b₂ m₂ h₂ f₂) (X.map u) := by
      intro m₁ m₂ h₁ h₂ f₁ f₂ hp1 hnat
      cases m₁ <;> cases m₂
      · exact hnat
      · exact False.elim (Bool.false_ne_true (h₁.symm.trans (S.closed u h₂)))
      · dsimp only [pAppM, gAppM] at hp1
        rw [catFunctor_id_comp] at hp1
        dsimp only [EmapM] at hnat
        rw [hp1, catFunctor_comp_id] at hnat
        exact hnat
      · exact hθPath_nat u h₁ h₂
    exact hgen (S.mem b₁) (S.mem b₂) rfl rfl (ℓ.app b₁) (ℓ.app b₂)
      (congrArg (fun α => α.app b₁) hℓ) (ℓ.naturality u)
  -- Build the lifted target η_tilde : X -> Y via pathEv1 ∘ F_path
  let η_tilde : DiagramNatTrans X Y := {
    app := fun b => CatFunctor.comp (pathEv1 (Y.obj b)) (F_path b)
    naturality := fun {b₁ b₂} u => by
      calc CatFunctor.comp (Y.map u) (CatFunctor.comp (pathEv1 (Y.obj b₁)) (F_path b₁))
          = CatFunctor.comp (pathEv1 (Y.obj b₂)) (CatFunctor.comp (pathMap (Y.map u)) (F_path b₁)) := rfl
        _ = CatFunctor.comp (pathEv1 (Y.obj b₂)) (CatFunctor.comp (F_path b₂) (X.map u)) := by
              rw [hF_nat u]
        _ = CatFunctor.comp (CatFunctor.comp (pathEv1 (Y.obj b₂)) (F_path b₂)) (X.map u) := rfl
  }
  -- Build the lifted modification θ_tilde : η -> η_tilde
  let θ_tilde : DiagramModif η η_tilde := {
    comp := fun b x =>
      homCast (congrFun (congrArg CatFunctor.obj (hF_ev0 b)) x) rfl ((F_path b).obj x).iso
    nat_gpd := fun b {x₁ x₂} m => by
      have hsrc : ∀ (F : GpdFunctor (X.obj b) (PathGpd (Y.obj b)))
          (G : GpdFunctor (X.obj b) (Y.obj b))
          (h : CatFunctor.comp (pathEv0 (Y.obj b)) F = G),
          (Y.obj b).toCat.comp
            (homCast (congrFun (congrArg CatFunctor.obj h) x₂) rfl (F.obj x₂).iso)
            (G.map m) =
          (Y.obj b).toCat.comp
            ((CatFunctor.comp (pathEv1 (Y.obj b)) F).map m)
            (homCast (congrFun (congrArg CatFunctor.obj h) x₁) rfl (F.obj x₁).iso) := by
        intro F G h
        cases h
        exact (F.map m).sq.symm
      exact hsrc (F_path b) (η.app b) (hF_ev0 b)
    nat_base := fun {b₁ b₂} u x => by
      have hgen : ∀ (F₁ : GpdFunctor (X.obj b₁) (PathGpd (Y.obj b₁)))
          (F₂ : GpdFunctor (X.obj b₂) (PathGpd (Y.obj b₂)))
          (G₁ : GpdFunctor (X.obj b₁) (Y.obj b₁))
          (G₂ : GpdFunctor (X.obj b₂) (Y.obj b₂))
          (hev₁ : CatFunctor.comp (pathEv0 (Y.obj b₁)) F₁ = G₁)
          (hev₂ : CatFunctor.comp (pathEv0 (Y.obj b₂)) F₂ = G₂)
          (hfn : CatFunctor.comp (pathMap (Y.map u)) F₁ = CatFunctor.comp F₂ (X.map u))
          (hη : CatFunctor.comp (Y.map u) G₁ = CatFunctor.comp G₂ (X.map u))
          (hηt : CatFunctor.comp (Y.map u) (CatFunctor.comp (pathEv1 (Y.obj b₁)) F₁) =
                 CatFunctor.comp (CatFunctor.comp (pathEv1 (Y.obj b₂)) F₂) (X.map u)),
          homCast (congrFun (congrArg CatFunctor.obj hη) x)
                  (congrFun (congrArg CatFunctor.obj hηt) x)
                  ((Y.map u).map (homCast (congrFun (congrArg CatFunctor.obj hev₁) x) rfl (F₁.obj x).iso)) =
          homCast (congrFun (congrArg CatFunctor.obj hev₂) ((X.map u).obj x)) rfl
                  (F₂.obj ((X.map u).obj x)).iso := by
        intro F₁ F₂ G₁ G₂ hev₁ hev₂ hfn hη hηt
        cases hev₁; cases hev₂
        have hobj : (CatFunctor.comp (pathMap (Y.map u)) F₁).obj x =
            (CatFunctor.comp F₂ (X.map u)).obj x :=
          congrFun (congrArg CatFunctor.obj hfn) x
        exact pathObj_eq_iso hobj
      exact hgen (F_path b₁) (F_path b₂) (η.app b₁) (η.app b₂)
        (hF_ev0 b₁) (hF_ev0 b₂) (hF_nat u) (η.naturality u) (η_tilde.naturality u)
  }
  have hF_in : ∀ (a : (FullSubcat S).Obj), F_path a.1 = θPath a.1 a.2 := by
    intro a
    have hgen : ∀ (m : Bool) (hm : S.mem a.1 = m) (h2 : m = true)
        (f : GpdFunctor (X.obj a.1) (EobjM a.1 m)),
        F_pathM a.1 m hm f = θPath a.1 (hm.trans h2) := by
      intro m hm h2 f; cases h2; rfl
    exact hgen (S.mem a.1) rfl a.2 (ℓ.app a.1)
  have hres_obj : restrictNatTrans (sieveIncl S) η_tilde = η' := by
    apply diagramNatTrans_ext
    intro a
    change CatFunctor.comp (pathEv1 (Y.obj a.1)) (F_path a.1) = η'.app a
    rw [hF_in a]
    exact catFunctor_ext (fun _ => rfl) (fun _ => rfl)
  refine ⟨η_tilde, hres_obj, θ_tilde, ?_⟩
  apply diagramModif_ext
  intro a x
  have hcast_comp : ∀ {η₁ η₂ η₂' : DiagramNatTrans (restrictDiagram (sieveIncl S) X)
      (restrictDiagram (sieveIncl S) Y)} (h : η₂ = η₂') (w : DiagramModif η₁ η₂),
      (homCast (C := (MappingGpd (restrictDiagram (sieveIncl S) X) (restrictDiagram (sieveIncl S) Y)).toCat)
        rfl h w).comp a x =
      homCast rfl (congrFun (congrArg (fun α => (α.app a).obj) h) x) (w.comp a x) := by
    intro η₁ η₂ η₂' h w; cases h; rfl
  refine Eq.trans (hcast_comp hres_obj ((restrictMap (sieveIncl S) X Y).map θ_tilde)) ?_
  change homCast rfl (congrFun (congrArg (fun α => (α.app a).obj) hres_obj) x)
      (homCast (congrFun (congrArg CatFunctor.obj (hF_ev0 a.1)) x) rfl ((F_path a.1).obj x).iso) =
    θ.comp a x
  refine Eq.trans (homCast_trans _ _ _ _ _) ?_
  have hgen : ∀ (F : GpdFunctor (X.obj a.1) (PathGpd (Y.obj a.1)))
      (hF : F = θPath a.1 a.2)
      (h0 : (F.obj x).src = (η.app a.1).obj x)
      (h1 : (F.obj x).dst = (η'.app a).obj x),
      homCast h0 h1 (F.obj x).iso = θ.comp a x := by
    intro F hF h0 h1; cases hF; rfl
  exact hgen (F_path a.1) (hF_in a) _ _

private theorem part3 (B : SmallCat) (S : DecidableSieve B) :
    IsFolkCofibration (sieveIncl S) ∧
    ∀ (X Y : GpdDiagram B),
      IsProjCofibrant X →
      IsIsofibration (restrictMap (sieveIncl S) X Y) :=
  ⟨fun _ _ h => Subtype.ext h, fun X Y hX => fullSieve_isIsofib S X Y hX⟩

/-! ### Part 4: Non-Degenerate Positive Witness -/

/-- Proper non-empty decidable full sieve {false} inside ArrowCat = (false -> true). -/
private def falseSieve : DecidableSieve ArrowCat where
  mem := fun b =>
    match b with
    | false => true
    | true => false
  closed := fun {b₁ b₂} u h₂ => by
    cases u with
    | id b => exact h₂
    | arr => exact False.elim (Bool.false_ne_true h₂)

private theorem part4 :
    ∃ (B : SmallCat) (S : DecidableSieve B) (X Y : GpdDiagram B),
      (∃ b₁ b₂ : B.Obj, S.mem b₁ = true ∧ S.mem b₂ = false) ∧
      IsFolkCofibration (sieveIncl S) ∧
      IsProjCofibrant X ∧
      IsProjCofibrant Y ∧
      (∃ η₁ η₂ : DiagramNatTrans X Y, η₁ ≠ η₂) ∧
      IsIsofibration (restrictMap (sieveIncl S) X Y) :=
  ⟨ArrowCat, falseSieve, X_rep, Y_const,
    ⟨false, true, rfl, rfl⟩,
    (part3 ArrowCat falseSieve).1,
    X_rep_isProjCofibrant,
    Y_const_isProjCofibrant,
    ⟨etaConst false, etaConst true, etaConst_ne⟩,
    (part3 ArrowCat falseSieve).2 X_rep Y_const X_rep_isProjCofibrant⟩

end OMA.P_mo_299115

theorem OMA.solution : type_of% @OMA.S_mo_299115.main :=
  ⟨OMA.P_mo_299115.part1,
   OMA.P_mo_299115.part2,
   OMA.P_mo_299115.part3,
   OMA.P_mo_299115.part4⟩
