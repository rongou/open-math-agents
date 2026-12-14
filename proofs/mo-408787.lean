import OMAStatements.S_mo_408787

namespace OMA.P_mo_408787

open OMA.S_mo_408787

/-! ### Part 0: Constructive Helpers & Universal Property of CoendGpd -/

private def homCast {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (u : C.Hom a₁ b₁) : C.Hom a₂ b₂ :=
  ha ▸ hb ▸ u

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

private lemma catFunctor_eq_map {A B : SmallCat} {F G : CatFunctor A B}
    (h : F = G) {a b : A.Obj} (u : A.Hom a b) :
    homCast (congrFun (congrArg CatFunctor.obj h) a) (congrFun (congrArg CatFunctor.obj h) b) (F.map u) =
    G.map u := by
  cases h; rfl

private lemma catFunctor_id_comp {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp (CatFunctor.id B) F = F :=
  catFunctor_ext (fun _ => rfl) (fun _ => rfl)

private lemma catFunctor_comp_id {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp F (CatFunctor.id A) = F :=
  catFunctor_ext (fun _ => rfl) (fun _ => rfl)

private lemma diagramNatTrans_ext {B : SmallCat} {X Y : GpdDiagram B}
    {α β : DiagramNatTrans X Y} (h : ∀ b, α.app b = β.app b) : α = β := by
  cases α; cases β
  simp only [DiagramNatTrans.mk.injEq]
  funext b
  exact h b

private lemma gpd_cancel_left {G : SmallGpd} {a b c : G.toCat.Obj}
    (w : G.toCat.Hom b c) (u v : G.toCat.Hom a b)
    (h : G.toCat.comp w u = G.toCat.comp w v) : u = v := by
  have h1 := congrArg (G.toCat.comp (G.inv w)) h
  rw [← G.toCat.comp_assoc, ← G.toCat.comp_assoc, G.inv_comp,
      G.toCat.id_comp, G.toCat.id_comp] at h1
  exact h1

private lemma gpd_cancel_right {G : SmallGpd} {a b c : G.toCat.Obj}
    (w : G.toCat.Hom a b) (u v : G.toCat.Hom b c)
    (h : G.toCat.comp u w = G.toCat.comp v w) : u = v := by
  have h1 := congrArg (fun z => G.toCat.comp z (G.inv w)) h
  rw [G.toCat.comp_assoc, G.toCat.comp_assoc, G.comp_inv,
      G.toCat.comp_id, G.toCat.comp_id] at h1
  exact h1

/-- Universal property of CoendGpd: any dinatural family of functors
    X(i) x D(i) -> H induces a groupoid functor CoendGpd X D -> H. -/
private def coendEvalPath {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    {H : SmallGpd}
    (fObj : (i : I.Obj) → (X.obj i).toCat.Obj → (D.obj i).toCat.Obj → H.toCat.Obj)
    (fMap : (i : I.Obj) → {x₁ x₂ : (X.obj i).toCat.Obj} → (X.obj i).toCat.Hom x₁ x₂ →
      {d₁ d₂ : (D.obj i).toCat.Obj} → (D.obj i).toCat.Hom d₁ d₂ →
      H.toCat.Hom (fObj i x₁ d₁) (fObj i x₂ d₂))
    (hstep_obj : ∀ {i j : I.Obj} (u : I.Hom i j) (x : (X.obj i).toCat.Obj)
      (d : (D.obj j).toCat.Obj), fObj i x ((D.map u).obj d) = fObj j ((X.map u).obj x) d) :
    {a b : CoendObj X D} → CoendPath X D a b →
      H.toCat.Hom
        (Quotient.lift (fun p => fObj p.1 p.2.1 p.2.2) (fun _ _ hpq => by
          induction hpq with
          | refl _ => rfl
          | symm _ ih => exact ih.symm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          | step u x d => exact hstep_obj u x d) a)
        (Quotient.lift (fun p => fObj p.1 p.2.1 p.2.2) (fun _ _ hpq => by
          induction hpq with
          | refl _ => rfl
          | symm _ ih => exact ih.symm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          | step u x d => exact hstep_obj u x d) b)
  | _, _, .nil a => H.toCat.id _
  | _, _, .cons i mx md h1 h2 rest =>
      H.toCat.comp (coendEvalPath fObj fMap hstep_obj rest)
        (homCast (congrArg _ h1.symm) (congrArg _ h2.symm) (fMap i mx md))

private def coendLift {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I))
    (H : SmallGpd)
    (fObj : (i : I.Obj) → (X.obj i).toCat.Obj → (D.obj i).toCat.Obj → H.toCat.Obj)
    (fMap : (i : I.Obj) → {x₁ x₂ : (X.obj i).toCat.Obj} → (X.obj i).toCat.Hom x₁ x₂ →
      {d₁ d₂ : (D.obj i).toCat.Obj} → (D.obj i).toCat.Hom d₁ d₂ →
      H.toCat.Hom (fObj i x₁ d₁) (fObj i x₂ d₂))
    (hstep_obj : ∀ {i j : I.Obj} (u : I.Hom i j) (x : (X.obj i).toCat.Obj)
      (d : (D.obj j).toCat.Obj), fObj i x ((D.map u).obj d) = fObj j ((X.map u).obj x) d)
    (hmap_id : ∀ (i : I.Obj) (x : (X.obj i).toCat.Obj) (d : (D.obj i).toCat.Obj),
      fMap i ((X.obj i).toCat.id x) ((D.obj i).toCat.id d) = H.toCat.id (fObj i x d))
    (hmap_comp : ∀ (i : I.Obj) {x₁ x₂ x₃ : (X.obj i).toCat.Obj}
      (mx₁ : (X.obj i).toCat.Hom x₁ x₂) (mx₂ : (X.obj i).toCat.Hom x₂ x₃)
      {d₁ d₂ d₃ : (D.obj i).toCat.Obj}
      (md₁ : (D.obj i).toCat.Hom d₁ d₂) (md₂ : (D.obj i).toCat.Hom d₂ d₃),
      fMap i ((X.obj i).toCat.comp mx₂ mx₁) ((D.obj i).toCat.comp md₂ md₁) =
      H.toCat.comp (fMap i mx₂ md₂) (fMap i mx₁ md₁))
    (hstep_map : ∀ {i j : I.Obj} (u : I.Hom i j)
      {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
      {d₁ d₂ : (D.obj j).toCat.Obj} (md : (D.obj j).toCat.Hom d₁ d₂),
      homCast (hstep_obj u x₁ d₁) (hstep_obj u x₂ d₂) (fMap i mx ((D.map u).map md)) =
      fMap j ((X.map u).map mx) md) :
    GpdFunctor (CoendGpd X D) H where
  obj := Quotient.lift (fun p => fObj p.1 p.2.1 p.2.2) (fun _ _ hpq => by
    induction hpq with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | step u x d => exact hstep_obj u x d)
  map := fun u => Quotient.liftOn u (coendEvalPath fObj fMap hstep_obj) (fun _ _ hpq => by
    have heval_append : ∀ {a b c : CoendObj X D} (p : CoendPath X D a b) (q : CoendPath X D b c),
        coendEvalPath fObj fMap hstep_obj (p.append q) =
        H.toCat.comp (coendEvalPath fObj fMap hstep_obj q) (coendEvalPath fObj fMap hstep_obj p) := by
      intro a b c p q
      induction p with
      | nil _ => exact (H.toCat.comp_id _).symm
      | cons i mx md h1 h2 rest ih =>
        change H.toCat.comp (coendEvalPath fObj fMap hstep_obj (rest.append q)) _ =
          H.toCat.comp (coendEvalPath fObj fMap hstep_obj q)
            (H.toCat.comp (coendEvalPath fObj fMap hstep_obj rest) _)
        rw [ih, H.toCat.comp_assoc]
    clear u
    induction hpq with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congr_append _ _ ih₁ ih₂ => rw [heval_append, heval_append, ih₁, ih₂]
    | id_gen i x d =>
      change H.toCat.comp (H.toCat.id _) (fMap i ((X.obj i).toCat.id x) ((D.obj i).toCat.id d)) =
        H.toCat.id _
      rw [H.toCat.id_comp, hmap_id]
    | comp_gen i mx₁ mx₂ md₁ md₂ =>
      change H.toCat.comp (H.toCat.comp (H.toCat.id _) (fMap i mx₂ md₂)) (fMap i mx₁ md₁) =
        H.toCat.comp (H.toCat.id _)
          (fMap i ((X.obj i).toCat.comp mx₂ mx₁) ((D.obj i).toCat.comp md₂ md₁))
      rw [H.toCat.id_comp, H.toCat.id_comp, hmap_comp]
    | dinat_gen u mx md =>
      change H.toCat.comp (H.toCat.id _) (fMap _ mx ((D.map u).map md)) =
        H.toCat.comp (H.toCat.id _) (homCast _ _ (fMap _ ((X.map u).map mx) md))
      rw [H.toCat.id_comp, H.toCat.id_comp]
      have h := hstep_map u mx md
      exact ((homCast_rfl (C := H.toCat) _).symm.trans
        (homCast_trans (C := H.toCat) _ _ _ _ _).symm).trans
        (congrArg (homCast (C := H.toCat) _ _) h))
  map_id := fun _ => rfl
  map_comp := fun v u =>
    Quotient.inductionOn₂ u v (fun p q => by
      clear u v
      change coendEvalPath fObj fMap hstep_obj (p.append q) =
        H.toCat.comp (coendEvalPath fObj fMap hstep_obj q) (coendEvalPath fObj fMap hstep_obj p)
      induction p with
      | nil _ => exact (H.toCat.comp_id _).symm
      | cons i mx md h1 h2 rest ih =>
        change H.toCat.comp (coendEvalPath fObj fMap hstep_obj (rest.append q)) _ =
          H.toCat.comp (coendEvalPath fObj fMap hstep_obj q)
            (H.toCat.comp (coendEvalPath fObj fMap hstep_obj rest) _)
        rw [ih, H.toCat.comp_assoc])

/-- Single-step morphism in CoendGpd X D. -/
private def coendStep {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    (i : I.Obj) {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
    {d₁ d₂ : (D.obj i).toCat.Obj} (md : (D.obj i).toCat.Hom d₁ d₂) :
    (CoendGpd X D).toCat.Hom
      (Quotient.mk (coendObjSetoid X D) ⟨i, (x₁, d₁)⟩)
      (Quotient.mk (coendObjSetoid X D) ⟨i, (x₂, d₂)⟩) :=
  Quotient.mk _ (.cons i mx md rfl rfl (.nil _))

private lemma coendLift_step {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I))
    (H : SmallGpd) fObj fMap hstep_obj hmap_id hmap_comp hstep_map
    (i : I.Obj) {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
    {d₁ d₂ : (D.obj i).toCat.Obj} (md : (D.obj i).toCat.Hom d₁ d₂) :
    (coendLift X D H fObj fMap hstep_obj hmap_id hmap_comp hstep_map).map (coendStep i mx md) =
    fMap i mx md :=
  H.toCat.id_comp (fMap i mx md)

private lemma coendStep_id {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    (i : I.Obj) (x : (X.obj i).toCat.Obj) (d : (D.obj i).toCat.Obj) :
    coendStep (X := X) (D := D) i ((X.obj i).toCat.id x) ((D.obj i).toCat.id d) =
    (CoendGpd X D).toCat.id (Quotient.mk (coendObjSetoid X D) ⟨i, (x, d)⟩) :=
  Quotient.sound (CoendHomRel.id_gen i x d)

private lemma coendStep_comp {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    (i : I.Obj) {x₁ x₂ x₃ : (X.obj i).toCat.Obj}
    (mx₁ : (X.obj i).toCat.Hom x₁ x₂) (mx₂ : (X.obj i).toCat.Hom x₂ x₃)
    {d₁ d₂ d₃ : (D.obj i).toCat.Obj}
    (md₁ : (D.obj i).toCat.Hom d₁ d₂) (md₂ : (D.obj i).toCat.Hom d₂ d₃) :
    (CoendGpd X D).toCat.comp (coendStep (X := X) (D := D) i mx₂ md₂)
      (coendStep (X := X) (D := D) i mx₁ md₁) =
    coendStep (X := X) (D := D) i ((X.obj i).toCat.comp mx₂ mx₁) ((D.obj i).toCat.comp md₂ md₁) :=
  Quotient.sound (CoendHomRel.comp_gen i mx₁ mx₂ md₁ md₂)

private lemma coendStep_dinat {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    {i j : I.Obj} (u : I.Hom i j)
    {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
    {d₁ d₂ : (D.obj j).toCat.Obj} (md : (D.obj j).toCat.Hom d₁ d₂) :
    homCast (C := (CoendGpd X D).toCat)
      (Quotient.sound (CoendObjEqv.step u x₁ d₁))
      (Quotient.sound (CoendObjEqv.step u x₂ d₂))
      (coendStep (X := X) (D := D) i mx ((D.map u).map md)) =
    coendStep (X := X) (D := D) j ((X.map u).map mx) md := by
  have h : Quotient.mk (coendHomSetoid X D _ _)
      (.cons i mx ((D.map u).map md) rfl rfl (.nil _)) =
      Quotient.mk (coendHomSetoid X D _ _)
      (.cons j ((X.map u).map mx) md
        (Quotient.sound (CoendObjEqv.step u x₁ d₁))
        (Quotient.sound (CoendObjEqv.step u x₂ d₂))
        (.nil _)) :=
    Quotient.sound (CoendHomRel.dinat_gen u mx md)
  have hcast : ∀ {a b : CoendObj X D} (h1 : a = Quotient.mk (coendObjSetoid X D) ⟨j, ((X.map u).obj x₁, d₁)⟩)
      (h2 : b = Quotient.mk (coendObjSetoid X D) ⟨j, ((X.map u).obj x₂, d₂)⟩),
      homCast (C := (CoendGpd X D).toCat) h1 h2
        (Quotient.mk (coendHomSetoid X D a b) (.cons j ((X.map u).map mx) md h1 h2 (.nil _))) =
      coendStep (X := X) (D := D) j ((X.map u).map mx) md := by
    intro a b h1 h2; cases h1; cases h2; rfl
  exact (congrArg (homCast (C := (CoendGpd X D).toCat) _ _) h).trans (hcast _ _)

/-! ### Part 1: Necessity (Co-Yoneda Criterion) -/

/-- Co-Yoneda functor: int^j I(i0, j) x D(j) -> D(i0). -/
private def coYonedaTo (I : SmallCat) (D : GpdDiagram (opCat I)) (i₀ : I.Obj) :
    GpdFunctor (CoendGpd (repDiagram I i₀) D) (D.obj i₀) :=
  coendLift (repDiagram I i₀) D (D.obj i₀)
    (fun _ u d => (D.map u).obj d)
    (fun j {u₁ u₂} hu {d₁ d₂} md =>
      homCast (congrArg (fun w => (D.map w).obj d₁) hu.down.symm) rfl ((D.map u₂).map md))
    (fun {j₁ j₂} v u d => by
      have hc : D.map (I.comp v u) = CatFunctor.comp (D.map u) (D.map v) := D.map_comp u v
      exact (congrFun (congrArg CatFunctor.obj hc) d).symm)
    (fun j u d => by
      change (D.map u).map ((D.obj j).toCat.id d) = (D.obj i₀).toCat.id ((D.map u).obj d)
      exact (D.map u).map_id d)
    (fun j {u₁ u₂ u₃} hu₁ hu₂ {d₁ d₂ d₃} md₁ md₂ => by
      cases hu₁ with | up h1 => cases hu₂ with | up h2 =>
      subst h1; subst h2
      exact (D.map u₁).map_comp md₂ md₁)
    (fun {j₁ j₂} v {u₁ u₂} hu {d₁ d₂} md => by
      cases hu with | up h =>
      subst h
      have hc : D.map (I.comp v u₁) = CatFunctor.comp (D.map u₁) (D.map v) := D.map_comp u₁ v
      have hmap := catFunctor_eq_map hc.symm md
      exact hmap)

/-- Co-Yoneda inverse functor: D(i0) -> int^j I(i0, j) x D(j). -/
private def coYonedaFrom (I : SmallCat) (D : GpdDiagram (opCat I)) (i₀ : I.Obj) :
    GpdFunctor (D.obj i₀) (CoendGpd (repDiagram I i₀) D) where
  obj := fun d => Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨i₀, (I.id i₀, d)⟩
  map := fun md => coendStep (X := repDiagram I i₀) (D := D) i₀ (x₁ := I.id i₀) (x₂ := I.id i₀) ⟨rfl⟩ md
  map_id := fun d => coendStep_id (X := repDiagram I i₀) (D := D) i₀ (I.id i₀) d
  map_comp := fun md₂ md₁ => (coendStep_comp (X := repDiagram I i₀) (D := D) i₀ (x₁ := I.id i₀) (x₂ := I.id i₀) (x₃ := I.id i₀) ⟨rfl⟩ ⟨rfl⟩ md₁ md₂).symm

private lemma coYoneda_isWeakEquiv (I : SmallCat) (D : GpdDiagram (opCat I)) (i₀ : I.Obj) :
    IsWeakEquivGpd (coYonedaTo I D i₀) := by
  let Φ := coYonedaTo I D i₀
  let Ψ := coYonedaFrom I D i₀
  have hΦΨ_obj : ∀ d : (D.obj i₀).toCat.Obj, Φ.obj (Ψ.obj d) = d := fun d => by
    change (D.map (I.id i₀)).obj d = d
    exact congrFun (congrArg CatFunctor.obj (D.map_id i₀)) d
  have hΦΨ_map : ∀ {d₁ d₂ : (D.obj i₀).toCat.Obj} (md : (D.obj i₀).toCat.Hom d₁ d₂),
      homCast (hΦΨ_obj d₁) (hΦΨ_obj d₂) (Φ.map (Ψ.map md)) = md := by
    intro d₁ d₂ md
    change homCast (C := (D.obj i₀).toCat) (hΦΨ_obj d₁) (hΦΨ_obj d₂)
      ((D.obj i₀).toCat.comp ((D.obj i₀).toCat.id ((D.map (I.id i₀)).obj d₂)) ((D.map (I.id i₀)).map md)) = md
    exact (congrArg (homCast (C := (D.obj i₀).toCat) (hΦΨ_obj d₁) (hΦΨ_obj d₂))
      ((D.obj i₀).toCat.id_comp ((D.map (I.id i₀)).map md))).trans
      (catFunctor_eq_map (D.map_id i₀) md)
  have hΨΦ_obj : ∀ a : CoendObj (repDiagram I i₀) D, Ψ.obj (Φ.obj a) = a := fun a =>
    Quotient.inductionOn a (fun p => by
      rcases p with ⟨j, ⟨u, d⟩⟩
      change Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨i₀, (I.id i₀, (D.map u).obj d)⟩ =
        Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u, d)⟩
      have hs := Quotient.sound (s := coendObjSetoid (repDiagram I i₀) D)
        (CoendObjEqv.step u (I.id i₀) d)
      have hid : ((repDiagram I i₀).map u).obj (I.id i₀) = u := I.comp_id u
      rw [hs, hid])
  have hΨΦ_map : ∀ {a b : CoendObj (repDiagram I i₀) D}
      (w : (CoendGpd (repDiagram I i₀) D).toCat.Hom a b),
      homCast (C := (CoendGpd (repDiagram I i₀) D).toCat) (hΨΦ_obj a) (hΨΦ_obj b)
        (Ψ.map (Φ.map w)) = w := by
    intro a b w
    refine Quotient.inductionOn w (fun p => ?_)
    clear w
    induction p with
    | nil a =>
      change homCast (C := (CoendGpd (repDiagram I i₀) D).toCat) (hΨΦ_obj a) (hΨΦ_obj a)
          (Ψ.map (Φ.map ((CoendGpd (repDiagram I i₀) D).toCat.id a))) =
        (CoendGpd (repDiagram I i₀) D).toCat.id a
      exact (congrArg (homCast (C := (CoendGpd (repDiagram I i₀) D).toCat) (hΨΦ_obj a) (hΨΦ_obj a))
        ((congrArg Ψ.map (Φ.map_id a)).trans (Ψ.map_id (Φ.obj a)))).trans
        (homCast_id (C := (CoendGpd (repDiagram I i₀) D).toCat) (hΨΦ_obj a))
    | cons j hu md h1 h2 rest ih =>
      have hdecomp : Quotient.mk (coendHomSetoid (repDiagram I i₀) D _ _)
          (CoendPath.cons j hu md h1 h2 rest) =
          (CoendGpd (repDiagram I i₀) D).toCat.comp
            (Quotient.mk _ rest)
            (Quotient.mk _ (CoendPath.cons j hu md h1 h2 (.nil _))) := rfl
      have hfc := Φ.map_comp
        (Quotient.mk (coendHomSetoid (repDiagram I i₀) D _ _) rest)
        (Quotient.mk (coendHomSetoid (repDiagram I i₀) D _ _) (CoendPath.cons j hu md h1 h2 (.nil _)))
      have hgc := Ψ.map_comp
        (Φ.map (Quotient.mk (coendHomSetoid (repDiagram I i₀) D _ _) rest))
        (Φ.map (Quotient.mk (coendHomSetoid (repDiagram I i₀) D _ _) (CoendPath.cons j hu md h1 h2 (.nil _))))
      rw [hdecomp]
      refine (congrArg (homCast (C := (CoendGpd (repDiagram I i₀) D).toCat) _ _)
        ((congrArg Ψ.map hfc).trans hgc)).trans
        ((homCast_comp (C := (CoendGpd (repDiagram I i₀) D).toCat) _ (hΨΦ_obj _) _ _ _).trans
          (congrArg₂ (CoendGpd (repDiagram I i₀) D).toCat.comp ih ?_))
      cases h1; cases h2
      rename_i _ u₁ u₂ d₁ d₂
      cases hu with | up h =>
      subst h
      change homCast (C := (CoendGpd (repDiagram I i₀) D).toCat)
          (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₁)⟩))
          (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₂)⟩))
          (Ψ.map ((D.obj i₀).toCat.comp ((D.obj i₀).toCat.id ((D.map u₁).obj d₂)) ((D.map u₁).map md))) =
        coendStep (X := repDiagram I i₀) (D := D) j (x₁ := u₁) (x₂ := u₁) ⟨rfl⟩ md
      refine (congrArg (homCast (C := (CoendGpd (repDiagram I i₀) D).toCat)
          (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₁)⟩))
          (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₂)⟩)))
        (congrArg Ψ.map ((D.obj i₀).toCat.id_comp ((D.map u₁).map md)))).trans ?_
      change homCast (C := (CoendGpd (repDiagram I i₀) D).toCat)
          (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₁)⟩))
          (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₂)⟩))
          (coendStep (X := repDiagram I i₀) (D := D) i₀ (x₁ := I.id i₀) (x₂ := I.id i₀) ⟨rfl⟩ ((D.map u₁).map md)) =
        coendStep (X := repDiagram I i₀) (D := D) j (x₁ := u₁) (x₂ := u₁) ⟨rfl⟩ md
      have hdin := coendStep_dinat (X := repDiagram I i₀) (D := D) u₁ (⟨rfl⟩ : (DiscreteGpd _).toCat.Hom (I.id i₀) (I.id i₀)) md
      have hid : ((repDiagram I i₀).map u₁).obj (I.id i₀) = u₁ := I.comp_id u₁
      have hgen : ∀ (u' : I.Hom i₀ j) (hu' : u' = u₁)
          (h1' : Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨i₀, (I.id i₀, (D.map u₁).obj d₁)⟩ =
                 Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u', d₁)⟩)
          (h2' : Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨i₀, (I.id i₀, (D.map u₁).obj d₂)⟩ =
                 Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u', d₂)⟩),
          homCast (C := (CoendGpd (repDiagram I i₀) D).toCat) h1' h2'
            (coendStep (X := repDiagram I i₀) (D := D) i₀ (x₁ := I.id i₀) (x₂ := I.id i₀) ⟨rfl⟩ ((D.map u₁).map md)) =
          coendStep (X := repDiagram I i₀) (D := D) j (x₁ := u') (x₂ := u') ⟨rfl⟩ md →
          homCast (C := (CoendGpd (repDiagram I i₀) D).toCat)
            (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₁)⟩))
            (hΨΦ_obj (Quotient.mk (coendObjSetoid (repDiagram I i₀) D) ⟨j, (u₁, d₂)⟩))
            (coendStep (X := repDiagram I i₀) (D := D) i₀ (x₁ := I.id i₀) (x₂ := I.id i₀) ⟨rfl⟩ ((D.map u₁).map md)) =
          coendStep (X := repDiagram I i₀) (D := D) j (x₁ := u₁) (x₂ := u₁) ⟨rfl⟩ md := by
        intro u' hu' h1' h2' heq
        subst hu'
        exact heq
      exact hgen (((repDiagram I i₀).map u₁).obj (I.id i₀)) hid _ _ hdin
  exact {
    essSurj := fun d => ⟨Ψ.obj d, ⟨homCast (hΦΨ_obj d).symm rfl ((D.obj i₀).toCat.id d)⟩⟩
    full := fun a b u => by
      refine ⟨homCast (C := (CoendGpd _ _).toCat) (hΨΦ_obj a) (hΨΦ_obj b) (Ψ.map u), ?_⟩
      rw [homCast_map Φ]
      have h1 : homCast (hΦΨ_obj (Φ.obj a)) (hΦΨ_obj (Φ.obj b)) (Φ.map (Ψ.map u)) = u :=
        hΦΨ_map u
      exact h1
    faithful := fun a b v₁ v₂ hv => by
      have h1 := hΨΦ_map v₁
      have h2 := hΨΦ_map v₂
      rw [hv] at h1
      exact h1.symm.trans h2
  }

private lemma contractible_of_weakEquiv {G H : SmallGpd} (F : GpdFunctor G H)
    (hF : IsWeakEquivGpd F) (hG : IsContractibleGpd G) : IsContractibleGpd H where
  inhab := by
    obtain ⟨x⟩ := hG.inhab
    exact ⟨F.obj x⟩
  hom_exists := fun y₁ y₂ => by
    obtain ⟨x₁, ⟨u₁⟩⟩ := hF.essSurj y₁
    obtain ⟨x₂, ⟨u₂⟩⟩ := hF.essSurj y₂
    obtain ⟨v⟩ := hG.hom_exists x₁ x₂
    exact ⟨H.toCat.comp u₂ (H.toCat.comp (F.map v) (H.inv u₁))⟩
  hom_unique := fun {y₁ y₂} w₁ w₂ => by
    obtain ⟨x₁, ⟨u₁⟩⟩ := hF.essSurj y₁
    obtain ⟨x₂, ⟨u₂⟩⟩ := hF.essSurj y₂
    let w₁' := H.toCat.comp (H.inv u₂) (H.toCat.comp w₁ u₁)
    let w₂' := H.toCat.comp (H.inv u₂) (H.toCat.comp w₂ u₁)
    obtain ⟨v₁, hv₁⟩ := hF.full x₁ x₂ w₁'
    obtain ⟨v₂, hv₂⟩ := hF.full x₁ x₂ w₂'
    have hveq : v₁ = v₂ := hG.hom_unique v₁ v₂
    have hweq : w₁' = w₂' := by rw [← hv₁, ← hv₂, hveq]
    have h1 := gpd_cancel_left (H.inv u₂) _ _ hweq
    exact gpd_cancel_right u₁ _ _ h1

private theorem part1 (I : SmallCat) (D : GpdDiagram (opCat I)) :
    (∀ i₀ : I.Obj, WeaklyEquivGpd (CoendGpd (repDiagram I i₀) D) (D.obj i₀)) ∧
    ((∀ i₀ : I.Obj, IsContractibleGpd (CoendGpd (repDiagram I i₀) D)) →
      IsObjContractible D) :=
  ⟨fun i₀ => ⟨coYonedaTo I D i₀, coYoneda_isWeakEquiv I D i₀⟩,
   fun h i₀ => contractible_of_weakEquiv (coYonedaTo I D i₀) (coYoneda_isWeakEquiv I D i₀) (h i₀)⟩

/-! ### Part 2: Sufficiency & Uniqueness (Projective Cofibrant Replacement Theorem) -/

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

private def ConstUnit (B : SmallCat) : GpdDiagram B where
  obj := fun _ => UnitGpd
  map := fun _ => CatFunctor.id UnitGpd.toCat
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def toConstUnit {B : SmallCat} (D : GpdDiagram B) : DiagramNatTrans D (ConstUnit B) where
  app := fun _ => {
    obj := fun _ => ()
    map := fun _ => ()
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  naturality := fun _ => rfl

private lemma toConstUnit_isProjTrivFib {B : SmallCat} (D : GpdDiagram B)
    (hD : IsObjContractible D) : IsProjTrivFibration (toConstUnit D) := by
  intro b
  exact {
    surjObj := fun _ => by
      obtain ⟨d⟩ := (hD b).inhab
      exact ⟨d, rfl⟩
    full := fun d₁ d₂ _ => by
      obtain ⟨m⟩ := (hD b).hom_exists d₁ d₂
      exact ⟨m, rfl⟩
    faithful := fun _ _ m₁ m₂ _ => (hD b).hom_unique m₁ m₂
  }

/-- Functoriality of CoendGpd X (-) in the right argument D. -/
private def coendMapRight {I : SmallCat} (X : GpdDiagram I)
    {D₁ D₂ : GpdDiagram (opCat I)} (f : DiagramNatTrans D₁ D₂) :
    GpdFunctor (CoendGpd X D₁) (CoendGpd X D₂) :=
  coendLift X D₁ (CoendGpd X D₂)
    (fun i x d => Quotient.mk (coendObjSetoid X D₂) ⟨i, (x, (f.app i).obj d)⟩)
    (fun i {x₁ x₂} mx {d₁ d₂} md => coendStep i mx ((f.app i).map md))
    (fun {i j} u x d => by
      have hnat : (f.app i).obj ((D₁.map u).obj d) = (D₂.map u).obj ((f.app j).obj d) :=
        (congrFun (congrArg CatFunctor.obj (f.naturality u)) d).symm
      rw [hnat]
      exact Quotient.sound (CoendObjEqv.step u x ((f.app j).obj d)))
    (fun i x d => by
      rw [(f.app i).map_id]
      exact coendStep_id i x ((f.app i).obj d))
    (fun i {x₁ x₂ x₃} mx₁ mx₂ {d₁ d₂ d₃} md₁ md₂ => by
      rw [(f.app i).map_comp]
      exact (coendStep_comp i mx₁ mx₂ ((f.app i).map md₁) ((f.app i).map md₂)).symm)
    (fun {i j} u {x₁ x₂} mx {d₁ d₂} md => by
      have hfn : CatFunctor.comp (D₂.map u) (f.app j) = CatFunctor.comp (f.app i) (D₁.map u) :=
        f.naturality u
      have hm := catFunctor_eq_map hfn.symm md
      have hstep : ∀ (d₁' d₂' : (D₂.obj i).toCat.Obj)
          (hd₁ : (f.app i).obj ((D₁.map u).obj d₁) = d₁')
          (hd₂ : (f.app i).obj ((D₁.map u).obj d₂) = d₂')
          (m : (D₂.obj i).toCat.Hom ((f.app i).obj ((D₁.map u).obj d₁))
                                    ((f.app i).obj ((D₁.map u).obj d₂))),
          homCast (C := (CoendGpd X D₂).toCat)
            (congrArg (fun d => Quotient.mk (coendObjSetoid X D₂) ⟨i, (x₁, d)⟩) hd₁)
            (congrArg (fun d => Quotient.mk (coendObjSetoid X D₂) ⟨i, (x₂, d)⟩) hd₂)
            (coendStep (X := X) (D := D₂) i mx m) =
          coendStep (X := X) (D := D₂) i mx (homCast hd₁ hd₂ m) := by
        intro d₁' d₂' hd₁ hd₂ m; cases hd₁; cases hd₂; rfl
      have hdin := coendStep_dinat (X := X) (D := D₂) u mx ((f.app j).map md)
      have hcomb := hstep ((D₂.map u).obj ((f.app j).obj d₁)) ((D₂.map u).obj ((f.app j).obj d₂))
        (congrFun (congrArg CatFunctor.obj hfn.symm) d₁)
        (congrFun (congrArg CatFunctor.obj hfn.symm) d₂)
        ((f.app i).map ((D₁.map u).map md))
      have hcomb2 := hcomb.trans (congrArg (coendStep (X := X) (D := D₂) i mx) hm)
      have hcomp2 := congrArg (homCast (C := (CoendGpd X D₂).toCat)
        (Quotient.sound (CoendObjEqv.step u x₁ ((f.app j).obj d₁)))
        (Quotient.sound (CoendObjEqv.step u x₂ ((f.app j).obj d₂)))) hcomb2
      exact (homCast_trans (C := (CoendGpd X D₂).toCat) _ _ _ _ _).symm.trans (hcomp2.trans hdin))

private lemma coendMapRight_comp {I : SmallCat} (X : GpdDiagram I)
    {D₁ D₂ D₃ : GpdDiagram (opCat I)} (g : DiagramNatTrans D₂ D₃) (f : DiagramNatTrans D₁ D₂) :
    coendMapRight X (DiagramNatTrans.comp g f) =
    CatFunctor.comp (coendMapRight X g) (coendMapRight X f) := by
  refine catFunctor_ext (fun a => Quotient.inductionOn a (fun _ => rfl)) (fun {a b} w => ?_)
  refine Quotient.inductionOn w (fun p => ?_)
  clear w
  induction p with
  | nil a =>
    have h1 := (coendMapRight X (DiagramNatTrans.comp g f)).map_id a
    have h2 := (CatFunctor.comp (coendMapRight X g) (coendMapRight X f)).map_id a
    change homCast _ _ ((coendMapRight X (DiagramNatTrans.comp g f)).map ((CoendGpd X D₁).toCat.id a)) =
      (CatFunctor.comp (coendMapRight X g) (coendMapRight X f)).map ((CoendGpd X D₁).toCat.id a)
    exact (congrArg (homCast (C := (CoendGpd X D₃).toCat) _ _) h1).trans
      ((homCast_id (C := (CoendGpd X D₃).toCat) _).trans h2.symm)
  | cons i mx md h1 h2 rest ih =>
    have hdecomp : Quotient.mk (coendHomSetoid X D₁ _ _) (CoendPath.cons i mx md h1 h2 rest) =
        (CoendGpd X D₁).toCat.comp (Quotient.mk _ rest)
          (Quotient.mk _ (CoendPath.cons i mx md h1 h2 (.nil _))) := rfl
    have hmc1 := (coendMapRight X (DiagramNatTrans.comp g f)).map_comp
      (Quotient.mk (coendHomSetoid X D₁ _ _) rest)
      (Quotient.mk (coendHomSetoid X D₁ _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))
    have hmc2 := (CatFunctor.comp (coendMapRight X g) (coendMapRight X f)).map_comp
      (Quotient.mk (coendHomSetoid X D₁ _ _) rest)
      (Quotient.mk (coendHomSetoid X D₁ _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))
    rw [hdecomp]
    refine (congrArg (homCast (C := (CoendGpd X D₃).toCat) _ _) hmc1).trans
      ((homCast_comp (C := (CoendGpd X D₃).toCat) _ _ _ _ _).trans
        ((congrArg₂ (CoendGpd X D₃).toCat.comp ih ?_).trans hmc2.symm))
    cases h1; cases h2
    change homCast (C := (CoendGpd X D₃).toCat) _ _
        ((CoendGpd X D₃).toCat.comp ((CoendGpd X D₃).toCat.id _) (coendStep (X := X) (D := D₃) i mx ((g.app i).map ((f.app i).map md)))) =
      (coendMapRight X g).map ((CoendGpd X D₂).toCat.comp ((CoendGpd X D₂).toCat.id _) (coendStep (X := X) (D := D₂) i mx ((f.app i).map md)))
    have hl := (homCast_rfl (C := (CoendGpd X D₃).toCat) _).trans
      ((CoendGpd X D₃).toCat.id_comp (coendStep (X := X) (D := D₃) i mx ((g.app i).map ((f.app i).map md))))
    have hr1 := congrArg (coendMapRight X g).map
      ((CoendGpd X D₂).toCat.id_comp (coendStep (X := X) (D := D₂) i mx ((f.app i).map md)))
    have hr2 : (coendMapRight X g).map (coendStep (X := X) (D := D₂) i mx ((f.app i).map md)) =
        coendStep (X := X) (D := D₃) i mx ((g.app i).map ((f.app i).map md)) :=
      (CoendGpd X D₃).toCat.id_comp (coendStep (X := X) (D := D₃) i mx ((g.app i).map ((f.app i).map md)))
    exact hl.trans (hr1.trans hr2).symm

/-- Canonical comparison morphism (coendMapRight X h)(a) -> a for an endomorphism h
    of an objectwise contractible diagram D. -/
private def IsCanonComp {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    (h : DiagramNatTrans D D) (a : CoendObj X D)
    (α : (CoendGpd X D).toCat.Hom ((coendMapRight X h).obj a) a) : Prop :=
  ∃ (i : I.Obj) (x : (X.obj i).toCat.Obj) (d : (D.obj i).toCat.Obj)
    (ha : a = Quotient.mk (coendObjSetoid X D) ⟨i, (x, d)⟩)
    (u : (D.obj i).toCat.Hom ((h.app i).obj d) d),
    α = homCast (C := (CoendGpd X D).toCat)
          (congrArg (coendMapRight X h).obj ha.symm) ha.symm
          (coendStep (X := X) (D := D) i ((X.obj i).toCat.id x) u)

private lemma canonComp_exists {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    (h : DiagramNatTrans D D) (hCont : IsObjContractible D) (a : CoendObj X D) :
    ∃ α, IsCanonComp (X := X) h a α :=
  Quotient.inductionOn a (fun p => by
    rcases p with ⟨i, ⟨x, d⟩⟩
    obtain ⟨u⟩ := (hCont i).hom_exists ((h.app i).obj d) d
    exact ⟨coendStep i ((X.obj i).toCat.id x) u, i, x, d, rfl, u, rfl⟩)

private lemma canonComp_unique {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    (h : DiagramNatTrans D D) (hCont : IsObjContractible D) (a : CoendObj X D)
    {α₁ α₂ : (CoendGpd X D).toCat.Hom ((coendMapRight X h).obj a) a}
    (h1 : IsCanonComp (X := X) h a α₁) (h2 : IsCanonComp (X := X) h a α₂) :
    α₁ = α₂ := by
  rcases h1 with ⟨i₁, x₁, d₁, ha₁, u₁, rfl⟩
  rcases h2 with ⟨i₂, x₂, d₂, ha₂, u₂, rfl⟩
  have hrel : CoendObjEqv X D ⟨i₁, (x₁, d₁)⟩ ⟨i₂, (x₂, d₂)⟩ :=
    Quotient.exact (ha₁.symm.trans ha₂)
  -- Prove by induction on CoendObjEqv that any two equivalent raw objects give the same morphism
  have hind : ∀ (p q : CoendObjRaw X D) (hpq : CoendObjEqv X D p q)
      (u : (D.obj p.1).toCat.Hom ((h.app p.1).obj p.2.2) p.2.2)
      (v : (D.obj q.1).toCat.Hom ((h.app q.1).obj q.2.2) q.2.2),
      homCast (C := (CoendGpd X D).toCat)
        (congrArg (coendMapRight X h).obj (Quotient.sound hpq))
        (Quotient.sound hpq)
        (coendStep (X := X) (D := D) p.1 ((X.obj p.1).toCat.id p.2.1) u) =
      coendStep (X := X) (D := D) q.1 ((X.obj q.1).toCat.id q.2.1) v := by
    intro p q hpq
    induction hpq with
    | refl p =>
      intro u v
      rw [(hCont p.1).hom_unique u v]
      rfl
    | symm hpq ih =>
      intro u v
      have h' := ih v u
      have h'' := congrArg (homCast (C := (CoendGpd X D).toCat)
        (congrArg (coendMapRight X h).obj (Quotient.sound (CoendObjEqv.symm hpq)))
        (Quotient.sound (CoendObjEqv.symm hpq))) h'.symm
      exact h''.trans ((homCast_trans (C := (CoendGpd X D).toCat) _ _ _ _ _).trans (homCast_rfl _))
    | trans hpq hqr ih₁ ih₂ =>
      intro u v
      obtain ⟨w⟩ := (hCont _).hom_exists ((h.app _).obj _) _
      have h1' := ih₁ u w
      have h2' := ih₂ w v
      exact (homCast_trans (C := (CoendGpd X D).toCat) _ _ _ _ _).symm.trans
        ((congrArg (homCast (C := (CoendGpd X D).toCat) _ _) h1').trans h2')
    | step s x d =>
      intro u v
      have hnat : (h.app _).obj ((D.map s).obj d) = (D.map s).obj ((h.app _).obj d) :=
        congrFun (congrArg CatFunctor.obj (h.naturality s).symm) d
      have hdin := coendStep_dinat (X := X) (D := D) s ((X.obj _).toCat.id x) v
      rw [(X.map s).map_id] at hdin
      have hu_eq : u = homCast hnat.symm rfl ((D.map s).map v) :=
        (hCont _).hom_unique _ _
      rw [hu_eq]
      have htr : ∀ (d' : (D.obj _).toCat.Obj) (hd' : (D.map s).obj ((h.app _).obj d) = d')
          (m : (D.obj _).toCat.Hom ((D.map s).obj ((h.app _).obj d)) ((D.map s).obj d)),
          coendStep (X := X) (D := D) _ ((X.obj _).toCat.id x) (homCast hd' rfl m) =
          homCast (C := (CoendGpd X D).toCat)
            (congrArg (fun z => Quotient.mk (coendObjSetoid X D) ⟨_, (x, z)⟩) hd')
            rfl
            (coendStep (X := X) (D := D) _ ((X.obj _).toCat.id x) m) := by
        intro d' hd' m; cases hd'; rfl
      rw [htr _ hnat.symm ((D.map s).map v)]
      exact (homCast_trans (C := (CoendGpd X D).toCat) _ _ _ _ _).trans hdin
  have hmain := hind ⟨i₁, (x₁, d₁)⟩ ⟨i₂, (x₂, d₂)⟩ hrel u₁ u₂
  have hfin := congrArg (homCast (C := (CoendGpd X D).toCat)
    (congrArg (coendMapRight X h).obj ha₂.symm) ha₂.symm) hmain
  exact (homCast_trans (C := (CoendGpd X D).toCat) _ _ _ _ _).symm.trans hfin

private lemma canonComp_nat {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    (h : DiagramNatTrans D D) (hCont : IsObjContractible D)
    {a b : CoendObj X D} (w : (CoendGpd X D).toCat.Hom a b)
    {α : (CoendGpd X D).toCat.Hom ((coendMapRight X h).obj a) a}
    {β : (CoendGpd X D).toCat.Hom ((coendMapRight X h).obj b) b}
    (hα : IsCanonComp (X := X) h a α) (hβ : IsCanonComp (X := X) h b β) :
    (CoendGpd X D).toCat.comp β ((coendMapRight X h).map w) =
    (CoendGpd X D).toCat.comp w α := by
  refine Quotient.inductionOn w (fun p => ?_)
  clear w
  induction p with
  | nil a =>
    have hmid : (coendMapRight X h).map ((CoendGpd X D).toCat.id a) =
        (CoendGpd X D).toCat.id ((coendMapRight X h).obj a) :=
      (coendMapRight X h).map_id a
    change (CoendGpd X D).toCat.comp β ((coendMapRight X h).map ((CoendGpd X D).toCat.id a)) =
      (CoendGpd X D).toCat.comp ((CoendGpd X D).toCat.id a) α
    rw [hmid]
    exact ((CoendGpd X D).toCat.comp_id β).trans
      ((canonComp_unique h hCont a hβ hα).trans ((CoendGpd X D).toCat.id_comp α).symm)
  | cons i mx md h1 h2 rest ih =>
    rename_i a' b' c' x₁' x₂' d₁' d₂'
    have hdecomp : Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 rest) =
        (CoendGpd X D).toCat.comp (Quotient.mk _ rest)
          (Quotient.mk _ (CoendPath.cons i mx md h1 h2 (.nil _))) := rfl
    have hmcomp : (coendMapRight X h).map
        ((CoendGpd X D).toCat.comp (Quotient.mk (coendHomSetoid X D _ _) rest)
          (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))) =
        (CoendGpd X D).toCat.comp
          ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) rest))
          ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))) :=
      (coendMapRight X h).map_comp _ _
    rw [hdecomp, hmcomp]
    obtain ⟨γ, hγ⟩ := canonComp_exists (X := X) h hCont b'
    calc (CoendGpd X D).toCat.comp β
          ((CoendGpd X D).toCat.comp
            ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) rest))
            ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))))
        = (CoendGpd X D).toCat.comp
            ((CoendGpd X D).toCat.comp β ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) rest)))
            ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))) :=
          ((CoendGpd X D).toCat.comp_assoc _ _ _).symm
      _ = (CoendGpd X D).toCat.comp
            ((CoendGpd X D).toCat.comp (Quotient.mk (coendHomSetoid X D _ _) rest) γ)
            ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))) :=
          congrArg (fun m => (CoendGpd X D).toCat.comp m _) (ih hγ hβ)
      _ = (CoendGpd X D).toCat.comp (Quotient.mk (coendHomSetoid X D _ _) rest)
            ((CoendGpd X D).toCat.comp γ
              ((coendMapRight X h).map (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _))))) :=
          (CoendGpd X D).toCat.comp_assoc _ _ _
      _ = (CoendGpd X D).toCat.comp (Quotient.mk (coendHomSetoid X D _ _) rest)
            ((CoendGpd X D).toCat.comp (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _))) α) := by
          apply congrArg ((CoendGpd X D).toCat.comp _)
          cases h1; cases h2
          obtain ⟨u₁⟩ := (hCont i).hom_exists ((h.app i).obj d₁') d₁'
          obtain ⟨u₂⟩ := (hCont i).hom_exists ((h.app i).obj d₂') d₂'
          have hα_eq : α = coendStep i ((X.obj i).toCat.id x₁') u₁ :=
            canonComp_unique h hCont _ hα ⟨i, x₁', d₁', rfl, u₁, rfl⟩
          have hγ_eq : γ = coendStep i ((X.obj i).toCat.id x₂') u₂ :=
            canonComp_unique h hCont _ hγ ⟨i, x₂', d₂', rfl, u₂, rfl⟩
          rw [hα_eq, hγ_eq]
          change (CoendGpd X D).toCat.comp (coendStep (X := X) (D := D) i ((X.obj i).toCat.id x₂') u₂)
              ((CoendGpd X D).toCat.comp ((CoendGpd X D).toCat.id _) (coendStep (X := X) (D := D) i mx ((h.app i).map md))) =
            (CoendGpd X D).toCat.comp (coendStep (X := X) (D := D) i mx md) (coendStep (X := X) (D := D) i ((X.obj i).toCat.id x₁') u₁)
          have h1s := congrArg ((CoendGpd X D).toCat.comp (coendStep (X := X) (D := D) i ((X.obj i).toCat.id x₂') u₂))
            ((CoendGpd X D).toCat.id_comp (coendStep (X := X) (D := D) i mx ((h.app i).map md)))
          have h2s := coendStep_comp (X := X) (D := D) i mx ((X.obj i).toCat.id x₂') ((h.app i).map md) u₂
          have h3s := coendStep_comp (X := X) (D := D) i ((X.obj i).toCat.id x₁') mx u₁ md
          have h4s : coendStep (X := X) (D := D) i ((X.obj i).toCat.comp ((X.obj i).toCat.id x₂') mx)
                ((D.obj i).toCat.comp u₂ ((h.app i).map md)) =
              coendStep (X := X) (D := D) i ((X.obj i).toCat.comp mx ((X.obj i).toCat.id x₁'))
                ((D.obj i).toCat.comp md u₁) := by
            rw [(X.obj i).toCat.id_comp, (X.obj i).toCat.comp_id,
                (hCont i).hom_unique ((D.obj i).toCat.comp u₂ ((h.app i).map md))
                                     ((D.obj i).toCat.comp md u₁)]
          exact h1s.trans (h2s.trans (h4s.trans h3s.symm))
      _ = (CoendGpd X D).toCat.comp
            ((CoendGpd X D).toCat.comp (Quotient.mk (coendHomSetoid X D _ _) rest)
              (Quotient.mk (coendHomSetoid X D _ _) (CoendPath.cons i mx md h1 h2 (.nil _)))) α :=
          ((CoendGpd X D).toCat.comp_assoc _ _ _).symm

private theorem part2 (I : SmallCat) (D₁ D₂ : GpdDiagram (opCat I))
    (hCof₁ : IsProjCofibrant D₁) (hCont₁ : IsObjContractible D₁)
    (hCof₂ : IsProjCofibrant D₂) (hCont₂ : IsObjContractible D₂)
    (X : GpdDiagram I) :
    WeaklyEquivGpd (CoendGpd X D₁) (CoendGpd X D₂) := by
  obtain ⟨f, _⟩ := hCof₁ D₂ (ConstUnit (opCat I)) (toConstUnit D₂)
    (toConstUnit_isProjTrivFib D₂ hCont₂) (toConstUnit D₁)
  obtain ⟨g, _⟩ := hCof₂ D₁ (ConstUnit (opCat I)) (toConstUnit D₁)
    (toConstUnit_isProjTrivFib D₁ hCont₁) (toConstUnit D₂)
  let F := coendMapRight X f
  let G := coendMapRight X g
  have hGF : CatFunctor.comp G F = coendMapRight X (DiagramNatTrans.comp g f) :=
    (coendMapRight_comp X g f).symm
  have hFG : CatFunctor.comp F G = coendMapRight X (DiagramNatTrans.comp f g) :=
    (coendMapRight_comp X f g).symm
  have hF_faith : ∀ (a b : CoendObj X D₁) (v₁ v₂ : (CoendGpd X D₁).toCat.Hom a b),
      F.map v₁ = F.map v₂ → v₁ = v₂ := by
    intro a b v₁ v₂ hv
    obtain ⟨α, hα⟩ := canonComp_exists (X := X) (DiagramNatTrans.comp g f) hCont₁ a
    obtain ⟨β, hβ⟩ := canonComp_exists (X := X) (DiagramNatTrans.comp g f) hCont₁ b
    have h1 := canonComp_nat (X := X) (DiagramNatTrans.comp g f) hCont₁ v₁ hα hβ
    have h2 := canonComp_nat (X := X) (DiagramNatTrans.comp g f) hCont₁ v₂ hα hβ
    have hgf_eq : (coendMapRight X (DiagramNatTrans.comp g f)).map v₁ =
        (coendMapRight X (DiagramNatTrans.comp g f)).map v₂ := by
      have hstep : ∀ {M N : GpdFunctor (CoendGpd X D₁) (CoendGpd X D₁)} (heq : M = N),
          (∀ {c d} (w₁ w₂ : (CoendGpd X D₁).toCat.Hom c d), M.map w₁ = M.map w₂ → N.map w₁ = N.map w₂) := by
        intro M N heq c d w₁ w₂ hm; cases heq; exact hm
      exact hstep hGF v₁ v₂ (congrArg G.map hv)
    rw [hgf_eq, h2] at h1
    exact gpd_cancel_right α v₁ v₂ h1.symm
  have hG_faith : ∀ (a b : CoendObj X D₂) (w₁ w₂ : (CoendGpd X D₂).toCat.Hom a b),
      G.map w₁ = G.map w₂ → w₁ = w₂ := by
    intro a b w₁ w₂ hw
    obtain ⟨α, hα⟩ := canonComp_exists (X := X) (DiagramNatTrans.comp f g) hCont₂ a
    obtain ⟨β, hβ⟩ := canonComp_exists (X := X) (DiagramNatTrans.comp f g) hCont₂ b
    have h1 := canonComp_nat (X := X) (DiagramNatTrans.comp f g) hCont₂ w₁ hα hβ
    have h2 := canonComp_nat (X := X) (DiagramNatTrans.comp f g) hCont₂ w₂ hα hβ
    have hfg_eq : (coendMapRight X (DiagramNatTrans.comp f g)).map w₁ =
        (coendMapRight X (DiagramNatTrans.comp f g)).map w₂ := by
      have hstep : ∀ {M N : GpdFunctor (CoendGpd X D₂) (CoendGpd X D₂)} (heq : M = N),
          (∀ {c d} (w₁ w₂ : (CoendGpd X D₂).toCat.Hom c d), M.map w₁ = M.map w₂ → N.map w₁ = N.map w₂) := by
        intro M N heq c d w₁ w₂ hm; cases heq; exact hm
      exact hstep hFG w₁ w₂ (congrArg F.map hw)
    rw [hfg_eq, h2] at h1
    exact gpd_cancel_right α w₁ w₂ h1.symm
  refine ⟨F, {
    essSurj := fun y => by
      obtain ⟨β, _⟩ := canonComp_exists (X := X) (DiagramNatTrans.comp f g) hCont₂ y
      have hobj : (coendMapRight X (DiagramNatTrans.comp f g)).obj y = F.obj (G.obj y) :=
        congrFun (congrArg CatFunctor.obj hFG.symm) y
      exact ⟨G.obj y, ⟨homCast hobj rfl β⟩⟩
    full := fun a b u => by
      obtain ⟨α, hα⟩ := canonComp_exists (X := X) (DiagramNatTrans.comp g f) hCont₁ a
      obtain ⟨β, hβ⟩ := canonComp_exists (X := X) (DiagramNatTrans.comp g f) hCont₁ b
      have ha_obj : (coendMapRight X (DiagramNatTrans.comp g f)).obj a = G.obj (F.obj a) :=
        congrFun (congrArg CatFunctor.obj hGF.symm) a
      have hb_obj : (coendMapRight X (DiagramNatTrans.comp g f)).obj b = G.obj (F.obj b) :=
        congrFun (congrArg CatFunctor.obj hGF.symm) b
      let α' : (CoendGpd X D₁).toCat.Hom (G.obj (F.obj a)) a := homCast ha_obj rfl α
      let β' : (CoendGpd X D₁).toCat.Hom (G.obj (F.obj b)) b := homCast hb_obj rfl β
      let v : (CoendGpd X D₁).toCat.Hom a b :=
        (CoendGpd X D₁).toCat.comp β' ((CoendGpd X D₁).toCat.comp (G.map u) ((CoendGpd X D₁).inv α'))
      refine ⟨v, hG_faith (F.obj a) (F.obj b) (F.map v) u ?_⟩
      have hnat := canonComp_nat (X := X) (DiagramNatTrans.comp g f) hCont₁ v hα hβ
      have hnat' : (CoendGpd X D₁).toCat.comp β' (G.map (F.map v)) =
          (CoendGpd X D₁).toCat.comp v α' := by
        have hstep : ∀ {M : GpdFunctor (CoendGpd X D₁) (CoendGpd X D₁)} (heq : M = CatFunctor.comp G F)
            (α₀ : (CoendGpd X D₁).toCat.Hom (M.obj a) a)
            (β₀ : (CoendGpd X D₁).toCat.Hom (M.obj b) b),
            (CoendGpd X D₁).toCat.comp β₀ (M.map v) = (CoendGpd X D₁).toCat.comp v α₀ →
            (CoendGpd X D₁).toCat.comp (homCast (congrFun (congrArg CatFunctor.obj heq) b) rfl β₀) (G.map (F.map v)) =
            (CoendGpd X D₁).toCat.comp v (homCast (congrFun (congrArg CatFunctor.obj heq) a) rfl α₀) := by
          intro M heq α₀ β₀ h; cases heq; exact h
        exact hstep hGF.symm α β hnat
      have hv_eq : (CoendGpd X D₁).toCat.comp v α' = (CoendGpd X D₁).toCat.comp β' (G.map u) := by
        dsimp only [v]
        rw [(CoendGpd X D₁).toCat.comp_assoc, (CoendGpd X D₁).toCat.comp_assoc,
            (CoendGpd X D₁).inv_comp, (CoendGpd X D₁).toCat.comp_id]
      rw [hv_eq] at hnat'
      exact gpd_cancel_left β' (G.map (F.map v)) (G.map u) hnat'
    faithful := hF_faith
  }⟩

/-! ### Parts 3 & 4: Span Category, Positive & Negative Witnesses -/

/-- The span category I = (b <- a -> c). -/
private inductive SpanObj : Type
  | a | b | c
  deriving DecidableEq

private inductive SpanHom : SpanObj → SpanObj → Type
  | id (x : SpanObj) : SpanHom x x
  | ab : SpanHom .a .b
  | ac : SpanHom .a .c

private def SpanHom.comp {x y z : SpanObj} (v : SpanHom y z) (u : SpanHom x y) : SpanHom x z :=
  match v, u with
  | .id _, u => u
  | .ab, .id .a => .ab
  | .ac, .id .a => .ac

private def SpanCat : SmallCat where
  Obj := SpanObj
  Hom := SpanHom
  id := SpanHom.id
  comp := SpanHom.comp
  id_comp := fun u => by cases u <;> rfl
  comp_id := fun u => by cases u <;> rfl
  comp_assoc := fun w v u => by cases w <;> cases v <;> cases u <;> rfl

/-- Suspension span diagram X : SpanCat -> Gpd with X(a) = S^0 (2 discrete points),
    X(b) = 1, X(c) = 1. -/
private def X_susp : GpdDiagram SpanCat where
  obj := fun s =>
    match s with
    | .a => DiscreteGpd Bool
    | .b => UnitGpd
    | .c => UnitGpd
  map := fun {s₁ s₂} u =>
    match u with
    | .id s => match s with | .a => CatFunctor.id _ | .b => CatFunctor.id _ | .c => CatFunctor.id _
    | .ab => { obj := fun _ => (), map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    | .ac => { obj := fun _ => (), map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  map_id := fun s => by cases s <;> rfl
  map_comp := fun {s₁ s₂ s₃} v u => by cases v <;> cases u <;> (try cases s₁) <;> rfl

/-- Indiscrete contractible groupoid on SpanObj (models the bar/slice groupoid (a ↓ I)^op). -/
private def IndiscSpanGpd : SmallGpd where
  toCat := {
    Obj := SpanObj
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

/-- Projective cofibrant contractible replacement D_bar : SpanCat^op -> Gpd:
    D_bar(b) = 1, D_bar(c) = 1, D_bar(a) = IndiscSpanGpd, with b |-> b and c |-> c. -/
private def D_bar : GpdDiagram (opCat SpanCat) where
  obj := fun s =>
    match s with
    | .a => IndiscSpanGpd
    | .b => UnitGpd
    | .c => UnitGpd
  map := fun {s₁ s₂} u =>
    match u with
    | .id s => match s with | .a => CatFunctor.id _ | .b => CatFunctor.id _ | .c => CatFunctor.id _
    | .ab => { obj := fun _ => .b, map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    | .ac => { obj := fun _ => .c, map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  map_id := fun s => by cases s <;> rfl
  map_comp := fun {s₁ s₂ s₃} v u => by cases v <;> cases u <;> (try cases s₁) <;> rfl

private lemma D_bar_isObjContractible : IsObjContractible D_bar := by
  intro s; cases s
  · exact ⟨⟨.a⟩, fun _ _ => ⟨()⟩, fun _ _ => rfl⟩
  · exact ⟨⟨()⟩, fun _ _ => ⟨()⟩, fun _ _ => rfl⟩
  · exact ⟨⟨()⟩, fun _ _ => ⟨()⟩, fun _ _ => rfl⟩

private lemma D_bar_isProjCofibrant : IsProjCofibrant D_bar := by
  intro E F p hp g
  obtain ⟨eb, heb⟩ := (hp .b).surjObj ((g.app .b).obj ())
  obtain ⟨ec, hec⟩ := (hp .c).surjObj ((g.app .c).obj ())
  obtain ⟨ea, hea⟩ := (hp .a).surjObj ((g.app .a).obj .a)
  let eb' : (E.obj .a).toCat.Obj := (E.map SpanHom.ab).obj eb
  let ec' : (E.obj .a).toCat.Obj := (E.map SpanHom.ac).obj ec
  have heb' : (p.app .a).obj eb' = (g.app .a).obj .b := by
    have h1 : (p.app .a).obj ((E.map SpanHom.ab).obj eb) = (F.map SpanHom.ab).obj ((p.app .b).obj eb) :=
      (congrFun (congrArg CatFunctor.obj (p.naturality SpanHom.ab)) eb).symm
    have h2 : (F.map SpanHom.ab).obj ((g.app .b).obj ()) = (g.app .a).obj .b :=
      congrFun (congrArg CatFunctor.obj (g.naturality SpanHom.ab)) ()
    rw [h1, heb, h2]
  have hec' : (p.app .a).obj ec' = (g.app .a).obj .c := by
    have h1 : (p.app .a).obj ((E.map SpanHom.ac).obj ec) = (F.map SpanHom.ac).obj ((p.app .c).obj ec) :=
      (congrFun (congrArg CatFunctor.obj (p.naturality SpanHom.ac)) ec).symm
    have h2 : (F.map SpanHom.ac).obj ((g.app .c).obj ()) = (g.app .a).obj .c :=
      congrFun (congrArg CatFunctor.obj (g.naturality SpanHom.ac)) ()
    rw [h1, hec, h2]
  obtain ⟨mab, hmab⟩ := (hp .a).full ea eb' (homCast hea.symm heb'.symm ((g.app .a).map ()))
  obtain ⟨mac, hmac⟩ := (hp .a).full ea ec' (homCast hea.symm hec'.symm ((g.app .a).map ()))
  let objA : SpanObj → (E.obj .a).toCat.Obj
    | .a => ea
    | .b => eb'
    | .c => ec'
  -- Express every morphism s₁ -> s₂ in IndiscSpanGpd as (fromA s₂) ∘ inv (fromA s₁)
  let fromA : (s : SpanObj) → (E.obj .a).toCat.Hom ea (objA s)
    | .a => (E.obj .a).toCat.id ea
    | .b => mab
    | .c => mac
  let mapA : {s₁ s₂ : SpanObj} → IndiscSpanGpd.toCat.Hom s₁ s₂ →
      (E.obj .a).toCat.Hom (objA s₁) (objA s₂) :=
    fun {s₁ s₂} _ => (E.obj .a).toCat.comp (fromA s₂) ((E.obj .a).inv (fromA s₁))
  let ℓa : GpdFunctor IndiscSpanGpd (E.obj .a) := {
    obj := objA
    map := mapA
    map_id := fun s => (E.obj .a).comp_inv (fromA s)
    map_comp := fun {s₁ s₂ s₃} _ _ => by
      dsimp only [mapA]
      rw [(E.obj .a).toCat.comp_assoc, ← (E.obj .a).toCat.comp_assoc ((E.obj .a).inv (fromA s₂)),
          (E.obj .a).inv_comp, (E.obj .a).toCat.id_comp]
  }
  let ℓb : GpdFunctor UnitGpd (E.obj .b) := {
    obj := fun _ => eb
    map := fun _ => (E.obj .b).toCat.id eb
    map_id := fun _ => rfl
    map_comp := fun _ _ => ((E.obj .b).toCat.id_comp _).symm
  }
  let ℓc : GpdFunctor UnitGpd (E.obj .c) := {
    obj := fun _ => ec
    map := fun _ => (E.obj .c).toCat.id ec
    map_id := fun _ => rfl
    map_comp := fun _ _ => ((E.obj .c).toCat.id_comp _).symm
  }
  let ℓ : DiagramNatTrans D_bar E := {
    app := fun s =>
      match s with
      | .a => ℓa
      | .b => ℓb
      | .c => ℓc
    naturality := fun {s₁ s₂} u => by
      cases u with
      | id =>
        have hid : E.map (SpanHom.id s₁) = CatFunctor.id (E.obj s₁).toCat := E.map_id s₁
        rw [hid, catFunctor_id_comp]
        cases s₁ <;> exact (catFunctor_comp_id _).symm
      | ab =>
        refine catFunctor_ext (fun _ => rfl) (fun {x y} _ => ?_)
        cases x; cases y
        change (E.map SpanHom.ab).map ((E.obj .b).toCat.id eb) =
          (E.obj .a).toCat.comp mab ((E.obj .a).inv mab)
        rw [(E.map SpanHom.ab).map_id, (E.obj .a).comp_inv]
      | ac =>
        refine catFunctor_ext (fun _ => rfl) (fun {x y} _ => ?_)
        cases x; cases y
        change (E.map SpanHom.ac).map ((E.obj .c).toCat.id ec) =
          (E.obj .a).toCat.comp mac ((E.obj .a).inv mac)
        rw [(E.map SpanHom.ac).map_id, (E.obj .a).comp_inv]
  }
  refine ⟨ℓ, diagramNatTrans_ext (fun s => ?_)⟩
  cases s with
  | b =>
    apply catFunctor_ext (fun u => by cases u; exact heb)
    intro x y m; cases x; cases y; cases m
    change homCast heb heb ((p.app .b).map ((E.obj .b).toCat.id eb)) = (g.app .b).map (UnitGpd.toCat.id ())
    rw [(p.app .b).map_id, homCast_id]; exact ((g.app .b).map_id ()).symm
  | c =>
    apply catFunctor_ext (fun u => by cases u; exact hec)
    intro x y m; cases x; cases y; cases m
    change homCast hec hec ((p.app .c).map ((E.obj .c).toCat.id ec)) = (g.app .c).map (UnitGpd.toCat.id ())
    rw [(p.app .c).map_id, homCast_id]; exact ((g.app .c).map_id ()).symm
  | a =>
    have hobjA : ∀ s : SpanObj, (CatFunctor.comp (p.app .a) ℓa).obj s = (g.app .a).obj s := by
      intro s; cases s
      · exact hea
      · exact heb'
      · exact hec'
    have hfromA : ∀ s : SpanObj,
        homCast hea (hobjA s) ((p.app .a).map (fromA s)) = (g.app .a).map (a := .a) (b := s) () := by
      intro s; cases s
      · change homCast hea hea ((p.app .a).map ((E.obj .a).toCat.id ea)) = (g.app .a).map (IndiscSpanGpd.toCat.id .a)
        rw [(p.app .a).map_id, homCast_id]; exact ((g.app .a).map_id .a).symm
      · change homCast hea heb' ((p.app .a).map mab) = (g.app .a).map ()
        rw [hmab, homCast_trans, homCast_rfl]
      · change homCast hea hec' ((p.app .a).map mac) = (g.app .a).map ()
        rw [hmac, homCast_trans, homCast_rfl]
    apply catFunctor_ext hobjA
    intro s₁ s₂ m; cases m
    change homCast (hobjA s₁) (hobjA s₂)
        ((p.app .a).map ((E.obj .a).toCat.comp (fromA s₂) ((E.obj .a).inv (fromA s₁)))) =
      (g.app .a).map ()
    have hmapinv : ∀ {G H : SmallGpd} (Q : GpdFunctor G H) {x y : G.toCat.Obj} (w : G.toCat.Hom x y),
        Q.map (G.inv w) = H.inv (Q.map w) := by
      intro G H Q x y w
      have hi : H.toCat.comp (Q.map (G.inv w)) (Q.map w) = H.toCat.id (Q.obj x) := by
        rw [← Q.map_comp, G.inv_comp, Q.map_id]
      calc Q.map (G.inv w)
          = H.toCat.comp (Q.map (G.inv w)) (H.toCat.id (Q.obj y)) := (H.toCat.comp_id _).symm
        _ = H.toCat.comp (Q.map (G.inv w)) (H.toCat.comp (Q.map w) (H.inv (Q.map w))) := by rw [H.comp_inv]
        _ = H.toCat.comp (H.toCat.comp (Q.map (G.inv w)) (Q.map w)) (H.inv (Q.map w)) := (H.toCat.comp_assoc _ _ _).symm
        _ = H.toCat.comp (H.toCat.id (Q.obj x)) (H.inv (Q.map w)) := by rw [hi]
        _ = H.inv (Q.map w) := H.toCat.id_comp _
    have hcastinv : ∀ {G : SmallGpd} {x₁ x₂ y₁ y₂ : G.toCat.Obj}
        (hx : x₁ = x₂) (hy : y₁ = y₂) (w : G.toCat.Hom x₁ y₁),
        homCast hy hx (G.inv w) = G.inv (homCast hx hy w) := by
      intro G x₁ x₂ y₁ y₂ hx hy w; cases hx; cases hy; rfl
    rw [(p.app .a).map_comp, hmapinv (p.app .a)]
    have hc := homCast_comp (C := (F.obj .a).toCat) (hobjA s₁) hea (hobjA s₂)
      ((p.app .a).map (fromA s₂)) ((F.obj .a).inv ((p.app .a).map (fromA s₁)))
    refine hc.trans ?_
    have h1 := hfromA s₂
    have h2 := (hcastinv hea (hobjA s₁) ((p.app .a).map (fromA s₁))).trans
      (congrArg (F.obj .a).inv (hfromA s₁))
    have h3 := (hmapinv (g.app .a) (x := .a) (y := s₁) ()).symm
    have h4 := ((g.app .a).map_comp (a := s₁) (b := .a) (c := s₂) () (IndiscSpanGpd.inv ())).symm
    exact (congrArg₂ (F.obj .a).toCat.comp h1 (h2.trans h3)).trans h4

/-- Delooping groupoid BZ of Int (one object, morphisms = Int). -/
private def BZ : SmallGpd where
  toCat := {
    Obj := Unit
    Hom := fun _ _ => Int
    id := fun _ => 0
    comp := fun v u => Int.add v u
    id_comp := fun u => Int.zero_add u
    comp_id := fun u => Int.add_zero u
    comp_assoc := fun w v u => Int.add_assoc w v u
  }
  inv := fun u => -u
  inv_comp := fun u => Int.add_left_neg u
  comp_inv := fun u => Int.add_right_neg u

/-- Potential function detecting the S^1 loop in CoendGpd X_susp D_bar. -/
private def loopPot : Bool → SpanObj → Int
  | false, _ => 0
  | true, .a => 0
  | true, .b => 0
  | true, .c => 1

private def loopDetector : GpdFunctor (CoendGpd X_susp D_bar) BZ :=
  coendLift X_susp D_bar BZ
    (fun _ _ _ => ())
    (fun s {x₁ x₂} mx {d₁ d₂} _ =>
      match s with
      | .a => loopPot x₁ d₂ - loopPot x₁ d₁
      | .b => (0 : Int)
      | .c => (0 : Int))
    (fun _ _ _ => rfl)
    (fun s x d => by
      cases s with
      | a => exact Int.sub_self (loopPot x d)
      | b => rfl
      | c => rfl)
    (fun s {x₁ x₂ x₃} mx₁ mx₂ {d₁ d₂ d₃} _ _ => by
      cases s with
      | a =>
        cases mx₁ with | up h1 => cases mx₂ with | up h2 =>
        subst h1; subst h2
        change loopPot x₁ d₃ - loopPot x₁ d₁ = (loopPot x₁ d₃ - loopPot x₁ d₂) + (loopPot x₁ d₂ - loopPot x₁ d₁)
        omega
      | b => rfl
      | c => rfl)
    (fun {s₁ s₂} u {x₁ x₂} mx {d₁ d₂} _ => by
      cases u with
      | id =>
        have hcast_bz : ∀ {a b c d : BZ.toCat.Obj} (h1 : a = c) (h2 : b = d) (v : BZ.toCat.Hom a b),
            homCast (C := BZ.toCat) h1 h2 v = v := by
          intro a b c d h1 h2 v; cases h1; cases h2; rfl
        refine (hcast_bz _ _ _).trans ?_
        cases s₁ with
        | a =>
          have h1 : (D_bar.map (SpanHom.id .a)).obj d₁ = d₁ := congrFun (congrArg CatFunctor.obj (D_bar.map_id .a)) d₁
          have h2 : (D_bar.map (SpanHom.id .a)).obj d₂ = d₂ := congrFun (congrArg CatFunctor.obj (D_bar.map_id .a)) d₂
          have h3 : (X_susp.map (SpanHom.id .a)).obj x₁ = x₁ := congrFun (congrArg CatFunctor.obj (X_susp.map_id .a)) x₁
          change loopPot x₁ ((D_bar.map (SpanHom.id .a)).obj d₂) - loopPot x₁ ((D_bar.map (SpanHom.id .a)).obj d₁) =
            loopPot ((X_susp.map (SpanHom.id .a)).obj x₁) d₂ - loopPot ((X_susp.map (SpanHom.id .a)).obj x₁) d₁
          rw [h1, h2, h3]
        | b => rfl
        | c => rfl
      | ab => exact Int.sub_self (loopPot x₁ .b)
      | ac => exact Int.sub_self (loopPot x₁ .c))

private lemma coend_D_bar_not_contractible :
    ¬ IsContractibleGpd (CoendGpd X_susp D_bar) := by
  intro hCont
  let p₀ : CoendObj X_susp D_bar := Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.b, ((), ())⟩
  have h1 : p₀ = Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.a, (true, .b)⟩ :=
    (Quotient.sound (CoendObjEqv.step (X := X_susp) (D := D_bar) SpanHom.ab true ())).symm
  have h2 : Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.a, (true, .c)⟩ =
            Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.a, (false, .c)⟩ :=
    (Quotient.sound (CoendObjEqv.step (X := X_susp) (D := D_bar) SpanHom.ac true ())).trans
      (Quotient.sound (CoendObjEqv.step (X := X_susp) (D := D_bar) SpanHom.ac false ())).symm
  have h3 : Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.a, (false, .b)⟩ = p₀ :=
    Quotient.sound (CoendObjEqv.step (X := X_susp) (D := D_bar) SpanHom.ab false ())
  let step1 : (CoendGpd X_susp D_bar).toCat.Hom p₀
      (Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.a, (true, .c)⟩) :=
    homCast (C := (CoendGpd X_susp D_bar).toCat) h1.symm rfl
      (coendStep (X := X_susp) (D := D_bar) .a ⟨rfl⟩ (d₁ := .b) (d₂ := .c) ())
  let step2 : (CoendGpd X_susp D_bar).toCat.Hom
      (Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.a, (true, .c)⟩) p₀ :=
    homCast (C := (CoendGpd X_susp D_bar).toCat) h2.symm h3
      (coendStep (X := X_susp) (D := D_bar) .a ⟨rfl⟩ (d₁ := .c) (d₂ := .b) ())
  let γ : (CoendGpd X_susp D_bar).toCat.Hom p₀ p₀ :=
    (CoendGpd X_susp D_bar).toCat.comp step2 step1
  have hγ_eq : γ = (CoendGpd X_susp D_bar).toCat.id p₀ :=
    hCont.hom_unique γ ((CoendGpd X_susp D_bar).toCat.id p₀)
  let bzVal : ∀ {a b : BZ.toCat.Obj}, BZ.toCat.Hom a b → Int := fun u => u
  have hbz_cast : ∀ {a b c d : BZ.toCat.Obj} (h1 : a = c) (h2 : b = d) (u : BZ.toCat.Hom a b),
      bzVal (homCast (C := BZ.toCat) h1 h2 u) = bzVal u := by
    intro a b c d h1 h2 u; cases h1; cases h2; rfl
  have hdet : bzVal (loopDetector.map γ) = bzVal (loopDetector.map ((CoendGpd X_susp D_bar).toCat.id p₀)) :=
    congrArg (fun m => bzVal (loopDetector.map m)) hγ_eq
  have hstep1 : bzVal (loopDetector.map step1) = (1 : Int) := by
    have hm := homCast_map loopDetector h1.symm rfl
      (coendStep (X := X_susp) (D := D_bar) .a ⟨rfl⟩ (d₁ := .b) (d₂ := .c) ())
    change bzVal (loopDetector.map (homCast (C := (CoendGpd X_susp D_bar).toCat) h1.symm rfl
      (coendStep (X := X_susp) (D := D_bar) .a ⟨rfl⟩ (d₁ := .b) (d₂ := .c) ()))) = 1
    rw [hm, hbz_cast]
    have hld : loopDetector.map (coendStep (X := X_susp) (D := D_bar) .a (x₁ := true) (x₂ := true) ⟨rfl⟩ (d₁ := .b) (d₂ := .c) ()) =
        (loopPot true .c - loopPot true .b) :=
      coendLift_step X_susp D_bar BZ _ _ _ _ _ _ .a (x₁ := true) (x₂ := true) ⟨rfl⟩ (d₁ := .b) (d₂ := .c) ()
    rw [hld]
    decide
  have hstep2 : bzVal (loopDetector.map step2) = (0 : Int) := by
    have hm := homCast_map loopDetector h2.symm h3
      (coendStep (X := X_susp) (D := D_bar) .a (x₁ := false) (x₂ := false) ⟨rfl⟩ (d₁ := .c) (d₂ := .b) ())
    change bzVal (loopDetector.map (homCast (C := (CoendGpd X_susp D_bar).toCat) h2.symm h3
      (coendStep (X := X_susp) (D := D_bar) .a (x₁ := false) (x₂ := false) ⟨rfl⟩ (d₁ := .c) (d₂ := .b) ()))) = 0
    rw [hm, hbz_cast]
    have hld : loopDetector.map (coendStep (X := X_susp) (D := D_bar) .a (x₁ := false) (x₂ := false) ⟨rfl⟩ (d₁ := .c) (d₂ := .b) ()) =
        (loopPot false .b - loopPot false .c) :=
      coendLift_step X_susp D_bar BZ _ _ _ _ _ _ .a (x₁ := false) (x₂ := false) ⟨rfl⟩ (d₁ := .c) (d₂ := .b) ()
    rw [hld]
    decide
  have hγ_val : bzVal (loopDetector.map γ) = (1 : Int) := by
    have hc : loopDetector.map γ = BZ.toCat.comp (loopDetector.map step2) (loopDetector.map step1) :=
      loopDetector.map_comp step2 step1
    rw [hc]
    change bzVal (loopDetector.map step2) + bzVal (loopDetector.map step1) = 1
    rw [hstep1, hstep2]
    rfl
  have hid_val : bzVal (loopDetector.map ((CoendGpd X_susp D_bar).toCat.id p₀)) = (0 : Int) :=
    congrArg bzVal (loopDetector.map_id p₀)
  rw [hγ_val, hid_val] at hdet
  exact absurd hdet (by decide)

/-- Constant terminal diagram D_star = ConstUnit (opCat SpanCat). -/
private def D_star : GpdDiagram (opCat SpanCat) := ConstUnit (opCat SpanCat)

private lemma D_star_isObjContractible : IsObjContractible D_star :=
  fun _ => ⟨⟨()⟩, fun _ _ => ⟨()⟩, fun _ _ => rfl⟩

/-- The coend CoendGpd X_susp D_star is contractible (ordinary colimit = *). -/
private lemma coend_D_star_isContractible :
    IsContractibleGpd (CoendGpd X_susp D_star) := by
  let p₀ : CoendObj X_susp D_star := Quotient.mk (coendObjSetoid X_susp D_star) ⟨.b, ((), ())⟩
  have hall_eq : ∀ q : CoendObj X_susp D_star, q = p₀ := fun q =>
    Quotient.inductionOn q (fun raw => by
      rcases raw with ⟨s, ⟨x, d⟩⟩
      cases d
      cases s with
      | b => cases x; rfl
      | a => exact Quotient.sound (CoendObjEqv.step (X := X_susp) (D := D_star) SpanHom.ab x ())
      | c =>
        cases x
        exact (Quotient.sound (CoendObjEqv.step (X := X_susp) (D := D_star) SpanHom.ac false ())).symm.trans
          (Quotient.sound (CoendObjEqv.step (X := X_susp) (D := D_star) SpanHom.ab false ())))
  have hpath_nil : ∀ {a b : CoendObj X_susp D_star} (p : CoendPath X_susp D_star a b),
      Quotient.mk (coendHomSetoid X_susp D_star a b) p =
      homCast (C := (CoendGpd X_susp D_star).toCat) (hall_eq a).symm (hall_eq b).symm
        ((CoendGpd X_susp D_star).toCat.id p₀) := by
    intro a b p
    induction p with
    | nil a =>
      exact (homCast_id (C := (CoendGpd X_susp D_star).toCat) (hall_eq a).symm).symm
    | cons s mx md h1 h2 rest ih =>
      have hdecomp : Quotient.mk (coendHomSetoid X_susp D_star _ _)
          (CoendPath.cons s mx md h1 h2 rest) =
          (CoendGpd X_susp D_star).toCat.comp (Quotient.mk _ rest)
            (Quotient.mk _ (CoendPath.cons s mx md h1 h2 (.nil _))) := rfl
      rw [hdecomp, ih]
      cases h1; cases h2
      rename_i c x₁ x₂ d₁ d₂
      have hstep_id : Quotient.mk (coendHomSetoid X_susp D_star _ _)
          (CoendPath.cons s mx md rfl rfl (.nil _)) =
          homCast (C := (CoendGpd X_susp D_star).toCat)
            (hall_eq (Quotient.mk (coendObjSetoid X_susp D_star) ⟨s, (x₁, d₁)⟩)).symm
            (hall_eq (Quotient.mk (coendObjSetoid X_susp D_star) ⟨s, (x₂, d₂)⟩)).symm
            ((CoendGpd X_susp D_star).toCat.id p₀) := by
        cases d₁; cases d₂; cases md
        cases s with
        | a =>
          cases mx with | up hx =>
          subst hx
          have hi := coendStep_id (X := X_susp) (D := D_star) .a x₁ ()
          exact hi.trans (homCast_id (C := (CoendGpd X_susp D_star).toCat) (hall_eq _).symm).symm
        | b =>
          cases x₁; cases x₂; cases mx
          have hi := coendStep_id (X := X_susp) (D := D_star) .b () ()
          exact hi.trans (homCast_id (C := (CoendGpd X_susp D_star).toCat) (hall_eq _).symm).symm
        | c =>
          cases x₁; cases x₂; cases mx
          have hi := coendStep_id (X := X_susp) (D := D_star) .c () ()
          exact hi.trans (homCast_id (C := (CoendGpd X_susp D_star).toCat) (hall_eq _).symm).symm
      rw [hstep_id]
      have hcomp := homCast_comp (C := (CoendGpd X_susp D_star).toCat)
        (hall_eq (Quotient.mk (coendObjSetoid X_susp D_star) ⟨s, (x₁, d₁)⟩)).symm
        (hall_eq (Quotient.mk (coendObjSetoid X_susp D_star) ⟨s, (x₂, d₂)⟩)).symm
        (hall_eq c).symm
        ((CoendGpd X_susp D_star).toCat.id p₀) ((CoendGpd X_susp D_star).toCat.id p₀)
      exact hcomp.symm.trans (congrArg
        (homCast (C := (CoendGpd X_susp D_star).toCat)
          (hall_eq (Quotient.mk (coendObjSetoid X_susp D_star) ⟨s, (x₁, d₁)⟩)).symm
          (hall_eq c).symm)
        ((CoendGpd X_susp D_star).toCat.id_comp ((CoendGpd X_susp D_star).toCat.id p₀)))
  exact {
    inhab := ⟨p₀⟩
    hom_exists := fun a b =>
      ⟨homCast (C := (CoendGpd X_susp D_star).toCat) (hall_eq a).symm (hall_eq b).symm
        ((CoendGpd X_susp D_star).toCat.id p₀)⟩
    hom_unique := fun {a b} u v =>
      Quotient.inductionOn₂ u v (fun p q => (hpath_nil p).trans (hpath_nil q).symm)
  }

private lemma coends_not_weaklyEquiv :
    ¬ WeaklyEquivGpd (CoendGpd X_susp D_bar) (CoendGpd X_susp D_star) := by
  intro ⟨F, hF⟩
  have hCont_bar : IsContractibleGpd (CoendGpd X_susp D_bar) := {
    inhab := ⟨Quotient.mk (coendObjSetoid X_susp D_bar) ⟨.b, ((), ())⟩⟩
    hom_exists := fun a b => by
      obtain ⟨w⟩ := coend_D_star_isContractible.hom_exists (F.obj a) (F.obj b)
      obtain ⟨v, _⟩ := hF.full a b w
      exact ⟨v⟩
    hom_unique := fun {a b} v₁ v₂ =>
      hF.faithful a b v₁ v₂ (coend_D_star_isContractible.hom_unique (F.map v₁) (F.map v₂))
  }
  exact coend_D_bar_not_contractible hCont_bar

private lemma D_star_not_projCofibrant : ¬ IsProjCofibrant D_star := by
  intro hCof
  exact coends_not_weaklyEquiv
    (part2 SpanCat D_bar D_star D_bar_isProjCofibrant D_bar_isObjContractible
      hCof D_star_isObjContractible X_susp)

private theorem part34 :
    ∃ (I : SmallCat) (X : GpdDiagram I) (D₁ D₂ : GpdDiagram (opCat I)),
      IsProjCofibrant D₁ ∧
      IsObjContractible D₁ ∧
      ¬ IsContractibleGpd (CoendGpd X D₁) ∧
      IsObjContractible D₂ ∧
      ¬ IsProjCofibrant D₂ ∧
      IsContractibleGpd (CoendGpd X D₂) ∧
      ¬ WeaklyEquivGpd (CoendGpd X D₁) (CoendGpd X D₂) :=
  ⟨SpanCat, X_susp, D_bar, D_star,
    D_bar_isProjCofibrant, D_bar_isObjContractible, coend_D_bar_not_contractible,
    D_star_isObjContractible, D_star_not_projCofibrant, coend_D_star_isContractible,
    coends_not_weaklyEquiv⟩

end OMA.P_mo_408787

theorem OMA.solution : type_of% @OMA.S_mo_408787.main :=
  ⟨OMA.P_mo_408787.part1,
   OMA.P_mo_408787.part2,
   OMA.P_mo_408787.part34⟩
