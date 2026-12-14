import OMAStatements.S_mo_471905

open OMA.S_mo_471905

universe u v
variable {J : Type v} {D : J → Type u} {G H : SmoothGroupoid D}

private theorem regularMap_ext {X Y : Presentation G} {a b : RegularMap X Y}
    (hb : a.base = b.base) (hl : a.label = b.label) : a = b := by
  cases a
  cases b
  cases hb
  cases hl
  rfl

private theorem lift_unique {X Y : Presentation G} {a : RegularMap X Y}
    {P : RightBundle H X.base} {Q : RightBundle H Y.base} (m : ImageMap a P Q)
    {x q e} (p : P.total.Pt) (hx : P.proj p = x) (hq : m.hom p = q) :
    m.lift x q e = p := by
  subst x
  subst q
  exact m.lift_hom p

private def sourceMap (F : StackMap G H) :=
  F.map (overAtlas (source G))

private def multiplyMap (F : StackMap G H) :=
  F.map ((universal G).comp (overAtlas (target G)))

private def action (F : StackMap G H) (g : G.Arr.Pt) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = G.src g) : (atlasBundle F).total.Pt :=
  (multiplyMap F).hom ((sourceMap F).lift g p e)

private theorem action_covers (F : StackMap G H) (g p e) :
    (atlasBundle F).proj (action F g p e) = G.tgt g :=
  ((multiplyMap F).covers _).trans (congrArg G.tgt ((sourceMap F).lift_proj g p e))

private theorem action_anchor (F : StackMap G H) (g p e) :
    (atlasBundle F).anchor (action F g p e) = (atlasBundle F).anchor p := by
  let m := sourceMap F
  let q := m.lift g p e
  calc
    (atlasBundle F).anchor (action F g p e) = (F.obj (source G)).anchor q :=
      (multiplyMap F).anchor q
    _ = (atlasBundle F).anchor (m.hom q) := (m.anchor q).symm
    _ = (atlasBundle F).anchor p := congrArg _ (m.hom_lift g p e)

private theorem lift_act {X Y : Presentation G} {a : RegularMap X Y}
    {P : RightBundle H X.base} {Q : RightBundle H Y.base} (m : ImageMap a P Q)
    (x : X.base.Pt) (p : Q.total.Pt) (e : Q.proj p = a.base x)
    (h : H.Arr.Pt) (d : H.tgt h = Q.anchor p) :
    m.lift x (Q.act p h d) ((Q.act_proj p h d).trans e) =
      P.act (m.lift x p e) h
        (d.trans ((congrArg Q.anchor (m.hom_lift x p e)).symm.trans (m.anchor _))) := by
  let q := m.lift x p e
  have hq := m.hom_lift x p e
  apply lift_unique m
  · exact (P.act_proj _ _ _).trans (m.lift_proj x p e)
  · have hact : ∀ (r : Q.total.Pt) (hr : r = p) (dr : H.tgt h = Q.anchor r),
        Q.act r h dr = Q.act p h d := by
      intro r hr dr
      subst r
      rfl
    exact (m.equivariant q _ _).trans (hact _ hq _)

private theorem action_commute (F : StackMap G H) (g p e h d) :
    action F g ((atlasBundle F).act p h d) (((atlasBundle F).act_proj p h d).trans e) =
      (atlasBundle F).act (action F g p e) h (d.trans (action_anchor F g p e).symm) := by
  exact (congrArg (multiplyMap F).hom (lift_act (sourceMap F) g p e h d)).trans
    ((multiplyMap F).equivariant _ h _)

private theorem source_point (g : G.Arr.Pt) :
    (evaluate (source G) g).comp (overAtlas (source G)) = overAtlas (atPoint (G.src g)) := by
  apply regularMap_ext
  · rfl
  funext z
  let x := G.src g
  have compat : ∀ (y : G.Obj.Pt) (hy : y = G.src (G.unit x))
      (e : G.src (G.unit x) = G.tgt (G.unit y)), G.mul (G.unit x) (G.unit y) e = G.unit x := by
    intro y hy e
    subst y
    exact G.mul_unit (G.unit x)
  exact compat x (G.src_unit x).symm _

private theorem multiply_point (g : G.Arr.Pt) :
    (evaluate (source G) g).comp ((universal G).comp (overAtlas (target G))) =
      (pointArrow g rfl rfl).comp (overAtlas (atPoint (G.tgt g))) := by
  apply regularMap_ext
  · rfl
  funext z
  change G.mul (G.mul (G.unit (G.tgt g)) g _) (G.unit (G.src g)) _ =
    G.mul (G.unit (G.tgt g)) g _
  have compat : ∀ (k : G.Arr.Pt) (h : k = g) (e : G.src k = G.tgt (G.unit (G.src g))),
      G.mul k (G.unit (G.src g)) e = g := by
    intro k h e
    subst k
    exact G.mul_unit g
  exact (compat _ (G.unit_mul g) _).trans (G.unit_mul g).symm

/-- The smooth map built over the full arrow manifold agrees with fiberwise transport. -/
private theorem action_induced (F : StackMap G H) (g p e) :
    action F g p e = pointTransport F g rfl rfl p e := by
  let ev := evaluate (source G) g
  let a := F.map (overAtlas (atPoint (G.src g)))
  let q := a.lift PUnit.unit p e
  have hs : (sourceMap F).hom ((F.map ev).hom q) = p := by
    calc
      _ = (F.map (ev.comp (overAtlas (source G)))).hom q :=
        (F.map_comp ev (overAtlas (source G)) q).symm
      _ = p := by
        dsimp [ev]
        rw [source_point]
        exact a.hom_lift PUnit.unit p e
  have hl : (sourceMap F).lift g p e = (F.map ev).hom q :=
    lift_unique (sourceMap F) _ ((F.map ev).covers q) hs
  calc
    action F g p e = (multiplyMap F).hom ((F.map ev).hom q) :=
      congrArg (multiplyMap F).hom hl
    _ = (F.map (ev.comp ((universal G).comp (overAtlas (target G))))).hom q :=
      (F.map_comp ev _ q).symm
    _ = (F.map ((pointArrow g rfl rfl).comp (overAtlas (atPoint (G.tgt g))))).hom q := by
      dsimp [ev]
      rw [multiply_point]
    _ = pointTransport F g rfl rfl p e := F.map_comp _ _ q

private theorem action_at (F : StackMap G H) {x y : G.Obj.Pt} (g : G.Arr.Pt)
    (hs : G.src g = x) (ht : G.tgt g = y) (p : (atlasBundle F).total.Pt)
    (hp : (atlasBundle F).proj p = x) :
    action F g p (hp.trans hs.symm) = pointTransport F g hs ht p hp := by
  subst x
  subst y
  exact action_induced F g p hp

private theorem point_unit (F : StackMap G H) (x : G.Obj.Pt) (p) (e) :
    pointTransport F (G.unit x) (G.src_unit x) (G.tgt_unit x) p e = p := by
  have hi : pointArrow (G.unit x) (G.src_unit x) (G.tgt_unit x) =
      RegularMap.id (atPoint x) := regularMap_ext rfl rfl
  let a := F.map (overAtlas (atPoint x))
  let q := a.lift PUnit.unit p e
  have hq : (F.map (pointArrow (G.unit x) (G.src_unit x) (G.tgt_unit x))).hom q = q :=
    (congrArg (fun b => (F.map b).hom q) hi).trans (F.map_id _ q)
  exact (congrArg a.hom hq).trans (a.hom_lift PUnit.unit p e)

private theorem point_mul (F : StackMap G H) {x y z : G.Obj.Pt}
    (g h : G.Arr.Pt) (gs : G.src g = y) (gt : G.tgt g = z)
    (hs : G.src h = x) (ht : G.tgt h = y) (p : (atlasBundle F).total.Pt)
    (hp : (atlasBundle F).proj p = x)
    (hq : (atlasBundle F).proj (pointTransport F h hs ht p hp) = y) :
    pointTransport F g gs gt (pointTransport F h hs ht p hp) hq =
      pointTransport F (G.mul g h (gs.trans ht.symm))
        ((G.src_mul _ _ _).trans hs) ((G.tgt_mul _ _ _).trans gt) p hp := by
  let a := F.map (overAtlas (atPoint x))
  let b := F.map (overAtlas (atPoint y))
  let c := F.map (overAtlas (atPoint z))
  let f := pointArrow h hs ht
  let k := pointArrow g gs gt
  let q := (F.map f).hom (a.lift PUnit.unit p hp)
  have hl : b.lift PUnit.unit (b.hom q) hq = q :=
    lift_unique b q (Subsingleton.elim _ _) rfl
  have hc : f.comp k = pointArrow (G.mul g h (gs.trans ht.symm))
      ((G.src_mul _ _ _).trans hs) ((G.tgt_mul _ _ _).trans gt) :=
    regularMap_ext rfl rfl
  calc
    _ = c.hom ((F.map k).hom q) := congrArg (c.hom ∘ (F.map k).hom) hl
    _ = c.hom ((F.map (f.comp k)).hom (a.lift PUnit.unit p hp)) :=
      congrArg c.hom (F.map_comp f k (a.lift PUnit.unit p hp)).symm
    _ = _ := congrArg (fun m => c.hom ((F.map m).hom (a.lift PUnit.unit p hp))) hc

private theorem action_mul (F : StackMap G H) (g h p e d) :
    action F g (action F h p d) ((action_covers F h p d).trans e.symm) =
      action F (G.mul g h e) p (d.trans (G.src_mul _ _ _).symm) := by
  let q := action F h p d
  let r := pointTransport F h rfl rfl p d
  have hr : q = r := action_induced F h p d
  have hrproj : (atlasBundle F).proj r = G.tgt h :=
    (congrArg (atlasBundle F).proj hr).symm.trans (action_covers F h p d)
  have change_point : ∀ (r' : (atlasBundle F).total.Pt) (hr' : q = r')
      (hproj : (atlasBundle F).proj r' = G.tgt h),
      pointTransport F g e rfl q (action_covers F h p d) =
        pointTransport F g e rfl r' hproj := by
    intro r' hr' hproj
    subst r'
    rfl
  calc
    _ = pointTransport F g e rfl q (action_covers F h p d) :=
      action_at F g e rfl q (action_covers F h p d)
    _ = pointTransport F g e rfl r hrproj := change_point r hr hrproj
    _ = pointTransport F (G.mul g h e) (G.src_mul _ _ _) (G.tgt_mul _ _ _) p d :=
      point_mul F g h e rfl rfl rfl p d hrproj
    _ = _ := (action_at F _ (G.src_mul _ _ _) (G.tgt_mul _ _ _) p d).symm

theorem OMA.solution : type_of% @OMA.S_mo_471905.main := by
  intro J D G H F
  exact ⟨{
    act := action F
    smooth := fun j g p e hg hp =>
      (multiplyMap F).smooth j _ ((sourceMap F).lift_smooth j g p e hg hp)
    covers := action_covers F
    unit := fun p =>
      (action_at F _ (G.src_unit _) (G.tgt_unit _) p rfl).trans (point_unit F _ p rfl)
    mul := action_mul F
    anchor := action_anchor F
    commute := action_commute F
    induced := action_induced F
  }⟩
