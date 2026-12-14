import Mathlib

/-!
# The left action induced by a morphism of classifying stacks

Source: https://mathoverflow.net/questions/471905
Reference: Eugene Lerman, *Orbifolds as stacks*, Remark 4.18.

We use the smooth plots of the spaces involved. For manifolds one can take
smooth maps from open subsets of Euclidean spaces as plots. Preservation of
these plots is the chartwise criterion for smoothness. For a fiber product
along a submersion its plots are exactly the pairs of smooth component plots
with equal base maps.

The source of the functor below is the category of trivial principal
G-bundles with chosen presentations over G₀, G₁ and a point. These
are all the test manifolds needed in the construction. A presentation
over X is a smooth map a : X → G₀ and presents a*G₁. A bundle map over f : X → Y has a
smooth family of labels γ(x) : a(x) → b(f(x)), and sends (x,k) to
(f(x), γ(x)k). This description follows by evaluating a bundle map on
(x,1_{a(x)}) and using right equivariance. It applies to both maps over G₁
and maps from a point.

The target data record the projections, anchors and right actions of the
image principal H-bundles. A map of principal H-bundles over f identifies
its source smoothly with the pullback of its target along f. In the
classifying stack this is the cartesian property of bundle maps. The two
lift laws below are the inverse equations for that comparison, and plot
preservation is its smoothness. The functor is over the base and preserves
identities and composition.
-/

namespace OMA.S_mo_471905

universe u v
variable {J : Type v} {D : J → Type u}

structure Space (D : J → Type u) where
  Pt : Type u
  plot : ∀ j, (D j → Pt) → Prop
  constant : ∀ j (x : Pt), plot j (fun _ => x)

def Space.Smooth (X Y : Space D) (f : X.Pt → Y.Pt) : Prop :=
  ∀ j p, X.plot j p → Y.plot j (f ∘ p)

abbrev pointSpace (D : J → Type u) : Space D where
  Pt := PUnit
  plot _ _ := True
  constant _ _ := trivial

structure SmoothGroupoid (D : J → Type u) where
  Obj : Space D
  Arr : Space D
  src : Arr.Pt → Obj.Pt
  tgt : Arr.Pt → Obj.Pt
  unit : Obj.Pt → Arr.Pt
  mul (g h : Arr.Pt) : src g = tgt h → Arr.Pt
  src_unit : ∀ x, src (unit x) = x
  tgt_unit : ∀ x, tgt (unit x) = x
  src_mul : ∀ g h e, src (mul g h e) = src h
  tgt_mul : ∀ g h e, tgt (mul g h e) = tgt g
  mul_unit : ∀ g, mul g (unit (src g)) (tgt_unit _).symm = g
  unit_mul : ∀ g, mul (unit (tgt g)) g (src_unit _) = g
  mul_assoc : ∀ g h k (e : src g = tgt h) (d : src h = tgt k),
    mul (mul g h e) k ((src_mul g h e).trans d) =
      mul g (mul h k d) (e.trans (tgt_mul h k d).symm)
  inv : Arr.Pt → Arr.Pt
  src_inv : ∀ g, src (inv g) = tgt g
  tgt_inv : ∀ g, tgt (inv g) = src g
  mul_inv : ∀ g, mul g (inv g) (tgt_inv g).symm = unit (tgt g)
  inv_mul : ∀ g, mul (inv g) g (src_inv g) = unit (src g)
  src_smooth : Arr.Smooth Obj src
  tgt_smooth : Arr.Smooth Obj tgt
  unit_smooth : Obj.Smooth Arr unit
  inv_smooth : Arr.Smooth Arr inv
  mul_smooth : ∀ j a b (e : ∀ z, src (a z) = tgt (b z)),
    Arr.plot j a → Arr.plot j b → Arr.plot j (fun z => mul (a z) (b z) (e z))

inductive TestManifold where
  | objects
  | arrows
  | point

abbrev TestManifold.space (G : SmoothGroupoid D) : TestManifold → Space D
  | .objects => G.Obj
  | .arrows => G.Arr
  | .point => pointSpace D

structure Presentation (G : SmoothGroupoid D) where
  test : TestManifold
  obj : (test.space G).Pt → G.Obj.Pt
  obj_smooth : (test.space G).Smooth G.Obj obj

abbrev Presentation.base {G : SmoothGroupoid D} (X : Presentation G) :=
  X.test.space G

variable {G H : SmoothGroupoid D}

structure RegularMap (X Y : Presentation G) where
  base : X.base.Pt → Y.base.Pt
  label : X.base.Pt → G.Arr.Pt
  base_smooth : X.base.Smooth Y.base base
  label_smooth : X.base.Smooth G.Arr label
  src : ∀ x, G.src (label x) = X.obj x
  tgt : ∀ x, G.tgt (label x) = Y.obj (base x)

namespace RegularMap

def id (X : Presentation G) : RegularMap X X where
  base := fun x => x
  label := G.unit ∘ X.obj
  base_smooth := fun _ _ hp => hp
  label_smooth := fun j p hp => G.unit_smooth j _ (X.obj_smooth j p hp)
  src := fun x => G.src_unit (X.obj x)
  tgt := fun x => G.tgt_unit (X.obj x)

def comp {X Y Z : Presentation G} (a : RegularMap X Y) (b : RegularMap Y Z) :
    RegularMap X Z where
  base := b.base ∘ a.base
  label := fun x => G.mul (b.label (a.base x)) (a.label x)
    ((b.src (a.base x)).trans (a.tgt x).symm)
  base_smooth := fun j p hp => b.base_smooth j _ (a.base_smooth j p hp)
  label_smooth := fun j p hp =>
    G.mul_smooth j _ _ _ (b.label_smooth j _ (a.base_smooth j p hp)) (a.label_smooth j p hp)
  src := fun x => (G.src_mul _ _ _).trans (a.src x)
  tgt := fun x => (G.tgt_mul _ _ _).trans (b.tgt (a.base x))

end RegularMap

abbrev atlas (G : SmoothGroupoid D) : Presentation G :=
  ⟨.objects, fun x => x, fun _ _ hp => hp⟩

abbrev source (G : SmoothGroupoid D) : Presentation G :=
  ⟨.arrows, G.src, G.src_smooth⟩

abbrev target (G : SmoothGroupoid D) : Presentation G :=
  ⟨.arrows, G.tgt, G.tgt_smooth⟩

def overAtlas (X : Presentation G) : RegularMap X (atlas G) :=
  ⟨X.obj, G.unit ∘ X.obj, X.obj_smooth,
    fun j p hp => G.unit_smooth j _ (X.obj_smooth j p hp), (fun x => G.src_unit (X.obj x)),
    (fun x => G.tgt_unit (X.obj x))⟩

def universal (G : SmoothGroupoid D) : RegularMap (source G) (target G) :=
  ⟨fun x => x, fun x => x, fun _ _ hp => hp, fun _ _ hp => hp, fun _ => rfl, fun _ => rfl⟩

abbrev atPoint (x : G.Obj.Pt) : Presentation G :=
  ⟨.point, fun _ => x, fun j _ _ => G.Obj.constant j x⟩

def evaluate (X : Presentation G) (x : X.base.Pt) : RegularMap (atPoint (X.obj x)) X :=
  ⟨fun _ => x, fun _ => G.unit (X.obj x), fun j _ _ => X.base.constant j x,
    fun j _ _ => G.Arr.constant j _, fun _ => G.src_unit _, fun _ => G.tgt_unit _⟩

def pointArrow {x y : G.Obj.Pt} (g : G.Arr.Pt) (hs : G.src g = x) (ht : G.tgt g = y) :
    RegularMap (atPoint x) (atPoint y) :=
  ⟨fun z => z, fun _ => g, fun _ _ h => h, fun j _ _ => G.Arr.constant j g,
    fun _ => hs, fun _ => ht⟩

structure RightBundle (H : SmoothGroupoid D) (X : Space D) where
  total : Space D
  proj : total.Pt → X.Pt
  anchor : total.Pt → H.Obj.Pt
  proj_smooth : total.Smooth X proj
  anchor_smooth : total.Smooth H.Obj anchor
  act (p : total.Pt) (h : H.Arr.Pt) : H.tgt h = anchor p → total.Pt
  act_proj : ∀ p h e, proj (act p h e) = proj p
  act_anchor : ∀ p h e, anchor (act p h e) = H.src h
  act_unit : ∀ p, act p (H.unit (anchor p)) (H.tgt_unit _) = p
  act_mul : ∀ p h k (e : H.tgt h = anchor p) (d : H.tgt k = anchor (act p h e)),
    act (act p h e) k d =
      act p (H.mul h k ((act_anchor p h e).symm.trans d.symm))
        ((H.tgt_mul _ _ _).trans e)
  act_smooth : ∀ j p h (e : ∀ z, H.tgt (h z) = anchor (p z)),
    total.plot j p → H.Arr.plot j h → total.plot j (fun z => act (p z) (h z) (e z))
  proj_surjective : Function.Surjective proj
  principal : ∀ p q : total.Pt, proj p = proj q →
    ∃! k : {h : H.Arr.Pt // H.tgt h = anchor p}, act p k.1 k.2 = q

structure ImageMap {X Y : Presentation G} (a : RegularMap X Y)
    (P : RightBundle H X.base) (Q : RightBundle H Y.base) where
  hom : P.total.Pt → Q.total.Pt
  smooth : P.total.Smooth Q.total hom
  covers : ∀ p, Q.proj (hom p) = a.base (P.proj p)
  anchor : ∀ p, Q.anchor (hom p) = P.anchor p
  equivariant : ∀ p h (e : H.tgt h = P.anchor p),
    hom (P.act p h e) = Q.act (hom p) h (e.trans (anchor p).symm)
  lift (x : X.base.Pt) (q : Q.total.Pt) : Q.proj q = a.base x → P.total.Pt
  lift_proj : ∀ x q e, P.proj (lift x q e) = x
  hom_lift : ∀ x q e, hom (lift x q e) = q
  lift_hom : ∀ p, lift (P.proj p) (hom p) (covers p) = p
  lift_smooth : ∀ j x q (e : ∀ z, Q.proj (q z) = a.base (x z)),
    X.base.plot j x → Q.total.plot j q →
      P.total.plot j (fun z => lift (x z) (q z) (e z))

structure StackMap (G H : SmoothGroupoid D) where
  obj : (X : Presentation G) → RightBundle H X.base
  map : ∀ {X Y : Presentation G} (a : RegularMap X Y), ImageMap a (obj X) (obj Y)
  map_id : ∀ X p, (map (RegularMap.id X)).hom p = p
  map_comp : ∀ {X Y Z : Presentation G} (a : RegularMap X Y) (b : RegularMap Y Z) p,
    (map (a.comp b)).hom p = (map b).hom ((map a).hom p)

abbrev atlasBundle (F : StackMap G H) := F.obj (atlas G)

def pointTransport (F : StackMap G H) {x y : G.Obj.Pt} (g : G.Arr.Pt)
    (hs : G.src g = x) (ht : G.tgt g = y) (p : (atlasBundle F).total.Pt)
    (hp : (atlasBundle F).proj p = x) : (atlasBundle F).total.Pt :=
  let a := F.map (overAtlas (atPoint x))
  let b := F.map (overAtlas (atPoint y))
  b.hom ((F.map (pointArrow g hs ht)).hom (a.lift PUnit.unit p hp))

structure InducedAction (F : StackMap G H) where
  act (g : G.Arr.Pt) (p : (atlasBundle F).total.Pt) :
    (atlasBundle F).proj p = G.src g → (atlasBundle F).total.Pt
  smooth : ∀ j g p (e : ∀ z, (atlasBundle F).proj (p z) = G.src (g z)),
    G.Arr.plot j g → (atlasBundle F).total.plot j p →
      (atlasBundle F).total.plot j (fun z => act (g z) (p z) (e z))
  covers : ∀ g p e, (atlasBundle F).proj (act g p e) = G.tgt g
  unit : ∀ p, act (G.unit ((atlasBundle F).proj p)) p (G.src_unit _).symm = p
  mul : ∀ g h p (e : G.src g = G.tgt h) (d : (atlasBundle F).proj p = G.src h),
    act g (act h p d) ((covers h p d).trans e.symm) =
      act (G.mul g h e) p (d.trans (G.src_mul _ _ _).symm)
  anchor : ∀ g p e, (atlasBundle F).anchor (act g p e) = (atlasBundle F).anchor p
  commute : ∀ g p e h (d : H.tgt h = (atlasBundle F).anchor p),
    act g ((atlasBundle F).act p h d) (((atlasBundle F).act_proj p h d).trans e) =
      (atlasBundle F).act (act g p e) h (d.trans (anchor g p e).symm)
  induced : ∀ g p e, act g p e = pointTransport F g rfl rfl p e

/-- The image of the regular bundle has the smooth left action induced on fibers by the functor. -/
theorem main : ∀ (G H : SmoothGroupoid D) (F : StackMap G H),
    Nonempty (InducedAction F) := by
  sorry

end OMA.S_mo_471905
