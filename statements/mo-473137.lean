import Mathlib.Logic.Basic

/-!
# MathOverflow 473137: Presentation of Double Categories and Virtual Double Categories as Algebras for Monads on Inverse Categories

This file formalizes the problem of presenting both strict double categories
and virtual double categories (fc-multicategories) as algebras for monads on
copresheaf categories over inverse categories, including the extension to a
bijection between (virtual) double functors and algebra morphisms:

1. **Inverse categories `J = P × P` and `X` and copresheaf equivalences**:
   - `P = (1 ⇉ 0)` is the parallel-pair category and `J = P × P` is an inverse
     category (admitting a degree function strictly lowered by every
     non-identity morphism) whose copresheaf category `Set^J` is isomorphic to
     the category of double graphs `DblGraph`.
   - `X` is an inverse category (objects `obj` of degree 0, `vArr` and `hArr`
     of degree 1, and `cell n` for `n : Nat` of degree 2) whose copresheaf
     category `Set^X` is isomorphic to the category of virtual double graphs
     (fc-graphs) `VDblGraph`.
2. **Monadicity of strict double categories over `DblGraph ≅ Set^J`**:
   There exists a monad `M` on `DblGraph` whose category of Eilenberg-Moore
   algebras is isomorphic to the category of strict double categories and
   strict double functors (preserving the underlying double graph).
3. **Monadicity of virtual double categories over `VDblGraph ≅ Set^X`**:
   There exists a monad `M` on `VDblGraph` whose category of Eilenberg-Moore
   algebras is isomorphic to the category of virtual double categories and
   virtual double functors (preserving the underlying virtual double graph).
-/

namespace OMA.S_mo_473137

/-! ## Section 1: Small Categories, Inverse Categories, and Copresheaves -/

/-- A small category (objects and morphisms in `Type`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A small category is an inverse category (of finite height) if it admits a
    degree function `deg : Obj → Nat` that is strictly lowered by every
    non-identity morphism. -/
def IsInverseCat (C : SmallCat) : Prop :=
  ∃ deg : C.Obj → Nat,
    ∀ {x y : C.Obj} (f : C.Hom x y),
      (∃ h : x = y, Eq.ndrec (motive := fun z => C.Hom x z) (C.id x) h = f) ∨
      deg y < deg x

/-- A `Set`-valued copresheaf (functor `C → Type`) on a small category `C`. -/
structure Copresheaf (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {x y : C.Obj}, C.Hom x y → obj x → obj y
  map_id : ∀ (x : C.Obj) (a : obj x), map (C.id x) a = a
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) (a : obj x),
    map (C.comp g f) a = map g (map f a)

/-- A natural transformation between copresheaves on `C`. -/
structure CopresheafHom {C : SmallCat} (F G : Copresheaf C) where
  app : ∀ x : C.Obj, F.obj x → G.obj x
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y) (a : F.obj x),
    app y (F.map f a) = G.map f (app x a)

/-! ## Section 2: The Parallel-Pair Product `J = P × P` and Double Graphs -/

/-- Objects of the parallel-pair category `P = (1 ⇉ 0)`. -/
inductive ParObj : Type where
  | zero : ParObj
  | one : ParObj
  deriving DecidableEq

/-- Morphisms of `P = (1 ⇉ 0)`: identities plus `src, tgt : one → zero`. -/
inductive ParHom : ParObj → ParObj → Type where
  | id0 : ParHom ParObj.zero ParObj.zero
  | id1 : ParHom ParObj.one ParObj.one
  | src : ParHom ParObj.one ParObj.zero
  | tgt : ParHom ParObj.one ParObj.zero

/-- Identity morphism in `P`. -/
def parId : ∀ x : ParObj, ParHom x x
  | ParObj.zero => ParHom.id0
  | ParObj.one => ParHom.id1

/-- Composition in `P`. -/
def parComp : ∀ {x y z : ParObj}, ParHom y z → ParHom x y → ParHom x z
  | _, _, _, ParHom.id0, f => f
  | _, _, _, ParHom.id1, f => f
  | _, _, _, ParHom.src, ParHom.id1 => ParHom.src
  | _, _, _, ParHom.tgt, ParHom.id1 => ParHom.tgt

/-- The product category `J = P × P`. -/
def JCat : SmallCat where
  Obj := ParObj × ParObj
  Hom x y := ParHom x.1 y.1 × ParHom x.2 y.2
  id x := (parId x.1, parId x.2)
  comp g f := (parComp g.1 f.1, parComp g.2 f.2)
  id_comp := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f1, f2⟩
    cases f1 <;> cases f2 <;> rfl
  comp_id := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f1, f2⟩
    cases f1 <;> cases f2 <;> rfl
  comp_assoc := by
    rintro ⟨w1, w2⟩ ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ ⟨h1, h2⟩ ⟨g1, g2⟩ ⟨f1, f2⟩
    cases h1 <;> cases g1 <;> cases f1 <;> cases h2 <;> cases g2 <;> cases f2 <;> rfl

/-- A double graph (reflexive-free): objects, horizontal arrows, vertical arrows,
    and squares with compatible horizontal and vertical boundaries. -/
structure DblGraph where
  obj : Type
  hArr : Type
  vArr : Type
  sq : Type
  hSrc : hArr → obj
  hTgt : hArr → obj
  vSrc : vArr → obj
  vTgt : vArr → obj
  sqTop : sq → hArr
  sqBot : sq → hArr
  sqLeft : sq → vArr
  sqRight : sq → vArr
  tl_compat : ∀ α : sq, hSrc (sqTop α) = vSrc (sqLeft α)
  tr_compat : ∀ α : sq, hTgt (sqTop α) = vSrc (sqRight α)
  bl_compat : ∀ α : sq, hSrc (sqBot α) = vTgt (sqLeft α)
  br_compat : ∀ α : sq, hTgt (sqBot α) = vTgt (sqRight α)

/-- A morphism of double graphs. -/
structure DblGraphHom (X Y : DblGraph) where
  onObj : X.obj → Y.obj
  onH : X.hArr → Y.hArr
  onV : X.vArr → Y.vArr
  onSq : X.sq → Y.sq
  map_hSrc : ∀ f, Y.hSrc (onH f) = onObj (X.hSrc f)
  map_hTgt : ∀ f, Y.hTgt (onH f) = onObj (X.hTgt f)
  map_vSrc : ∀ u, Y.vSrc (onV u) = onObj (X.vSrc u)
  map_vTgt : ∀ u, Y.vTgt (onV u) = onObj (X.vTgt u)
  map_sqTop : ∀ α, Y.sqTop (onSq α) = onH (X.sqTop α)
  map_sqBot : ∀ α, Y.sqBot (onSq α) = onH (X.sqBot α)
  map_sqLeft : ∀ α, Y.sqLeft (onSq α) = onV (X.sqLeft α)
  map_sqRight : ∀ α, Y.sqRight (onSq α) = onV (X.sqRight α)

/-- Identity double graph morphism. -/
def DblGraphHom.id (X : DblGraph) : DblGraphHom X X where
  onObj := fun x => x
  onH := fun f => f
  onV := fun u => u
  onSq := fun α => α
  map_hSrc := fun _ => rfl
  map_hTgt := fun _ => rfl
  map_vSrc := fun _ => rfl
  map_vTgt := fun _ => rfl
  map_sqTop := fun _ => rfl
  map_sqBot := fun _ => rfl
  map_sqLeft := fun _ => rfl
  map_sqRight := fun _ => rfl

/-- Composition of double graph morphisms. -/
def DblGraphHom.comp {X Y Z : DblGraph}
    (g : DblGraphHom Y Z) (f : DblGraphHom X Y) : DblGraphHom X Z where
  onObj x := g.onObj (f.onObj x)
  onH h := g.onH (f.onH h)
  onV v := g.onV (f.onV v)
  onSq α := g.onSq (f.onSq α)
  map_hSrc h := (g.map_hSrc (f.onH h)).trans (congrArg g.onObj (f.map_hSrc h))
  map_hTgt h := (g.map_hTgt (f.onH h)).trans (congrArg g.onObj (f.map_hTgt h))
  map_vSrc v := (g.map_vSrc (f.onV v)).trans (congrArg g.onObj (f.map_vSrc v))
  map_vTgt v := (g.map_vTgt (f.onV v)).trans (congrArg g.onObj (f.map_vTgt v))
  map_sqTop α := (g.map_sqTop (f.onSq α)).trans (congrArg g.onH (f.map_sqTop α))
  map_sqBot α := (g.map_sqBot (f.onSq α)).trans (congrArg g.onH (f.map_sqBot α))
  map_sqLeft α := (g.map_sqLeft (f.onSq α)).trans (congrArg g.onV (f.map_sqLeft α))
  map_sqRight α := (g.map_sqRight (f.onSq α)).trans (congrArg g.onV (f.map_sqRight α))

/-! ## Section 3: The Inverse Category `X` and Virtual Double Graphs -/

/-- Objects of the indexing category `X` for virtual double graphs (fc-graphs):
    objects (degree 0), vertical arrows and horizontal arrows (degree 1), and
    `n`-ary multi-cells for each `n : Nat` (degree 2). -/
inductive XObj : Type where
  | obj : XObj
  | vArr : XObj
  | hArr : XObj
  | cell : Nat → XObj

/-- Morphisms of `X`. -/
inductive XHom : XObj → XObj → Type where
  | idObj : XHom XObj.obj XObj.obj
  | idV : XHom XObj.vArr XObj.vArr
  | idH : XHom XObj.hArr XObj.hArr
  | idCell (n : Nat) : XHom (XObj.cell n) (XObj.cell n)
  | vSrc : XHom XObj.vArr XObj.obj
  | vTgt : XHom XObj.vArr XObj.obj
  | hSrc : XHom XObj.hArr XObj.obj
  | hTgt : XHom XObj.hArr XObj.obj
  | cLeft (n : Nat) : XHom (XObj.cell n) XObj.vArr
  | cRight (n : Nat) : XHom (XObj.cell n) XObj.vArr
  | cBot (n : Nat) : XHom (XObj.cell n) XObj.hArr
  | cTopH (n : Nat) (i : Fin n) : XHom (XObj.cell n) XObj.hArr
  | cTopObj (n : Nat) (j : Fin (n + 1)) : XHom (XObj.cell n) XObj.obj
  | cBotSrc (n : Nat) : XHom (XObj.cell n) XObj.obj
  | cBotTgt (n : Nat) : XHom (XObj.cell n) XObj.obj

/-- Identity morphism in `X`. -/
def xId : ∀ x : XObj, XHom x x
  | XObj.obj => XHom.idObj
  | XObj.vArr => XHom.idV
  | XObj.hArr => XHom.idH
  | XObj.cell n => XHom.idCell n

/-- Composition in `X`. -/
def xComp : ∀ {x y z : XObj}, XHom y z → XHom x y → XHom x z
  | _, _, _, XHom.idObj, f => f
  | _, _, _, XHom.idV, f => f
  | _, _, _, XHom.idH, f => f
  | _, _, _, XHom.idCell _, f => f
  | _, _, _, XHom.vSrc, XHom.idV => XHom.vSrc
  | _, _, _, XHom.vTgt, XHom.idV => XHom.vTgt
  | _, _, _, XHom.hSrc, XHom.idH => XHom.hSrc
  | _, _, _, XHom.hTgt, XHom.idH => XHom.hTgt
  | _, _, _, XHom.cLeft n, XHom.idCell _ => XHom.cLeft n
  | _, _, _, XHom.cRight n, XHom.idCell _ => XHom.cRight n
  | _, _, _, XHom.cBot n, XHom.idCell _ => XHom.cBot n
  | _, _, _, XHom.cTopH n i, XHom.idCell _ => XHom.cTopH n i
  | _, _, _, XHom.cTopObj n j, XHom.idCell _ => XHom.cTopObj n j
  | _, _, _, XHom.cBotSrc n, XHom.idCell _ => XHom.cBotSrc n
  | _, _, _, XHom.cBotTgt n, XHom.idCell _ => XHom.cBotTgt n
  | _, _, _, XHom.vSrc, XHom.cLeft n => XHom.cTopObj n ⟨0, Nat.zero_lt_succ n⟩
  | _, _, _, XHom.vTgt, XHom.cLeft n => XHom.cBotSrc n
  | _, _, _, XHom.vSrc, XHom.cRight n => XHom.cTopObj n ⟨n, Nat.lt_succ_self n⟩
  | _, _, _, XHom.vTgt, XHom.cRight n => XHom.cBotTgt n
  | _, _, _, XHom.hSrc, XHom.cBot n => XHom.cBotSrc n
  | _, _, _, XHom.hTgt, XHom.cBot n => XHom.cBotTgt n
  | _, _, _, XHom.hSrc, XHom.cTopH n i => XHom.cTopObj n ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  | _, _, _, XHom.hTgt, XHom.cTopH n i => XHom.cTopObj n ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

/-- The indexing category `X` for virtual double graphs. -/
def XCat : SmallCat where
  Obj := XObj
  Hom := XHom
  id := xId
  comp := xComp
  id_comp := by
    intro x y f
    cases f <;> rfl
  comp_id := by
    intro x y f
    cases f <;> rfl
  comp_assoc := by
    intro w x y z h g f
    cases h <;> cases g <;> cases f <;> rfl

/-- A virtual double graph (fc-graph): objects, vertical arrows, horizontal
    arrows, and `n`-ary multi-cells whose top boundary is a chain of `n`
    horizontal arrows and whose bottom boundary is a single horizontal arrow. -/
structure VDblGraph where
  obj : Type
  vArr : Type
  hArr : Type
  cell : Nat → Type
  vSrc : vArr → obj
  vTgt : vArr → obj
  hSrc : hArr → obj
  hTgt : hArr → obj
  cLeft : ∀ {n : Nat}, cell n → vArr
  cRight : ∀ {n : Nat}, cell n → vArr
  cBot : ∀ {n : Nat}, cell n → hArr
  cTopH : ∀ {n : Nat}, cell n → Fin n → hArr
  cTopObj : ∀ {n : Nat}, cell n → Fin (n + 1) → obj
  cLeft_src : ∀ {n : Nat} (c : cell n), vSrc (cLeft c) = cTopObj c ⟨0, Nat.zero_lt_succ n⟩
  cRight_src : ∀ {n : Nat} (c : cell n), vSrc (cRight c) = cTopObj c ⟨n, Nat.lt_succ_self n⟩
  cLeft_tgt : ∀ {n : Nat} (c : cell n), vTgt (cLeft c) = hSrc (cBot c)
  cRight_tgt : ∀ {n : Nat} (c : cell n), vTgt (cRight c) = hTgt (cBot c)
  cTopH_src : ∀ {n : Nat} (c : cell n) (i : Fin n),
    hSrc (cTopH c i) = cTopObj c ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  cTopH_tgt : ∀ {n : Nat} (c : cell n) (i : Fin n),
    hTgt (cTopH c i) = cTopObj c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

/-- A morphism of virtual double graphs. -/
structure VDblGraphHom (X Y : VDblGraph) where
  onObj : X.obj → Y.obj
  onV : X.vArr → Y.vArr
  onH : X.hArr → Y.hArr
  onCell : ∀ {n : Nat}, X.cell n → Y.cell n
  map_vSrc : ∀ u, Y.vSrc (onV u) = onObj (X.vSrc u)
  map_vTgt : ∀ u, Y.vTgt (onV u) = onObj (X.vTgt u)
  map_hSrc : ∀ f, Y.hSrc (onH f) = onObj (X.hSrc f)
  map_hTgt : ∀ f, Y.hTgt (onH f) = onObj (X.hTgt f)
  map_cLeft : ∀ {n} (c : X.cell n), Y.cLeft (onCell c) = onV (X.cLeft c)
  map_cRight : ∀ {n} (c : X.cell n), Y.cRight (onCell c) = onV (X.cRight c)
  map_cBot : ∀ {n} (c : X.cell n), Y.cBot (onCell c) = onH (X.cBot c)
  map_cTopH : ∀ {n} (c : X.cell n) (i : Fin n), Y.cTopH (onCell c) i = onH (X.cTopH c i)
  map_cTopObj : ∀ {n} (c : X.cell n) (j : Fin (n + 1)), Y.cTopObj (onCell c) j = onObj (X.cTopObj c j)

/-- Identity virtual double graph morphism. -/
def VDblGraphHom.id (X : VDblGraph) : VDblGraphHom X X where
  onObj := fun x => x
  onV := fun u => u
  onH := fun f => f
  onCell := fun c => c
  map_vSrc := fun _ => rfl
  map_vTgt := fun _ => rfl
  map_hSrc := fun _ => rfl
  map_hTgt := fun _ => rfl
  map_cLeft := fun _ => rfl
  map_cRight := fun _ => rfl
  map_cBot := fun _ => rfl
  map_cTopH := fun _ _ => rfl
  map_cTopObj := fun _ _ => rfl

/-- Composition of virtual double graph morphisms. -/
def VDblGraphHom.comp {X Y Z : VDblGraph}
    (g : VDblGraphHom Y Z) (f : VDblGraphHom X Y) : VDblGraphHom X Z where
  onObj x := g.onObj (f.onObj x)
  onV u := g.onV (f.onV u)
  onH h := g.onH (f.onH h)
  onCell c := g.onCell (f.onCell c)
  map_vSrc u := (g.map_vSrc (f.onV u)).trans (congrArg g.onObj (f.map_vSrc u))
  map_vTgt u := (g.map_vTgt (f.onV u)).trans (congrArg g.onObj (f.map_vTgt u))
  map_hSrc h := (g.map_hSrc (f.onH h)).trans (congrArg g.onObj (f.map_hSrc h))
  map_hTgt h := (g.map_hTgt (f.onH h)).trans (congrArg g.onObj (f.map_hTgt h))
  map_cLeft c := (g.map_cLeft (f.onCell c)).trans (congrArg g.onV (f.map_cLeft c))
  map_cRight c := (g.map_cRight (f.onCell c)).trans (congrArg g.onV (f.map_cRight c))
  map_cBot c := (g.map_cBot (f.onCell c)).trans (congrArg g.onH (f.map_cBot c))
  map_cTopH c i := (g.map_cTopH (f.onCell c) i).trans (congrArg g.onH (f.map_cTopH c i))
  map_cTopObj c j := (g.map_cTopObj (f.onCell c) j).trans (congrArg g.onObj (f.map_cTopObj c j))

/-! ## Section 4: Monads on `DblGraph` and Strict Double Categories -/

/-- A monad on the category of double graphs `DblGraph ≅ Set^J`. -/
structure DblMonad where
  T : DblGraph → DblGraph
  map : ∀ {X Y : DblGraph}, DblGraphHom X Y → DblGraphHom (T X) (T Y)
  eta : ∀ X : DblGraph, DblGraphHom X (T X)
  mu : ∀ X : DblGraph, DblGraphHom (T (T X)) (T X)
  map_id : ∀ X : DblGraph, map (DblGraphHom.id X) = DblGraphHom.id (T X)
  map_comp : ∀ {X Y Z : DblGraph} (g : DblGraphHom Y Z) (f : DblGraphHom X Y),
    map (DblGraphHom.comp g f) = DblGraphHom.comp (map g) (map f)
  eta_nat : ∀ {X Y : DblGraph} (f : DblGraphHom X Y),
    DblGraphHom.comp (map f) (eta X) = DblGraphHom.comp (eta Y) f
  mu_nat : ∀ {X Y : DblGraph} (f : DblGraphHom X Y),
    DblGraphHom.comp (map f) (mu X) = DblGraphHom.comp (mu Y) (map (map f))
  mu_eta : ∀ X : DblGraph,
    DblGraphHom.comp (mu X) (eta (T X)) = DblGraphHom.id (T X)
  mu_map_eta : ∀ X : DblGraph,
    DblGraphHom.comp (mu X) (map (eta X)) = DblGraphHom.id (T X)
  mu_assoc : ∀ X : DblGraph,
    DblGraphHom.comp (mu X) (mu (T X)) = DblGraphHom.comp (mu X) (map (mu X))

/-- An Eilenberg-Moore algebra for a monad `M` on `DblGraph`. -/
structure DblMonadAlg (M : DblMonad) where
  carrier : DblGraph
  act : DblGraphHom (M.T carrier) carrier
  act_eta : DblGraphHom.comp act (M.eta carrier) = DblGraphHom.id carrier
  act_mu : DblGraphHom.comp act (M.mu carrier) = DblGraphHom.comp act (M.map act)

/-- A morphism of `M`-algebras on `DblGraph`. -/
structure DblAlgHom {M : DblMonad} (A B : DblMonadAlg M) where
  hom : DblGraphHom A.carrier B.carrier
  comm : DblGraphHom.comp hom A.act = DblGraphHom.comp B.act (M.map hom)

/-- A strict double category (internal category in `Cat`) on an underlying
    double graph. -/
structure StrictDblCat where
  graph : DblGraph
  hId : graph.obj → graph.hArr
  hComp : ∀ (g f : graph.hArr), graph.hSrc g = graph.hTgt f → graph.hArr
  vId : graph.obj → graph.vArr
  vComp : ∀ (v u : graph.vArr), graph.vSrc v = graph.vTgt u → graph.vArr
  sqHId : graph.vArr → graph.sq
  sqVId : graph.hArr → graph.sq
  sqHComp : ∀ (β α : graph.sq), graph.sqLeft β = graph.sqRight α → graph.sq
  sqVComp : ∀ (β α : graph.sq), graph.sqTop β = graph.sqBot α → graph.sq
  -- Horizontal arrow category axioms
  hId_src : ∀ x, graph.hSrc (hId x) = x
  hId_tgt : ∀ x, graph.hTgt (hId x) = x
  hComp_src : ∀ g f (h : graph.hSrc g = graph.hTgt f), graph.hSrc (hComp g f h) = graph.hSrc f
  hComp_tgt : ∀ g f (h : graph.hSrc g = graph.hTgt f), graph.hTgt (hComp g f h) = graph.hTgt g
  hId_comp : ∀ f, hComp (hId (graph.hTgt f)) f (hId_src _) = f
  hComp_id : ∀ f, hComp f (hId (graph.hSrc f)) (hId_tgt _).symm = f
  hComp_assoc : ∀ k g f (hkg : graph.hSrc k = graph.hTgt g) (hgf : graph.hSrc g = graph.hTgt f),
    hComp (hComp k g hkg) f ((hComp_src k g hkg).trans hgf) =
      hComp k (hComp g f hgf) (hkg.trans (hComp_tgt g f hgf).symm)
  -- Vertical arrow category axioms
  vId_src : ∀ x, graph.vSrc (vId x) = x
  vId_tgt : ∀ x, graph.vTgt (vId x) = x
  vComp_src : ∀ v u (h : graph.vSrc v = graph.vTgt u), graph.vSrc (vComp v u h) = graph.vSrc u
  vComp_tgt : ∀ v u (h : graph.vSrc v = graph.vTgt u), graph.vTgt (vComp v u h) = graph.vTgt v
  vId_comp : ∀ u, vComp (vId (graph.vTgt u)) u (vId_src _) = u
  vComp_id : ∀ u, vComp u (vId (graph.vSrc u)) (vId_tgt _).symm = u
  vComp_assoc : ∀ w v u (hwv : graph.vSrc w = graph.vTgt v) (hvu : graph.vSrc v = graph.vTgt u),
    vComp (vComp w v hwv) u ((vComp_src w v hwv).trans hvu) =
      vComp w (vComp v u hvu) (hwv.trans (vComp_tgt v u hvu).symm)
  -- Square boundary axioms
  sqHId_top : ∀ u, graph.sqTop (sqHId u) = hId (graph.vSrc u)
  sqHId_bot : ∀ u, graph.sqBot (sqHId u) = hId (graph.vTgt u)
  sqHId_left : ∀ u, graph.sqLeft (sqHId u) = u
  sqHId_right : ∀ u, graph.sqRight (sqHId u) = u
  sqVId_top : ∀ f, graph.sqTop (sqVId f) = f
  sqVId_bot : ∀ f, graph.sqBot (sqVId f) = f
  sqVId_left : ∀ f, graph.sqLeft (sqVId f) = vId (graph.hSrc f)
  sqVId_right : ∀ f, graph.sqRight (sqVId f) = vId (graph.hTgt f)
  sqHComp_top : ∀ β α (h : graph.sqLeft β = graph.sqRight α),
    graph.sqTop (sqHComp β α h) =
      hComp (graph.sqTop β) (graph.sqTop α)
        ((graph.tl_compat β).trans ((congrArg graph.vSrc h).trans (graph.tr_compat α).symm))
  sqHComp_bot : ∀ β α (h : graph.sqLeft β = graph.sqRight α),
    graph.sqBot (sqHComp β α h) =
      hComp (graph.sqBot β) (graph.sqBot α)
        ((graph.bl_compat β).trans ((congrArg graph.vTgt h).trans (graph.br_compat α).symm))
  sqHComp_left : ∀ β α (h : graph.sqLeft β = graph.sqRight α),
    graph.sqLeft (sqHComp β α h) = graph.sqLeft α
  sqHComp_right : ∀ β α (h : graph.sqLeft β = graph.sqRight α),
    graph.sqRight (sqHComp β α h) = graph.sqRight β
  sqVComp_top : ∀ β α (h : graph.sqTop β = graph.sqBot α),
    graph.sqTop (sqVComp β α h) = graph.sqTop α
  sqVComp_bot : ∀ β α (h : graph.sqTop β = graph.sqBot α),
    graph.sqBot (sqVComp β α h) = graph.sqBot β
  sqVComp_left : ∀ β α (h : graph.sqTop β = graph.sqBot α),
    graph.sqLeft (sqVComp β α h) =
      vComp (graph.sqLeft β) (graph.sqLeft α)
        ((graph.tl_compat β).symm.trans ((congrArg graph.hSrc h).trans (graph.bl_compat α)))
  sqVComp_right : ∀ β α (h : graph.sqTop β = graph.sqBot α),
    graph.sqRight (sqVComp β α h) =
      vComp (graph.sqRight β) (graph.sqRight α)
        ((graph.tr_compat β).symm.trans ((congrArg graph.hTgt h).trans (graph.br_compat α)))
  -- Square category axioms (horizontal and vertical)
  sqHId_comp : ∀ α, sqHComp (sqHId (graph.sqRight α)) α (sqHId_left _) = α
  sqHComp_id : ∀ α, sqHComp α (sqHId (graph.sqLeft α)) (sqHId_right _).symm = α
  sqHComp_assoc : ∀ γ β α (hγβ : graph.sqLeft γ = graph.sqRight β) (hβα : graph.sqLeft β = graph.sqRight α),
    sqHComp (sqHComp γ β hγβ) α ((sqHComp_left γ β hγβ).trans hβα) =
      sqHComp γ (sqHComp β α hβα) (hγβ.trans (sqHComp_right β α hβα).symm)
  sqVId_comp : ∀ α, sqVComp (sqVId (graph.sqBot α)) α (sqVId_top _) = α
  sqVComp_id : ∀ α, sqVComp α (sqVId (graph.sqTop α)) (sqVId_bot _).symm = α
  sqVComp_assoc : ∀ γ β α (hγβ : graph.sqTop γ = graph.sqBot β) (hβα : graph.sqTop β = graph.sqBot α),
    sqVComp (sqVComp γ β hγβ) α ((sqVComp_top γ β hγβ).trans hβα) =
      sqVComp γ (sqVComp β α hβα) (hγβ.trans (sqVComp_bot β α hβα).symm)
  -- Functoriality of identities and interchange law
  sqHId_vId : ∀ x, sqHId (vId x) = sqVId (hId x)
  sqHId_vComp : ∀ v u (h : graph.vSrc v = graph.vTgt u),
    sqHId (vComp v u h) = sqVComp (sqHId v) (sqHId u)
      ((sqHId_top v).trans ((congrArg hId h).trans (sqHId_bot u).symm))
  sqVId_hComp : ∀ g f (h : graph.hSrc g = graph.hTgt f),
    sqVId (hComp g f h) = sqHComp (sqVId g) (sqVId f)
      ((sqVId_left g).trans ((congrArg vId h).trans (sqVId_right f).symm))
  interchange : ∀ α11 α12 α21 α22
    (h1 : graph.sqLeft α12 = graph.sqRight α11)
    (h2 : graph.sqLeft α22 = graph.sqRight α21)
    (v1 : graph.sqTop α21 = graph.sqBot α11)
    (v2 : graph.sqTop α22 = graph.sqBot α12)
    (hv : graph.sqTop (sqHComp α22 α21 h2) = graph.sqBot (sqHComp α12 α11 h1))
    (hh : graph.sqLeft (sqVComp α22 α12 v2) = graph.sqRight (sqVComp α21 α11 v1)),
    sqVComp (sqHComp α22 α21 h2) (sqHComp α12 α11 h1) hv =
      sqHComp (sqVComp α22 α12 v2) (sqVComp α21 α11 v1) hh

/-- A strict double functor between strict double categories. -/
structure StrictDblFunctor (D E : StrictDblCat) where
  hom : DblGraphHom D.graph E.graph
  map_hId : ∀ x, hom.onH (D.hId x) = E.hId (hom.onObj x)
  map_hComp : ∀ g f (h : D.graph.hSrc g = D.graph.hTgt f),
    hom.onH (D.hComp g f h) =
      E.hComp (hom.onH g) (hom.onH f)
        ((hom.map_hSrc g).trans ((congrArg hom.onObj h).trans (hom.map_hTgt f).symm))
  map_vId : ∀ x, hom.onV (D.vId x) = E.vId (hom.onObj x)
  map_vComp : ∀ v u (h : D.graph.vSrc v = D.graph.vTgt u),
    hom.onV (D.vComp v u h) =
      E.vComp (hom.onV v) (hom.onV u)
        ((hom.map_vSrc v).trans ((congrArg hom.onObj h).trans (hom.map_vTgt u).symm))
  map_sqHId : ∀ u, hom.onSq (D.sqHId u) = E.sqHId (hom.onV u)
  map_sqVId : ∀ f, hom.onSq (D.sqVId f) = E.sqVId (hom.onH f)
  map_sqHComp : ∀ β α (h : D.graph.sqLeft β = D.graph.sqRight α),
    hom.onSq (D.sqHComp β α h) =
      E.sqHComp (hom.onSq β) (hom.onSq α)
        ((hom.map_sqLeft β).trans ((congrArg hom.onV h).trans (hom.map_sqRight α).symm))
  map_sqVComp : ∀ β α (h : D.graph.sqTop β = D.graph.sqBot α),
    hom.onSq (D.sqVComp β α h) =
      E.sqVComp (hom.onSq β) (hom.onSq α)
        ((hom.map_sqTop β).trans ((congrArg hom.onH h).trans (hom.map_sqBot α).symm))

/-! ## Section 5: Monads on `VDblGraph` and Virtual Double Categories -/

/-- A monad on the category of virtual double graphs `VDblGraph ≅ Set^X`. -/
structure VDblMonad where
  T : VDblGraph → VDblGraph
  map : ∀ {X Y : VDblGraph}, VDblGraphHom X Y → VDblGraphHom (T X) (T Y)
  eta : ∀ X : VDblGraph, VDblGraphHom X (T X)
  mu : ∀ X : VDblGraph, VDblGraphHom (T (T X)) (T X)
  map_id : ∀ X : VDblGraph, map (VDblGraphHom.id X) = VDblGraphHom.id (T X)
  map_comp : ∀ {X Y Z : VDblGraph} (g : VDblGraphHom Y Z) (f : VDblGraphHom X Y),
    map (VDblGraphHom.comp g f) = VDblGraphHom.comp (map g) (map f)
  eta_nat : ∀ {X Y : VDblGraph} (f : VDblGraphHom X Y),
    VDblGraphHom.comp (map f) (eta X) = VDblGraphHom.comp (eta Y) f
  mu_nat : ∀ {X Y : VDblGraph} (f : VDblGraphHom X Y),
    VDblGraphHom.comp (map f) (mu X) = VDblGraphHom.comp (mu Y) (map (map f))
  mu_eta : ∀ X : VDblGraph,
    VDblGraphHom.comp (mu X) (eta (T X)) = VDblGraphHom.id (T X)
  mu_map_eta : ∀ X : VDblGraph,
    VDblGraphHom.comp (mu X) (map (eta X)) = VDblGraphHom.id (T X)
  mu_assoc : ∀ X : VDblGraph,
    VDblGraphHom.comp (mu X) (mu (T X)) = VDblGraphHom.comp (mu X) (map (mu X))

/-- An Eilenberg-Moore algebra for a monad `M` on `VDblGraph`. -/
structure VDblMonadAlg (M : VDblMonad) where
  carrier : VDblGraph
  act : VDblGraphHom (M.T carrier) carrier
  act_eta : VDblGraphHom.comp act (M.eta carrier) = VDblGraphHom.id carrier
  act_mu : VDblGraphHom.comp act (M.mu carrier) = VDblGraphHom.comp act (M.map act)

/-- A morphism of `M`-algebras on `VDblGraph`. -/
structure VDblAlgHom {M : VDblMonad} (A B : VDblMonadAlg M) where
  hom : VDblGraphHom A.carrier B.carrier
  comm : VDblGraphHom.comp hom A.act = VDblGraphHom.comp B.act (M.map hom)

/-- Total type of multi-cells of a virtual double graph `Y`. -/
abbrev AnyCell (Y : VDblGraph) : Type := Sigma Y.cell

/-- Top horizontal arrows of an `AnyCell` as a list of length `c.1`. -/
def anyCellTopList {Y : VDblGraph} (c : AnyCell Y) : List Y.hArr :=
  List.ofFn (Y.cTopH c.2)

/-- Top-left object of an `AnyCell`. -/
def anyCellTopLeft {Y : VDblGraph} (c : AnyCell Y) : Y.obj :=
  Y.cTopObj c.2 ⟨0, Nat.zero_lt_succ c.1⟩

/-- Rightmost vertical arrow of a composable list of cells with initial left
    vertical arrow `w`. -/
def lastVert {Y : VDblGraph} (w : Y.vArr) : List (AnyCell Y) → Y.vArr
  | [] => w
  | [d] => Y.cRight d.2
  | _ :: d2 :: ds => lastVert (Y.cLeft d2.2) (d2 :: ds)

/-- Compatibility condition for vertically composing a bottom cell `c` with
    initial left vertical arrow `w` and top list of cells `ds` (unifying both
    the 0-ary precomposition case `ds = []` and the positive-arity
    multicategorical composition case `ds.length = c.1 ≥ 1`). -/
def ValidCellComp (Y : VDblGraph) (c : AnyCell Y) (w : Y.vArr) (ds : List (AnyCell Y)) : Prop :=
  Y.vTgt w = anyCellTopLeft c ∧
  ds.map (fun d => Y.cBot d.2) = anyCellTopList c ∧
  (∀ d ds', ds = d :: ds' → Y.cLeft d.2 = w) ∧
  (∀ i : Nat, ∀ h1 : i < ds.length, ∀ h2 : i + 1 < ds.length,
    Y.cRight (ds[i]'h1).2 = Y.cLeft (ds[i + 1]'h2).2)

/-- Map an `AnyCell` along a virtual double graph morphism. -/
def mapAnyCell {X Y : VDblGraph} (f : VDblGraphHom X Y) (c : AnyCell X) : AnyCell Y :=
  ⟨c.1, f.onCell c.2⟩

/-- Splitting a second-layer list `es` along the arities of first-layer cells
    `ds`, returning the list of `(sub_left_vert, sub_es)` pairs for recursive
    composition. -/
def splitForComp {Y : VDblGraph} :
    List (AnyCell Y) → Y.vArr → List (AnyCell Y) → List (AnyCell Y × Y.vArr × List (AnyCell Y))
  | [], _, _ => []
  | d :: ds, w, es =>
    let sub := es.take d.1
    let rest := es.drop d.1
    let nextW := lastVert w sub
    (d, w, sub) :: splitForComp ds nextW rest

/-- A virtual double category (fc-multicategory, Cruttwell-Shulman) on an
    underlying virtual double graph, with unified cell composition `cComp`
    covering both 0-ary precomposition and positive-arity multicategorical
    composition. -/
structure VirtualDblCat where
  graph : VDblGraph
  vId : graph.obj → graph.vArr
  vComp : ∀ (v u : graph.vArr), graph.vSrc v = graph.vTgt u → graph.vArr
  cId : graph.hArr → AnyCell graph
  cComp : ∀ (c : AnyCell graph) (w : graph.vArr) (ds : List (AnyCell graph)),
    ValidCellComp graph c w ds → AnyCell graph
  -- Vertical category axioms
  vId_src : ∀ x, graph.vSrc (vId x) = x
  vId_tgt : ∀ x, graph.vTgt (vId x) = x
  vComp_src : ∀ v u (h : graph.vSrc v = graph.vTgt u), graph.vSrc (vComp v u h) = graph.vSrc u
  vComp_tgt : ∀ v u (h : graph.vSrc v = graph.vTgt u), graph.vTgt (vComp v u h) = graph.vTgt v
  vId_comp : ∀ u, vComp (vId (graph.vTgt u)) u (vId_src _) = u
  vComp_id : ∀ u, vComp u (vId (graph.vSrc u)) (vId_tgt _).symm = u
  vComp_assoc : ∀ w v u (hwv : graph.vSrc w = graph.vTgt v) (hvu : graph.vSrc v = graph.vTgt u),
    vComp (vComp w v hwv) u ((vComp_src w v hwv).trans hvu) =
      vComp w (vComp v u hvu) (hwv.trans (vComp_tgt v u hvu).symm)
  -- Identity 1-ary cell boundaries
  cId_arity : ∀ f, (cId f).1 = 1
  cId_topList : ∀ f, anyCellTopList (cId f) = [f]
  cId_bot : ∀ f, graph.cBot (cId f).2 = f
  cId_left : ∀ f, graph.cLeft (cId f).2 = vId (graph.hSrc f)
  cId_right : ∀ f, graph.cRight (cId f).2 = vId (graph.hTgt f)
  -- Composite cell boundaries
  cComp_topList : ∀ c w ds (hv : ValidCellComp graph c w ds),
    anyCellTopList (cComp c w ds hv) = ds.flatMap anyCellTopList
  cComp_bot : ∀ c w ds (hv : ValidCellComp graph c w ds),
    graph.cBot (cComp c w ds hv).2 = graph.cBot c.2
  cComp_left : ∀ c w ds (hv : ValidCellComp graph c w ds),
    graph.cLeft (cComp c w ds hv).2 =
      vComp (graph.cLeft c.2) w ((graph.cLeft_src c.2).trans hv.1.symm)
  cComp_right : ∀ c w ds (hv : ValidCellComp graph c w ds)
      (hr : graph.vSrc (graph.cRight c.2) = graph.vTgt (lastVert w ds)),
    graph.cRight (cComp c w ds hv).2 = vComp (graph.cRight c.2) (lastVert w ds) hr
  -- Virtual double category laws: left unit, right unit, and associativity
  cComp_left_unit : ∀ (c : AnyCell graph)
      (hv : ValidCellComp graph c (vId (anyCellTopLeft c)) ((anyCellTopList c).map cId)),
    cComp c (vId (anyCellTopLeft c)) ((anyCellTopList c).map cId) hv = c
  cComp_right_unit : ∀ (d : AnyCell graph)
      (hv : ValidCellComp graph (cId (graph.cBot d.2)) (graph.cLeft d.2) [d]),
    cComp (cId (graph.cBot d.2)) (graph.cLeft d.2) [d] hv = d
  cComp_assoc : ∀ (c : AnyCell graph) (w1 : graph.vArr) (ds : List (AnyCell graph))
      (hv1 : ValidCellComp graph c w1 ds)
      (w2 : graph.vArr) (es : List (AnyCell graph))
      (hv2 : ValidCellComp graph (cComp c w1 ds hv1) w2 es)
      (hw12 : graph.vSrc w1 = graph.vTgt w2)
      (ds' : List (AnyCell graph))
      (_ : ds'.length = ds.length ∧
        ∀ (i : Nat) (h1 : i < ds'.length) (h2 : i < (splitForComp ds w2 es).length),
          let p := (splitForComp ds w2 es)[i]'h2
          ∃ hvp : ValidCellComp graph p.1 p.2.1 p.2.2,
            ds'[i]'h1 = cComp p.1 p.2.1 p.2.2 hvp)
      (hv3 : ValidCellComp graph c (vComp w1 w2 hw12) ds'),
    cComp (cComp c w1 ds hv1) w2 es hv2 = cComp c (vComp w1 w2 hw12) ds' hv3

/-- A virtual double functor between virtual double categories. -/
structure VirtualDblFunctor (D E : VirtualDblCat) where
  hom : VDblGraphHom D.graph E.graph
  map_vId : ∀ x, hom.onV (D.vId x) = E.vId (hom.onObj x)
  map_vComp : ∀ v u (h : D.graph.vSrc v = D.graph.vTgt u),
    hom.onV (D.vComp v u h) =
      E.vComp (hom.onV v) (hom.onV u)
        ((hom.map_vSrc v).trans ((congrArg hom.onObj h).trans (hom.map_vTgt u).symm))
  map_cId : ∀ f, mapAnyCell hom (D.cId f) = E.cId (hom.onH f)
  map_cComp : ∀ c w ds (hv : ValidCellComp D.graph c w ds)
      (hv' : ValidCellComp E.graph (mapAnyCell hom c) (hom.onV w) (ds.map (mapAnyCell hom))),
    mapAnyCell hom (D.cComp c w ds hv) =
      E.cComp (mapAnyCell hom c) (hom.onV w) (ds.map (mapAnyCell hom)) hv'

/-! ## Main Theorem -/

/-- Main theorem for MathOverflow 473137:
    1. `J = P × P` and `X` are inverse categories, with categorical isomorphisms
       `Copresheaf J ≅ DblGraph` and `Copresheaf X ≅ VDblGraph`.
    2. Strict double categories and strict double functors are presented as
       algebras and algebra morphisms for a monad on `DblGraph ≅ Set^J`.
    3. Virtual double categories and virtual double functors are presented as
       algebras and algebra morphisms for a monad on `VDblGraph ≅ Set^X`. -/
theorem main :
    -- Part 1: Inverse categories J = P × P and X, and copresheaf isomorphisms
    (IsInverseCat JCat ∧
     (∃ (toG : Copresheaf JCat → DblGraph) (ofG : DblGraph → Copresheaf JCat),
       (∀ F, ofG (toG F) = F) ∧ (∀ G, toG (ofG G) = G) ∧
       (∀ F1 F2 : Copresheaf JCat,
         ∃ (toH : CopresheafHom F1 F2 → DblGraphHom (toG F1) (toG F2))
           (ofH : DblGraphHom (toG F1) (toG F2) → CopresheafHom F1 F2),
           (∀ α, ofH (toH α) = α) ∧ (∀ β, toH (ofH β) = β))) ∧
     IsInverseCat XCat ∧
     (∃ (toVG : Copresheaf XCat → VDblGraph) (ofVG : VDblGraph → Copresheaf XCat),
       (∀ F, ofVG (toVG F) = F) ∧ (∀ G, toVG (ofVG G) = G) ∧
       (∀ F1 F2 : Copresheaf XCat,
         ∃ (toH : CopresheafHom F1 F2 → VDblGraphHom (toVG F1) (toVG F2))
           (ofH : VDblGraphHom (toVG F1) (toVG F2) → CopresheafHom F1 F2),
           (∀ α, ofH (toH α) = α) ∧ (∀ β, toH (ofH β) = β)))) ∧
    -- Part 2: Presentation of strict double categories as algebras for a monad on DblGraph ≅ Set^J
    (∃ (M : DblMonad)
       (toCat : DblMonadAlg M → StrictDblCat)
       (ofCat : StrictDblCat → DblMonadAlg M),
       (∀ A, (toCat A).graph = A.carrier) ∧
       (∀ A, ofCat (toCat A) = A) ∧
       (∀ D, toCat (ofCat D) = D) ∧
       (∀ A B : DblMonadAlg M,
         ∃ (toF : DblAlgHom A B → StrictDblFunctor (toCat A) (toCat B))
           (ofF : StrictDblFunctor (toCat A) (toCat B) → DblAlgHom A B),
           (∀ f, ofF (toF f) = f) ∧ (∀ F, toF (ofF F) = F))) ∧
    -- Part 3: Presentation of virtual double categories as algebras for a monad on VDblGraph ≅ Set^X
    (∃ (M : VDblMonad)
       (toVCat : VDblMonadAlg M → VirtualDblCat)
       (ofVCat : VirtualDblCat → VDblMonadAlg M),
       (∀ A, (toVCat A).graph = A.carrier) ∧
       (∀ A, ofVCat (toVCat A) = A) ∧
       (∀ D, toVCat (ofVCat D) = D) ∧
       (∀ A B : VDblMonadAlg M,
         ∃ (toF : VDblAlgHom A B → VirtualDblFunctor (toVCat A) (toVCat B))
           (ofF : VirtualDblFunctor (toVCat A) (toVCat B) → VDblAlgHom A B),
           (∀ f, ofF (toF f) = f) ∧ (∀ F, toF (ofF F) = F))) := by
  sorry

end OMA.S_mo_473137
