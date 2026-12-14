import Mathlib.Logic.Equiv.Defs

-- Problem: Whiskering a monad (MathOverflow 188063, Matthew Sartwell)
-- Formalization: General categorical whiskering of a monad via mapping cylinders
-- in a cylinder category, yielding a monad T' with cofibration unit (HEP),
-- a monad morphism pi : T' -> T that is a strong deformation retraction
-- (hence homotopy equivalence) on every object, functoriality in monad morphisms,
-- and concrete topological positive and negative witnesses on TopSpace.

namespace OMA.S_mo_188063

/-- A small-hom category with objects in Type 1 and morphisms in Type. -/
structure SmallCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A monad on a category C. -/
structure MonadData (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : {X Y : C.Obj} → C.Hom X Y → C.Hom (obj X) (obj Y)
  eta : (X : C.Obj) → C.Hom X (obj X)
  mul : (X : C.Obj) → C.Hom (obj (obj X)) (obj X)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (eta Y) = C.comp (eta X) (map f)
  mul_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map (map f)) (mul Y) = C.comp (mul X) (map f)
  unit_left : ∀ X : C.Obj, C.comp (eta (obj X)) (mul X) = C.id (obj X)
  unit_right : ∀ X : C.Obj, C.comp (map (eta X)) (mul X) = C.id (obj X)
  assoc : ∀ X : C.Obj, C.comp (map (mul X)) (mul X) = C.comp (mul (obj X)) (mul X)

/-- Proposition stating that given operations (obj, map, eta, mul) form a monad on C. -/
structure IsMonad (C : SmallCat)
    (obj : C.Obj → C.Obj)
    (map : {X Y : C.Obj} → C.Hom X Y → C.Hom (obj X) (obj Y))
    (eta : (X : C.Obj) → C.Hom X (obj X))
    (mul : (X : C.Obj) → C.Hom (obj (obj X)) (obj X)) : Prop where
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (eta Y) = C.comp (eta X) (map f)
  mul_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map (map f)) (mul Y) = C.comp (mul X) (map f)
  unit_left : ∀ X : C.Obj, C.comp (eta (obj X)) (mul X) = C.id (obj X)
  unit_right : ∀ X : C.Obj, C.comp (map (eta X)) (mul X) = C.id (obj X)
  assoc : ∀ X : C.Obj, C.comp (map (mul X)) (mul X) = C.comp (mul (obj X)) (mul X)

/-- Proposition stating that phi is a strict monad morphism between monad operations. -/
structure IsMonadHomOps (C : SmallCat)
    {objS : C.Obj → C.Obj}
    {mapS : {X Y : C.Obj} → C.Hom X Y → C.Hom (objS X) (objS Y)}
    {etaS : (X : C.Obj) → C.Hom X (objS X)}
    {mulS : (X : C.Obj) → C.Hom (objS (objS X)) (objS X)}
    {objT : C.Obj → C.Obj}
    {mapT : {X Y : C.Obj} → C.Hom X Y → C.Hom (objT X) (objT Y)}
    {etaT : (X : C.Obj) → C.Hom X (objT X)}
    {mulT : (X : C.Obj) → C.Hom (objT (objT X)) (objT X)}
    (phi : (X : C.Obj) → C.Hom (objS X) (objT X)) : Prop where
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (mapS f) (phi Y) = C.comp (phi X) (mapT f)
  unit : ∀ X : C.Obj, C.comp (etaS X) (phi X) = etaT X
  mul : ∀ X : C.Obj,
    C.comp (mulS X) (phi X) = C.comp (mapS (phi X)) (C.comp (phi (objT X)) (mulT X))

/-- A strict morphism of monads phi : S -> T. -/
abbrev IsMonadHom {C : SmallCat} (S T : MonadData C)
    (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X)) : Prop :=
  IsMonadHomOps C (mapS := S.map) (etaS := S.eta) (mulS := S.mul)
    (mapT := T.map) (etaT := T.eta) (mulT := T.mul) phi

/-- A category equipped with a functorial cylinder I x (-) having endpoints i0, i1,
projection proj, associative connection join (with unit 0 and absorbing element 1),
and the relative homotopy extension property for i0 relative to i1. -/
structure CylCat extends SmallCat where
  cylObj : Obj → Obj
  cylMap : {X Y : Obj} → Hom X Y → Hom (cylObj X) (cylObj Y)
  cylMap_id : ∀ X : Obj, cylMap (id X) = id (cylObj X)
  cylMap_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
    cylMap (comp f g) = comp (cylMap f) (cylMap g)
  i0 : (X : Obj) → Hom X (cylObj X)
  i1 : (X : Obj) → Hom X (cylObj X)
  proj : (X : Obj) → Hom (cylObj X) X
  join : (X : Obj) → Hom (cylObj (cylObj X)) (cylObj X)
  i0_nat : ∀ {X Y : Obj} (f : Hom X Y), comp f (i0 Y) = comp (i0 X) (cylMap f)
  i1_nat : ∀ {X Y : Obj} (f : Hom X Y), comp f (i1 Y) = comp (i1 X) (cylMap f)
  proj_nat : ∀ {X Y : Obj} (f : Hom X Y), comp (cylMap f) (proj Y) = comp (proj X) f
  join_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (cylMap (cylMap f)) (join Y) = comp (join X) (cylMap f)
  i0_proj : ∀ X : Obj, comp (i0 X) (proj X) = id X
  i1_proj : ∀ X : Obj, comp (i1 X) (proj X) = id X
  join_proj : ∀ X : Obj, comp (join X) (proj X) = comp (proj (cylObj X)) (proj X)
  join_assoc : ∀ X : Obj, comp (cylMap (join X)) (join X) = comp (join (cylObj X)) (join X)
  i0_join : ∀ X : Obj, comp (i0 (cylObj X)) (join X) = id (cylObj X)
  join_i0 : ∀ X : Obj, comp (cylMap (i0 X)) (join X) = id (cylObj X)
  i1_join : ∀ X : Obj, comp (i1 (cylObj X)) (join X) = comp (proj X) (i1 X)
  join_i1 : ∀ X : Obj, comp (cylMap (i1 X)) (join X) = comp (proj X) (i1 X)
  rev : (X : Obj) → Hom (cylObj X) (cylObj X)
  i0_rev : ∀ X : Obj, comp (i0 X) (rev X) = i1 X
  i1_rev : ∀ X : Obj, comp (i1 X) (rev X) = i0 X
  relHEP : ∀ {X Z : Obj} (f h : Hom (cylObj X) Z),
    comp (i0 X) f = comp (i0 X) h →
    ∃ H : Hom (cylObj (cylObj X)) Z,
      comp (i0 (cylObj X)) H = f ∧
      comp (cylMap (i0 X)) H = h ∧
      comp (cylMap (i1 X)) H = comp (proj X) (comp (i1 X) f)

/-- A cylinder homotopy between morphisms f and g. -/
def AreHomotopic (C : CylCat) {X Y : C.Obj} (f g : C.Hom X Y) : Prop :=
  ∃ H : C.Hom (C.cylObj X) Y, C.comp (C.i0 X) H = f ∧ C.comp (C.i1 X) H = g

/-- A morphism p : Y -> X is a strong deformation retraction with section s : X -> Y
if s >> p = id_X and there is a homotopy H : cyl(Y) -> Y from id_Y to p >> s
that is stationary on s. -/
def IsStrongDeformRetract (C : CylCat) {X Y : C.Obj}
    (p : C.Hom Y X) (s : C.Hom X Y) : Prop :=
  C.comp s p = C.id X ∧
  ∃ H : C.Hom (C.cylObj Y) Y,
    C.comp (C.i0 Y) H = C.id Y ∧
    C.comp (C.i1 Y) H = C.comp p s ∧
    C.comp (C.cylMap s) H = C.comp (C.proj X) s

/-- A morphism p : Y -> X is a homotopy equivalence if it admits a homotopy inverse. -/
def IsHomotopyEquiv (C : CylCat) {X Y : C.Obj} (p : C.Hom Y X) : Prop :=
  ∃ s : C.Hom X Y, AreHomotopic C (C.comp s p) (C.id X) ∧ AreHomotopic C (C.comp p s) (C.id Y)

/-- A morphism i : A -> B satisfies the Homotopy Extension Property (cofibration). -/
def HasHEP (C : CylCat) {A B : C.Obj} (i : C.Hom A B) : Prop :=
  ∀ {Z : C.Obj} (f : C.Hom B Z) (h : C.Hom (C.cylObj A) Z),
    C.comp (C.i0 A) h = C.comp i f →
    ∃ H : C.Hom (C.cylObj B) Z,
      C.comp (C.i0 B) H = f ∧ C.comp (C.cylMap i) H = h

/-- Functorial pushouts W(X) = T(X) U_{X} cyl(X) of eta_X along i1_X,
preserved by the cylinder functor cylObj. -/
structure WhiskerPushouts (C : CylCat) (T : MonadData C.toSmallCat) where
  obj : C.Obj → C.Obj
  inl : (X : C.Obj) → C.Hom (T.obj X) (obj X)
  inr : (X : C.Obj) → C.Hom (C.cylObj X) (obj X)
  glue : ∀ X : C.Obj, C.comp (T.eta X) (inl X) = C.comp (C.i1 X) (inr X)
  desc : ∀ {X Z : C.Obj} (u : C.Hom (T.obj X) Z) (v : C.Hom (C.cylObj X) Z),
    C.comp (T.eta X) u = C.comp (C.i1 X) v → C.Hom (obj X) Z
  desc_inl : ∀ {X Z : C.Obj} (u : C.Hom (T.obj X) Z) (v : C.Hom (C.cylObj X) Z)
    (h : C.comp (T.eta X) u = C.comp (C.i1 X) v),
    C.comp (inl X) (desc u v h) = u
  desc_inr : ∀ {X Z : C.Obj} (u : C.Hom (T.obj X) Z) (v : C.Hom (C.cylObj X) Z)
    (h : C.comp (T.eta X) u = C.comp (C.i1 X) v),
    C.comp (inr X) (desc u v h) = v
  desc_uniq : ∀ {X Z : C.Obj} (k1 k2 : C.Hom (obj X) Z),
    C.comp (inl X) k1 = C.comp (inl X) k2 →
    C.comp (inr X) k1 = C.comp (inr X) k2 → k1 = k2
  cylDesc : ∀ {X Z : C.Obj} (u : C.Hom (C.cylObj (T.obj X)) Z)
    (v : C.Hom (C.cylObj (C.cylObj X)) Z),
    C.comp (C.cylMap (T.eta X)) u = C.comp (C.cylMap (C.i1 X)) v →
    C.Hom (C.cylObj (obj X)) Z
  cylDesc_inl : ∀ {X Z : C.Obj} (u : C.Hom (C.cylObj (T.obj X)) Z)
    (v : C.Hom (C.cylObj (C.cylObj X)) Z)
    (h : C.comp (C.cylMap (T.eta X)) u = C.comp (C.cylMap (C.i1 X)) v),
    C.comp (C.cylMap (inl X)) (cylDesc u v h) = u
  cylDesc_inr : ∀ {X Z : C.Obj} (u : C.Hom (C.cylObj (T.obj X)) Z)
    (v : C.Hom (C.cylObj (C.cylObj X)) Z)
    (h : C.comp (C.cylMap (T.eta X)) u = C.comp (C.cylMap (C.i1 X)) v),
    C.comp (C.cylMap (inr X)) (cylDesc u v h) = v
  cylDesc_uniq : ∀ {X Z : C.Obj} (k1 k2 : C.Hom (C.cylObj (obj X)) Z),
    C.comp (C.cylMap (inl X)) k1 = C.comp (C.cylMap (inl X)) k2 →
    C.comp (C.cylMap (inr X)) k1 = C.comp (C.cylMap (inr X)) k2 → k1 = k2
  cyl2Desc_uniq : ∀ {X Z : C.Obj} (k1 k2 : C.Hom (C.cylObj (C.cylObj (obj X))) Z),
    C.comp (C.cylMap (C.cylMap (inl X))) k1 = C.comp (C.cylMap (C.cylMap (inl X))) k2 →
    C.comp (C.cylMap (C.cylMap (inr X))) k1 = C.comp (C.cylMap (C.cylMap (inr X))) k2 → k1 = k2

/-- Canonical whisker projection pi_X : W(X) -> T(X) collapsing the whisker to eta_X. -/
def whiskerPi {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) : C.Hom (W.obj X) (T.obj X) :=
  W.desc (C.id (T.obj X)) (C.comp (C.proj X) (T.eta X))
    (by rw [C.comp_id, ← C.comp_assoc, C.i1_proj, C.id_comp])

/-- Canonical whiskered unit eta'_X : X -> W(X) attaching at the free end t = 0. -/
def whiskerEta {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) : C.Hom X (W.obj X) :=
  C.comp (C.i0 X) (W.inr X)

/-- Canonical whiskered functorial action on morphisms. -/
def whiskerMap {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) {X Y : C.Obj} (f : C.Hom X Y) :
    C.Hom (W.obj X) (W.obj Y) :=
  W.desc (C.comp (T.map f) (W.inl Y)) (C.comp (C.cylMap f) (W.inr Y))
    (by rw [← C.comp_assoc, ← T.eta_nat, C.comp_assoc, W.glue, ← C.comp_assoc, C.i1_nat, C.comp_assoc])

/-- Canonical strong deformation retraction homotopy H_X : cyl(W(X)) -> W(X). -/
def whiskerDeform {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) : C.Hom (C.cylObj (W.obj X)) (W.obj X) :=
  W.cylDesc (C.comp (C.proj (T.obj X)) (W.inl X)) (C.comp (C.join X) (W.inr X))
    (by rw [← C.comp_assoc, C.proj_nat, C.comp_assoc, W.glue, ← C.comp_assoc (C.cylMap (C.i1 X)), C.join_i1, C.comp_assoc])

/-- Canonical whiskered multiplication mu'_X : W(W(X)) -> W(X). -/
def whiskerMul {C : CylCat} {T : MonadData C.toSmallCat}
    (W : WhiskerPushouts C T) (X : C.Obj) : C.Hom (W.obj (W.obj X)) (W.obj X) :=
  W.desc
    (C.comp (T.map (whiskerPi W X)) (C.comp (T.mul X) (W.inl X)))
    (whiskerDeform W X)
    (by
      apply W.desc_uniq
      · rw [← C.comp_assoc, ← C.comp_assoc, T.eta_nat, C.comp_assoc (T.eta (T.obj X)),
          ← T.map_comp, whiskerPi, W.desc_inl, T.map_id, C.comp_id,
          ← C.comp_assoc (T.eta (T.obj X)), T.unit_left, C.id_comp]
        rw [← C.comp_assoc, C.i1_nat, C.comp_assoc, whiskerDeform, W.cylDesc_inl,
          ← C.comp_assoc, C.i1_proj, C.id_comp]
      · rw [← C.comp_assoc, ← C.comp_assoc, T.eta_nat, C.comp_assoc (T.eta (C.cylObj X)),
          ← T.map_comp, whiskerPi, W.desc_inr, T.map_comp,
          ← C.comp_assoc (T.eta (C.cylObj X)), ← T.eta_nat,
          C.comp_assoc (C.proj X), C.comp_assoc (C.proj X), C.comp_assoc (T.eta X),
          ← C.comp_assoc (T.map (T.eta X)), T.unit_right, C.id_comp]
        rw [← C.comp_assoc (W.inr X), C.i1_nat, C.comp_assoc, whiskerDeform, W.cylDesc_inr,
          ← C.comp_assoc (C.i1 (C.cylObj X)), C.i1_join, C.comp_assoc, ← W.glue])

/-- Canonical lift of a monad morphism phi : S -> T to the whiskered monads. -/
def whiskerLiftHom {C : CylCat} {S T : MonadData C.toSmallCat}
    (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
    (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X))
    (hphi : IsMonadHom S T phi) (X : C.Obj) : C.Hom (WS.obj X) (WT.obj X) :=
  WS.desc (C.comp (phi X) (WT.inl X)) (WT.inr X)
    (by rw [← C.comp_assoc, hphi.unit, WT.glue])

/-! ### Concrete Topological Witness Infrastructure -/

/-- A topological space axiomatized via its closed subsets. -/
structure TopSpace where
  Carrier : Type
  IsClosed : (Carrier → Prop) → Prop
  closed_const : ∀ P : Prop, IsClosed (fun _ => P)
  closed_union : ∀ {A B}, IsClosed A → IsClosed B → IsClosed (fun x => A x ∨ B x)
  closed_sInter : ∀ {ι : Type} (F : ι → Carrier → Prop),
    (∀ i, IsClosed (F i)) → IsClosed (fun x => ∀ i, F i x)

/-- A continuous map between topological spaces. -/
structure ContMap (X Y : TopSpace) where
  toFun : X.Carrier → Y.Carrier
  isClosed_preimage : ∀ {F : Y.Carrier → Prop}, Y.IsClosed F → X.IsClosed (fun x => F (toFun x))

/-- The category of topological spaces. -/
def topCat : SmallCat where
  Obj := TopSpace
  Hom := ContMap
  id := fun _ => ⟨fun x => x, fun h => h⟩
  comp := fun f g => ⟨fun x => g.toFun (f.toFun x), fun h => f.isClosed_preimage (g.isClosed_preimage h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The cylinder space X x Bool (with discrete Bool). -/
def topCylObj (X : TopSpace) : TopSpace where
  Carrier := X.Carrier × Bool
  IsClosed := fun F => X.IsClosed (fun x => F (x, false)) ∧ X.IsClosed (fun x => F (x, true))
  closed_const := fun P => ⟨X.closed_const P, X.closed_const P⟩
  closed_union := fun hA hB => ⟨X.closed_union hA.1 hB.1, X.closed_union hA.2 hB.2⟩
  closed_sInter := fun F h => ⟨X.closed_sInter (fun i x => F i (x, false)) (fun i => (h i).1),
    X.closed_sInter (fun i x => F i (x, true)) (fun i => (h i).2)⟩

/-- Topological cylinder category with Bool-interval connection and relative HEP. -/
def topCylCat : CylCat where
  toSmallCat := topCat
  cylObj := topCylObj
  cylMap := fun f => ⟨fun p => (f.toFun p.1, p.2),
    fun h => ⟨f.isClosed_preimage h.1, f.isClosed_preimage h.2⟩⟩
  cylMap_id := fun _ => rfl
  cylMap_comp := fun _ _ => rfl
  i0 := fun _ => ⟨fun x => (x, false), fun h => h.1⟩
  i1 := fun _ => ⟨fun x => (x, true), fun h => h.2⟩
  proj := fun _ => ⟨fun p => p.1, fun h => ⟨h, h⟩⟩
  join := fun _ => ⟨fun p => (p.1.1, p.1.2 || p.2),
    fun h => ⟨⟨h.1, h.2⟩, ⟨h.2, h.2⟩⟩⟩
  i0_nat := fun _ => rfl
  i1_nat := fun _ => rfl
  proj_nat := fun _ => rfl
  join_nat := fun _ => rfl
  i0_proj := fun _ => rfl
  i1_proj := fun _ => rfl
  join_proj := fun _ => rfl
  join_assoc := fun _ => by
    show ContMap.mk _ _ = ContMap.mk _ _
    congr 1
    funext ⟨⟨⟨x, b1⟩, b2⟩, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  i0_join := fun _ => by
    show ContMap.mk _ _ = ContMap.mk _ _
    congr 1
    funext ⟨x, b⟩
    cases b <;> rfl
  join_i0 := fun _ => rfl
  i1_join := fun _ => by
    show ContMap.mk _ _ = ContMap.mk _ _
    congr 1
    funext ⟨x, b⟩
    cases b <;> rfl
  join_i1 := fun _ => rfl
  rev := fun _ => ⟨fun p => (p.1, !p.2), fun h => ⟨h.2, h.1⟩⟩
  i0_rev := fun _ => rfl
  i1_rev := fun _ => rfl
  relHEP := fun {X Z} f h h0 => by
    refine ⟨⟨fun p => if p.1.2 then f.toFun (p.1.1, true) else h.toFun (p.1.1, p.2),
      fun hF => ⟨⟨(h.isClosed_preimage hF).1, (f.isClosed_preimage hF).2⟩,
        ⟨(h.isClosed_preimage hF).2, (f.isClosed_preimage hF).2⟩⟩⟩, ?_, rfl, rfl⟩
    cases f with
    | mk ff hf =>
      cases h with
      | mk hh hh_cl =>
        show ContMap.mk _ _ = ContMap.mk _ _
        congr 1
        funext ⟨x, b⟩
        cases b
        · exact (congrFun (congrArg ContMap.toFun h0) x).symm
        · rfl

/-- Gluing relation for the topological mapping cylinder T(X) U_{X} (X x Bool). -/
inductive TopWhiskerRel (T : MonadData topCat) (X : TopSpace) :
    Sum (T.obj X).Carrier (X.Carrier × Bool) →
    Sum (T.obj X).Carrier (X.Carrier × Bool) → Prop
  | glue (x : X.Carrier) : TopWhiskerRel T X (Sum.inl ((T.eta X).toFun x)) (Sum.inr (x, true))

/-- Topological mapping cylinder space T'(X) with the quotient topology. -/
def topWhiskerSpace (T : MonadData topCat) (X : TopSpace) : TopSpace where
  Carrier := Quot (TopWhiskerRel T X)
  IsClosed := fun F =>
    (T.obj X).IsClosed (fun y => F (Quot.mk _ (Sum.inl y))) ∧
    (topCylObj X).IsClosed (fun p => F (Quot.mk _ (Sum.inr p)))
  closed_const := fun P => ⟨(T.obj X).closed_const P, (topCylObj X).closed_const P⟩
  closed_union := fun hA hB =>
    ⟨(T.obj X).closed_union hA.1 hB.1, (topCylObj X).closed_union hA.2 hB.2⟩
  closed_sInter := fun _ h =>
    ⟨(T.obj X).closed_sInter _ (fun i => (h i).1),
     (topCylObj X).closed_sInter _ (fun i => (h i).2)⟩

/-- Every topological monad on topCylCat admits functorial whiskering pushouts. -/
def topWhiskerPushouts (T : MonadData topCat) : WhiskerPushouts topCylCat T where
  obj := topWhiskerSpace T
  inl := fun X => ⟨fun y => Quot.mk _ (Sum.inl y), fun h => h.1⟩
  inr := fun X => ⟨fun p => Quot.mk _ (Sum.inr p), fun h => h.2⟩
  glue := fun X => by
    show ContMap.mk _ _ = ContMap.mk _ _
    congr 1
    funext x
    exact Quot.sound (TopWhiskerRel.glue x)
  desc := fun {X Z} u v h =>
    ⟨Quot.lift (fun s => match s with | Sum.inl y => u.toFun y | Sum.inr p => v.toFun p)
      (fun a b hr => by
        cases hr with
        | glue x => exact congrFun (congrArg ContMap.toFun h) x),
      fun hF => ⟨u.isClosed_preimage hF, v.isClosed_preimage hF⟩⟩
  desc_inl := fun _ _ _ => rfl
  desc_inr := fun _ _ _ => rfl
  desc_uniq := fun {X Z} k1 k2 h1 h2 => by
    cases k1 with
    | mk f1 hf1 =>
      cases k2 with
      | mk f2 hf2 =>
        congr 1
        funext q
        exact Quot.ind (β := fun q => f1 q = f2 q) (fun s => match s with
          | Sum.inl y => congrFun (congrArg ContMap.toFun h1) y
          | Sum.inr p => congrFun (congrArg ContMap.toFun h2) p) q
  cylDesc := fun {X Z} u v h =>
    ⟨fun q => Quot.lift
        (fun s => match s with | Sum.inl y => u.toFun (y, q.2) | Sum.inr p => v.toFun (p, q.2))
        (fun a b hr => by
          cases hr with
          | glue x => exact congrFun (congrArg ContMap.toFun h) (x, q.2))
        q.1,
      fun hF =>
        ⟨⟨(u.isClosed_preimage hF).1, ⟨(v.isClosed_preimage hF).1.1, (v.isClosed_preimage hF).1.2⟩⟩,
         ⟨(u.isClosed_preimage hF).2, ⟨(v.isClosed_preimage hF).2.1, (v.isClosed_preimage hF).2.2⟩⟩⟩⟩
  cylDesc_inl := fun _ _ _ => rfl
  cylDesc_inr := fun _ _ _ => rfl
  cylDesc_uniq := fun {X Z} k1 k2 h1 h2 => by
    cases k1 with
    | mk f1 hf1 =>
      cases k2 with
      | mk f2 hf2 =>
        congr 1
        funext ⟨q, b⟩
        exact Quot.ind (β := fun q => f1 (q, b) = f2 (q, b)) (fun s => match s with
          | Sum.inl y => congrFun (congrArg ContMap.toFun h1) (y, b)
          | Sum.inr p => congrFun (congrArg ContMap.toFun h2) (p, b)) q
  cyl2Desc_uniq := fun {X Z} k1 k2 h1 h2 => by
    cases k1 with
    | mk f1 hf1 =>
      cases k2 with
      | mk f2 hf2 =>
        congr 1
        funext ⟨⟨q, b1⟩, b2⟩
        exact Quot.ind (β := fun q => f1 ((q, b1), b2) = f2 ((q, b1), b2)) (fun s => match s with
          | Sum.inl y => congrFun (congrArg ContMap.toFun h1) ((y, b1), b2)
          | Sum.inr p => congrFun (congrArg ContMap.toFun h2) ((p, b1), b2)) q

/-- The terminal (one-point) topological space. -/
def punitSpace : TopSpace where
  Carrier := PUnit
  IsClosed := fun _ => True
  closed_const := fun _ => trivial
  closed_union := fun _ _ => trivial
  closed_sInter := fun _ _ => trivial

/-- The terminal topological monad T(X) = PUnit. -/
def terminalMonad : MonadData topCat where
  obj := fun _ => punitSpace
  map := fun _ => ⟨fun _ => PUnit.unit, fun _ => trivial⟩
  eta := fun X => ⟨fun _ => PUnit.unit, fun {F} _ => X.closed_const (F PUnit.unit)⟩
  mul := fun _ => ⟨fun _ => PUnit.unit, fun _ => trivial⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  eta_nat := fun _ => rfl
  mul_nat := fun _ => rfl
  unit_left := fun _ => rfl
  unit_right := fun _ => rfl
  assoc := fun _ => rfl

/-- The indiscrete 2-point topological space (a subset is closed iff false and true agree). -/
def indiscreteBool : TopSpace where
  Carrier := Bool
  IsClosed := fun F => F false ↔ F true
  closed_const := fun _ => Iff.rfl
  closed_union := fun hA hB =>
    ⟨fun h => h.elim (fun ha => Or.inl (hA.mp ha)) (fun hb => Or.inr (hB.mp hb)),
     fun h => h.elim (fun ha => Or.inl (hA.mpr ha)) (fun hb => Or.inr (hB.mpr hb))⟩
  closed_sInter := fun _ h =>
    ⟨fun hf i => (h i).mp (hf i), fun ht i => (h i).mpr (ht i)⟩

/-- Main theorem for MO 188063 (Whiskering a monad):
1. Whiskered monad existence: for every monad T on a cylinder category C admitting
   cylinder-preserved mapping-cylinder pushouts W, the canonical operations
   (W.obj, whiskerMap W, whiskerEta W, whiskerMul W) form a monad T' on C.
2. Monad morphism and homotopy equivalence: whiskerPi W : T' -> T is a strict
   morphism of monads and a strong deformation retraction (hence homotopy equivalence)
   on every object X.
3. Cofibration unit: the whiskered unit whiskerEta W X : X -> W.obj X satisfies the
   Homotopy Extension Property (HasHEP) for every object X.
4. Functoriality: every monad morphism phi : S -> T lifts canonically via
   whiskerLiftHom to a strict monad morphism phi' : S' -> T' commuting with whiskerPi.
5. Non-degenerate positive topological witness: on topCylCat, for any topological
   monad T and space X, the whiskered unit whiskerEta is injective, has closed image,
   and satisfies HasHEP; for terminalMonad on indiscreteBool, whiskerEta is non-surjective
   while whiskerPi is a strong deformation retraction onto PUnit.
6. Non-degenerate negative witness: on the same topCylCat, terminalMonad, and
   indiscreteBool, the unwhiskered unit terminalMonad.eta indiscreteBool fails both
   HasHEP and injectivity. -/
theorem main :
    (∀ (C : CylCat) (T : MonadData C.toSmallCat) (W : WhiskerPushouts C T),
      IsMonad C.toSmallCat W.obj (whiskerMap W) (whiskerEta W) (whiskerMul W) ∧
      IsMonadHomOps C.toSmallCat
        (mapS := whiskerMap W) (etaS := whiskerEta W) (mulS := whiskerMul W)
        (mapT := T.map) (etaT := T.eta) (mulT := T.mul) (whiskerPi W) ∧
      (∀ X : C.Obj, IsStrongDeformRetract C (whiskerPi W X) (W.inl X) ∧
        IsHomotopyEquiv C (whiskerPi W X)) ∧
      (∀ X : C.Obj, HasHEP C (whiskerEta W X))) ∧
    (∀ (C : CylCat) (S T : MonadData C.toSmallCat)
        (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
        (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X))
        (hphi : IsMonadHom S T phi),
      IsMonadHomOps C.toSmallCat
        (mapS := whiskerMap WS) (etaS := whiskerEta WS) (mulS := whiskerMul WS)
        (mapT := whiskerMap WT) (etaT := whiskerEta WT) (mulT := whiskerMul WT)
        (whiskerLiftHom WS WT phi hphi) ∧
      (∀ X : C.Obj, C.comp (whiskerLiftHom WS WT phi hphi X) (whiskerPi WT X) =
        C.comp (whiskerPi WS X) (phi X))) ∧
    ((∀ (T : MonadData topCat) (X : TopSpace),
      (∀ x1 x2 : X.Carrier,
        (whiskerEta (topWhiskerPushouts T) X).toFun x1 =
        (whiskerEta (topWhiskerPushouts T) X).toFun x2 → x1 = x2) ∧
      (topWhiskerSpace T X).IsClosed
        (fun z => ∃ x : X.Carrier, (whiskerEta (topWhiskerPushouts T) X).toFun x = z) ∧
      HasHEP topCylCat (whiskerEta (topWhiskerPushouts T) X)) ∧
      (∃ z : (topWhiskerSpace terminalMonad indiscreteBool).Carrier,
        ∀ x : indiscreteBool.Carrier,
          (whiskerEta (topWhiskerPushouts terminalMonad) indiscreteBool).toFun x ≠ z) ∧
      IsStrongDeformRetract topCylCat
        (whiskerPi (topWhiskerPushouts terminalMonad) indiscreteBool)
        ((topWhiskerPushouts terminalMonad).inl indiscreteBool)) ∧
    (¬ HasHEP topCylCat (terminalMonad.eta indiscreteBool) ∧
      ¬ (∀ x1 x2 : indiscreteBool.Carrier,
        (terminalMonad.eta indiscreteBool).toFun x1 =
        (terminalMonad.eta indiscreteBool).toFun x2 → x1 = x2)) := by
  sorry

end OMA.S_mo_188063
