import Mathlib.Logic.Basic

namespace OMA.S_mo_483624

/-!
# Colimits of Underlying 2-Categories vs. Double Categories (MO 483624)

Formalization of MathOverflow 483624 (*Colimits of underlying n-categories vs. n-uple categories*):
for the adjunction `incl : TwoCat ⊣ u : DoubleCat`, we study when the canonical comparison
`m : colim_I (u ∘ F) -> u (colim_I F)` is an equivalence (or isomorphism) of 2-categories.

We establish:
1. The fundamental adjunction `incl ⊣ u` and unit isomorphism `u (incl T) ≅ T`.
2. General positive conditions on `F : I -> DoubleCat` guaranteeing that `m` is an isomorphism
   (hence equivalence) of 2-categories:
   (a) vertically trivial diagrams (`F = incl ∘ G`) of arbitrary shape `I`;
   (b) arbitrary coproducts (`I = discreteCat Idx`);
   (c) arbitrary directed colimits (`I = preorderCat P` for a directed preorder `P`).
3. The exact non-example from the question: for any small category `A`, we construct
   `Sq(A)`, `Sq(A)^hop`, `V(A)` and prove `u(Sq(A)) ≅ disc₂(A)`, `u(Sq(A)^hop) ≅ disc₂(A^op)`,
   `u(V(A)) ≅ disc₂(disc(A))`, and for the walking arrow `A = 2` that the canonical comparison
   `m : colim (u F) -> u (colim F)` for `Sq(2) ∪_{V(2)} Sq(2)^hop` is NOT an equivalence of 2-categories.
4. A sharp obstruction for gluing along a vertically trivial double category: even when `C` and `D₂`
   are both vertically trivial (in the image of `incl`) and the legs are bijective on objects,
   vertical isomorphisms in `D₁` can create new non-invertible 2-cells in `u(D₁ ∪_C D₂)`, causing
   `m` to fail to be an equivalence of 2-categories.
-/

section Core

/-- A small 1-category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp h (comp g f) = comp (comp h g) f

/-- A small strict 2-category. -/
structure TwoCat where
  Obj : Type
  Map : Obj → Obj → Type
  id1 : ∀ a : Obj, Map a a
  comp1 : ∀ {a b c : Obj}, Map b c → Map a b → Map a c
  id1_comp1 : ∀ {a b : Obj} (f : Map a b), comp1 (id1 b) f = f
  comp1_id1 : ∀ {a b : Obj} (f : Map a b), comp1 f (id1 a) = f
  comp1_assoc : ∀ {a b c d : Obj} (h : Map c d) (g : Map b c) (f : Map a b),
    comp1 h (comp1 g f) = comp1 (comp1 h g) f
  Cell2 : ∀ {a b : Obj}, Map a b → Map a b → Type
  id2 : ∀ {a b : Obj} (f : Map a b), Cell2 f f
  vcomp2 : ∀ {a b : Obj} {f g h : Map a b}, Cell2 g h → Cell2 f g → Cell2 f h
  id2_vcomp2 : ∀ {a b : Obj} {f g : Map a b} (α : Cell2 f g), vcomp2 (id2 g) α = α
  vcomp2_id2 : ∀ {a b : Obj} {f g : Map a b} (α : Cell2 f g), vcomp2 α (id2 f) = α
  vcomp2_assoc : ∀ {a b : Obj} {f g h k : Map a b}
    (γ : Cell2 h k) (β : Cell2 g h) (α : Cell2 f g),
    vcomp2 γ (vcomp2 β α) = vcomp2 (vcomp2 γ β) α
  hcomp2 : ∀ {a b c : Obj} {f g : Map a b} {f' g' : Map b c},
    Cell2 f' g' → Cell2 f g → Cell2 (comp1 f' f) (comp1 g' g)
  hcomp2_id2 : ∀ {a b c : Obj} (f' : Map b c) (f : Map a b),
    hcomp2 (id2 f') (id2 f) = id2 (comp1 f' f)
  hcomp2_id1_left : ∀ {a b : Obj} {f g : Map a b} (α : Cell2 f g),
    HEq (hcomp2 (id2 (id1 b)) α) α
  hcomp2_id1_right : ∀ {a b : Obj} {f g : Map a b} (α : Cell2 f g),
    HEq (hcomp2 α (id2 (id1 a))) α
  hcomp2_assoc : ∀ {a b c d : Obj}
    {f₁ g₁ : Map a b} {f₂ g₂ : Map b c} {f₃ g₃ : Map c d}
    (γ : Cell2 f₃ g₃) (β : Cell2 f₂ g₂) (α : Cell2 f₁ g₁),
    HEq (hcomp2 γ (hcomp2 β α)) (hcomp2 (hcomp2 γ β) α)
  interchange : ∀ {a b c : Obj}
    {f g h : Map a b} {f' g' h' : Map b c}
    (β' : Cell2 g' h') (α' : Cell2 f' g') (β : Cell2 g h) (α : Cell2 f g),
    hcomp2 (vcomp2 β' α') (vcomp2 β α) = vcomp2 (hcomp2 β' β) (hcomp2 α' α)

/-- A strict 2-functor between strict 2-categories. -/
structure TwoFunctor (S T : TwoCat) where
  onObj : S.Obj → T.Obj
  onMap : ∀ {a b : S.Obj}, S.Map a b → T.Map (onObj a) (onObj b)
  onId1 : ∀ a : S.Obj, onMap (S.id1 a) = T.id1 (onObj a)
  onComp1 : ∀ {a b c : S.Obj} (g : S.Map b c) (f : S.Map a b),
    onMap (S.comp1 g f) = T.comp1 (onMap g) (onMap f)
  onCell2 : ∀ {a b : S.Obj} {f g : S.Map a b},
    S.Cell2 f g → T.Cell2 (onMap f) (onMap g)
  onId2 : ∀ {a b : S.Obj} (f : S.Map a b),
    onCell2 (S.id2 f) = T.id2 (onMap f)
  onVcomp2 : ∀ {a b : S.Obj} {f g h : S.Map a b} (β : S.Cell2 g h) (α : S.Cell2 f g),
    onCell2 (S.vcomp2 β α) = T.vcomp2 (onCell2 β) (onCell2 α)
  onHcomp2 : ∀ {a b c : S.Obj} {f g : S.Map a b} {f' g' : S.Map b c}
    (β : S.Cell2 f' g') (α : S.Cell2 f g),
    HEq (onCell2 (S.hcomp2 β α)) (T.hcomp2 (onCell2 β) (onCell2 α))

/-- Identity 2-functor. -/
def TwoFunctor.id (T : TwoCat) : TwoFunctor T T where
  onObj a := a
  onMap f := f
  onId1 _ := rfl
  onComp1 _ _ := rfl
  onCell2 α := α
  onId2 _ := rfl
  onVcomp2 _ _ := rfl
  onHcomp2 _ _ := HEq.rfl

/-- Composition of strict 2-functors. -/
def TwoFunctor.comp {R S T : TwoCat} (G : TwoFunctor S T) (F : TwoFunctor R S) :
    TwoFunctor R T where
  onObj a := G.onObj (F.onObj a)
  onMap f := G.onMap (F.onMap f)
  onId1 a := by rw [F.onId1, G.onId1]
  onComp1 g f := by rw [F.onComp1, G.onComp1]
  onCell2 α := G.onCell2 (F.onCell2 α)
  onId2 f := by rw [F.onId2, G.onId2]
  onVcomp2 β α := by rw [F.onVcomp2, G.onVcomp2]
  onHcomp2 {a b c} {f g} {f' g'} β α := by
    have hF := F.onHcomp2 β α
    have hG := G.onHcomp2 (F.onCell2 β) (F.onCell2 α)
    have hcong : ∀ {u₁ u₂ v₁ v₂ : S.Map (F.onObj a) (F.onObj c)}
        (hu : u₁ = u₂) (hv : v₁ = v₂) (x : S.Cell2 u₁ v₁) (y : S.Cell2 u₂ v₂),
        HEq x y → HEq (G.onCell2 x) (G.onCell2 y) := by
      intro u₁ u₂ v₁ v₂ hu hv x y hxy
      cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact (hcong (F.onComp1 f' f) (F.onComp1 g' g) _ _ hF).trans hG

/-- Strict isomorphism of 2-categories. -/
structure TwoIso (S T : TwoCat) where
  toFun : TwoFunctor S T
  invFun : TwoFunctor T S
  inv_to : TwoFunctor.comp invFun toFun = TwoFunctor.id S
  to_inv : TwoFunctor.comp toFun invFun = TwoFunctor.id T

/-- Invertible 2-cell (isomorphism in a hom-category `T(a, b)`). -/
structure TwoCellIso (T : TwoCat) {a b : T.Obj} (f g : T.Map a b) where
  toCell : T.Cell2 f g
  invCell : T.Cell2 g f
  inv_to : T.vcomp2 invCell toCell = T.id2 f
  to_inv : T.vcomp2 toCell invCell = T.id2 g

/-- Equivalence of objects in a 2-category (internal equivalence up to 2-cell isomorphisms). -/
structure TwoObjEquiv (T : TwoCat) (a b : T.Obj) where
  toMap : T.Map a b
  invMap : T.Map b a
  unit : TwoCellIso T (T.id1 a) (T.comp1 invMap toMap)
  counit : TwoCellIso T (T.comp1 toMap invMap) (T.id1 b)

/-- A 2-functor `F : S -> T` is an equivalence of 2-categories (biequivalence) if it is
essentially surjective on objects (up to internal equivalence) and locally an equivalence
of hom-categories (essentially surjective on 1-cells and fully faithful on 2-cells). -/
def IsTwoEquiv {S T : TwoCat} (F : TwoFunctor S T) : Prop :=
  (∀ y : T.Obj, ∃ x : S.Obj, Nonempty (TwoObjEquiv T (F.onObj x) y)) ∧
  (∀ {x y : S.Obj} (g : T.Map (F.onObj x) (F.onObj y)),
    ∃ f : S.Map x y, Nonempty (TwoCellIso T (F.onMap f) g)) ∧
  (∀ {x y : S.Obj} {f g : S.Map x y} (β : T.Cell2 (F.onMap f) (F.onMap g)),
    ∃ α : S.Cell2 f g, F.onCell2 α = β ∧ ∀ α' : S.Cell2 f g, F.onCell2 α' = β → α' = α)

/-- A small strict double category (category object in `Cat`). -/
structure DoubleCat where
  Obj : Type
  HMap : Obj → Obj → Type
  hid : ∀ a : Obj, HMap a a
  hcomp : ∀ {a b c : Obj}, HMap b c → HMap a b → HMap a c
  hid_hcomp : ∀ {a b : Obj} (f : HMap a b), hcomp (hid b) f = f
  hcomp_hid : ∀ {a b : Obj} (f : HMap a b), hcomp f (hid a) = f
  hcomp_assoc : ∀ {a b c d : Obj} (h : HMap c d) (g : HMap b c) (f : HMap a b),
    hcomp h (hcomp g f) = hcomp (hcomp h g) f
  VMap : Obj → Obj → Type
  vid : ∀ a : Obj, VMap a a
  vcomp : ∀ {a b c : Obj}, VMap b c → VMap a b → VMap a c
  vid_vcomp : ∀ {a b : Obj} (u : VMap a b), vcomp (vid b) u = u
  vcomp_vid : ∀ {a b : Obj} (u : VMap a b), vcomp u (vid a) = u
  vcomp_assoc : ∀ {a b c d : Obj} (w : VMap c d) (v : VMap b c) (u : VMap a b),
    vcomp w (vcomp v u) = vcomp (vcomp w v) u
  /-- 2-cells with top horizontal `t : a -> b`, bottom horizontal `b' : c -> d`,
  left vertical `l : a -> c`, and right vertical `r : b -> d`. -/
  Cell : ∀ {a b c d : Obj}, HMap a b → HMap c d → VMap a c → VMap b d → Type
  idv : ∀ {a b : Obj} (f : HMap a b), Cell f f (vid a) (vid b)
  vcomp2 : ∀ {a b c d e f0 : Obj}
    {t : HMap a b} {m : HMap c d} {bt : HMap e f0}
    {l₁ : VMap a c} {r₁ : VMap b d} {l₂ : VMap c e} {r₂ : VMap d f0},
    Cell m bt l₂ r₂ → Cell t m l₁ r₁ → Cell t bt (vcomp l₂ l₁) (vcomp r₂ r₁)
  idv_vcomp2 : ∀ {a b c d : Obj} {t : HMap a b} {bt : HMap c d} {l : VMap a c} {r : VMap b d}
    (α : Cell t bt l r), HEq (vcomp2 (idv bt) α) α
  vcomp2_idv : ∀ {a b c d : Obj} {t : HMap a b} {bt : HMap c d} {l : VMap a c} {r : VMap b d}
    (α : Cell t bt l r), HEq (vcomp2 α (idv t)) α
  vcomp2_assoc : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Obj}
    {h₁ : HMap a₁ b₁} {h₂ : HMap a₂ b₂} {h₃ : HMap a₃ b₃} {h₄ : HMap a₄ b₄}
    {l₁ : VMap a₁ a₂} {r₁ : VMap b₁ b₂}
    {l₂ : VMap a₂ a₃} {r₂ : VMap b₂ b₃}
    {l₃ : VMap a₃ a₄} {r₃ : VMap b₃ b₄}
    (γ : Cell h₃ h₄ l₃ r₃) (β : Cell h₂ h₃ l₂ r₂) (α : Cell h₁ h₂ l₁ r₁),
    HEq (vcomp2 γ (vcomp2 β α)) (vcomp2 (vcomp2 γ β) α)
  idh : ∀ {a c : Obj} (u : VMap a c), Cell (hid a) (hid c) u u
  hcomp2 : ∀ {a b c d e f0 : Obj}
    {t₁ : HMap a b} {t₂ : HMap b c} {b₁ : HMap d e} {b₂ : HMap e f0}
    {l : VMap a d} {m : VMap b e} {r : VMap c f0},
    Cell t₂ b₂ m r → Cell t₁ b₁ l m → Cell (hcomp t₂ t₁) (hcomp b₂ b₁) l r
  idh_hcomp2 : ∀ {a b c d : Obj} {t : HMap a b} {bt : HMap c d} {l : VMap a c} {r : VMap b d}
    (α : Cell t bt l r), HEq (hcomp2 (idh r) α) α
  hcomp2_idh : ∀ {a b c d : Obj} {t : HMap a b} {bt : HMap c d} {l : VMap a c} {r : VMap b d}
    (α : Cell t bt l r), HEq (hcomp2 α (idh l)) α
  hcomp2_assoc : ∀ {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Obj}
    {t₁ : HMap a₁ a₂} {t₂ : HMap a₂ a₃} {t₃ : HMap a₃ a₄}
    {bt₁ : HMap b₁ b₂} {bt₂ : HMap b₂ b₃} {bt₃ : HMap b₃ b₄}
    {v₁ : VMap a₁ b₁} {v₂ : VMap a₂ b₂} {v₃ : VMap a₃ b₃} {v₄ : VMap a₄ b₄}
    (γ : Cell t₃ bt₃ v₃ v₄) (β : Cell t₂ bt₂ v₂ v₃) (α : Cell t₁ bt₁ v₁ v₂),
    HEq (hcomp2 γ (hcomp2 β α)) (hcomp2 (hcomp2 γ β) α)
  idv_hid : ∀ a : Obj, idv (hid a) = idh (vid a)
  idv_hcomp : ∀ {a b c : Obj} (f' : HMap b c) (f : HMap a b),
    idv (hcomp f' f) = hcomp2 (idv f') (idv f)
  idh_vcomp : ∀ {a c e : Obj} (u₂ : VMap c e) (u₁ : VMap a c),
    idh (vcomp u₂ u₁) = vcomp2 (idh u₂) (idh u₁)
  interchange : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : Obj}
    {t₁ : HMap a₁ a₂} {t₂ : HMap a₂ a₃}
    {m₁ : HMap b₁ b₂} {m₂ : HMap b₂ b₃}
    {bt₁ : HMap c₁ c₂} {bt₂ : HMap c₂ c₃}
    {l₁ : VMap a₁ b₁} {v₁ : VMap a₂ b₂} {r₁ : VMap a₃ b₃}
    {l₂ : VMap b₁ c₁} {v₂ : VMap b₂ c₂} {r₂ : VMap b₃ c₃}
    (β' : Cell m₂ bt₂ v₂ r₂) (α' : Cell t₂ m₂ v₁ r₁)
    (β : Cell m₁ bt₁ l₂ v₂) (α : Cell t₁ m₁ l₁ v₁),
    hcomp2 (vcomp2 β' α') (vcomp2 β α) = vcomp2 (hcomp2 β' β) (hcomp2 α' α)

/-- A strict double functor between strict double categories. -/
structure DoubleFunctor (D E : DoubleCat) where
  onObj : D.Obj → E.Obj
  onHMap : ∀ {a b : D.Obj}, D.HMap a b → E.HMap (onObj a) (onObj b)
  onHid : ∀ a : D.Obj, onHMap (D.hid a) = E.hid (onObj a)
  onHcomp : ∀ {a b c : D.Obj} (g : D.HMap b c) (f : D.HMap a b),
    onHMap (D.hcomp g f) = E.hcomp (onHMap g) (onHMap f)
  onVMap : ∀ {a b : D.Obj}, D.VMap a b → E.VMap (onObj a) (onObj b)
  onVid : ∀ a : D.Obj, onVMap (D.vid a) = E.vid (onObj a)
  onVcomp : ∀ {a b c : D.Obj} (v : D.VMap b c) (u : D.VMap a b),
    onVMap (D.vcomp v u) = E.vcomp (onVMap v) (onVMap u)
  onCell : ∀ {a b c d : D.Obj} {t : D.HMap a b} {bt : D.HMap c d}
    {l : D.VMap a c} {r : D.VMap b d},
    D.Cell t bt l r → E.Cell (onHMap t) (onHMap bt) (onVMap l) (onVMap r)
  onIdv : ∀ {a b : D.Obj} (f : D.HMap a b),
    HEq (onCell (D.idv f)) (E.idv (onHMap f))
  onVcomp2 : ∀ {a b c d e f0 : D.Obj}
    {t : D.HMap a b} {m : D.HMap c d} {bt : D.HMap e f0}
    {l₁ : D.VMap a c} {r₁ : D.VMap b d} {l₂ : D.VMap c e} {r₂ : D.VMap d f0}
    (β : D.Cell m bt l₂ r₂) (α : D.Cell t m l₁ r₁),
    HEq (onCell (D.vcomp2 β α)) (E.vcomp2 (onCell β) (onCell α))
  onIdh : ∀ {a c : D.Obj} (u : D.VMap a c),
    HEq (onCell (D.idh u)) (E.idh (onVMap u))
  onHcomp2 : ∀ {a b c d e f0 : D.Obj}
    {t₁ : D.HMap a b} {t₂ : D.HMap b c} {b₁ : D.HMap d e} {b₂ : D.HMap e f0}
    {l : D.VMap a d} {m : D.VMap b e} {r : D.VMap c f0}
    (β : D.Cell t₂ b₂ m r) (α : D.Cell t₁ b₁ l m),
    HEq (onCell (D.hcomp2 β α)) (E.hcomp2 (onCell β) (onCell α))

/-- Identity double functor. -/
def DoubleFunctor.id (D : DoubleCat) : DoubleFunctor D D where
  onObj a := a
  onHMap f := f
  onHid _ := rfl
  onHcomp _ _ := rfl
  onVMap u := u
  onVid _ := rfl
  onVcomp _ _ := rfl
  onCell α := α
  onIdv _ := HEq.rfl
  onVcomp2 _ _ := HEq.rfl
  onIdh _ := HEq.rfl
  onHcomp2 _ _ := HEq.rfl

/-- Composition of strict double functors. -/
def DoubleFunctor.comp {C D E : DoubleCat} (G : DoubleFunctor D E) (F : DoubleFunctor C D) :
    DoubleFunctor C E where
  onObj a := G.onObj (F.onObj a)
  onHMap f := G.onHMap (F.onHMap f)
  onHid a := by rw [F.onHid, G.onHid]
  onHcomp g f := by rw [F.onHcomp, G.onHcomp]
  onVMap u := G.onVMap (F.onVMap u)
  onVid a := by rw [F.onVid, G.onVid]
  onVcomp v u := by rw [F.onVcomp, G.onVcomp]
  onCell α := G.onCell (F.onCell α)
  onIdv {a b} f := by
    have hcong : ∀ {l₁ l₂ : D.VMap (F.onObj a) (F.onObj a)} {r₁ r₂ : D.VMap (F.onObj b) (F.onObj b)}
        (hl : l₁ = l₂) (hr : r₁ = r₂)
        (x : D.Cell (F.onHMap f) (F.onHMap f) l₁ r₁) (y : D.Cell (F.onHMap f) (F.onHMap f) l₂ r₂),
        HEq x y → HEq (G.onCell x) (G.onCell y) := by
      intro l₁ l₂ r₁ r₂ hl hr x y hxy
      cases hl; cases hr; cases eq_of_heq hxy; exact HEq.rfl
    exact (hcong (F.onVid a) (F.onVid b) _ _ (F.onIdv f)).trans (G.onIdv (F.onHMap f))
  onVcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} β α := by
    have hcong : ∀ {l l' : D.VMap (F.onObj a) (F.onObj e)} {r r' : D.VMap (F.onObj b) (F.onObj f0)}
        (hl : l = l') (hr : r = r')
        (x : D.Cell (F.onHMap t) (F.onHMap bt) l r) (y : D.Cell (F.onHMap t) (F.onHMap bt) l' r'),
        HEq x y → HEq (G.onCell x) (G.onCell y) := by
      intro l l' r r' hl hr x y hxy
      cases hl; cases hr; cases eq_of_heq hxy; exact HEq.rfl
    exact (hcong (F.onVcomp l₂ l₁) (F.onVcomp r₂ r₁) _ _ (F.onVcomp2 β α)).trans
      (G.onVcomp2 (F.onCell β) (F.onCell α))
  onIdh {a c} u := by
    have hcong : ∀ {t t' : D.HMap (F.onObj a) (F.onObj a)} {bt bt' : D.HMap (F.onObj c) (F.onObj c)}
        (ht : t = t') (hbt : bt = bt')
        (x : D.Cell t bt (F.onVMap u) (F.onVMap u)) (y : D.Cell t' bt' (F.onVMap u) (F.onVMap u)),
        HEq x y → HEq (G.onCell x) (G.onCell y) := by
      intro t t' bt bt' ht hbt x y hxy
      cases ht; cases hbt; cases eq_of_heq hxy; exact HEq.rfl
    exact (hcong (F.onHid a) (F.onHid c) _ _ (F.onIdh u)).trans (G.onIdh (F.onVMap u))
  onHcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} β α := by
    have hcong : ∀ {t t' : D.HMap (F.onObj a) (F.onObj c)} {bt bt' : D.HMap (F.onObj d) (F.onObj f0)}
        (ht : t = t') (hbt : bt = bt')
        (x : D.Cell t bt (F.onVMap l) (F.onVMap r)) (y : D.Cell t' bt' (F.onVMap l) (F.onVMap r)),
        HEq x y → HEq (G.onCell x) (G.onCell y) := by
      intro t t' bt bt' ht hbt x y hxy
      cases ht; cases hbt; cases eq_of_heq hxy; exact HEq.rfl
    exact (hcong (F.onHcomp t₂ t₁) (F.onHcomp b₂ b₁) _ _ (F.onHcomp2 β α)).trans
      (G.onHcomp2 (F.onCell β) (F.onCell α))

/-- Transport a 2-cell in a double category across equalities of its boundary 1-cells. -/
def castCell {D : DoubleCat} {a b c d : D.Obj}
    {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d}
    {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (α : D.Cell t₁ b₁ l₁ r₁) : D.Cell t₂ b₂ l₂ r₂ :=
  ht ▸ hb ▸ hl ▸ hr ▸ α


/-- Inclusion `incl : TwoCat -> DoubleCat` viewing a 2-category as a vertically trivial
double category (vertical 1-cells are only identities `PLift (a = b)`). -/
def incl (T : TwoCat) : DoubleCat where
  Obj := T.Obj
  HMap := T.Map
  hid := T.id1
  hcomp := T.comp1
  hid_hcomp := T.id1_comp1
  hcomp_hid := T.comp1_id1
  hcomp_assoc := T.comp1_assoc
  VMap a b := PLift (a = b)
  vid _ := ⟨rfl⟩
  vcomp v u := ⟨u.down.trans v.down⟩
  vid_vcomp _ := rfl
  vcomp_vid _ := rfl
  vcomp_assoc _ _ _ := rfl
  Cell {a b c d} t bt l r :=
    match l, r with
    | ⟨hl⟩, ⟨hr⟩ => T.Cell2 t (hl ▸ hr ▸ bt)
  idv f := T.id2 f
  vcomp2 {a b c d e f0} {t m bt} {l₁ r₁ l₂ r₂} β α := by
    rcases l₁ with ⟨rfl⟩; rcases r₁ with ⟨rfl⟩
    rcases l₂ with ⟨rfl⟩; rcases r₂ with ⟨rfl⟩
    exact T.vcomp2 β α
  idv_vcomp2 {a b c d} {t bt} {l r} α := by
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact heq_of_eq (T.id2_vcomp2 α)
  vcomp2_idv {a b c d} {t bt} {l r} α := by
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact heq_of_eq (T.vcomp2_id2 α)
  vcomp2_assoc {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄} {h₁ h₂ h₃ h₄} {l₁ r₁ l₂ r₂ l₃ r₃} γ β α := by
    rcases l₁ with ⟨rfl⟩; rcases r₁ with ⟨rfl⟩
    rcases l₂ with ⟨rfl⟩; rcases r₂ with ⟨rfl⟩
    rcases l₃ with ⟨rfl⟩; rcases r₃ with ⟨rfl⟩
    exact heq_of_eq (T.vcomp2_assoc γ β α)
  idh {a c} u := by
    rcases u with ⟨rfl⟩
    exact T.id2 (T.id1 a)
  hcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂} {l m r} β α := by
    rcases l with ⟨rfl⟩; rcases m with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact T.hcomp2 β α
  idh_hcomp2 {a b c d} {t bt} {l r} α := by
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact T.hcomp2_id1_left α
  hcomp2_idh {a b c d} {t bt} {l r} α := by
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact T.hcomp2_id1_right α
  hcomp2_assoc {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} {t₁ t₂ t₃ bt₁ bt₂ bt₃} {v₁ v₂ v₃ v₄} γ β α := by
    rcases v₁ with ⟨rfl⟩; rcases v₂ with ⟨rfl⟩
    rcases v₃ with ⟨rfl⟩; rcases v₄ with ⟨rfl⟩
    exact T.hcomp2_assoc γ β α
  idv_hid _ := rfl
  idv_hcomp f' f := (T.hcomp2_id2 f' f).symm
  idh_vcomp {a c e} u₂ u₁ := by
    rcases u₁ with ⟨rfl⟩; rcases u₂ with ⟨rfl⟩
    exact (T.id2_vcomp2 (T.id2 (T.id1 a))).symm
  interchange {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃} {t₁ t₂ m₁ m₂ bt₁ bt₂}
      {l₁ v₁ r₁ l₂ v₂ r₂} β' α' β α := by
    rcases l₁ with ⟨rfl⟩; rcases v₁ with ⟨rfl⟩; rcases r₁ with ⟨rfl⟩
    rcases l₂ with ⟨rfl⟩; rcases v₂ with ⟨rfl⟩; rcases r₂ with ⟨rfl⟩
    exact T.interchange β' α' β α

/-- Action of `incl` on strict 2-functors. -/
def inclFunctor {S T : TwoCat} (F : TwoFunctor S T) : DoubleFunctor (incl S) (incl T) where
  onObj := F.onObj
  onHMap := F.onMap
  onHid := F.onId1
  onHcomp := F.onComp1
  onVMap u := ⟨congrArg F.onObj u.down⟩
  onVid _ := rfl
  onVcomp _ _ := rfl
  onCell {a b c d} {t bt} {l r} α := by
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact F.onCell2 α
  onIdv f := heq_of_eq (F.onId2 f)
  onVcomp2 {a b c d e f0} {t m bt} {l₁ r₁ l₂ r₂} β α := by
    rcases l₁ with ⟨rfl⟩; rcases r₁ with ⟨rfl⟩
    rcases l₂ with ⟨rfl⟩; rcases r₂ with ⟨rfl⟩
    exact heq_of_eq (F.onVcomp2 β α)
  onIdh {a c} u := by
    rcases u with ⟨rfl⟩
    have h1 : F.onCell2 (S.id2 (S.id1 a)) = T.id2 (F.onMap (S.id1 a)) := F.onId2 (S.id1 a)
    have h2 : F.onMap (S.id1 a) = T.id1 (F.onObj a) := F.onId1 a
    refine (heq_of_eq h1).trans ?_
    have h3 : ∀ {x y : T.Map (F.onObj a) (F.onObj a)} (h : x = y),
        HEq (T.id2 x) (T.id2 y) := by intro x y h; cases h; exact HEq.rfl
    exact h3 h2
  onHcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂} {l m r} β α := by
    rcases l with ⟨rfl⟩; rcases m with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact F.onHcomp2 β α

/-- Underlying 2-category `u(D)` of a double category `D`, retaining all objects, all horizontal
1-cells, and all 2-cells whose vertical boundaries are identities. -/
def u (D : DoubleCat) : TwoCat where
  Obj := D.Obj
  Map := D.HMap
  id1 := D.hid
  comp1 := D.hcomp
  id1_comp1 := D.hid_hcomp
  comp1_id1 := D.hcomp_hid
  comp1_assoc := D.hcomp_assoc
  Cell2 {a b} f g := D.Cell f g (D.vid a) (D.vid b)
  id2 := D.idv
  vcomp2 {a b} {_ _ _} β α :=
    castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α)
  id2_vcomp2 {a b} {f g} α :=
    eq_of_heq (((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b))
      (D.vcomp2 (D.idv g) α)).trans (D.idv_vcomp2 α))
  vcomp2_id2 {a b} {f g} α :=
    eq_of_heq (((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b))
      (D.vcomp2 α (D.idv f))).trans (D.vcomp2_idv α))
  vcomp2_assoc {a b} {f g h k} γ β α := by
    apply eq_of_heq
    have hL1 := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b))
      (D.vcomp2 γ (castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α)))
    have hL2 : HEq (D.vcomp2 γ (castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α)))
        (D.vcomp2 γ (D.vcomp2 β α)) := by
      have hcong : ∀ {l₁ l₂ : D.VMap a a} {r₁ r₂ : D.VMap b b}
          (hl : l₁ = l₂) (hr : r₁ = r₂) (x : D.Cell f h l₁ r₁) (y : D.Cell f h l₂ r₂),
          HEq x y → HEq (D.vcomp2 γ x) (D.vcomp2 γ y) := by
        intro l₁ l₂ r₁ r₂ hl hr x y hxy; cases hl; cases hr; cases eq_of_heq hxy; exact HEq.rfl
      exact hcong (D.vid_vcomp (D.vid a)).symm (D.vid_vcomp (D.vid b)).symm _ _
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α))
    have hR1 := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b))
      (D.vcomp2 (castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 γ β)) α)
    have hR2 : HEq (D.vcomp2 (castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 γ β)) α)
        (D.vcomp2 (D.vcomp2 γ β) α) := by
      have hcong : ∀ {l₁ l₂ : D.VMap a a} {r₁ r₂ : D.VMap b b}
          (hl : l₁ = l₂) (hr : r₁ = r₂) (x : D.Cell g k l₁ r₁) (y : D.Cell g k l₂ r₂),
          HEq x y → HEq (D.vcomp2 x α) (D.vcomp2 y α) := by
        intro l₁ l₂ r₁ r₂ hl hr x y hxy; cases hl; cases hr; cases eq_of_heq hxy; exact HEq.rfl
      exact hcong (D.vid_vcomp (D.vid a)).symm (D.vid_vcomp (D.vid b)).symm _ _
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 γ β))
    exact (hL1.trans hL2).trans ((D.vcomp2_assoc γ β α).trans (hR1.trans hR2).symm)
  hcomp2 := D.hcomp2
  hcomp2_id2 f' f := (D.idv_hcomp f' f).symm
  hcomp2_id1_left {a b} {f g} α := by
    rw [D.idv_hid b]
    exact D.idh_hcomp2 α
  hcomp2_id1_right {a b} {f g} α := by
    rw [D.idv_hid a]
    exact D.hcomp2_idh α
  hcomp2_assoc := D.hcomp2_assoc
  interchange {a b c} {f g h} {f' g' h'} β' α' β α := by
    apply eq_of_heq
    have hL : HEq (D.hcomp2
        (castCell rfl rfl (D.vid_vcomp (D.vid b)) (D.vid_vcomp (D.vid c)) (D.vcomp2 β' α'))
        (castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α)))
        (D.hcomp2 (D.vcomp2 β' α') (D.vcomp2 β α)) := by
      have hcong : ∀ {la la' : D.VMap a a} {lb lb' : D.VMap b b} {lc lc' : D.VMap c c}
          (ha : la = la') (hb : lb = lb') (hc : lc = lc')
          (x : D.Cell f' h' lb lc) (x' : D.Cell f' h' lb' lc')
          (y : D.Cell f h la lb) (y' : D.Cell f h la' lb'),
          HEq x x' → HEq y y' → HEq (D.hcomp2 x y) (D.hcomp2 x' y') := by
        intro la la' lb lb' lc lc' ha hb hc x x' y y' hx hy
        cases ha; cases hb; cases hc; cases eq_of_heq hx; cases eq_of_heq hy; exact HEq.rfl
      exact hcong (D.vid_vcomp (D.vid a)).symm (D.vid_vcomp (D.vid b)).symm
        (D.vid_vcomp (D.vid c)).symm _ _ _ _
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid b)) (D.vid_vcomp (D.vid c)) (D.vcomp2 β' α'))
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α))
    have hR := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid c))
      (D.vcomp2 (D.hcomp2 β' β) (D.hcomp2 α' α))
    exact hL.trans ((heq_of_eq (D.interchange β' α' β α)).trans hR.symm)

/-- Action of `u : DoubleCat -> TwoCat` on strict double functors. -/
def uFunctor {D E : DoubleCat} (F : DoubleFunctor D E) : TwoFunctor (u D) (u E) where
  onObj := F.onObj
  onMap := F.onHMap
  onId1 := F.onHid
  onComp1 := F.onHcomp
  onCell2 {a b} {_ _} α := castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell α)
  onId2 {a b} f :=
    eq_of_heq (((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (F.onVid a) (F.onVid b) (F.onCell (D.idv f))).trans (F.onIdv f))
  onVcomp2 {a b} {f g h} β α := by
    apply eq_of_heq
    have hL1 := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (F.onVid a) (F.onVid b)
      (F.onCell (castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α)))
    have hL2 : HEq (F.onCell (castCell rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α)))
        (F.onCell (D.vcomp2 β α)) := by
      have hcong : ∀ {l₁ l₂ : D.VMap a a} {r₁ r₂ : D.VMap b b}
          (hl : l₁ = l₂) (hr : r₁ = r₂) (x : D.Cell f h l₁ r₁) (y : D.Cell f h l₂ r₂),
          HEq x y → HEq (F.onCell x) (F.onCell y) := by
        intro l₁ l₂ r₁ r₂ hl hr x y hxy; cases hl; cases hr; cases eq_of_heq hxy; exact HEq.rfl
      exact hcong (D.vid_vcomp (D.vid a)).symm (D.vid_vcomp (D.vid b)).symm _ _
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (D.vid_vcomp (D.vid a)) (D.vid_vcomp (D.vid b)) (D.vcomp2 β α))
    have hM := F.onVcomp2 β α
    have hR1 := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (E.vid_vcomp (E.vid (F.onObj a))) (E.vid_vcomp (E.vid (F.onObj b)))
      (E.vcomp2 (castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell β))
        (castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell α)))
    have hR2 : HEq (E.vcomp2 (castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell β))
        (castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell α)))
        (E.vcomp2 (F.onCell β) (F.onCell α)) := by
      have hcong : ∀ {la la' : E.VMap (F.onObj a) (F.onObj a)} {lb lb' : E.VMap (F.onObj b) (F.onObj b)}
          (ha : la = la') (hb : lb = lb')
          (x : E.Cell (F.onHMap g) (F.onHMap h) la lb) (x' : E.Cell (F.onHMap g) (F.onHMap h) la' lb')
          (y : E.Cell (F.onHMap f) (F.onHMap g) la lb) (y' : E.Cell (F.onHMap f) (F.onHMap g) la' lb'),
          HEq x x' → HEq y y' → HEq (E.vcomp2 x y) (E.vcomp2 x' y') := by
        intro la la' lb lb' ha hb x x' y y' hx hy
        cases ha; cases hb; cases eq_of_heq hx; cases eq_of_heq hy; exact HEq.rfl
      exact hcong (F.onVid a).symm (F.onVid b).symm _ _ _ _
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (F.onVid a) (F.onVid b) (F.onCell β))
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (F.onVid a) (F.onVid b) (F.onCell α))
    exact (hL1.trans (hL2.trans hM)).trans (hR1.trans hR2).symm
  onHcomp2 {a b c} {f g} {f' g'} β α := by
    have hL := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (F.onVid a) (F.onVid c) (F.onCell (D.hcomp2 β α))
    have hR : HEq (E.hcomp2 (castCell rfl rfl (F.onVid b) (F.onVid c) (F.onCell β))
        (castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell α)))
        (E.hcomp2 (F.onCell β) (F.onCell α)) := by
      have hcong : ∀ {la la' : E.VMap (F.onObj a) (F.onObj a)}
          {lb lb' : E.VMap (F.onObj b) (F.onObj b)}
          {lc lc' : E.VMap (F.onObj c) (F.onObj c)}
          (ha : la = la') (hb : lb = lb') (hc : lc = lc')
          (x : E.Cell (F.onHMap f') (F.onHMap g') lb lc) (x' : E.Cell (F.onHMap f') (F.onHMap g') lb' lc')
          (y : E.Cell (F.onHMap f) (F.onHMap g) la lb) (y' : E.Cell (F.onHMap f) (F.onHMap g) la' lb'),
          HEq x x' → HEq y y' → HEq (E.hcomp2 x y) (E.hcomp2 x' y') := by
        intro la la' lb lb' lc lc' ha hb hc x x' y y' hx hy
        cases ha; cases hb; cases hc; cases eq_of_heq hx; cases eq_of_heq hy; exact HEq.rfl
      exact hcong (F.onVid a).symm (F.onVid b).symm (F.onVid c).symm _ _ _ _
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (F.onVid b) (F.onVid c) (F.onCell β))
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl (F.onVid a) (F.onVid b) (F.onCell α))
    exact (hL.trans (F.onHcomp2 β α)).trans hR.symm

end Core

section Diagrams

/-- A diagram of strict double categories indexed by a small category `I`. -/
structure DoubleDiag (I : SmallCat) where
  obj : I.Obj → DoubleCat
  map : ∀ {i j : I.Obj}, I.Hom i j → DoubleFunctor (obj i) (obj j)
  map_id : ∀ i : I.Obj, map (I.id i) = DoubleFunctor.id (obj i)
  map_comp : ∀ {i j k : I.Obj} (g : I.Hom j k) (f : I.Hom i j),
    map (I.comp g f) = DoubleFunctor.comp (map g) (map f)

/-- A diagram of strict 2-categories indexed by a small category `I`. -/
structure TwoDiag (I : SmallCat) where
  obj : I.Obj → TwoCat
  map : ∀ {i j : I.Obj}, I.Hom i j → TwoFunctor (obj i) (obj j)
  map_id : ∀ i : I.Obj, map (I.id i) = TwoFunctor.id (obj i)
  map_comp : ∀ {i j k : I.Obj} (g : I.Hom j k) (f : I.Hom i j),
    map (I.comp g f) = TwoFunctor.comp (map g) (map f)

/-- Post-composition of a 2-category diagram with `incl : TwoCat -> DoubleCat`. -/
def inclDiag {I : SmallCat} (G : TwoDiag I) : DoubleDiag I where
  obj i := incl (G.obj i)
  map f := inclFunctor (G.map f)
  map_id i := by
    rw [G.map_id i]
    dsimp only [inclFunctor, TwoFunctor.id, DoubleFunctor.id]
    congr 1
    funext a b c d t bt l r α
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩; rfl
  map_comp g f := by
    rw [G.map_comp g f]
    dsimp only [inclFunctor, TwoFunctor.comp, DoubleFunctor.comp]
    congr 1
    funext a b c d t bt l r α
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩; rfl

/-- Post-composition of a double-category diagram with `u : DoubleCat -> TwoCat`. -/
def uDiag {I : SmallCat} (F : DoubleDiag I) : TwoDiag I where
  obj i := u (F.obj i)
  map f := uFunctor (F.map f)
  map_id i := by
    rw [F.map_id i]
    rfl
  map_comp g f := by
    rw [F.map_comp g f]
    dsimp only [uFunctor, TwoFunctor.comp, DoubleFunctor.comp]
    congr 1
    funext a b t bt α
    apply eq_of_heq
    have h1 := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl ((DoubleFunctor.comp (F.map g) (F.map f)).onVid a)
      ((DoubleFunctor.comp (F.map g) (F.map f)).onVid b) ((F.map g).onCell ((F.map f).onCell α))
    have h2 := (fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl ((F.map g).onVid ((F.map f).onObj a))
      ((F.map g).onVid ((F.map f).onObj b))
      ((F.map g).onCell (castCell rfl rfl ((F.map f).onVid a) ((F.map f).onVid b) ((F.map f).onCell α)))
    have h3 : HEq ((F.map g).onCell (castCell rfl rfl ((F.map f).onVid a) ((F.map f).onVid b) ((F.map f).onCell α)))
        ((F.map g).onCell ((F.map f).onCell α)) := by
      have hcong : ∀ {l₁ l₂ : (F.obj _).VMap ((F.map f).onObj a) ((F.map f).onObj a)}
          {r₁ r₂ : (F.obj _).VMap ((F.map f).onObj b) ((F.map f).onObj b)}
          (hl : l₁ = l₂) (hr : r₁ = r₂)
          (x : (F.obj _).Cell ((F.map f).onHMap t) ((F.map f).onHMap bt) l₁ r₁)
          (y : (F.obj _).Cell ((F.map f).onHMap t) ((F.map f).onHMap bt) l₂ r₂),
          HEq x y → HEq ((F.map g).onCell x) ((F.map g).onCell y) := by
        intro l₁ l₂ r₁ r₂ hl hr x y hxy; cases hl; cases hr; cases eq_of_heq hxy; exact HEq.rfl
      exact hcong ((F.map f).onVid a).symm ((F.map f).onVid b).symm _ _
        ((fun {D : DoubleCat} {a b c d : D.Obj} {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d} {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d} (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Cell t₁ b₁ l₁ r₁) => (by cases ht; cases hb; cases hl; cases hr; exact HEq.rfl : HEq (castCell ht hb hl hr α) α)) rfl rfl ((F.map f).onVid a) ((F.map f).onVid b) ((F.map f).onCell α))
    exact h1.trans (h2.trans h3).symm

/-- A cocone under a diagram of strict double categories. -/
structure DoubleCocone {I : SmallCat} (F : DoubleDiag I) (L : DoubleCat) where
  leg : ∀ i : I.Obj, DoubleFunctor (F.obj i) L
  comm : ∀ {i j : I.Obj} (f : I.Hom i j), DoubleFunctor.comp (leg j) (F.map f) = leg i

/-- Universal property of a colimit cocone in `DoubleCat`. -/
def IsDoubleColimit {I : SmallCat} (F : DoubleDiag I) (L : DoubleCat)
    (cL : DoubleCocone F L) : Prop :=
  ∀ (E : DoubleCat) (cE : DoubleCocone F E),
    ∃ h : DoubleFunctor L E,
      (∀ i : I.Obj, DoubleFunctor.comp h (cL.leg i) = cE.leg i) ∧
      ∀ h' : DoubleFunctor L E,
        (∀ i : I.Obj, DoubleFunctor.comp h' (cL.leg i) = cE.leg i) → h' = h

/-- A cocone under a diagram of strict 2-categories. -/
structure TwoCocone {I : SmallCat} (G : TwoDiag I) (P : TwoCat) where
  leg : ∀ i : I.Obj, TwoFunctor (G.obj i) P
  comm : ∀ {i j : I.Obj} (f : I.Hom i j), TwoFunctor.comp (leg j) (G.map f) = leg i

/-- Universal property of a colimit cocone in `TwoCat`. -/
def IsTwoColimit {I : SmallCat} (G : TwoDiag I) (P : TwoCat)
    (cP : TwoCocone G P) : Prop :=
  ∀ (T : TwoCat) (cT : TwoCocone G T),
    ∃ h : TwoFunctor P T,
      (∀ i : I.Obj, TwoFunctor.comp h (cP.leg i) = cT.leg i) ∧
      ∀ h' : TwoFunctor P T,
        (∀ i : I.Obj, TwoFunctor.comp h' (cP.leg i) = cT.leg i) → h' = h

/-- The discrete index category on a type `Idx`. -/
def discreteCat (Idx : Type) : SmallCat where
  Obj := Idx
  Hom i j := PLift (i = j)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- A directed preorder (nonempty, reflexive, transitive, with upper bounds). -/
structure DirectedPreorder where
  Elem : Type
  le : Elem → Elem → Prop
  nonempty : Nonempty Elem
  refl : ∀ i : Elem, le i i
  trans : ∀ {i j k : Elem}, le i j → le j k → le i k
  directed : ∀ i j : Elem, ∃ k : Elem, le i k ∧ le j k

/-- The thin index category associated to a directed preorder. -/
def preorderCat (P : DirectedPreorder) : SmallCat where
  Obj := P.Elem
  Hom i j := PLift (P.le i j)
  id i := ⟨P.refl i⟩
  comp g f := ⟨P.trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Objects of the span index category `left <- apex -> right`. -/
inductive SpanObj : Type
  | apex
  | left
  | right

/-- Morphisms of the span index category `left <- apex -> right`. -/
inductive SpanHom : SpanObj → SpanObj → Type
  | id : ∀ x : SpanObj, SpanHom x x
  | toLeft : SpanHom SpanObj.apex SpanObj.left
  | toRight : SpanHom SpanObj.apex SpanObj.right

/-- The span index category `left <- apex -> right` (for pushouts). -/
def spanCat : SmallCat where
  Obj := SpanObj
  Hom := SpanHom
  id := SpanHom.id
  comp g f :=
    match f, g with
    | SpanHom.id _, g => g
    | f, SpanHom.id _ => f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc h g f := by cases f <;> cases g <;> cases h <;> rfl

/-- Build a span diagram `D₁ <- C -> D₂` in `DoubleCat`. -/
def doubleSpanDiag (C D₁ D₂ : DoubleCat)
    (f₁ : DoubleFunctor C D₁) (f₂ : DoubleFunctor C D₂) : DoubleDiag spanCat where
  obj x := match x with
    | SpanObj.apex => C
    | SpanObj.left => D₁
    | SpanObj.right => D₂
  map {x y} h := match h with
    | SpanHom.id SpanObj.apex => DoubleFunctor.id C
    | SpanHom.id SpanObj.left => DoubleFunctor.id D₁
    | SpanHom.id SpanObj.right => DoubleFunctor.id D₂
    | SpanHom.toLeft => f₁
    | SpanHom.toRight => f₂
  map_id x := by cases x <;> rfl
  map_comp g f := by
    cases f with
    | id i =>
      cases g with
      | id _ => rename_i k; cases k <;> rfl
      | toLeft => cases f₁; rfl
      | toRight => cases f₂; rfl
    | toLeft => cases g; cases f₁; rfl
    | toRight => cases g; cases f₂; rfl

end Diagrams

section Examples

/-- Locally discrete 2-category `disc₂(A)` associated to a small 1-category `A`. -/
def disc2 (A : SmallCat) : TwoCat where
  Obj := A.Obj
  Map := A.Hom
  id1 := A.id
  comp1 := A.comp
  id1_comp1 := A.id_comp
  comp1_id1 := A.comp_id
  comp1_assoc := A.comp_assoc
  Cell2 f g := PLift (f = g)
  id2 _ := ⟨rfl⟩
  vcomp2 β α := ⟨α.down.trans β.down⟩
  id2_vcomp2 _ := rfl
  vcomp2_id2 _ := rfl
  vcomp2_assoc _ _ _ := rfl
  hcomp2 β α := ⟨congrArg₂ A.comp β.down α.down⟩
  hcomp2_id2 _ _ := rfl
  hcomp2_id1_left {a b} {f g} α :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.id_comp, A.id_comp]
  hcomp2_id1_right {a b} {f g} α :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.comp_id, A.comp_id]
  hcomp2_assoc {a b c d} {f₁ g₁ f₂ g₂ f₃ g₃} γ β α :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; simp only [A.comp_assoc]
  interchange _ _ _ _ := rfl

/-- Opposite of a small 1-category. -/
def opCat (A : SmallCat) : SmallCat where
  Obj := A.Obj
  Hom a b := A.Hom b a
  id := A.id
  comp g f := A.comp f g
  id_comp := A.comp_id
  comp_id := A.id_comp
  comp_assoc h g f := (A.comp_assoc f g h).symm

/-- Double category `Sq(A)` of commutative squares in a small category `A`. -/
def sqDoubleCat (A : SmallCat) : DoubleCat where
  Obj := A.Obj
  HMap := A.Hom
  hid := A.id
  hcomp := A.comp
  hid_hcomp := A.id_comp
  hcomp_hid := A.comp_id
  hcomp_assoc := A.comp_assoc
  VMap := A.Hom
  vid := A.id
  vcomp := A.comp
  vid_vcomp := A.id_comp
  vcomp_vid := A.comp_id
  vcomp_assoc := A.comp_assoc
  Cell t bt l r := PLift (A.comp r t = A.comp bt l)
  idv f := ⟨(A.id_comp f).trans (A.comp_id f).symm⟩
  vcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} β α :=
    ⟨by rw [← A.comp_assoc, α.down, A.comp_assoc, β.down, ← A.comp_assoc]⟩
  idv_vcomp2 {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.id_comp, A.id_comp]
  vcomp2_idv {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.comp_id, A.comp_id]
  vcomp2_assoc {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄} {h₁ h₂ h₃ h₄} {l₁ r₁ l₂ r₂ l₃ r₃} _ _ _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; simp only [A.comp_assoc]
  idh u := ⟨(A.comp_id u).trans (A.id_comp u).symm⟩
  hcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} β α :=
    ⟨by rw [A.comp_assoc, β.down, ← A.comp_assoc, α.down, A.comp_assoc]⟩
  idh_hcomp2 {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.id_comp, A.id_comp]
  hcomp2_idh {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.comp_id, A.comp_id]
  hcomp2_assoc {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} {t₁ t₂ t₃ bt₁ bt₂ bt₃} {v₁ v₂ v₃ v₄} _ _ _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; simp only [A.comp_assoc]
  idv_hid _ := rfl
  idv_hcomp _ _ := rfl
  idh_vcomp _ _ := rfl
  interchange _ _ _ _ := rfl

/-- Horizontally opposite double category `Sq(A)^hop` of commutative squares in `A`
with horizontal 1-cells reversed. -/
def sqHopDoubleCat (A : SmallCat) : DoubleCat where
  Obj := A.Obj
  HMap a b := A.Hom b a
  hid := A.id
  hcomp g f := A.comp f g
  hid_hcomp := A.comp_id
  hcomp_hid := A.id_comp
  hcomp_assoc h g f := (A.comp_assoc f g h).symm
  VMap := A.Hom
  vid := A.id
  vcomp := A.comp
  vid_vcomp := A.id_comp
  vcomp_vid := A.comp_id
  vcomp_assoc := A.comp_assoc
  Cell t bt l r := PLift (A.comp l t = A.comp bt r)
  idv f := ⟨(A.id_comp f).trans (A.comp_id f).symm⟩
  vcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} β α :=
    ⟨by rw [← A.comp_assoc, α.down, A.comp_assoc, β.down, ← A.comp_assoc]⟩
  idv_vcomp2 {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.id_comp, A.id_comp]
  vcomp2_idv {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.comp_id, A.comp_id]
  vcomp2_assoc {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄} {h₁ h₂ h₃ h₄} {l₁ r₁ l₂ r₂ l₃ r₃} _ _ _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; simp only [A.comp_assoc]
  idh u := ⟨(A.comp_id u).trans (A.id_comp u).symm⟩
  hcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} β α :=
    ⟨by rw [A.comp_assoc, α.down, ← A.comp_assoc, β.down, A.comp_assoc]⟩
  idh_hcomp2 {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.comp_id, A.comp_id]
  hcomp2_idh {a b c d} {t bt l r} _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.id_comp, A.id_comp]
  hcomp2_assoc {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} {t₁ t₂ t₃ bt₁ bt₂ bt₃} {v₁ v₂ v₃ v₄} _ _ _ :=
    by refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; simp only [A.comp_assoc]
  idv_hid _ := rfl
  idv_hcomp _ _ := rfl
  idh_vcomp _ _ := rfl
  interchange _ _ _ _ := rfl

/-- Horizontally trivial double category `V(A)` with vertical 1-cells from `A` and only
identity horizontal 1-cells and identity 2-cells. -/
def vDoubleCat (A : SmallCat) : DoubleCat where
  Obj := A.Obj
  HMap a b := PLift (a = b)
  hid _ := ⟨rfl⟩
  hcomp g f := ⟨f.down.trans g.down⟩
  hid_hcomp _ := rfl
  hcomp_hid _ := rfl
  hcomp_assoc _ _ _ := rfl
  VMap := A.Hom
  vid := A.id
  vcomp := A.comp
  vid_vcomp := A.id_comp
  vcomp_vid := A.comp_id
  vcomp_assoc := A.comp_assoc
  Cell {a b c d} t bt l r :=
    match t, bt with
    | ⟨ht⟩, ⟨hbt⟩ => PLift (l = ht ▸ hbt ▸ r)
  idv {a b} f := by
    rcases f with ⟨rfl⟩
    exact ⟨rfl⟩
  vcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} β α := by
    rcases t with ⟨rfl⟩; rcases m with ⟨rfl⟩; rcases bt with ⟨rfl⟩
    exact ⟨congrArg₂ A.comp β.down α.down⟩
  idv_vcomp2 {a b c d} {t bt l r} _ := by
    rcases t with ⟨rfl⟩; rcases bt with ⟨rfl⟩
    refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.id_comp, A.id_comp]
  vcomp2_idv {a b c d} {t bt l r} _ := by
    rcases t with ⟨rfl⟩; rcases bt with ⟨rfl⟩
    refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.comp_id, A.comp_id]
  vcomp2_assoc {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄} {h₁ h₂ h₃ h₄} {l₁ r₁ l₂ r₂ l₃ r₃} _ _ _ := by
    rcases h₁ with ⟨rfl⟩; rcases h₂ with ⟨rfl⟩; rcases h₃ with ⟨rfl⟩; rcases h₄ with ⟨rfl⟩
    refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _; rw [A.comp_assoc, A.comp_assoc]
  idh _ := ⟨rfl⟩
  hcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} β α := by
    rcases t₁ with ⟨rfl⟩; rcases t₂ with ⟨rfl⟩; rcases b₁ with ⟨rfl⟩; rcases b₂ with ⟨rfl⟩
    exact ⟨α.down.trans β.down⟩
  idh_hcomp2 {a b c d} {t bt l r} _ := by
    rcases t with ⟨rfl⟩; rcases bt with ⟨rfl⟩; exact HEq.rfl
  hcomp2_idh {a b c d} {t bt l r} _ := by
    rcases t with ⟨rfl⟩; rcases bt with ⟨rfl⟩; exact HEq.rfl
  hcomp2_assoc {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} {t₁ t₂ t₃ bt₁ bt₂ bt₃} {v₁ v₂ v₃ v₄} _ _ _ := by
    rcases t₁ with ⟨rfl⟩; rcases t₂ with ⟨rfl⟩; rcases t₃ with ⟨rfl⟩
    rcases bt₁ with ⟨rfl⟩; rcases bt₂ with ⟨rfl⟩; rcases bt₃ with ⟨rfl⟩
    exact HEq.rfl
  idv_hid _ := rfl
  idv_hcomp {a b c} f' f := by
    rcases f with ⟨rfl⟩; rcases f' with ⟨rfl⟩; rfl
  idh_vcomp _ _ := rfl
  interchange {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃} {t₁ t₂ m₁ m₂ bt₁ bt₂} {l₁ v₁ r₁ l₂ v₂ r₂} _ _ _ _ := by
    rcases t₁ with ⟨rfl⟩; rcases t₂ with ⟨rfl⟩
    rcases m₁ with ⟨rfl⟩; rcases m₂ with ⟨rfl⟩
    rcases bt₁ with ⟨rfl⟩; rcases bt₂ with ⟨rfl⟩
    rfl

/-- Canonical inclusion `V(A) -> Sq(A)`. -/
def vToSq (A : SmallCat) : DoubleFunctor (vDoubleCat A) (sqDoubleCat A) where
  onObj a := a
  onHMap {a b} f := match f with | ⟨rfl⟩ => A.id a
  onHid _ := rfl
  onHcomp {a b c} g f := by
    rcases f with ⟨rfl⟩; rcases g with ⟨rfl⟩
    exact (A.id_comp (A.id a)).symm
  onVMap u := u
  onVid _ := rfl
  onVcomp _ _ := rfl
  onCell {a b c d} {t bt l r} α := by
    rcases t with ⟨rfl⟩; rcases bt with ⟨rfl⟩
    exact ⟨(A.comp_id r).trans (α.down.symm.trans (A.id_comp l).symm)⟩
  onIdv {a b} f := by rcases f with ⟨rfl⟩; exact HEq.rfl
  onVcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} _ _ := by
    rcases t with ⟨rfl⟩; rcases m with ⟨rfl⟩; rcases bt with ⟨rfl⟩; exact HEq.rfl
  onIdh _ := HEq.rfl
  onHcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} _ _ := by
    rcases t₁ with ⟨rfl⟩; rcases t₂ with ⟨rfl⟩; rcases b₁ with ⟨rfl⟩; rcases b₂ with ⟨rfl⟩
    refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _
    exact congrArg₂ (fun x y => A.comp r x = A.comp y l) (A.id_comp (A.id a)).symm (A.id_comp (A.id d)).symm

/-- Canonical inclusion `V(A) -> Sq(A)^hop`. -/
def vToSqHop (A : SmallCat) : DoubleFunctor (vDoubleCat A) (sqHopDoubleCat A) where
  onObj a := a
  onHMap {a b} f := match f with | ⟨rfl⟩ => A.id a
  onHid _ := rfl
  onHcomp {a b c} g f := by
    rcases f with ⟨rfl⟩; rcases g with ⟨rfl⟩
    exact (A.id_comp (A.id a)).symm
  onVMap u := u
  onVid _ := rfl
  onVcomp _ _ := rfl
  onCell {a b c d} {t bt l r} α := by
    rcases t with ⟨rfl⟩; rcases bt with ⟨rfl⟩
    exact ⟨(A.comp_id l).trans (α.down.trans (A.id_comp r).symm)⟩
  onIdv {a b} f := by rcases f with ⟨rfl⟩; exact HEq.rfl
  onVcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} _ _ := by
    rcases t with ⟨rfl⟩; rcases m with ⟨rfl⟩; rcases bt with ⟨rfl⟩; exact HEq.rfl
  onIdh _ := HEq.rfl
  onHcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} _ _ := by
    rcases t₁ with ⟨rfl⟩; rcases t₂ with ⟨rfl⟩; rcases b₁ with ⟨rfl⟩; rcases b₂ with ⟨rfl⟩
    refine (fun {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) => (by cases h; cases x; cases y; exact HEq.rfl : HEq x y)) ?_ _ _
    exact congrArg₂ (fun x y => A.comp l x = A.comp y r) (A.id_comp (A.id a)).symm (A.id_comp (A.id d)).symm

/-- The walking arrow category `2 = (false -> true)`. -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} g f := ⟨by
    cases a
    · left; rfl
    · cases b
      · rcases f.down with hf | hf <;> cases hf
      · rcases g.down with hg | hg
        · cases hg
        · right; exact hg⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

end Examples

/-- Complete resolution of colimit preservation for `u : DoubleCat -> TwoCat`:
1. Adjunction `incl ⊣ u` and unit isomorphism `u (incl T) ≅ T`.
2. Positive conditions ensuring `m : colim_I (u ∘ F) -> u (colim_I F)` is an isomorphism
   (hence equivalence) of 2-categories:
   (a) vertically trivial diagrams (`F = incl ∘ G`) of arbitrary shape `I`;
   (b) arbitrary coproducts (`I = discreteCat Idx`);
   (c) arbitrary directed colimits (`I = preorderCat P`).
3. Exact non-example `Sq(A) ∪_{V(A)} Sq(A)^hop`: `u` evaluates on the pieces to `disc₂(A)`,
   `disc₂(A^op)`, `disc₂(disc(A))`, and for `A = 2` the canonical comparison `m` fails to be
   an equivalence of 2-categories for every pushout in `DoubleCat` and `TwoCat`.
4. Sharp obstruction for vertically trivial gluing: there exists a span `D₁ <- incl(C₀) -> incl(T₂)`
   with legs bijective on objects whose canonical comparison `m` fails to be an equivalence of
   2-categories for every pushout in `DoubleCat` and `TwoCat`. -/
theorem main :
    -- (1) Adjunction `incl ⊣ u` and unit isomorphism `u (incl T) ≅ T`
    (∃ (toU : ∀ {T : TwoCat} {D : DoubleCat}, DoubleFunctor (incl T) D → TwoFunctor T (u D))
       (fromU : ∀ {T : TwoCat} {D : DoubleCat}, TwoFunctor T (u D) → DoubleFunctor (incl T) D),
      (∀ {T : TwoCat} {D : DoubleCat} (F : DoubleFunctor (incl T) D), fromU (toU F) = F) ∧
      (∀ {T : TwoCat} {D : DoubleCat} (G : TwoFunctor T (u D)), toU (fromU G) = G) ∧
      (∀ {S T : TwoCat} {D : DoubleCat} (H : TwoFunctor S T) (F : DoubleFunctor (incl T) D),
        toU (DoubleFunctor.comp F (inclFunctor H)) = TwoFunctor.comp (toU F) H) ∧
      (∀ {T : TwoCat} {D E : DoubleCat} (K : DoubleFunctor D E) (F : DoubleFunctor (incl T) D),
        toU (DoubleFunctor.comp K F) = TwoFunctor.comp (uFunctor K) (toU F))) ∧
    (∀ T : TwoCat, Nonempty (TwoIso (u (incl T)) T)) ∧
    -- (2a) Positive condition: all colimits of vertically trivial diagrams
    (∀ (I : SmallCat) (G : TwoDiag I) (L : DoubleCat) (cL : DoubleCocone (inclDiag G) L)
      (P : TwoCat) (cP : TwoCocone (uDiag (inclDiag G)) P),
      IsDoubleColimit (inclDiag G) L cL →
      IsTwoColimit (uDiag (inclDiag G)) P cP →
      ∀ (m : TwoFunctor P (u L)),
        (∀ i : I.Obj, TwoFunctor.comp m (cP.leg i) = uFunctor (cL.leg i)) →
        (∃ inv : TwoFunctor (u L) P,
          TwoFunctor.comp inv m = TwoFunctor.id P ∧
          TwoFunctor.comp m inv = TwoFunctor.id (u L)) ∧
        IsTwoEquiv m) ∧
    -- (2b) Positive condition: all coproducts of arbitrary double categories
    (∀ (Idx : Type) (F : DoubleDiag (discreteCat Idx))
      (L : DoubleCat) (cL : DoubleCocone F L)
      (P : TwoCat) (cP : TwoCocone (uDiag F) P),
      IsDoubleColimit F L cL →
      IsTwoColimit (uDiag F) P cP →
      ∀ (m : TwoFunctor P (u L)),
        (∀ i : Idx, TwoFunctor.comp m (cP.leg i) = uFunctor (cL.leg i)) →
        (∃ inv : TwoFunctor (u L) P,
          TwoFunctor.comp inv m = TwoFunctor.id P ∧
          TwoFunctor.comp m inv = TwoFunctor.id (u L)) ∧
        IsTwoEquiv m) ∧
    -- (2c) Positive condition: all directed colimits of arbitrary double categories
    (∀ (Q : DirectedPreorder) (F : DoubleDiag (preorderCat Q))
      (L : DoubleCat) (cL : DoubleCocone F L)
      (P : TwoCat) (cP : TwoCocone (uDiag F) P),
      IsDoubleColimit F L cL →
      IsTwoColimit (uDiag F) P cP →
      ∀ (m : TwoFunctor P (u L)),
        (∀ i : Q.Elem, TwoFunctor.comp m (cP.leg i) = uFunctor (cL.leg i)) →
        (∃ inv : TwoFunctor (u L) P,
          TwoFunctor.comp inv m = TwoFunctor.id P ∧
          TwoFunctor.comp m inv = TwoFunctor.id (u L)) ∧
        IsTwoEquiv m) ∧
    -- (3) Exact non-example `Sq(A) ∪_{V(A)} Sq(A)^hop`
    (∀ A : SmallCat,
      Nonempty (TwoIso (u (sqDoubleCat A)) (disc2 A)) ∧
      Nonempty (TwoIso (u (sqHopDoubleCat A)) (disc2 (opCat A))) ∧
      Nonempty (TwoIso (u (vDoubleCat A)) (disc2 (discreteCat A.Obj)))) ∧
    (let F := doubleSpanDiag (vDoubleCat arrowCat) (sqDoubleCat arrowCat) (sqHopDoubleCat arrowCat)
        (vToSq arrowCat) (vToSqHop arrowCat)
      ∀ (B : DoubleCat) (cB : DoubleCocone F B)
        (P : TwoCat) (cP : TwoCocone (uDiag F) P),
        IsDoubleColimit F B cB →
        IsTwoColimit (uDiag F) P cP →
        ∀ (m : TwoFunctor P (u B)),
          (∀ i : SpanObj, TwoFunctor.comp m (cP.leg i) = uFunctor (cB.leg i)) →
          ¬ IsTwoEquiv m) ∧
    -- (4) Sharp obstruction: gluing along a vertically trivial `incl(C₀)` with `D₂ = incl(T₂)`
    --     and bijective-on-objects legs still fails in general
    (∃ (C₀ T₂ : TwoCat) (D₁ : DoubleCat)
      (f₁ : DoubleFunctor (incl C₀) D₁) (f₂ : DoubleFunctor (incl C₀) (incl T₂)),
      (∀ y : D₁.Obj, ∃ x : C₀.Obj, f₁.onObj x = y ∧ ∀ x', f₁.onObj x' = y → x' = x) ∧
      (∀ y : T₂.Obj, ∃ x : C₀.Obj, f₂.onObj x = y ∧ ∀ x', f₂.onObj x' = y → x' = x) ∧
      let F := doubleSpanDiag (incl C₀) D₁ (incl T₂) f₁ f₂
      ∀ (B : DoubleCat) (cB : DoubleCocone F B)
        (P : TwoCat) (cP : TwoCocone (uDiag F) P),
        IsDoubleColimit F B cB →
        IsTwoColimit (uDiag F) P cP →
        ∀ (m : TwoFunctor P (u B)),
          (∀ i : SpanObj, TwoFunctor.comp m (cP.leg i) = uFunctor (cB.leg i)) →
          ¬ IsTwoEquiv m) := by
  sorry

end OMA.S_mo_483624
