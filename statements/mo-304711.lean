import Mathlib.Logic.Basic

namespace OMA.S_mo_304711

universe u v

/-- A bijection between two types. -/
structure Bij (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- The identity bijection. -/
def Bij.id (α : Type u) : Bij α α where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of bijections (diagrammatic order: `f` then `g`). -/
def Bij.comp {α β γ : Type u} (f : Bij α β) (g : Bij β γ) : Bij α γ where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]

/-- Inverse of a bijection. -/
def Bij.symm {α β : Type u} (f : Bij α β) : Bij β α where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

/-- A small groupoid: a category in which every morphism is equipped with a two-sided inverse. -/
structure Grpd.{a} where
  Obj : Type a
  Hom : Obj → Obj → Type a
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id x
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id y

/-- Canonical morphism induced by an equality of objects in a groupoid. -/
def Grpd.eqToHom {G : Grpd.{u}} {x y : G.Obj} (h : x = y) : G.Hom x y :=
  h ▸ G.id x

/-- A 1-cell in the 2-category of groupoids: a functor between groupoids. -/
structure GrpdFunctor (G H : Grpd.{u}) where
  obj : G.Obj → H.Obj
  map : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (obj x) (obj y)
  map_id : ∀ x : G.Obj, map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom y z),
    map (G.comp f g) = H.comp (map f) (map g)

/-- Identity 1-cell on a groupoid. -/
def GrpdFunctor.id (G : Grpd.{u}) : GrpdFunctor G G where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of 1-cells (diagrammatic order: `F` then `L`). -/
def GrpdFunctor.comp {G H K : Grpd.{u}}
    (F : GrpdFunctor G H) (L : GrpdFunctor H K) : GrpdFunctor G K where
  obj x := L.obj (F.obj x)
  map f := L.map (F.map f)
  map_id x := by rw [F.map_id, L.map_id]
  map_comp f g := by rw [F.map_comp, L.map_comp]

/-- A 2-cell in the 2-category of groupoids: a natural transformation (automatically a natural
isomorphism since the target is a groupoid). -/
structure GrpdNatIso {G H : Grpd.{u}} (F K : GrpdFunctor G H) where
  app : ∀ x : G.Obj, H.Hom (F.obj x) (K.obj x)
  naturality : ∀ {x y : G.Obj} (f : G.Hom x y),
    H.comp (F.map f) (app y) = H.comp (app x) (K.map f)

/-- Identity 2-cell on a functor. -/
def GrpdNatIso.id {G H : Grpd.{u}} (F : GrpdFunctor G H) : GrpdNatIso F F where
  app x := H.id (F.obj x)
  naturality f := by rw [H.comp_id, H.id_comp]

/-- Vertical composition of 2-cells. -/
def GrpdNatIso.vcomp {G H : Grpd.{u}} {F K L : GrpdFunctor G H}
    (α : GrpdNatIso F K) (β : GrpdNatIso K L) : GrpdNatIso F L where
  app x := H.comp (α.app x) (β.app x)
  naturality f := by
    rw [← H.comp_assoc, α.naturality, H.comp_assoc, β.naturality, ← H.comp_assoc]

/-- Inverse of a 2-cell in the 2-category of groupoids. -/
def GrpdNatIso.inv {G H : Grpd.{u}} {F K : GrpdFunctor G H}
    (α : GrpdNatIso F K) : GrpdNatIso K F where
  app x := H.inv (α.app x)
  naturality {x y} f := by
    calc H.comp (K.map f) (H.inv (α.app y))
        = H.comp (H.comp (H.inv (α.app x)) (α.app x)) (H.comp (K.map f) (H.inv (α.app y))) := by
          rw [H.inv_comp, H.id_comp]
      _ = H.comp (H.inv (α.app x)) (H.comp (H.comp (α.app x) (K.map f)) (H.inv (α.app y))) := by
          rw [H.comp_assoc, H.comp_assoc]
      _ = H.comp (H.inv (α.app x)) (H.comp (H.comp (F.map f) (α.app y)) (H.inv (α.app y))) := by
          rw [← α.naturality]
      _ = H.comp (H.inv (α.app x)) (F.map f) := by
          rw [H.comp_assoc, H.comp_inv, H.comp_id]

/-- Horizontal composition of 2-cells. -/
def GrpdNatIso.hcomp {G H K : Grpd.{u}}
    {F₁ F₂ : GrpdFunctor G H} {L₁ L₂ : GrpdFunctor H K}
    (α : GrpdNatIso F₁ F₂) (β : GrpdNatIso L₁ L₂) :
    GrpdNatIso (GrpdFunctor.comp F₁ L₁) (GrpdFunctor.comp F₂ L₂) where
  app x := K.comp (L₁.map (α.app x)) (β.app (F₂.obj x))
  naturality {x y} f := by
    show K.comp (L₁.map (F₁.map f)) (K.comp (L₁.map (α.app y)) (β.app (F₂.obj y))) =
      K.comp (K.comp (L₁.map (α.app x)) (β.app (F₂.obj x))) (L₂.map (F₂.map f))
    rw [← K.comp_assoc, ← L₁.map_comp, α.naturality, L₁.map_comp,
      K.comp_assoc, β.naturality, ← K.comp_assoc]

/-- Left whiskering of a 2-cell `β : L₁ ⇒ L₂` by a 1-cell `F : G → H`. -/
def GrpdNatIso.whiskerLeft {G H K : Grpd.{u}} (F : GrpdFunctor G H)
    {L₁ L₂ : GrpdFunctor H K} (β : GrpdNatIso L₁ L₂) :
    GrpdNatIso (GrpdFunctor.comp F L₁) (GrpdFunctor.comp F L₂) where
  app x := β.app (F.obj x)
  naturality f := β.naturality (F.map f)

/-- Right whiskering of a 2-cell `α : F₁ ⇒ F₂` by a 1-cell `L : H → K`. -/
def GrpdNatIso.whiskerRight {G H K : Grpd.{u}} {F₁ F₂ : GrpdFunctor G H}
    (α : GrpdNatIso F₁ F₂) (L : GrpdFunctor H K) :
    GrpdNatIso (GrpdFunctor.comp F₁ L) (GrpdFunctor.comp F₂ L) where
  app x := L.map (α.app x)
  naturality f := by
    show K.comp (L.map (F₁.map f)) (L.map (α.app _)) = K.comp (L.map (α.app _)) (L.map (F₂.map f))
    rw [← L.map_comp, α.naturality, L.map_comp]

/-- The strict 2-category axioms for `Grpd` (groupoids, functors, natural isomorphisms):
vertical composition groupoid laws and the interchange law between vertical and horizontal
composition. -/
def IsTwoCatGpd : Prop :=
  (∀ {G H : Grpd.{u}} {F K : GrpdFunctor G H} (α : GrpdNatIso F K),
    GrpdNatIso.vcomp (GrpdNatIso.id F) α = α ∧
    GrpdNatIso.vcomp α (GrpdNatIso.id K) = α ∧
    GrpdNatIso.vcomp α (GrpdNatIso.inv α) = GrpdNatIso.id F ∧
    GrpdNatIso.vcomp (GrpdNatIso.inv α) α = GrpdNatIso.id K) ∧
  (∀ {G H : Grpd.{u}} {F K L M : GrpdFunctor G H}
    (α : GrpdNatIso F K) (β : GrpdNatIso K L) (γ : GrpdNatIso L M),
    GrpdNatIso.vcomp (GrpdNatIso.vcomp α β) γ = GrpdNatIso.vcomp α (GrpdNatIso.vcomp β γ)) ∧
  (∀ {G H K : Grpd.{u}}
    {F₁ F₂ F₃ : GrpdFunctor G H} {L₁ L₂ L₃ : GrpdFunctor H K}
    (α₁ : GrpdNatIso F₁ F₂) (α₂ : GrpdNatIso F₂ F₃)
    (β₁ : GrpdNatIso L₁ L₂) (β₂ : GrpdNatIso L₂ L₃),
    GrpdNatIso.hcomp (GrpdNatIso.vcomp α₁ α₂) (GrpdNatIso.vcomp β₁ β₂) =
      GrpdNatIso.vcomp (GrpdNatIso.hcomp α₁ β₁) (GrpdNatIso.hcomp α₂ β₂))

/-- A strict 2-endofunctor on the 2-category of groupoids. -/
structure TwoEndoFunctorGpd where
  onObj : Grpd.{u} → Grpd.{u}
  onFun : ∀ {G H : Grpd.{u}}, GrpdFunctor G H → GrpdFunctor (onObj G) (onObj H)
  onNat : ∀ {G H : Grpd.{u}} {F K : GrpdFunctor G H},
    GrpdNatIso F K → GrpdNatIso (onFun F) (onFun K)
  onFun_id : ∀ G : Grpd.{u}, onFun (GrpdFunctor.id G) = GrpdFunctor.id (onObj G)
  onFun_comp : ∀ {G H K : Grpd.{u}} (F : GrpdFunctor G H) (L : GrpdFunctor H K),
    onFun (GrpdFunctor.comp F L) = GrpdFunctor.comp (onFun F) (onFun L)
  onNat_id : ∀ {G H : Grpd.{u}} (F : GrpdFunctor G H),
    onNat (GrpdNatIso.id F) = GrpdNatIso.id (onFun F)
  onNat_vcomp : ∀ {G H : Grpd.{u}} {F K L : GrpdFunctor G H}
    (α : GrpdNatIso F K) (β : GrpdNatIso K L),
    onNat (GrpdNatIso.vcomp α β) = GrpdNatIso.vcomp (onNat α) (onNat β)
  onNat_hcomp : ∀ {G H K : Grpd.{u}}
    {F₁ F₂ : GrpdFunctor G H} {L₁ L₂ : GrpdFunctor H K}
    (α : GrpdNatIso F₁ F₂) (β : GrpdNatIso L₁ L₂) (x : (onObj G).Obj),
    (onObj K).comp
      (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (onFun_comp F₁ L₁)).symm x))
      ((onNat (GrpdNatIso.hcomp α β)).app x) =
    (onObj K).comp
      ((GrpdNatIso.hcomp (onNat α) (onNat β)).app x)
      (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (onFun_comp F₂ L₂)).symm x))

/-- Identity 2-endofunctor on `Grpd`. -/
def TwoEndoFunctorGpd.id : TwoEndoFunctorGpd.{u} where
  onObj G := G
  onFun F := F
  onNat α := α
  onFun_id _ := rfl
  onFun_comp _ _ := rfl
  onNat_id _ := rfl
  onNat_vcomp _ _ := rfl
  onNat_hcomp _ _ _ := by
    dsimp only [Grpd.eqToHom]
    rw [Grpd.id_comp, Grpd.comp_id]

/-- Composition of 2-endofunctors on `Grpd` (`T` then `S`). -/
def TwoEndoFunctorGpd.comp (T S : TwoEndoFunctorGpd.{u}) : TwoEndoFunctorGpd.{u} where
  onObj G := S.onObj (T.onObj G)
  onFun F := S.onFun (T.onFun F)
  onNat α := S.onNat (T.onNat α)
  onFun_id G := by rw [T.onFun_id, S.onFun_id]
  onFun_comp F L := by rw [T.onFun_comp, S.onFun_comp]
  onNat_id F := by rw [T.onNat_id, S.onNat_id]
  onNat_vcomp α β := by rw [T.onNat_vcomp, S.onNat_vcomp]
  onNat_hcomp {G H K} {F₁ F₂} {L₁ L₂} α β x := by
    have h_eqToHom_trans : ∀ {C : Grpd.{u}} {a b c : C.Obj} (h1 : a = b) (h2 : b = c),
        C.comp (Grpd.eqToHom h1) (Grpd.eqToHom h2) = Grpd.eqToHom (h1.trans h2) := by
      intro C a b c h1 h2; subst h1; subst h2; exact C.id_comp _
    have h_nat_eq : ∀ {A B : Grpd.{u}} {P₁ P₂ Q₁ Q₂ : GrpdFunctor A B}
        (h1 : P₁ = Q₁) (h2 : P₂ = Q₂)
        (η : GrpdNatIso P₁ P₂) (θ : GrpdNatIso Q₁ Q₂),
        (∀ y, B.comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj h1).symm y)) (η.app y) =
              B.comp (θ.app y) (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj h2).symm y))) →
        ∀ z : (S.onObj A).Obj,
        (S.onObj B).comp
          (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (congrArg S.onFun h1)).symm z))
          ((S.onNat η).app z) =
        (S.onObj B).comp
          ((S.onNat θ).app z)
          (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (congrArg S.onFun h2)).symm z)) := by
      intro A B P₁ P₂ Q₁ Q₂ h1 h2 η θ hcomm z
      subst h1; subst h2
      have hηθ : η = θ := by
        cases η; cases θ; congr 1; funext y
        have hy := hcomm y
        dsimp only [Grpd.eqToHom] at hy
        rw [B.id_comp, B.comp_id] at hy
        exact hy
      subst hηθ
      dsimp only [Grpd.eqToHom]
      rw [(S.onObj B).id_comp, (S.onObj B).comp_id]
    have h1 := h_nat_eq (T.onFun_comp F₁ L₁) (T.onFun_comp F₂ L₂)
      (T.onNat (GrpdNatIso.hcomp α β)) (GrpdNatIso.hcomp (T.onNat α) (T.onNat β))
      (T.onNat_hcomp α β) x
    have h2 := S.onNat_hcomp (T.onNat α) (T.onNat β) x
    have h1' : (S.onObj (T.onObj K)).comp
        (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (S.onFun_comp (T.onFun F₁) (T.onFun L₁))).symm x))
        ((S.onObj (T.onObj K)).comp
          (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (congrArg S.onFun (T.onFun_comp F₁ L₁))).symm x))
          ((S.onNat (T.onNat (GrpdNatIso.hcomp α β))).app x)) =
      (S.onObj (T.onObj K)).comp
        ((GrpdNatIso.hcomp (S.onNat (T.onNat α)) (S.onNat (T.onNat β))).app x)
        ((S.onObj (T.onObj K)).comp
          (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (S.onFun_comp (T.onFun F₂) (T.onFun L₂))).symm x))
          (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (congrArg S.onFun (T.onFun_comp F₂ L₂))).symm x))) := by
      rw [h1, ← (S.onObj (T.onObj K)).comp_assoc, h2, (S.onObj (T.onObj K)).comp_assoc]
    rw [← (S.onObj (T.onObj K)).comp_assoc, h_eqToHom_trans, h_eqToHom_trans] at h1'
    exact h1'

/-- A strict 2-natural transformation between 2-endofunctors on `Grpd`. -/
structure TwoNatTrans (T S : TwoEndoFunctorGpd.{u}) where
  comp : ∀ G : Grpd.{u}, GrpdFunctor (T.onObj G) (S.onObj G)
  nat_fun : ∀ {G H : Grpd.{u}} (F : GrpdFunctor G H),
    GrpdFunctor.comp (T.onFun F) (comp H) = GrpdFunctor.comp (comp G) (S.onFun F)
  nat_two : ∀ {G H : Grpd.{u}} {F K : GrpdFunctor G H} (α : GrpdNatIso F K)
    (x : (T.onObj G).Obj),
    (S.onObj H).comp
      ((GrpdNatIso.whiskerRight (T.onNat α) (comp H)).app x)
      (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (nat_fun K)) x)) =
    (S.onObj H).comp
      (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.obj (nat_fun F)) x))
      ((GrpdNatIso.whiskerLeft (comp G) (S.onNat α)).app x)

/-- A pseudomonad structure on a 2-endofunctor `T` on the 2-category of groupoids,
consisting of 2-natural unit `η : Id ⇒ T` and multiplication `μ : T ∘ T ⇒ T`,
invertible unitors `λ, ρ` and associator `α`, satisfying the triangle and pentagon coherence
identities. -/
structure PseudoMonadOnGpd (T : TwoEndoFunctorGpd.{u}) where
  unit : TwoNatTrans TwoEndoFunctorGpd.id T
  mul : TwoNatTrans (TwoEndoFunctorGpd.comp T T) T
  leftUnit : ∀ G : Grpd.{u},
    GrpdNatIso (GrpdFunctor.comp (unit.comp (T.onObj G)) (mul.comp G))
      (GrpdFunctor.id (T.onObj G))
  rightUnit : ∀ G : Grpd.{u},
    GrpdNatIso (GrpdFunctor.comp (T.onFun (unit.comp G)) (mul.comp G))
      (GrpdFunctor.id (T.onObj G))
  assoc : ∀ G : Grpd.{u},
    GrpdNatIso
      (GrpdFunctor.comp (T.onFun (mul.comp G)) (mul.comp G))
      (GrpdFunctor.comp (mul.comp (T.onObj G)) (mul.comp G))
  triangle : ∀ (G : Grpd.{u}) (x : (T.onObj (T.onObj G)).Obj),
    (T.onObj G).comp
      ((assoc G).app ((T.onFun (unit.comp (T.onObj G))).obj x))
      ((mul.comp G).map ((rightUnit (T.onObj G)).app x)) =
    (T.onObj G).comp
      (Grpd.eqToHom
        (congrArg (mul.comp G).obj
          (congrFun (congrArg GrpdFunctor.obj
            (T.onFun_comp (unit.comp (T.onObj G)) (mul.comp G))).symm x)))
      ((T.onObj G).comp
        ((mul.comp G).map ((T.onNat (leftUnit G)).app x))
        (Grpd.eqToHom
          (congrArg (mul.comp G).obj
            (congrFun (congrArg GrpdFunctor.obj (T.onFun_id (T.onObj G))) x))))
  pentagon : ∀ (G : Grpd.{u}) (x : (T.onObj (T.onObj (T.onObj (T.onObj G)))).Obj),
    (T.onObj G).comp
      (Grpd.eqToHom
        (congrArg (mul.comp G).obj
          (congrFun (congrArg GrpdFunctor.obj
            (T.onFun_comp (T.onFun (mul.comp G)) (mul.comp G))).symm x)))
      ((T.onObj G).comp
        ((mul.comp G).map ((T.onNat (assoc G)).app x))
        ((T.onObj G).comp
          (Grpd.eqToHom
            (congrArg (mul.comp G).obj
              (congrFun (congrArg GrpdFunctor.obj
                (T.onFun_comp (mul.comp (T.onObj G)) (mul.comp G))) x)))
          ((T.onObj G).comp
            ((assoc G).app ((T.onFun (mul.comp (T.onObj G))).obj x))
            ((mul.comp G).map ((assoc (T.onObj G)).app x))))) =
    (T.onObj G).comp
      ((assoc G).app ((T.onFun (T.onFun (mul.comp G))).obj x))
      ((T.onObj G).comp
        (Grpd.eqToHom
          (congrArg (mul.comp G).obj
            (congrFun (congrArg GrpdFunctor.obj (mul.nat_fun (mul.comp G))) x)))
        ((assoc G).app ((mul.comp (T.onObj (T.onObj G))).obj x)))

/-- An object of the Bag (Multiset / Free Symmetric Monoidal Groupoid) polynomial functor on a
groupoid `G`: a finite family `Fin size → G.Obj` representing a finite bag of elements of `G`. -/
structure BagObj (G : Grpd.{u}) where
  size : Nat
  elem : Fin size → G.Obj

/-- A morphism in `bagGrpd G`: a permutation/bijection `Fin x.size ≃ Fin y.size` together with
componentwise morphisms in `G`. -/
structure BagHom {G : Grpd.{u}} (x y : BagObj G) where
  perm : Bij (Fin x.size) (Fin y.size)
  maps : ∀ i : Fin x.size, G.Hom (x.elem i) (y.elem (perm.toFun i))

/-- The Bag / Multiset groupoid `Bag(G) ≃ Σ_{n : ℕ} G^n / S_n` on a groupoid `G`. -/
def bagGrpd (G : Grpd.{u}) : Grpd.{u} where
  Obj := BagObj G
  Hom := BagHom
  id x :=
    { perm := Bij.id (Fin x.size)
      maps := fun i => G.id (x.elem i) }
  comp f g :=
    { perm := Bij.comp f.perm g.perm
      maps := fun i => G.comp (f.maps i) (g.maps (f.perm.toFun i)) }
  inv {x y} f :=
    { perm := Bij.symm f.perm
      maps := fun j =>
        G.comp (Grpd.eqToHom (congrArg y.elem (f.perm.right_inv j)).symm)
          (G.inv (f.maps (f.perm.invFun j))) }
  id_comp f := by
    cases f with
    | mk p m =>
      dsimp only [Bij.comp, Bij.id]
      congr 1
      funext i
      exact G.id_comp (m i)
  comp_id f := by
    cases f with
    | mk p m =>
      dsimp only [Bij.comp, Bij.id]
      congr 1
      funext i
      exact G.comp_id (m i)
  comp_assoc f g h := by
    dsimp only [Bij.comp]
    congr 1
    funext i
    exact G.comp_assoc _ _ _
  comp_inv {x y} f := by
    cases f with
    | mk p m =>
      cases p with
      | mk tf iv li ri =>
        have hp : Bij.comp ⟨tf, iv, li, ri⟩ (Bij.symm ⟨tf, iv, li, ri⟩) = Bij.id (Fin x.size) := by
          dsimp only [Bij.comp, Bij.symm, Bij.id]
          congr 1
          · funext i; exact li i
          · funext i; exact li i
        dsimp only
        refine (BagHom.mk.injEq _ _ _ _).mpr ⟨hp, ?_⟩
        have hfun : ∀ {P Q : Fin x.size → Type u} (hP : P = Q)
            (g₁ : ∀ i, P i) (g₂ : ∀ i, Q i), (∀ i, HEq (g₁ i) (g₂ i)) → HEq g₁ g₂ := by
          intro P Q hP g₁ g₂ h; subst hP; exact heq_of_eq (funext fun i => eq_of_heq (h i))
        refine hfun (funext fun i => by dsimp only [Bij.comp, Bij.symm, Bij.id]; rw [li i]) _ _ fun i₁ => ?_
        have hstep : ∀ (v : Fin x.size) (hv : v = i₁),
            HEq (G.comp (m i₁) (G.comp (Grpd.eqToHom (congrArg y.elem (congrArg tf hv)).symm) (G.inv (m v))))
              (G.id (x.elem i₁)) := by
          intro v hv; subst hv
          dsimp only [Grpd.eqToHom]
          rw [G.id_comp, G.comp_inv]
        exact hstep (iv (tf i₁)) (li i₁)
  inv_comp {x y} f := by
    cases f with
    | mk p m =>
      cases p with
      | mk tf iv li ri =>
        have hp : Bij.comp (Bij.symm ⟨tf, iv, li, ri⟩) ⟨tf, iv, li, ri⟩ = Bij.id (Fin y.size) := by
          dsimp only [Bij.comp, Bij.symm, Bij.id]
          congr 1
          · funext j; exact ri j
          · funext j; exact ri j
        dsimp only
        refine (BagHom.mk.injEq _ _ _ _).mpr ⟨hp, ?_⟩
        have hfun : ∀ {P Q : Fin y.size → Type u} (hP : P = Q)
            (g₁ : ∀ j, P j) (g₂ : ∀ j, Q j), (∀ j, HEq (g₁ j) (g₂ j)) → HEq g₁ g₂ := by
          intro P Q hP g₁ g₂ h; subst hP; exact heq_of_eq (funext fun j => eq_of_heq (h j))
        refine hfun (funext fun j => by dsimp only [Bij.comp, Bij.symm, Bij.id]; rw [ri j]) _ _ fun j₁ => ?_
        dsimp only [Bij.comp, Bij.symm, Bij.id]
        rw [G.comp_assoc, G.inv_comp, G.comp_id]
        have heq_id : ∀ {a b : G.Obj} (h : a = b), HEq (Grpd.eqToHom h) (G.id a) := by
          intro a b h; subst h; exact HEq.rfl
        exact heq_id (congrArg y.elem (ri j₁)).symm

/-- The terminal groupoid `1` with one object and one morphism. -/
def termGrpd : Grpd.{u} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  comp_inv _ := rfl
  inv_comp _ := rfl

/-- Product of two groupoids. -/
def prodGrpd (G H : Grpd.{u}) : Grpd.{u} where
  Obj := G.Obj × H.Obj
  Hom x y := G.Hom x.1 y.1 × H.Hom x.2 y.2
  id x := (G.id x.1, H.id x.2)
  comp f g := (G.comp f.1 g.1, H.comp f.2 g.2)
  inv f := (G.inv f.1, H.inv f.2)
  id_comp f := Prod.ext (G.id_comp f.1) (H.id_comp f.2)
  comp_id f := Prod.ext (G.comp_id f.1) (H.comp_id f.2)
  comp_assoc f g h := Prod.ext (G.comp_assoc f.1 g.1 h.1) (H.comp_assoc f.2 g.2 h.2)
  comp_inv f := Prod.ext (G.comp_inv f.1) (H.comp_inv f.2)
  inv_comp f := Prod.ext (G.inv_comp f.1) (H.inv_comp f.2)

/-- Swap functor `G × G → G × G` on a product groupoid. -/
def swapProdGrpd (G : Grpd.{u}) : GrpdFunctor (prodGrpd G G) (prodGrpd G G) where
  obj p := (p.2, p.1)
  map f := (f.2, f.1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Main theorem answering MathOverflow 304711:
1. Small groupoids, functors, and natural isomorphisms form a strict 2-category (`IsTwoCatGpd`).
2. The polynomial Bag / Multiset construction `G ↦ bagGrpd G` (finite bags with permutation
   symmetries) extends to a strict 2-endofunctor on the 2-category of groupoids carrying a full
   pseudomonad structure (`PseudoMonadOnGpd`: 2-natural unit and multiplication, invertible unitors
   and associator, and both triangle and pentagon coherence laws).
3. On the terminal groupoid `1`, `bagGrpd 1` is the groupoid of finite sets and bijections
   (morphisms `(n, _) → (m, _)` are in bijection with `Bij (Fin n) (Fin m)`).
4. For every groupoid `G`, `bagGrpd G` carries a symmetric monoidal bag-union functor
   `union : Bag(G) × Bag(G) → Bag(G)` with an empty bag and an involutive natural braiding
   `swap : union(x, y) ≅ union(y, x)`. -/
theorem main :
    IsTwoCatGpd.{u} ∧
    (∃ T : TwoEndoFunctorGpd.{u},
      T.onObj = bagGrpd.{u} ∧ Nonempty (PseudoMonadOnGpd T)) ∧
    (∀ x y : (bagGrpd termGrpd.{u}).Obj,
      Nonempty (Bij ((bagGrpd termGrpd.{u}).Hom x y) (Bij (Fin x.size) (Fin y.size)))) ∧
    (∀ G : Grpd.{u},
      ∃ (empty : (bagGrpd G).Obj)
        (union : GrpdFunctor (prodGrpd (bagGrpd G) (bagGrpd G)) (bagGrpd G))
        (swap : GrpdNatIso union (GrpdFunctor.comp (swapProdGrpd (bagGrpd G)) union)),
        empty.size = 0 ∧
        (∀ x y : (bagGrpd G).Obj, (union.obj (x, y)).size = x.size + y.size) ∧
        (∀ x y : (bagGrpd G).Obj,
          (bagGrpd G).comp (swap.app (x, y)) (swap.app (y, x)) =
            (bagGrpd G).id (union.obj (x, y)))) := by
  sorry

end OMA.S_mo_304711
