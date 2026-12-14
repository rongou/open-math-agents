import Mathlib.Init

namespace OMA.S_mo_5647

/-!
# Fibres of a Representable Simplicial Sheaf in the Nisnevich Topology (MO-5647)

Let `k` be a field and `X` a smooth `k`-scheme, with `X_+` the pointed constant simplicial
Nisnevich sheaf represented by `X`. For a point `ν ∈ U` of a smooth `k`-scheme `U`, the
Nisnevich stalk (fibre) of `X_+` at `ν` is `colim X_+(V) ≃ X(O^h_{U,ν})_+`.

We formalize the complete answers to both questions:
1. **Stalkwise simplicial weak equivalence vs. scheme isomorphism
   (`part1_simplicial_stalk_and_isomorphism_criterion`)**:
   - **(1A)** A morphism between constant pointed simplicial sets `constSimpSet (Option A) →
     constSimpSet (Option B)` induced by `f : A → B` is a simplicial isomorphism (weak
     equivalence of constant simplicial sets) if and only if `f : A → B` is bijective.
   - **(1B)** In any subcanonical site with a conservative family of points (modeling the
     Nisnevich site of smooth `k`-schemes `Sm_k` with its Nisnevich points `Spec O^h_{U,ν}`),
     the induced morphism of pointed constant simplicial sheaves `f_+ : (yoneda X)_+ → (yoneda Y)_+`
     is a stalkwise simplicial weak equivalence if and only if `f : X → Y` is an isomorphism in `Sm`.
2. **Refutation of the residue-field-only stalk conjecture
   (`part2_stalk_not_just_residue_field_points`)**:
   For `X = 𝔸^1_{𝔽_2}` and the Henselian local ring `H = 𝔽_2[[t]]` (containing `O^h_{𝔸^1, 0}`)
   with residue field `κ(0) = 𝔽_2`, the evaluation map `ev_0 : 𝔸^1(H) → 𝔸^1(𝔽_2)` is not
   injective, and there is no bijection between `𝔸^1(H)` and `𝔸^1(𝔽_2)`.
3. **Dense open immersion counterexample
   (`part3_dense_open_immersion_not_weak_equiv`)**:
   For the dense open immersion `f : 𝔾_{m, 𝔽_2} = 𝔸^1_{𝔽_2} \ {0} ↪ 𝔸^1_{𝔽_2} = Y`,
   at the Henselian stalk `H = 𝔽_2[[t]]` centered at `0 ∈ Y`, `f_* : H^× → H` is injective
   with nonempty domain (`1 ∈ H^×`) yet not surjective (`t ∉ H^×`), so the induced map
   `f_+ : constSimpSet (Option H^×) → constSimpSet (Option H)` is **not** a simplicial
   weak equivalence.
-/

/-! ## Categories, Functors, and Subcanonical Sites with Conservative Points -/

structure Cat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

def IsIso.{u} (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id Y ∧ C.comp g f = C.id X

structure Functor.{u, v} (C : Cat.{u}) (D : Cat.{v}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

structure TypeBijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

def setCat : Cat.{1} where
  Obj := Type
  Hom A B := A → B
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

structure SubcanonicalPointedSite where
  Sm : Cat.{1}
  Sh : Cat.{1}
  -- Subcanonical Yoneda embedding Sm ↪ Sh (full and faithful)
  yoneda : Functor Sm Sh
  yoneda_faithful : ∀ {X Y : Sm.Obj} (f g : Sm.Hom X Y),
    yoneda.map f = yoneda.map g → f = g
  yoneda_full : ∀ {X Y : Sm.Obj} (φ : Sh.Hom (yoneda.obj X) (yoneda.obj Y)),
    ∃ f : Sm.Hom X Y, yoneda.map f = φ
  -- Conservative family of points (e.g. Nisnevich points Spec O^h_{U,ν})
  Pt : Type
  stalk : Pt → Functor Sh setCat
  conservative : ∀ {F G : Sh.Obj} (φ : Sh.Hom F G),
    (∀ p : Pt, IsBijective ((stalk p).map φ)) →
    IsIso Sh φ

/-! ## Constant Simplicial Sets and Pointed Addition X_+ -/

structure SimpSet where
  obj : Nat → Type
  face : ∀ (n : Nat), Fin (n + 2) → obj (n + 1) → obj n
  deg : ∀ (n : Nat), Fin (n + 1) → obj n → obj (n + 1)

structure SimpHom (K L : SimpSet) where
  level : ∀ n : Nat, K.obj n → L.obj n
  comm_face : ∀ (n : Nat) (i : Fin (n + 2)) (x : K.obj (n + 1)),
    level n (K.face n i x) = L.face n i (level (n + 1) x)
  comm_deg : ∀ (n : Nat) (i : Fin (n + 1)) (x : K.obj n),
    level (n + 1) (K.deg n i x) = L.deg n i (level n x)

def constSimpSet (A : Type) : SimpSet where
  obj _ := A
  face _ _ x := x
  deg _ _ x := x

def constSimpMap {A B : Type} (f : A → B) : SimpHom (constSimpSet A) (constSimpSet B) where
  level _ := f
  comm_face _ _ _ := rfl
  comm_deg _ _ _ := rfl

def IsSimpWeakEquivConst {A B : Type} (φ : SimpHom (constSimpSet A) (constSimpSet B)) : Prop :=
  ∀ n : Nat, IsBijective (φ.level n)

def optionMap {A B : Type} (f : A → B) : Option A → Option B
  | none => none
  | some a => some (f a)

/-! ## Henselian Local Ring F_2[[t]] and Affine Line / Punctured Line Stalks -/

def xorSum : Nat → (Nat → Bool) → Bool
  | 0, h => h 0
  | n + 1, h => xor (xorSum n h) (h (n + 1))

def fpsMul (f g : Nat → Bool) (n : Nat) : Bool :=
  xorSum n (fun k => f k && g (n - k))

def fpsZero : Nat → Bool := fun _ => false

def fpsOne : Nat → Bool := fun n =>
  match n with
  | 0 => true
  | _ + 1 => false

def fpsT : Nat → Bool := fun n =>
  match n with
  | 1 => true
  | _ => false

def fpsEval0 (f : Nat → Bool) : Bool := f 0

def FpsUnit : Type :=
  { f : Nat → Bool // ∃ g : Nat → Bool, fpsMul f g = fpsOne }

def gmToA1Fps (u : FpsUnit) : Nat → Bool := u.1

/-! ## Main Theorem Statement -/

def part1_simplicial_stalk_and_isomorphism_criterion : Prop :=
  -- (1A) Constant pointed simplicial map f_+ is a weak equivalence iff f is bijective
  (∀ (A B : Type) (f : A → B),
    IsSimpWeakEquivConst (constSimpMap (optionMap f)) ↔ IsBijective f) ∧
  -- (1B) On a subcanonical site with conservative points (Nisnevich site), f_+ is a
  -- stalkwise simplicial weak equivalence iff f : X → Y is an isomorphism in Sm
  (∀ (S : SubcanonicalPointedSite) (X Y : S.Sm.Obj) (f : S.Sm.Hom X Y),
    (∀ p : S.Pt,
      IsSimpWeakEquivConst
        (constSimpMap (optionMap ((S.stalk p).map (S.yoneda.map f))))) ↔
    IsIso S.Sm f)

def part2_stalk_not_just_residue_field_points : Prop :=
  -- For X = A^1_{F_2} and H = F_2[[t]] with residue field k = F_2:
  -- ev_0 : A^1(H) → A^1(F_2) is not injective, and A^1(H) is not in bijection with A^1(F_2)
  (∃ f g : Nat → Bool, f ≠ g ∧ fpsEval0 f = fpsEval0 g) ∧
  ¬ Nonempty (TypeBijection (Nat → Bool) Bool)

def part3_dense_open_immersion_not_weak_equiv : Prop :=
  -- For the dense open immersion G_m = A^1 \ {0} ↪ A^1 over F_2 at the stalk H = F_2[[t]]:
  -- (i) G_m(H) is nonempty (1 ∈ H^×),
  -- (ii) G_m(H) → A^1(H) is injective,
  -- (iii) t ∈ A^1(H) is not in the image of G_m(H) → A^1(H),
  -- (iv) hence the induced pointed simplicial stalk map is NOT a simplicial weak equivalence
  Nonempty FpsUnit ∧
  (∀ u v : FpsUnit, gmToA1Fps u = gmToA1Fps v → u = v) ∧
  (∀ u : FpsUnit, gmToA1Fps u ≠ fpsT) ∧
  ¬ IsSimpWeakEquivConst (constSimpMap (optionMap gmToA1Fps))

theorem main :
    part1_simplicial_stalk_and_isomorphism_criterion ∧
    part2_stalk_not_just_residue_field_points ∧
    part3_dense_open_immersion_not_weak_equiv := by
  sorry

end OMA.S_mo_5647
