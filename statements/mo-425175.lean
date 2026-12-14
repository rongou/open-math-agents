import Mathlib.Init

/-!
# The Free Lax-Idempotent Adjunction (`mo-425175`)

We construct the strict 3-category `Adj^l` whose four hom-2-categories are the locally-full
sub-2-categories of the augmented simplex 2-category `Delta_aug^l` (all monotone maps,
bottom-preserving monotone maps, top-preserving monotone maps, and bottom-and-top-preserving
monotone maps, ordered pointwise), together with the free lax-idempotent monad
`Mnd^l = B(Delta_aug^l)` and its dual `Mnd^{l,co}` (reversing 2-cells and 3-cells).

We formulate the universal properties answering Questions A, B, and C:
1. `Adj^l`, `Mnd^l`, and `Mnd^{l,co}` are genuine strict 3-categories, and `Mnd^l` and
   `Mnd^{l,co}` embed into `Adj^l` on its two objects (the latter via Joyal duality).
2. The underlying 2-category `Adj` represents adjunctions in any strict 3-category `K`.
3. Extending an adjunction `Adj -> K` to a strict 3-functor `Adj^l -> K` is a property:
   any two strict 3-functor extensions are strictly equal.
4. For any adjunction `Phi : Adj -> K`, extending to `Adj^l -> K` is equivalent to each of:
   - the finite 3-categorical presentation `F eta -| eps F` (one 3-cell `e` with 2 equations),
   - the dual finite presentation `G eps -| eta G` (one 3-cell `h` with 2 equations),
   - the restricted monad `Mnd -> K` extending to `Mnd^l -> K`,
   - the restricted comonad `Mnd^co -> K` extending to `Mnd^{l,co} -> K`.
-/

namespace OMA.S_mo_425175

/-! ### Strict 3-categories and strict 2- and 3-functors -/

/-- Underlying data of a strict 3-category (a `2-Cat`-enriched category). -/
structure Strict3CatData where
  Obj : Type
  Hom1 : Obj → Obj → Type
  id1 : ∀ A, Hom1 A A
  comp1 : ∀ {A B C}, Hom1 B C → Hom1 A B → Hom1 A C
  Hom2 : ∀ {A B}, Hom1 A B → Hom1 A B → Type
  id2 : ∀ {A B} (f : Hom1 A B), Hom2 f f
  vcomp2 : ∀ {A B} {f g h : Hom1 A B}, Hom2 g h → Hom2 f g → Hom2 f h
  hcomp2 : ∀ {A B C} {f₁ f₂ : Hom1 B C} {g₁ g₂ : Hom1 A B},
    Hom2 f₁ f₂ → Hom2 g₁ g₂ → Hom2 (comp1 f₁ g₁) (comp1 f₂ g₂)
  Hom3 : ∀ {A B} {f g : Hom1 A B}, Hom2 f g → Hom2 f g → Type
  id3 : ∀ {A B} {f g : Hom1 A B} (α : Hom2 f g), Hom3 α α
  mcomp3 : ∀ {A B} {f g : Hom1 A B} {α β γ : Hom2 f g},
    Hom3 β γ → Hom3 α β → Hom3 α γ
  vcomp3 : ∀ {A B} {f g h : Hom1 A B} {α₁ α₂ : Hom2 g h} {β₁ β₂ : Hom2 f g},
    Hom3 α₁ α₂ → Hom3 β₁ β₂ → Hom3 (vcomp2 α₁ β₁) (vcomp2 α₂ β₂)
  hcomp3 : ∀ {A B C} {f₁ f₂ : Hom1 B C} {g₁ g₂ : Hom1 A B}
    {α₁ α₂ : Hom2 f₁ f₂} {β₁ β₂ : Hom2 g₁ g₂},
    Hom3 α₁ α₂ → Hom3 β₁ β₂ → Hom3 (hcomp2 α₁ β₁) (hcomp2 α₂ β₂)

/-- Strict 3-category axioms (1-cell, 2-cell, and 3-cell associativity, unitality,
    and interchange laws). -/
structure IsStrict3Cat (K : Strict3CatData) : Prop where
  comp1_assoc : ∀ {A B C D} (f : K.Hom1 C D) (g : K.Hom1 B C) (h : K.Hom1 A B),
    K.comp1 (K.comp1 f g) h = K.comp1 f (K.comp1 g h)
  comp1_id_left : ∀ {A B} (f : K.Hom1 A B), K.comp1 (K.id1 B) f = f
  comp1_id_right : ∀ {A B} (f : K.Hom1 A B), K.comp1 f (K.id1 A) = f
  vcomp2_assoc : ∀ {A B} {f g h k : K.Hom1 A B}
    (α : K.Hom2 h k) (β : K.Hom2 g h) (γ : K.Hom2 f g),
    K.vcomp2 (K.vcomp2 α β) γ = K.vcomp2 α (K.vcomp2 β γ)
  vcomp2_id_left : ∀ {A B} {f g : K.Hom1 A B} (α : K.Hom2 f g),
    K.vcomp2 (K.id2 g) α = α
  vcomp2_id_right : ∀ {A B} {f g : K.Hom1 A B} (α : K.Hom2 f g),
    K.vcomp2 α (K.id2 f) = α
  hcomp2_id2 : ∀ {A B C} (f : K.Hom1 B C) (g : K.Hom1 A B),
    K.hcomp2 (K.id2 f) (K.id2 g) = K.id2 (K.comp1 f g)
  hcomp2_vcomp2 : ∀ {A B C} {f₁ f₂ f₃ : K.Hom1 B C} {g₁ g₂ g₃ : K.Hom1 A B}
    (α₁ : K.Hom2 f₂ f₃) (α₂ : K.Hom2 f₁ f₂) (β₁ : K.Hom2 g₂ g₃) (β₂ : K.Hom2 g₁ g₂),
    K.hcomp2 (K.vcomp2 α₁ α₂) (K.vcomp2 β₁ β₂) =
      K.vcomp2 (K.hcomp2 α₁ β₁) (K.hcomp2 α₂ β₂)
  hcomp2_assoc : ∀ {A B C D} {f₁ f₂ : K.Hom1 C D} {g₁ g₂ : K.Hom1 B C} {h₁ h₂ : K.Hom1 A B}
    (α : K.Hom2 f₁ f₂) (β : K.Hom2 g₁ g₂) (γ : K.Hom2 h₁ h₂),
    HEq (K.hcomp2 (K.hcomp2 α β) γ) (K.hcomp2 α (K.hcomp2 β γ))
  hcomp2_id1_left : ∀ {A B} {f₁ f₂ : K.Hom1 A B} (α : K.Hom2 f₁ f₂),
    HEq (K.hcomp2 (K.id2 (K.id1 B)) α) α
  hcomp2_id1_right : ∀ {A B} {f₁ f₂ : K.Hom1 A B} (α : K.Hom2 f₁ f₂),
    HEq (K.hcomp2 α (K.id2 (K.id1 A))) α
  mcomp3_assoc : ∀ {A B} {f g : K.Hom1 A B} {α β γ δ : K.Hom2 f g}
    (θ₁ : K.Hom3 γ δ) (θ₂ : K.Hom3 β γ) (θ₃ : K.Hom3 α β),
    K.mcomp3 (K.mcomp3 θ₁ θ₂) θ₃ = K.mcomp3 θ₁ (K.mcomp3 θ₂ θ₃)
  mcomp3_id_left : ∀ {A B} {f g : K.Hom1 A B} {α β : K.Hom2 f g} (θ : K.Hom3 α β),
    K.mcomp3 (K.id3 β) θ = θ
  mcomp3_id_right : ∀ {A B} {f g : K.Hom1 A B} {α β : K.Hom2 f g} (θ : K.Hom3 α β),
    K.mcomp3 θ (K.id3 α) = θ
  vcomp3_id3 : ∀ {A B} {f g h : K.Hom1 A B} (α : K.Hom2 g h) (β : K.Hom2 f g),
    K.vcomp3 (K.id3 α) (K.id3 β) = K.id3 (K.vcomp2 α β)
  vcomp3_mcomp3 : ∀ {A B} {f g h : K.Hom1 A B}
    {α₁ α₂ α₃ : K.Hom2 g h} {β₁ β₂ β₃ : K.Hom2 f g}
    (θ₁ : K.Hom3 α₂ α₃) (θ₂ : K.Hom3 α₁ α₂) (φ₁ : K.Hom3 β₂ β₃) (φ₂ : K.Hom3 β₁ β₂),
    K.vcomp3 (K.mcomp3 θ₁ θ₂) (K.mcomp3 φ₁ φ₂) =
      K.mcomp3 (K.vcomp3 θ₁ φ₁) (K.vcomp3 θ₂ φ₂)
  vcomp3_assoc : ∀ {A B} {f g h k : K.Hom1 A B}
    {α₁ α₂ : K.Hom2 h k} {β₁ β₂ : K.Hom2 g h} {γ₁ γ₂ : K.Hom2 f g}
    (θ : K.Hom3 α₁ α₂) (φ : K.Hom3 β₁ β₂) (ψ : K.Hom3 γ₁ γ₂),
    HEq (K.vcomp3 (K.vcomp3 θ φ) ψ) (K.vcomp3 θ (K.vcomp3 φ ψ))
  vcomp3_id2_left : ∀ {A B} {f g : K.Hom1 A B} {α₁ α₂ : K.Hom2 f g} (θ : K.Hom3 α₁ α₂),
    HEq (K.vcomp3 (K.id3 (K.id2 g)) θ) θ
  vcomp3_id2_right : ∀ {A B} {f g : K.Hom1 A B} {α₁ α₂ : K.Hom2 f g} (θ : K.Hom3 α₁ α₂),
    HEq (K.vcomp3 θ (K.id3 (K.id2 f))) θ
  hcomp3_id3 : ∀ {A B C} {f₁ f₂ : K.Hom1 B C} {g₁ g₂ : K.Hom1 A B}
    (α : K.Hom2 f₁ f₂) (β : K.Hom2 g₁ g₂),
    K.hcomp3 (K.id3 α) (K.id3 β) = K.id3 (K.hcomp2 α β)
  hcomp3_mcomp3 : ∀ {A B C} {f₁ f₂ : K.Hom1 B C} {g₁ g₂ : K.Hom1 A B}
    {α₁ α₂ α₃ : K.Hom2 f₁ f₂} {β₁ β₂ β₃ : K.Hom2 g₁ g₂}
    (θ₁ : K.Hom3 α₂ α₃) (θ₂ : K.Hom3 α₁ α₂) (φ₁ : K.Hom3 β₂ β₃) (φ₂ : K.Hom3 β₁ β₂),
    K.hcomp3 (K.mcomp3 θ₁ θ₂) (K.mcomp3 φ₁ φ₂) =
      K.mcomp3 (K.hcomp3 θ₁ φ₁) (K.hcomp3 θ₂ φ₂)
  hcomp3_vcomp3 : ∀ {A B C} {f₁ f₂ f₃ : K.Hom1 B C} {g₁ g₂ g₃ : K.Hom1 A B}
    {α₁ α₂ : K.Hom2 f₂ f₃} {α₃ α₄ : K.Hom2 f₁ f₂}
    {β₁ β₂ : K.Hom2 g₂ g₃} {β₃ β₄ : K.Hom2 g₁ g₂}
    (θ₁ : K.Hom3 α₁ α₂) (θ₂ : K.Hom3 α₃ α₄) (φ₁ : K.Hom3 β₁ β₂) (φ₂ : K.Hom3 β₃ β₄),
    HEq (K.hcomp3 (K.vcomp3 θ₁ θ₂) (K.vcomp3 φ₁ φ₂))
        (K.vcomp3 (K.hcomp3 θ₁ φ₁) (K.hcomp3 θ₂ φ₂))
  hcomp3_assoc : ∀ {A B C D} {f₁ f₂ : K.Hom1 C D} {g₁ g₂ : K.Hom1 B C} {h₁ h₂ : K.Hom1 A B}
    {α₁ α₂ : K.Hom2 f₁ f₂} {β₁ β₂ : K.Hom2 g₁ g₂} {γ₁ γ₂ : K.Hom2 h₁ h₂}
    (θ : K.Hom3 α₁ α₂) (φ : K.Hom3 β₁ β₂) (ψ : K.Hom3 γ₁ γ₂),
    HEq (K.hcomp3 (K.hcomp3 θ φ) ψ) (K.hcomp3 θ (K.hcomp3 φ ψ))
  hcomp3_id1_left : ∀ {A B} {f₁ f₂ : K.Hom1 A B} {α₁ α₂ : K.Hom2 f₁ f₂} (θ : K.Hom3 α₁ α₂),
    HEq (K.hcomp3 (K.id3 (K.id2 (K.id1 B))) θ) θ
  hcomp3_id1_right : ∀ {A B} {f₁ f₂ : K.Hom1 A B} {α₁ α₂ : K.Hom2 f₁ f₂} (θ : K.Hom3 α₁ α₂),
    HEq (K.hcomp3 θ (K.id3 (K.id2 (K.id1 A)))) θ

/-- A strict 2-functor between the underlying 2-categories of two strict 3-categories. -/
structure Strict2Functor (C D : Strict3CatData) where
  mapObj : C.Obj → D.Obj
  map1 : ∀ {A B}, C.Hom1 A B → D.Hom1 (mapObj A) (mapObj B)
  map1_id : ∀ A, map1 (C.id1 A) = D.id1 (mapObj A)
  map1_comp : ∀ {A B C'} (f : C.Hom1 B C') (g : C.Hom1 A B),
    map1 (C.comp1 f g) = D.comp1 (map1 f) (map1 g)
  map2 : ∀ {A B} {f g : C.Hom1 A B}, C.Hom2 f g → D.Hom2 (map1 f) (map1 g)
  map2_id : ∀ {A B} (f : C.Hom1 A B), map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ {A B} {f g h : C.Hom1 A B} (α : C.Hom2 g h) (β : C.Hom2 f g),
    map2 (C.vcomp2 α β) = D.vcomp2 (map2 α) (map2 β)
  map2_hcomp : ∀ {A B C'} {f₁ f₂ : C.Hom1 B C'} {g₁ g₂ : C.Hom1 A B}
    (α : C.Hom2 f₁ f₂) (β : C.Hom2 g₁ g₂),
    HEq (map2 (C.hcomp2 α β)) (D.hcomp2 (map2 α) (map2 β))

/-- A strict 3-functor extending a strict 2-functor by a functorial action on 3-cells. -/
structure Strict3Functor (C D : Strict3CatData) extends Strict2Functor C D where
  map3 : ∀ {A B} {f g : C.Hom1 A B} {α β : C.Hom2 f g},
    C.Hom3 α β → D.Hom3 (map2 α) (map2 β)
  map3_id : ∀ {A B} {f g : C.Hom1 A B} (α : C.Hom2 f g),
    map3 (C.id3 α) = D.id3 (map2 α)
  map3_mcomp : ∀ {A B} {f g : C.Hom1 A B} {α β γ : C.Hom2 f g}
    (θ : C.Hom3 β γ) (φ : C.Hom3 α β),
    map3 (C.mcomp3 θ φ) = D.mcomp3 (map3 θ) (map3 φ)
  map3_vcomp : ∀ {A B} {f g h : C.Hom1 A B}
    {α₁ α₂ : C.Hom2 g h} {β₁ β₂ : C.Hom2 f g}
    (θ : C.Hom3 α₁ α₂) (φ : C.Hom3 β₁ β₂),
    HEq (map3 (C.vcomp3 θ φ)) (D.vcomp3 (map3 θ) (map3 φ))
  map3_hcomp : ∀ {A B C'} {f₁ f₂ : C.Hom1 B C'} {g₁ g₂ : C.Hom1 A B}
    {α₁ α₂ : C.Hom2 f₁ f₂} {β₁ β₂ : C.Hom2 g₁ g₂}
    (θ : C.Hom3 α₁ α₂) (φ : C.Hom3 β₁ β₂),
    HEq (map3 (C.hcomp3 θ φ)) (D.hcomp3 (map3 θ) (map3 φ))

/-- Composition of strict 2-functors. -/
def comp2Functor {C D E : Strict3CatData}
    (G : Strict2Functor D E) (F : Strict2Functor C D) : Strict2Functor C E where
  mapObj := fun A => G.mapObj (F.mapObj A)
  map1 := fun f => G.map1 (F.map1 f)
  map1_id := fun A => by rw [F.map1_id, G.map1_id]
  map1_comp := fun f g => by rw [F.map1_comp, G.map1_comp]
  map2 := fun α => G.map2 (F.map2 α)
  map2_id := fun f => by rw [F.map2_id, G.map2_id]
  map2_vcomp := fun α β => by rw [F.map2_vcomp, G.map2_vcomp]
  map2_hcomp := fun {A B C'} {f₁ f₂ g₁ g₂} α β => by
    have h1 := F.map2_hcomp α β
    have h2 := G.map2_hcomp (F.map2 α) (F.map2 β)
    have hcomp1 : F.map1 (C.comp1 f₁ g₁) = D.comp1 (F.map1 f₁) (F.map1 g₁) := F.map1_comp f₁ g₁
    have hcomp2 : F.map1 (C.comp1 f₂ g₂) = D.comp1 (F.map1 f₂) (F.map1 g₂) := F.map1_comp f₂ g₂
    have hmap : ∀ {u₁ u₂ v₁ v₂ : D.Hom1 (F.mapObj A) (F.mapObj C')}
        (hu : u₁ = u₂) (hv : v₁ = v₂) (x : D.Hom2 u₁ v₁) (y : D.Hom2 u₂ v₂),
        HEq x y → HEq (G.map2 x) (G.map2 y) := by
      intro u₁ u₂ v₁ v₂ hu hv x y hxy
      cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact HEq.trans (hmap hcomp1 hcomp2 _ _ h1) h2

/-! ### The Schanuel-Street 3-category `Adj^l` of locally-full sub-2-categories of `Delta_aug^l` -/

/-- The two objects of `Adj` and `Adj^l`. -/
inductive AdjObj : Type where
  | zero : AdjObj
  | one : AdjObj
  deriving DecidableEq

/-- Ordinal size representing a 1-cell `n : AdjHom1 x y`:
    `(0,0,n)` = `(GF)^n` has ordinal `n`, while `(0,1,n)`, `(1,0,n)`, `(1,1,n)` have ordinal `n + 1`. -/
def ordSize : AdjObj → AdjObj → Nat → Nat
  | .zero, .zero, n => n
  | .zero, .one, n => n + 1
  | .one, .zero, n => n + 1
  | .one, .one, n => n + 1

/-- Composition of 1-cells in `Adj` / `Adj^l` (matching word concatenation of alternating `F, G`). -/
def adjComp1 : (x y z : AdjObj) → Nat → Nat → Nat
  | .zero, .one, .zero, m, n => m + n + 1
  | .one, .zero, .one, m, n => m + n + 1
  | _, _, _, m, n => m + n

/-- 2-cells of `Adj` / `Adj^l`: monotone maps between finite ordinals preserving the bottom
    element when `y = one` and the top element when `x = one`. -/
structure AdjHom2 (x y : AdjObj) (m n : Nat) where
  toFun : Fin (ordSize x y m) → Fin (ordSize x y n)
  mono : ∀ i j : Fin (ordSize x y m), i.1 ≤ j.1 → (toFun i).1 ≤ (toFun j).1
  presBot : ∀ (hy : y = .one),
    (toFun ⟨0, by cases x <;> cases hy <;> dsimp [ordSize] <;> omega⟩).1 = 0
  presTop : ∀ (hx : x = .one),
    (toFun ⟨ordSize x y m - 1, by cases hx <;> cases y <;> dsimp [ordSize] <;> omega⟩).1 =
      ordSize x y n - 1

/-- Vertical composition of 2-cells in `Adj` / `Adj^l`. -/
def adjVcomp2 {x y : AdjObj} {m n p : Nat}
    (α : AdjHom2 x y n p) (β : AdjHom2 x y m n) : AdjHom2 x y m p where
  toFun := fun i => α.toFun (β.toFun i)
  mono := fun i j hij => α.mono _ _ (β.mono i j hij)
  presBot := fun hy => by
    have hb : β.toFun ⟨0, by cases x <;> cases hy <;> dsimp [ordSize] <;> omega⟩ =
        ⟨0, by cases x <;> cases hy <;> dsimp [ordSize] <;> omega⟩ :=
      Fin.ext (β.presBot hy)
    rw [hb]
    exact α.presBot hy
  presTop := fun hx => by
    have ht : β.toFun ⟨ordSize x y m - 1, by cases hx <;> cases y <;> dsimp [ordSize] <;> omega⟩ =
        ⟨ordSize x y n - 1, by cases hx <;> cases y <;> dsimp [ordSize] <;> omega⟩ :=
      Fin.ext (β.presTop hx)
    rw [ht]
    exact α.presTop hx

/-- Horizontal composition of 2-cells in `Adj` / `Adj^l`:
    disjoint ordinal sum when `y = zero`, and glued ordinal sum (identifying `top` of `α` with
    `bot` of `β`) when `y = one`. -/
def adjHcomp2 {x y z : AdjObj} {m₁ n₁ m₂ n₂ : Nat}
    (α : AdjHom2 y z m₁ n₁) (β : AdjHom2 x y m₂ n₂) :
    AdjHom2 x z (adjComp1 x y z m₁ m₂) (adjComp1 x y z n₁ n₂) :=
  match y with
  | .zero =>
    have hsm : ordSize x z (adjComp1 x .zero z m₁ m₂) = ordSize .zero z m₁ + ordSize x .zero m₂ := by
      cases x <;> cases z <;> dsimp [ordSize, adjComp1] <;> omega
    have hsn : ordSize x z (adjComp1 x .zero z n₁ n₂) = ordSize .zero z n₁ + ordSize x .zero n₂ := by
      cases x <;> cases z <;> dsimp [ordSize, adjComp1] <;> omega
    { toFun := fun i =>
        if h : i.1 < ordSize .zero z m₁ then
          ⟨(α.toFun ⟨i.1, h⟩).1, Nat.lt_of_lt_of_le (α.toFun ⟨i.1, h⟩).2 (by omega)⟩
        else
          ⟨ordSize .zero z n₁ + (β.toFun ⟨i.1 - ordSize .zero z m₁, by omega⟩).1,
           by have := (β.toFun ⟨i.1 - ordSize .zero z m₁, by omega⟩).2; omega⟩
      mono := fun i j hij => by
        by_cases hi : i.1 < ordSize .zero z m₁ <;> by_cases hj : j.1 < ordSize .zero z m₁
        · simp only [dif_pos hi, dif_pos hj]; exact α.mono _ _ hij
        · simp only [dif_pos hi, dif_neg hj]; have := (α.toFun ⟨i.1, hi⟩).2; omega
        · omega
        · simp only [dif_neg hi, dif_neg hj]
          exact Nat.add_le_add_left (β.mono _ _ (by dsimp only; omega)) _
      presBot := fun hz => by
        cases hz
        have h0 : 0 < ordSize .zero .one m₁ := by dsimp [ordSize]; omega
        simp only [dif_pos h0]
        exact α.presBot rfl
      presTop := fun hx => by
        cases hx
        have hpos : 0 < ordSize .one .zero m₂ := by dsimp [ordSize]; omega
        have hnot : ¬ (ordSize .one z (adjComp1 .one .zero z m₁ m₂) - 1 < ordSize .zero z m₁) := by omega
        simp only [dif_neg hnot]
        have hidx : (⟨ordSize .one z (adjComp1 .one .zero z m₁ m₂) - 1 - ordSize .zero z m₁, by omega⟩ :
            Fin (ordSize .one .zero m₂)) = ⟨ordSize .one .zero m₂ - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hidx, β.presTop rfl]
        have hposn : 0 < ordSize .one .zero n₂ := by dsimp [ordSize]; omega
        omega }
  | .one =>
    have hpos1m : 0 < ordSize .one z m₁ := by cases z <;> dsimp [ordSize] <;> omega
    have hpos1n : 0 < ordSize .one z n₁ := by cases z <;> dsimp [ordSize] <;> omega
    have hpos2m : 0 < ordSize x .one m₂ := by cases x <;> dsimp [ordSize] <;> omega
    have hpos2n : 0 < ordSize x .one n₂ := by cases x <;> dsimp [ordSize] <;> omega
    have hsm : ordSize x z (adjComp1 x .one z m₁ m₂) =
        ordSize .one z m₁ + ordSize x .one m₂ - 1 := by
      cases x <;> cases z <;> dsimp [ordSize, adjComp1] <;> omega
    have hsn : ordSize x z (adjComp1 x .one z n₁ n₂) =
        ordSize .one z n₁ + ordSize x .one n₂ - 1 := by
      cases x <;> cases z <;> dsimp [ordSize, adjComp1] <;> omega
    { toFun := fun i =>
        if h : i.1 < ordSize .one z m₁ then
          ⟨(α.toFun ⟨i.1, h⟩).1, Nat.lt_of_lt_of_le (α.toFun ⟨i.1, h⟩).2 (by omega)⟩
        else
          ⟨(ordSize .one z n₁ - 1) + (β.toFun ⟨i.1 - (ordSize .one z m₁ - 1), by omega⟩).1,
           by have := (β.toFun ⟨i.1 - (ordSize .one z m₁ - 1), by omega⟩).2; omega⟩
      mono := fun i j hij => by
        by_cases hi : i.1 < ordSize .one z m₁ <;> by_cases hj : j.1 < ordSize .one z m₁
        · simp only [dif_pos hi, dif_pos hj]; exact α.mono _ _ hij
        · simp only [dif_pos hi, dif_neg hj]; have := (α.toFun ⟨i.1, hi⟩).2; omega
        · omega
        · simp only [dif_neg hi, dif_neg hj]
          exact Nat.add_le_add_left (β.mono _ _ (by dsimp only; omega)) _
      presBot := fun hz => by
        cases hz
        simp only [dif_pos hpos1m]
        exact α.presBot rfl
      presTop := fun hx => by
        cases hx
        by_cases hlt : ordSize .one z (adjComp1 .one .one z m₁ m₂) - 1 < ordSize .one z m₁
        · have hm2 : m₂ = 0 := by cases z <;> dsimp [ordSize, adjComp1] at hlt <;> omega
          subst hm2
          simp only [dif_pos hlt]
          have hidx : (⟨ordSize .one z (adjComp1 .one .one z m₁ 0) - 1, hlt⟩ :
              Fin (ordSize .one z m₁)) = ⟨ordSize .one z m₁ - 1, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hidx, α.presTop rfl]
          have hb0 : (β.toFun ⟨0, by dsimp [ordSize]; omega⟩).1 = 0 := β.presBot rfl
          have hbt : (β.toFun ⟨0, by dsimp [ordSize]; omega⟩).1 = ordSize .one .one n₂ - 1 :=
            β.presTop rfl
          omega
        · simp only [dif_neg hlt]
          have hidx : (⟨ordSize .one z (adjComp1 .one .one z m₁ m₂) - 1 - (ordSize .one z m₁ - 1),
              by omega⟩ : Fin (ordSize .one .one m₂)) = ⟨ordSize .one .one m₂ - 1, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hidx, β.presTop rfl]
          omega }

/-- The strict 3-category `Adj^l` whose 4 hom-2-categories are the locally-full sub-2-categories
    of `Delta_aug^l` (`Delta_aug^l`, `Delta_bot^l`, `Delta_top^l`, `Delta_{bot,top}^l`). -/
def adjLData : Strict3CatData where
  Obj := AdjObj
  Hom1 := fun _ _ => Nat
  id1 := fun _ => 0
  comp1 := fun {A B C} m n => adjComp1 A B C m n
  Hom2 := fun {A B} m n => AdjHom2 A B m n
  id2 := fun {A B} m =>
    { toFun := fun i => i
      mono := fun _ _ h => h
      presBot := fun _ => rfl
      presTop := fun _ => rfl }
  vcomp2 := fun α β => adjVcomp2 α β
  hcomp2 := fun α β => adjHcomp2 α β
  Hom3 := fun {A B} {m n} α β =>
    PLift (∀ i : Fin (ordSize A B m), (α.toFun i).1 ≤ (β.toFun i).1)
  id3 := fun _ => ⟨fun _ => Nat.le_refl _⟩
  mcomp3 := fun θ φ => ⟨fun i => Nat.le_trans (φ.down i) (θ.down i)⟩
  vcomp3 := fun {A B} {m n p} {α₁ α₂ β₁ β₂} θ φ =>
    ⟨fun i => Nat.le_trans (α₁.mono _ _ (φ.down i)) (θ.down (β₂.toFun i))⟩
  hcomp3 := fun {A B C} {m₁ n₁ m₂ n₂} {α₁ α₂ β₁ β₂} θ φ =>
    ⟨fun i => by
      cases B with
      | zero =>
        dsimp only [adjHcomp2]
        split
        · exact θ.down _
        · exact Nat.add_le_add_left (φ.down _) _
      | one =>
        dsimp only [adjHcomp2]
        split
        · exact θ.down _
        · exact Nat.add_le_add_left (φ.down _) _⟩

/-! ### Generating cells of `Adj` inside `Adj^l` -/

/-- The generating left adjoint `F : 0 -> 1`. -/
def adjF : adjLData.Hom1 .zero .one := (0 : Nat)

/-- The generating right adjoint `G : 1 -> 0`. -/
def adjG : adjLData.Hom1 .one .zero := (0 : Nat)

/-- The generating unit `eta : id_0 => G F`. -/
def adjEta : adjLData.Hom2 (adjLData.id1 .zero) (adjLData.comp1 adjG adjF) where
  toFun := fun i => Fin.elim0 i
  mono := fun i => Fin.elim0 i
  presBot := fun h => nomatch h
  presTop := fun h => nomatch h

/-- The generating counit `eps : F G => id_1`. -/
def adjEps : adjLData.Hom2 (adjLData.comp1 adjF adjG) (adjLData.id1 .one) where
  toFun := fun _ => ⟨0, by dsimp [ordSize]; omega⟩
  mono := fun _ _ _ => Nat.le_refl 0
  presBot := fun _ => rfl
  presTop := fun _ => rfl

/-- The 2-cell `F eta : F => F G F`. -/
def adjFEta : adjLData.Hom2 adjF (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)) :=
  adjLData.hcomp2 (adjLData.id2 adjF) adjEta

/-- The 2-cell `eps F : F G F => F`. -/
def adjEpsF : adjLData.Hom2 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)) adjF :=
  adjLData.hcomp2 adjEps (adjLData.id2 adjF)

/-- The 2-cell `eta G : G => G F G`. -/
def adjEtaG : adjLData.Hom2 adjG (adjLData.comp1 (adjLData.comp1 adjG adjF) adjG) :=
  adjLData.hcomp2 adjEta (adjLData.id2 adjG)

/-- The 2-cell `G eps : G F G => G`. -/
def adjGEps : adjLData.Hom2 (adjLData.comp1 (adjLData.comp1 adjG adjF) adjG) adjG :=
  adjLData.hcomp2 (adjLData.id2 adjG) adjEps

/-! ### `Mnd^l = B(Delta_aug^l)` and its dual `Mnd^{l,co}` with canonical embeddings into `Adj^l` -/

/-- The 1-object strict 3-category `Mnd^l = B(Delta_aug^l)` (full sub-3-category of `Adj^l`
    on object `0`). -/
def mndLData : Strict3CatData where
  Obj := PUnit
  Hom1 := fun _ _ => Nat
  id1 := fun _ => 0
  comp1 := fun m n => m + n
  Hom2 := fun m n => AdjHom2 .zero .zero m n
  id2 := fun m => adjLData.id2 (A := .zero) (B := .zero) m
  vcomp2 := fun α β => adjLData.vcomp2 (A := .zero) (B := .zero) α β
  hcomp2 := fun α β => adjLData.hcomp2 (A := .zero) (B := .zero) (C := .zero) α β
  Hom3 := fun α β => adjLData.Hom3 (A := .zero) (B := .zero) α β
  id3 := fun α => adjLData.id3 (A := .zero) (B := .zero) α
  mcomp3 := fun θ φ => adjLData.mcomp3 (A := .zero) (B := .zero) θ φ
  vcomp3 := fun θ φ => adjLData.vcomp3 (A := .zero) (B := .zero) θ φ
  hcomp3 := fun θ φ => adjLData.hcomp3 (A := .zero) (B := .zero) (C := .zero) θ φ

/-- The dual 1-object strict 3-category `Mnd^{l,co}` obtained from `Mnd^l` by reversing
    2-cells and 3-cells (representing lax-idempotent / colax-idempotent comonads). -/
def mndLCoData : Strict3CatData where
  Obj := PUnit
  Hom1 := fun _ _ => Nat
  id1 := fun _ => 0
  comp1 := fun m n => m + n
  Hom2 := fun m n => AdjHom2 .zero .zero n m
  id2 := fun m => mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) m
  vcomp2 := fun α β => mndLData.vcomp2 (A := PUnit.unit) (B := PUnit.unit) β α
  hcomp2 := fun α β => mndLData.hcomp2 (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) α β
  Hom3 := fun α β => mndLData.Hom3 (A := PUnit.unit) (B := PUnit.unit) β α
  id3 := fun α => mndLData.id3 (A := PUnit.unit) (B := PUnit.unit) α
  mcomp3 := fun θ φ => mndLData.mcomp3 (A := PUnit.unit) (B := PUnit.unit) φ θ
  vcomp3 := fun θ φ => mndLData.vcomp3 (A := PUnit.unit) (B := PUnit.unit) φ θ
  hcomp3 := fun θ φ => mndLData.hcomp3 (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) θ φ

/-- Canonical strict 2-embedding `Mnd -> Adj` (sending the unique object to `0`). -/
def mndEmbed2 : Strict2Functor mndLData adjLData where
  mapObj := fun _ => .zero
  map1 := fun n => n
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun α => α
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => HEq.rfl

/-- Counts how many `k : Fin n` satisfy `g k < i`. -/
def countLt {n m : Nat} (g : Fin n → Fin m) (i : Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 =>
    countLt (fun k : Fin n' => g ⟨k.1, by omega⟩) i +
      if (g ⟨n', by omega⟩).1 < i then 1 else 0

/-- Joyal dual of a monotone map `Fin n -> Fin m`, yielding a bottom-and-top preserving
    monotone map `Fin (m + 1) -> Fin (n + 1)`. -/
def joyalDualFun {m n : Nat} (g : Fin n → Fin m) : Fin (m + 1) → Fin (n + 1) :=
  fun i => ⟨countLt g i.1, by
    have hle : ∀ (k : Nat) (h : Fin k → Fin m), countLt h i.1 ≤ k := by
      intro k
      induction k with
      | zero => intro _; exact Nat.le_refl 0
      | succ k' ih =>
        intro h
        dsimp only [countLt]
        have := ih (fun t => h ⟨t.1, by omega⟩)
        split <;> omega
    exact Nat.lt_succ_of_le (hle n g)⟩

/-- Joyal duality sends `Mnd^{l,co}` onto the full sub-3-category of `Adj^l` on object `1`. -/
def comndMap2 {m n : Nat} (α : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m n) :
    adjLData.Hom2 (A := .one) (B := .one) m n where
  toFun := joyalDualFun α.toFun
  mono := fun i j hij => by
    have hmono : ∀ (k : Nat) (h : Fin k → Fin m), countLt h i.1 ≤ countLt h j.1 := by
      intro k
      induction k with
      | zero => intro _; exact Nat.le_refl 0
      | succ k' ih =>
        intro h
        dsimp only [countLt]
        have h1 := ih (fun t => h ⟨t.1, by omega⟩)
        split <;> split <;> omega
    exact hmono n α.toFun
  presBot := fun _ => by
    have h0 : ∀ (k : Nat) (h : Fin k → Fin m), countLt h 0 = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k' ih =>
        intro h
        dsimp only [countLt]
        rw [ih (fun t => h ⟨t.1, by omega⟩)]
        have : ¬ ((h ⟨k', by omega⟩).1 < 0) := Nat.not_lt_zero _
        rw [if_neg this]
    exact h0 n α.toFun
  presTop := fun _ => by
    have hm : ∀ (k : Nat) (h : Fin k → Fin m), countLt h m = k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k' ih =>
        intro h
        dsimp only [countLt]
        rw [ih (fun t => h ⟨t.1, by omega⟩)]
        rw [if_pos (h ⟨k', by omega⟩).2]
    exact hm n α.toFun

/-! ### Adjunctions in a strict 3-category and finite-presentation conditions -/

/-- An adjunction `(A, B, F, G, eta, eps)` in the underlying 2-category of `K`. -/
structure AdjunctionIn (K : Strict3CatData) where
  A : K.Obj
  B : K.Obj
  F : K.Hom1 A B
  G : K.Hom1 B A
  eta : K.Hom2 (K.id1 A) (K.comp1 G F)
  eps : K.Hom2 (K.comp1 F G) (K.id1 B)
  triF : ∀ (α : K.Hom2 (K.comp1 F (K.comp1 G F)) (K.comp1 (K.id1 B) F)),
    HEq α (K.hcomp2 eps (K.id2 F)) →
    HEq (K.vcomp2 α (K.hcomp2 (K.id2 F) eta)) (K.id2 F)
  triG : ∀ (β : K.Hom2 (K.comp1 (K.comp1 G F) G) (K.comp1 G (K.id1 B))),
    HEq β (K.hcomp2 (K.id2 G) eps) →
    HEq (K.vcomp2 β (K.hcomp2 eta (K.id2 G))) (K.id2 G)

/-- A strict 3-functor `Psi` extends a strict 2-functor `Phi` if they agree on all
    objects, 1-cells, and 2-cells. -/
def Extends2Functor {C D : Strict3CatData}
    (Phi : Strict2Functor C D) (Psi : Strict3Functor C D) : Prop :=
  Psi.toStrict2Functor = Phi

/-- Pointwise strict equality of two strict 3-functors. -/
def Strict3FunctorEq {C D : Strict3CatData} (Psi₁ Psi₂ : Strict3Functor C D) : Prop :=
  Psi₁ = Psi₂

/-- Finite 3-categorical presentation on `F eta -| eps F` (1 generating 3-cell `e`
    satisfying 2 triangle equations). -/
def HasFEtaRetractAdjoint {K : Strict3CatData} (Phi : Strict2Functor adjLData K) : Prop :=
  ∃ e : K.Hom3 (K.vcomp2 (Phi.map2 adjFEta) (Phi.map2 adjEpsF))
               (K.id2 (Phi.map1 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)))),
    HEq (K.vcomp3 e (K.id3 (Phi.map2 adjFEta))) (K.id3 (Phi.map2 adjFEta)) ∧
    HEq (K.vcomp3 (K.id3 (Phi.map2 adjEpsF)) e) (K.id3 (Phi.map2 adjEpsF))

/-- Dual finite 3-categorical presentation on `G eps -| eta G` (1 generating 3-cell `h`
    satisfying 2 triangle equations). -/
def HasGEpsCoretractAdjoint {K : Strict3CatData} (Phi : Strict2Functor adjLData K) : Prop :=
  ∃ h : K.Hom3 (K.id2 (Phi.map1 (adjLData.comp1 (adjLData.comp1 adjG adjF) adjG)))
               (K.vcomp2 (Phi.map2 adjEtaG) (Phi.map2 adjGEps)),
    HEq (K.vcomp3 (K.id3 (Phi.map2 adjGEps)) h) (K.id3 (Phi.map2 adjGEps)) ∧
    HEq (K.vcomp3 h (K.id3 (Phi.map2 adjEtaG))) (K.id3 (Phi.map2 adjEtaG))

/-- Main theorem for `mo-425175` (*What is the free lax-idempotent adjunction?*):
    1. `Adj^l`, `Mnd^l`, and `Mnd^{l,co}` are strict 3-categories, and Joyal duality
       `comndMap2` defines a strict 2-embedding `comndEmbed2 : Mnd^{l,co} -> Adj^l` onto
       object `1` (which is a local 2-isomorphism on hom-2-categories).
    2. For every strict 3-category `K`, `Adj` represents adjunctions in `K`: every
       `AdjunctionIn K` determines a unique strict 2-functor `Phi : Adj -> K` sending the
       generating cells `(0, 1, F, G, eta, eps)` to the given adjunction.
    3. Extending any strict 2-functor `Phi : Adj -> K` to a strict 3-functor `Adj^l -> K`
       is a property (any two extensions are strictly equal).
    4. For every strict 3-category `K` and every strict 2-functor `Phi : Adj -> K`, the
       following five conditions are pairwise equivalent:
       - `Phi` extends to a strict 3-functor `Adj^l -> K`;
       - `HasFEtaRetractAdjoint Phi` (`Adj^l` is finitely presented over `Adj` by 1 3-cell
         and 2 equations);
       - `HasGEpsCoretractAdjoint Phi`;
       - the restricted monad `Phi o mndEmbed2 : Mnd -> K` extends to `Mnd^l -> K`;
       - the restricted comonad `Phi o comndEmbed2 : Mnd^co -> K` extends to `Mnd^{l,co} -> K`. -/
theorem main :
    IsStrict3Cat adjLData ∧
    IsStrict3Cat mndLData ∧
    IsStrict3Cat mndLCoData ∧
    ∃ (comndEmbed2 : Strict2Functor mndLCoData adjLData),
      (comndEmbed2.mapObj PUnit.unit = .one) ∧
      (∀ m : Nat, comndEmbed2.map1 (A := PUnit.unit) (B := PUnit.unit) m = m) ∧
      (∀ {m n} (α : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m n),
        HEq (comndEmbed2.map2 α) (comndMap2 α)) ∧
      (∀ (K : Strict3CatData), IsStrict3Cat K →
        (∀ (adj : AdjunctionIn K),
          ∃ Phi : Strict2Functor adjLData K,
            (Phi.mapObj .zero = adj.A ∧
              Phi.mapObj .one = adj.B ∧
              HEq (Phi.map1 adjF) adj.F ∧
              HEq (Phi.map1 adjG) adj.G ∧
              HEq (Phi.map2 adjEta) adj.eta ∧
              HEq (Phi.map2 adjEps) adj.eps) ∧
            (∀ Phi' : Strict2Functor adjLData K,
              Phi'.mapObj .zero = adj.A →
              Phi'.mapObj .one = adj.B →
              HEq (Phi'.map1 adjF) adj.F →
              HEq (Phi'.map1 adjG) adj.G →
              HEq (Phi'.map2 adjEta) adj.eta →
              HEq (Phi'.map2 adjEps) adj.eps →
              Phi' = Phi)) ∧
        (∀ (Phi : Strict2Functor adjLData K) (Psi₁ Psi₂ : Strict3Functor adjLData K),
          Extends2Functor Phi Psi₁ → Extends2Functor Phi Psi₂ →
          Strict3FunctorEq Psi₁ Psi₂) ∧
        (∀ (Phi : Strict2Functor adjLData K),
          ((∃ Psi : Strict3Functor adjLData K, Extends2Functor Phi Psi) ↔
            HasFEtaRetractAdjoint Phi) ∧
          ((∃ Psi : Strict3Functor adjLData K, Extends2Functor Phi Psi) ↔
            HasGEpsCoretractAdjoint Phi) ∧
          ((∃ Psi : Strict3Functor adjLData K, Extends2Functor Phi Psi) ↔
            (∃ PsiM : Strict3Functor mndLData K,
              Extends2Functor (comp2Functor Phi mndEmbed2) PsiM)) ∧
          ((∃ Psi : Strict3Functor adjLData K, Extends2Functor Phi Psi) ↔
            (∃ PsiC : Strict3Functor mndLCoData K,
              Extends2Functor (comp2Functor Phi comndEmbed2) PsiC)))) := by
  sorry

end OMA.S_mo_425175
