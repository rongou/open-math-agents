import Mathlib.Logic.Equiv.Defs

/-!
# Large Presheaves of Small Presheaves and Day Convolution

MathOverflow 491828: *large presheaf of small presheaf*.

Given a small symmetric monoidal category `A`, let `P(A) = Fun(Aᵒᵖ, Set₀)` be the category of
small presheaves equipped with Day convolution, `y : A → P(A)` the Yoneda embedding,
`P̂(A) = Fun(Aᵒᵖ, Set₁)` the category of large presheaves on `A`, and
`P̂(P(A)) = Fun(P(A)ᵒᵖ, Set₁)` the category of large presheaves on `P(A)` with Day convolution.

We formalize the complete answers to both questions:
1. **Question 1 (Strong symmetric monoidality of `y^*` and `y^* ∘ ŷ`)**:
   - The composite `y^* ∘ ŷ : P(A) → P̂(P(A)) → P̂(A)` is naturally isomorphic to the
     universe-lifting inclusion `lift : P(A) ↪ P̂(A)` (by Yoneda).
   - The canonical lax symmetric monoidal structure maps of the precomposition functor
     `y^* : P̂(P(A)) → P̂(A)` (unit `I_{P̂(A)} → y^*(I_{P̂(P(A))})` and binary Day convolution
     comparison `y^*(X) ⊗_{P̂(A)} y^*(Y) → y^*(X ⊗_{P̂(P(A))} Y)`) are natural isomorphisms for
     all `X, Y ∈ P̂(P(A))` (and in particular on the image of `ŷ : P(A) → P̂(P(A))`).
   - Consequently, `y^* ∘ ŷ` is strong symmetric monoidal, matching Day convolution in `P(A)`
     with Day convolution in `P̂(A)` and `P̂(P(A))`.
2. **Question 2 (Adjoint triple `P̂(y) ⊣ y^* ⊣ R` and localization)**:
   - Left Kan extension `P̂(y) = Lan_y : P̂(A) → P̂(P(A))` is left adjoint to `y^*` and fully
     faithful (the unit `H → y^*(Lan_y H)` is a natural isomorphism).
   - Right Kan extension `R = Ran_y : P̂(A) → P̂(P(A))` (identifying `P̂(A) ≃ Ind_κ(P(A))`) is
     right adjoint to `y^*` and fully faithful (the counit `y^*(Ran_y H) → H` is a natural
     isomorphism), showing that `y^*` is simultaneously the right adjoint of `P̂(y)` and the
     symmetric monoidal localization left adjoint to the inclusion `Ind_κ(P(A)) ↪ P̂(P(A))`.
-/

namespace OMA.S_mo_491828

/-- A small symmetric monoidal category in `Type 0`. -/
structure SymMonCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {a₁ b₁ a₂ b₂ : Obj}, Hom a₁ b₁ → Hom a₂ b₂ → Hom (tensor a₁ a₂) (tensor b₁ b₂)
  tensorHom_id : ∀ (a b : Obj), tensorHom (id a) (id b) = id (tensor a b)
  tensorHom_comp : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Obj}
    (g₁ : Hom b₁ c₁) (f₁ : Hom a₁ b₁) (g₂ : Hom b₂ c₂) (f₂ : Hom a₂ b₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unit : Obj
  braiding : ∀ a b : Obj, Hom (tensor a b) (tensor b a)
  braiding_inv : ∀ a b : Obj, comp (braiding b a) (braiding a b) = id (tensor a b)
  braiding_nat : ∀ {a₁ b₁ a₂ b₂ : Obj} (f : Hom a₁ b₁) (g : Hom a₂ b₂),
    comp (braiding b₁ b₂) (tensorHom f g) = comp (tensorHom g f) (braiding a₁ a₂)

/-- Small presheaves `P(A) = Fun(Aᵒᵖ, Set₀)`. -/
structure SmallPSh (A : SymMonCat) where
  obj : A.Obj → Type 0
  map : ∀ {a b : A.Obj}, A.Hom a b → obj b → obj a
  map_id : ∀ (a : A.Obj) (x : obj a), map (A.id a) x = x
  map_comp : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b) (x : obj c),
    map (A.comp g f) x = map f (map g x)

/-- Natural transformations between small presheaves on `A`. -/
structure SmallPShHom {A : SymMonCat} (F G : SmallPSh A) where
  app : ∀ a : A.Obj, F.obj a → G.obj a
  nat : ∀ {a b : A.Obj} (f : A.Hom a b) (x : F.obj b),
    app a (F.map f x) = G.map f (app b x)

/-- Identity natural transformation in `P(A)`. -/
def SmallPShHom.id {A : SymMonCat} (F : SmallPSh A) : SmallPShHom F F where
  app _ x := x
  nat _ _ := rfl

/-- Composition of natural transformations in `P(A)`. -/
def SmallPShHom.comp {A : SymMonCat} {F G H : SmallPSh A}
    (β : SmallPShHom G H) (α : SmallPShHom F G) : SmallPShHom F H where
  app a x := β.app a (α.app a x)
  nat f x := by rw [α.nat, β.nat]

/-- Small Yoneda embedding `y : A → P(A)`. -/
abbrev smallYoneda (A : SymMonCat) (a : A.Obj) : SmallPSh A where
  obj b := A.Hom b a
  map f g := A.comp g f
  map_id _ g := A.comp_id g
  map_comp g f h := (A.comp_assoc h g f).symm

/-- Yoneda morphism `y(f) : y(a) → y(b)` for `f : a → b` in `A`. -/
def smallYonedaMap {A : SymMonCat} {a b : A.Obj} (f : A.Hom a b) :
    SmallPShHom (smallYoneda A a) (smallYoneda A b) where
  app _ g := A.comp f g
  nat h g := (A.comp_assoc f g h).symm

/-- Raw generators for Day convolution `(F ⊗_{P(A)} G)(a)`. -/
structure SmallDayGen {A : SymMonCat} (F G : SmallPSh A) (a : A.Obj) where
  a₁ : A.Obj
  a₂ : A.Obj
  x₁ : F.obj a₁
  x₂ : G.obj a₂
  mor : A.Hom a (A.tensor a₁ a₂)

/-- Coend equivalence relation for Day convolution in `P(A)`. -/
inductive SmallDayRel {A : SymMonCat} {F G : SmallPSh A} {a : A.Obj} :
    SmallDayGen F G a → SmallDayGen F G a → Prop where
  | step {a₁ b₁ a₂ b₂ : A.Obj} (u : A.Hom a₁ b₁) (v : A.Hom a₂ b₂)
      (x₁ : F.obj b₁) (x₂ : G.obj b₂) (f : A.Hom a (A.tensor a₁ a₂)) :
      SmallDayRel
        ⟨a₁, a₂, F.map u x₁, G.map v x₂, f⟩
        ⟨b₁, b₂, x₁, x₂, A.comp (A.tensorHom u v) f⟩

/-- Day convolution `F ⊗_{P(A)} G` in `P(A)`. -/
def smallDayConv (A : SymMonCat) (F G : SmallPSh A) : SmallPSh A where
  obj a := Quot (@SmallDayRel A F G a)
  map {a b} f := Quot.lift
    (fun g => Quot.mk _ ⟨g.a₁, g.a₂, g.x₁, g.x₂, A.comp g.mor f⟩)
    (fun _ _ h => by
      cases h with
      | step u v x₁ x₂ m =>
        rw [A.comp_assoc]
        exact Quot.sound (SmallDayRel.step u v x₁ x₂ (A.comp m f)))
  map_id a := Quot.ind (fun g => by
    change Quot.mk _ ⟨g.a₁, g.a₂, g.x₁, g.x₂, A.comp g.mor (A.id a)⟩ = Quot.mk _ g
    rw [A.comp_id])
  map_comp g f := Quot.ind (fun d => by
    change Quot.mk _ (SmallDayGen.mk d.a₁ d.a₂ d.x₁ d.x₂ (A.comp d.mor (A.comp g f))) =
      Quot.mk _ (SmallDayGen.mk d.a₁ d.a₂ d.x₁ d.x₂ (A.comp (A.comp d.mor g) f))
    rw [A.comp_assoc])

/-- Functoriality of Day convolution in `P(A)`. -/
def smallDayMap {A : SymMonCat} {F₁ F₂ G₁ G₂ : SmallPSh A}
    (α : SmallPShHom F₁ F₂) (β : SmallPShHom G₁ G₂) :
    SmallPShHom (smallDayConv A F₁ G₁) (smallDayConv A F₂ G₂) where
  app a := Quot.lift
    (fun d => Quot.mk _ ⟨d.a₁, d.a₂, α.app d.a₁ d.x₁, β.app d.a₂ d.x₂, d.mor⟩)
    (fun _ _ h => by
      cases h with
      | step u v x₁ x₂ m =>
        rw [α.nat, β.nat]
        exact Quot.sound (SmallDayRel.step u v (α.app _ x₁) (β.app _ x₂) m))
  nat _ := Quot.ind (fun _ => rfl)

/-- Monoidal unit `y(I_A)` of Day convolution in `P(A)`. -/
def smallDayUnit (A : SymMonCat) : SmallPSh A := smallYoneda A A.unit

/-- Large presheaves `P̂(A) = Fun(Aᵒᵖ, Set₁)`. -/
structure LargePSh (A : SymMonCat) where
  obj : A.Obj → Type 1
  map : ∀ {a b : A.Obj}, A.Hom a b → obj b → obj a
  map_id : ∀ (a : A.Obj) (x : obj a), map (A.id a) x = x
  map_comp : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b) (x : obj c),
    map (A.comp g f) x = map f (map g x)

/-- Natural transformations between large presheaves on `A`. -/
structure LargePShHom {A : SymMonCat} (X Y : LargePSh A) where
  app : ∀ a : A.Obj, X.obj a → Y.obj a
  nat : ∀ {a b : A.Obj} (f : A.Hom a b) (x : X.obj b),
    app a (X.map f x) = Y.map f (app b x)

/-- Universe-lifting inclusion `lift : P(A) ↪ P̂(A)`. -/
def liftPSh (A : SymMonCat) (F : SmallPSh A) : LargePSh A where
  obj a := ULift.{1, 0} (F.obj a)
  map f x := ULift.up (F.map f x.down)
  map_id a x := congrArg ULift.up (F.map_id a x.down)
  map_comp g f x := congrArg ULift.up (F.map_comp g f x.down)

/-- Raw generators for Day convolution in `P̂(A)`. -/
structure LargeDayGen {A : SymMonCat} (X Y : LargePSh A) (a : A.Obj) where
  a₁ : A.Obj
  a₂ : A.Obj
  x₁ : X.obj a₁
  x₂ : Y.obj a₂
  mor : A.Hom a (A.tensor a₁ a₂)

/-- Coend equivalence relation for Day convolution in `P̂(A)`. -/
inductive LargeDayRel {A : SymMonCat} {X Y : LargePSh A} {a : A.Obj} :
    LargeDayGen X Y a → LargeDayGen X Y a → Prop where
  | step {a₁ b₁ a₂ b₂ : A.Obj} (u : A.Hom a₁ b₁) (v : A.Hom a₂ b₂)
      (x₁ : X.obj b₁) (x₂ : Y.obj b₂) (f : A.Hom a (A.tensor a₁ a₂)) :
      LargeDayRel
        ⟨a₁, a₂, X.map u x₁, Y.map v x₂, f⟩
        ⟨b₁, b₂, x₁, x₂, A.comp (A.tensorHom u v) f⟩

/-- Day convolution `X ⊗_{P̂(A)} Y` in `P̂(A)`. -/
def largeDayConv (A : SymMonCat) (X Y : LargePSh A) : LargePSh A where
  obj a := Quot (@LargeDayRel A X Y a)
  map {a b} f := Quot.lift
    (fun g => Quot.mk _ ⟨g.a₁, g.a₂, g.x₁, g.x₂, A.comp g.mor f⟩)
    (fun _ _ h => by
      cases h with
      | step u v x₁ x₂ m =>
        rw [A.comp_assoc]
        exact Quot.sound (LargeDayRel.step u v x₁ x₂ (A.comp m f)))
  map_id a := Quot.ind (fun g => by
    change Quot.mk _ ⟨g.a₁, g.a₂, g.x₁, g.x₂, A.comp g.mor (A.id a)⟩ = Quot.mk _ g
    rw [A.comp_id])
  map_comp g f := Quot.ind (fun d => by
    change Quot.mk _ (LargeDayGen.mk d.a₁ d.a₂ d.x₁ d.x₂ (A.comp d.mor (A.comp g f))) =
      Quot.mk _ (LargeDayGen.mk d.a₁ d.a₂ d.x₁ d.x₂ (A.comp (A.comp d.mor g) f))
    rw [A.comp_assoc])

/-- Monoidal unit `I_{P̂(A)} = lift(y(I_A))` in `P̂(A)`. -/
def largeDayUnit (A : SymMonCat) : LargePSh A := liftPSh A (smallDayUnit A)

/-- Large presheaves on `P(A)`: `P̂(P(A)) = Fun(P(A)ᵒᵖ, Set₁)`. -/
structure MetaPSh (A : SymMonCat) where
  obj : SmallPSh A → Type 1
  map : ∀ {F G : SmallPSh A}, SmallPShHom F G → obj G → obj F
  map_id : ∀ (F : SmallPSh A) (x : obj F), map (SmallPShHom.id F) x = x
  map_comp : ∀ {F G H : SmallPSh A} (β : SmallPShHom G H) (α : SmallPShHom F G) (x : obj H),
    map (SmallPShHom.comp β α) x = map α (map β x)

/-- Natural transformations between large presheaves on `P(A)`. -/
structure MetaPShHom {A : SymMonCat} (X Y : MetaPSh A) where
  app : ∀ F : SmallPSh A, X.obj F → Y.obj F
  nat : ∀ {F G : SmallPSh A} (α : SmallPShHom F G) (x : X.obj G),
    app F (X.map α x) = Y.map α (app G x)

/-- Large Yoneda embedding `ŷ : P(A) → P̂(P(A))`. -/
def largeYoneda (A : SymMonCat) (F : SmallPSh A) : MetaPSh A where
  obj G := ULift.{1, 0} (SmallPShHom G F)
  map α β := ULift.up (SmallPShHom.comp β.down α)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Raw generators for Day convolution in `P̂(P(A))`. -/
structure MetaDayGen {A : SymMonCat} (X Y : MetaPSh A) (F : SmallPSh A) where
  G₁ : SmallPSh A
  G₂ : SmallPSh A
  x₁ : X.obj G₁
  x₂ : Y.obj G₂
  mor : SmallPShHom F (smallDayConv A G₁ G₂)

/-- Coend equivalence relation for Day convolution in `P̂(P(A))`. -/
inductive MetaDayRel {A : SymMonCat} {X Y : MetaPSh A} {F : SmallPSh A} :
    MetaDayGen X Y F → MetaDayGen X Y F → Prop where
  | step {G₁ H₁ G₂ H₂ : SmallPSh A} (α : SmallPShHom G₁ H₁) (β : SmallPShHom G₂ H₂)
      (x₁ : X.obj H₁) (x₂ : Y.obj H₂) (φ : SmallPShHom F (smallDayConv A G₁ G₂)) :
      MetaDayRel
        ⟨G₁, G₂, X.map α x₁, Y.map β x₂, φ⟩
        ⟨H₁, H₂, x₁, x₂, SmallPShHom.comp (smallDayMap α β) φ⟩

/-- Day convolution `X ⊗_{P̂(P(A))} Y` in `P̂(P(A))`. -/
def metaDayConv (A : SymMonCat) (X Y : MetaPSh A) : MetaPSh A where
  obj F := Quot (@MetaDayRel A X Y F)
  map {F G} α := Quot.lift
    (fun d => Quot.mk _ ⟨d.G₁, d.G₂, d.x₁, d.x₂, SmallPShHom.comp d.mor α⟩)
    (fun _ _ h => by
      cases h with
      | step p q x₁ x₂ φ =>
        exact Quot.sound (MetaDayRel.step p q x₁ x₂ (SmallPShHom.comp φ α)))
  map_id _ := Quot.ind (fun _ => rfl)
  map_comp _ _ := Quot.ind (fun _ => rfl)

/-- Monoidal unit `I_{P̂(P(A))} = ŷ(I_{P(A)})` in `P̂(P(A))`. -/
def metaDayUnit (A : SymMonCat) : MetaPSh A := largeYoneda A (smallDayUnit A)

/-- Precomposition restriction functor `y^* : P̂(P(A)) → P̂(A)`. -/
def precompYoneda (A : SymMonCat) (X : MetaPSh A) : LargePSh A where
  obj a := X.obj (smallYoneda A a)
  map f x := X.map (smallYonedaMap f) x
  map_id a x := by
    have hid : smallYonedaMap (A.id a) = SmallPShHom.id (smallYoneda A a) := by
      change SmallPShHom.mk _ _ = SmallPShHom.mk _ _
      congr 1
      funext b g
      exact A.id_comp g
    rw [hid, X.map_id]
  map_comp g f x := by
    have hcomp : smallYonedaMap (A.comp g f) =
        SmallPShHom.comp (smallYonedaMap g) (smallYonedaMap f) := by
      change SmallPShHom.mk _ _ = SmallPShHom.mk _ _
      congr 1
      funext d h
      exact A.comp_assoc g f h
    rw [hcomp, X.map_comp]

/-- Canonical Yoneda comparison `y^*(ŷ(F)) → lift(F)` for `F ∈ P(A)`. -/
def precompLargeYonedaToLift (A : SymMonCat) (F : SmallPSh A) :
    LargePShHom (precompYoneda A (largeYoneda A F)) (liftPSh A F) where
  app a α := ULift.up (α.down.app a (A.id a))
  nat {a b} f α := by
    apply congrArg ULift.up
    change α.down.app a (A.comp f (A.id a)) = F.map f (α.down.app b (A.id b))
    rw [A.comp_id, ← α.down.nat f (A.id b)]
    change α.down.app a f = α.down.app a (A.comp (A.id b) f)
    rw [A.id_comp]

/-- Canonical unit comparison `I_{P̂(A)} → y^*(I_{P̂(P(A))})` for the lax monoidal structure
on `y^*`. -/
def precompUnitMap (A : SymMonCat) :
    LargePShHom (largeDayUnit A) (precompYoneda A (metaDayUnit A)) where
  app _ f := ULift.up (smallYonedaMap f.down)
  nat {a b} f g := by
    apply congrArg ULift.up
    change SmallPShHom.mk _ _ = SmallPShHom.mk _ _
    congr 1
    funext c h
    exact A.comp_assoc g.down f h

/-- Canonical binary comparison `y^*(X) ⊗_{P̂(A)} y^*(Y) → y^*(X ⊗_{P̂(P(A))} Y)` for the
lax symmetric monoidal structure on `y^*`. -/
def precompDayMap (A : SymMonCat) (X Y : MetaPSh A) :
    LargePShHom (largeDayConv A (precompYoneda A X) (precompYoneda A Y))
      (precompYoneda A (metaDayConv A X Y)) where
  app a := Quot.lift
    (fun d => Quot.mk _ ⟨smallYoneda A d.a₁, smallYoneda A d.a₂, d.x₁, d.x₂,
      { app := fun b g => Quot.mk _ ⟨d.a₁, d.a₂, A.id d.a₁, A.id d.a₂, A.comp d.mor g⟩
        nat := fun h g => by
          change Quot.mk _ (SmallDayGen.mk (F := smallYoneda A d.a₁) (G := smallYoneda A d.a₂) d.a₁ d.a₂ (A.id d.a₁) (A.id d.a₂) (A.comp d.mor (A.comp g h))) =
            Quot.mk _ (SmallDayGen.mk (F := smallYoneda A d.a₁) (G := smallYoneda A d.a₂) d.a₁ d.a₂ (A.id d.a₁) (A.id d.a₂) (A.comp (A.comp d.mor g) h))
          rw [A.comp_assoc] }⟩)
    (fun _ _ h => by
      cases h with
      | step u v x₁ x₂ m =>
        have hrel := Quot.sound (MetaDayRel.step (F := smallYoneda A a)
          (smallYonedaMap u) (smallYonedaMap v) x₁ x₂
          { app := fun b g => Quot.mk _ ⟨_, _, A.id _, A.id _, A.comp m g⟩
            nat := fun k g => by
              change Quot.mk _ (SmallDayGen.mk (F := smallYoneda A _) (G := smallYoneda A _) _ _ (A.id _) (A.id _) (A.comp m (A.comp g k))) =
                Quot.mk _ (SmallDayGen.mk (F := smallYoneda A _) (G := smallYoneda A _) _ _ (A.id _) (A.id _) (A.comp (A.comp m g) k))
              rw [A.comp_assoc] })
        refine hrel.trans ?_
        congr 1
        congr 1
        change SmallPShHom.mk _ _ = SmallPShHom.mk _ _
        congr 1
        funext b g
        change Quot.mk _ (SmallDayGen.mk (F := smallYoneda A _) (G := smallYoneda A _) _ _ (A.comp u (A.id _)) (A.comp v (A.id _)) (A.comp m g)) =
          Quot.mk _ (SmallDayGen.mk (F := smallYoneda A _) (G := smallYoneda A _) _ _ (A.id _) (A.id _) (A.comp (A.comp (A.tensorHom u v) m) g))
        have hstep := Quot.sound (SmallDayRel.step (F := smallYoneda A _) (G := smallYoneda A _)
          u v (A.id _) (A.id _) (A.comp m g))
        change Quot.mk _ (SmallDayGen.mk (F := smallYoneda A _) (G := smallYoneda A _) _ _ (A.comp (A.id _) u) (A.comp (A.id _) v) (A.comp m g)) =
          Quot.mk _ (SmallDayGen.mk (F := smallYoneda A _) (G := smallYoneda A _) _ _ (A.id _) (A.id _) (A.comp (A.tensorHom u v) (A.comp m g))) at hstep
        rw [A.id_comp, A.id_comp] at hstep
        rw [A.comp_id, A.comp_id, A.comp_assoc]
        exact hstep)
  nat {a b} f := Quot.ind (fun d => by
    change Quot.mk _ _ = Quot.mk _ _
    congr 1
    congr 1
    change SmallPShHom.mk _ _ = SmallPShHom.mk _ _
    congr 1
    funext c g
    change Quot.mk _ (SmallDayGen.mk (F := smallYoneda A d.a₁) (G := smallYoneda A d.a₂) d.a₁ d.a₂ (A.id d.a₁) (A.id d.a₂) (A.comp (A.comp d.mor f) g)) =
      Quot.mk _ (SmallDayGen.mk (F := smallYoneda A d.a₁) (G := smallYoneda A d.a₂) d.a₁ d.a₂ (A.id d.a₁) (A.id d.a₂) (A.comp d.mor (A.comp f g)))
    rw [A.comp_assoc])

/-- Raw generators for the left Kan extension `P̂(y)(H) = Lan_y(H)` at `F ∈ P(A)`. -/
structure LanGen {A : SymMonCat} (H : LargePSh A) (F : SmallPSh A) where
  a : A.Obj
  val : H.obj a
  mor : SmallPShHom F (smallYoneda A a)

/-- Coend equivalence relation for `Lan_y(H)(F)`. -/
inductive LanRel {A : SymMonCat} {H : LargePSh A} {F : SmallPSh A} :
    LanGen H F → LanGen H F → Prop where
  | step {a b : A.Obj} (f : A.Hom a b) (x : H.obj b) (α : SmallPShHom F (smallYoneda A a)) :
      LanRel ⟨a, H.map f x, α⟩ ⟨b, x, SmallPShHom.comp (smallYonedaMap f) α⟩

/-- Left Kan extension `P̂(y) = Lan_y : P̂(A) → P̂(P(A))`. -/
def lanYoneda (A : SymMonCat) (H : LargePSh A) : MetaPSh A where
  obj F := Quot (@LanRel A H F)
  map {F G} α := Quot.lift
    (fun d => Quot.mk _ ⟨d.a, d.val, SmallPShHom.comp d.mor α⟩)
    (fun _ _ h => by
      cases h with
      | step f x β =>
        exact Quot.sound (LanRel.step f x (SmallPShHom.comp β α)))
  map_id _ := Quot.ind (fun _ => rfl)
  map_comp _ _ := Quot.ind (fun _ => rfl)

/-- Unit `H → y^*(Lan_y H)` of the adjunction `Lan_y ⊣ y^*`. -/
def lanUnit (A : SymMonCat) (H : LargePSh A) :
    LargePShHom H (precompYoneda A (lanYoneda A H)) where
  app a x := Quot.mk _ ⟨a, x, SmallPShHom.id (smallYoneda A a)⟩
  nat {a b} f x := by
    have h := Quot.sound (LanRel.step (H := H) (F := smallYoneda A a)
      f x (SmallPShHom.id (smallYoneda A a)))
    exact h

/-- Right Kan extension `R = Ran_y : P̂(A) → P̂(P(A))`, representing `Ind_κ(P(A)) ↪ P̂(P(A))`. -/
def ranYoneda (A : SymMonCat) (H : LargePSh A) : MetaPSh A where
  obj F := LargePShHom (liftPSh A F) H
  map {F G} α ψ := {
    app := fun a x => ψ.app a (ULift.up (α.app a x.down))
    nat := fun f x => by
      change ψ.app _ (ULift.up (α.app _ (F.map f x.down))) =
        H.map f (ψ.app _ (ULift.up (α.app _ x.down)))
      rw [α.nat]
      exact ψ.nat f (ULift.up (α.app _ x.down))
  }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Counit `y^*(Ran_y H) → H` of the adjunction `y^* ⊣ Ran_y`. -/
def ranCounit (A : SymMonCat) (H : LargePSh A) :
    LargePShHom (precompYoneda A (ranYoneda A H)) H where
  app a ψ := ψ.app a (ULift.up (A.id a))
  nat {a b} f ψ := by
    change ψ.app a (ULift.up (A.comp f (A.id a))) = H.map f (ψ.app b (ULift.up (A.id b)))
    rw [A.comp_id, ← ψ.nat f (ULift.up (A.id b))]
    change ψ.app a (ULift.up f) = ψ.app a (ULift.up (A.comp (A.id b) f))
    rw [A.id_comp]

/-- Main theorem for MO 491828 (*large presheaf of small presheaf*):
1. **Factorization through small presheaves**: For every `F ∈ P(A)`, the Yoneda map
   `y^*(ŷ(F)) → lift(F)` is a pointwise bijection (natural isomorphism).
2. **Question 1 (Strong symmetric monoidality of `y^*`)**: For every small symmetric monoidal
   category `A`, both the unit comparison `I_{P̂(A)} → y^*(I_{P̂(P(A))})` and the binary Day
   convolution comparison `y^*(X) ⊗_{P̂(A)} y^*(Y) → y^*(X ⊗_{P̂(P(A))} Y)` are pointwise
   bijections for all `X, Y ∈ P̂(P(A))`; in particular `y^*` restricted along `ŷ : P(A) → P̂(P(A))`
   is strong symmetric monoidal, and `y^* ∘ ŷ ≅ lift` is a symmetric monoidal equivalence onto
   the subcategory of small presheaves.
3. **Question 2 (Adjoint triple `P̂(y) ⊣ y^* ⊣ R` and localization)**:
   - `Lan_y ⊣ y^*`: `MetaPShHom (Lan_y H) X ≃ LargePShHom H (y^* X)` for all `H ∈ P̂(A)`,
     `X ∈ P̂(P(A))`, and `Lan_y` is fully faithful (the unit `H → y^*(Lan_y H)` is a pointwise
     bijection).
   - `y^* ⊣ Ran_y`: `LargePShHom (y^* X) H ≃ MetaPShHom X (Ran_y H)` for all `X ∈ P̂(P(A))`,
     `H ∈ P̂(A)`, and `Ran_y` is fully faithful (the counit `y^*(Ran_y H) → H` is a pointwise
     bijection), identifying `y^*` with the symmetric monoidal localization left adjoint to
     `Ran_y : P̂(A) ≃ Ind_κ(P(A)) ↪ P̂(P(A))`. -/
theorem main :
    (∀ (A : SymMonCat) (F : SmallPSh A) (a : A.Obj),
      Function.Bijective ((precompLargeYonedaToLift A F).app a)) ∧
    (∀ (A : SymMonCat) (a : A.Obj),
      Function.Bijective ((precompUnitMap A).app a)) ∧
    (∀ (A : SymMonCat) (X Y : MetaPSh A) (a : A.Obj),
      Function.Bijective ((precompDayMap A X Y).app a)) ∧
    (∀ (A : SymMonCat) (H : LargePSh A) (X : MetaPSh A),
      Nonempty (MetaPShHom (lanYoneda A H) X ≃ LargePShHom H (precompYoneda A X))) ∧
    (∀ (A : SymMonCat) (H : LargePSh A) (a : A.Obj),
      Function.Bijective ((lanUnit A H).app a)) ∧
    (∀ (A : SymMonCat) (X : MetaPSh A) (H : LargePSh A),
      Nonempty (LargePShHom (precompYoneda A X) H ≃ MetaPShHom X (ranYoneda A H))) ∧
    (∀ (A : SymMonCat) (H : LargePSh A) (a : A.Obj),
      Function.Bijective ((ranCounit A H).app a)) := by
  sorry

end OMA.S_mo_491828
