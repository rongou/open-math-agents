import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 84807: About a General Definition of Profunctor

For small categories `A, B`, profunctors `P : A ↛ B` (objects of `(A^op × B)^< = Fun(A^op × B, Set)`)
correspond naturally to `Fun(A^op, B^<)` by currying and to colimit-preserving functors
`CoCont(A^<, B^<)` by left Kan extension along the contravariant Yoneda embedding, with profunctor
composition corresponding to functor composition.

For internal categories `A, B` in a topos `E`, the question asks whether internal profunctors
`E^{A^op × B}` are naturally equivalent to a category of cocontinuous functors `E^A → E^B`.
We formalize the complete answer:
1. Over `Set`, the full chain `(A^op × B)^< ≃ Fun(A^op, B^<) ≃ CoCont(A^<, B^<)` holds naturally
   and respects profunctor composition `Q ⊗ P`.
2. For naive external cocontinuous functors `E^A → E^B`, the equivalence FAILS even in the
   Boolean Grothendieck topos `E = Set × Set` with terminal internal categories `A = B = 1`
   (the swap automorphism preserves all small colimits yet is not induced by any internal
   profunctor).
3. For any category `E` with pullbacks and pullback-stable coequalizers (in particular every
   elementary or Grothendieck topos) and any internal categories `A, B` in `E`, internal
   profunctors `E^{A^op × B}` are naturally equivalent both to internal `A^op`-diagrams in `E^B`
   and to `E`-indexed cocontinuous functors `IndexedCoCont(E^A, E^B)` (preserving pullback
   reindexing `u^*`, internal coproducts `Σ_u`, and fiberwise coequalizers), via explicit
   canonical tensor-product / Yoneda-evaluation functors that are full, faithful, and inverse up
   to natural isomorphism.
-/

namespace OMA.S_mo_84807

universe u

/-! ### Part 1: Small categories, copresheaves, profunctors, and cocontinuous functors over Set -/

/-- A small category with objects in `Type u` and morphisms in `Type u`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A copresheaf `F : A → Set` (an object of `A^<`). -/
structure Copsh (A : SmallCat.{u}) where
  obj : A.Obj → Type u
  map : ∀ {a a' : A.Obj}, A.Hom a a' → obj a → obj a'
  map_id : ∀ (a : A.Obj) (x : obj a), map (A.id a) x = x
  map_comp : ∀ {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c) (x : obj a),
    map (A.comp f g) x = map g (map f x)

/-- A natural transformation between copresheaves on `A`. -/
structure CopshHom {A : SmallCat.{u}} (F G : Copsh A) where
  app : ∀ a : A.Obj, F.obj a → G.obj a
  naturality : ∀ {a a' : A.Obj} (f : A.Hom a a') (x : F.obj a),
    app a' (F.map f x) = G.map f (app a x)

/-- Identity natural transformation on a copresheaf. -/
def CopshHom.id {A : SmallCat.{u}} (F : Copsh A) : CopshHom F F where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of natural transformations between copresheaves. -/
def CopshHom.comp {A : SmallCat.{u}} {F G H : Copsh A}
    (φ : CopshHom F G) (ψ : CopshHom G H) : CopshHom F H where
  app a x := ψ.app a (φ.app a x)
  naturality f x := by rw [φ.naturality, ψ.naturality]

/-- The contravariant Yoneda embedding `h^-(a) = Hom_A(a, -)` as a copresheaf on `A`. -/
def yonedaCopsh (A : SmallCat.{u}) (a : A.Obj) : Copsh A where
  obj a' := A.Hom a a'
  map f g := A.comp g f
  map_id _ g := A.comp_id g
  map_comp f g h := (A.comp_assoc h f g).symm

/-- Contravariant action of `f : a' → a` on representable copresheaves `h^-(a) → h^-(a')`. -/
def yonedaCopshMap {A : SmallCat.{u}} {a' a : A.Obj} (f : A.Hom a' a) :
    CopshHom (yonedaCopsh A a) (yonedaCopsh A a') where
  app _ g := A.comp f g
  naturality h g := (A.comp_assoc f g h).symm

/-- A profunctor `P : A ↛ B`, i.e., a functor `A^op × B → Set`. -/
structure Profunctor (A B : SmallCat.{u}) where
  obj : A.Obj → B.Obj → Type u
  lmap : ∀ {a' a : A.Obj} {b : B.Obj}, A.Hom a' a → obj a b → obj a' b
  rmap : ∀ {a : A.Obj} {b b' : B.Obj}, B.Hom b b' → obj a b → obj a b'
  lmap_id : ∀ (a : A.Obj) (b : B.Obj) (x : obj a b), lmap (A.id a) x = x
  lmap_comp : ∀ {a'' a' a : A.Obj} {b : B.Obj} (f : A.Hom a'' a') (g : A.Hom a' a) (x : obj a b),
    lmap (A.comp f g) x = lmap f (lmap g x)
  rmap_id : ∀ (a : A.Obj) (b : B.Obj) (x : obj a b), rmap (B.id b) x = x
  rmap_comp : ∀ {a : A.Obj} {b b' b'' : B.Obj} (f : B.Hom b b') (g : B.Hom b' b'') (x : obj a b),
    rmap (B.comp f g) x = rmap g (rmap f x)
  lr_comm : ∀ {a' a : A.Obj} {b b' : B.Obj} (f : A.Hom a' a) (g : B.Hom b b') (x : obj a b),
    lmap f (rmap g x) = rmap g (lmap f x)

/-- A natural transformation between profunctors `A ↛ B`. -/
structure ProfHom {A B : SmallCat.{u}} (P Q : Profunctor A B) where
  app : ∀ (a : A.Obj) (b : B.Obj), P.obj a b → Q.obj a b
  nat_left : ∀ {a' a : A.Obj} {b : B.Obj} (f : A.Hom a' a) (x : P.obj a b),
    app a' b (P.lmap f x) = Q.lmap f (app a b x)
  nat_right : ∀ {a : A.Obj} {b b' : B.Obj} (g : B.Hom b b') (x : P.obj a b),
    app a b' (P.rmap g x) = Q.rmap g (app a b x)

/-- Natural isomorphism between profunctors `A ↛ B`. -/
structure ProfIso {A B : SmallCat.{u}} (P Q : Profunctor A B) where
  hom : ProfHom P Q
  inv : ProfHom Q P
  hom_inv_id : ∀ a b x, inv.app a b (hom.app a b x) = x
  inv_hom_id : ∀ a b y, hom.app a b (inv.app a b y) = y

/-- A contravariant functor `A^op → B^<`. -/
structure OpToCopsh (A B : SmallCat.{u}) where
  obj : A.Obj → Copsh B
  map : ∀ {a' a : A.Obj}, A.Hom a' a → CopshHom (obj a) (obj a')
  map_id : ∀ a : A.Obj, map (A.id a) = CopshHom.id (obj a)
  map_comp : ∀ {a'' a' a : A.Obj} (f : A.Hom a'' a') (g : A.Hom a' a),
    map (A.comp f g) = CopshHom.comp (map g) (map f)

/-- A natural transformation between functors `A^op → B^<`. -/
structure OpToCopshHom {A B : SmallCat.{u}} (F G : OpToCopsh A B) where
  app : ∀ a : A.Obj, CopshHom (F.obj a) (G.obj a)
  naturality : ∀ {a' a : A.Obj} (f : A.Hom a' a),
    CopshHom.comp (F.map f) (app a') = CopshHom.comp (app a) (G.map f)

/-- Canonical currying `(A^op × B)^< → Fun(A^op, B^<)`. -/
def curryProf {A B : SmallCat.{u}} (P : Profunctor A B) : OpToCopsh A B where
  obj a :=
    { obj := fun b => P.obj a b
      map := fun g x => P.rmap g x
      map_id := fun b x => P.rmap_id a b x
      map_comp := fun f g x => P.rmap_comp f g x }
  map f :=
    { app := fun _ x => P.lmap f x
      naturality := fun g x => P.lr_comm f g x }
  map_id a := by
    simp only [CopshHom.id]
    congr 1; funext b x; exact P.lmap_id a b x
  map_comp f g := by
    simp only [CopshHom.comp]
    congr 1; funext b x; exact P.lmap_comp f g x

/-- Canonical currying on profunctor morphisms `ProfHom P Q → OpToCopshHom (curryProf P) (curryProf Q)`. -/
def curryProfHom {A B : SmallCat.{u}} {P Q : Profunctor A B} (η : ProfHom P Q) :
    OpToCopshHom (curryProf P) (curryProf Q) where
  app a :=
    { app := fun b x => η.app a b x
      naturality := fun g x => η.nat_right g x }
  naturality f := by
    simp only [curryProf, CopshHom.comp]
    congr 1; funext b x; exact η.nat_left f x

/-- A functor `L : A^< → B^<` between copresheaf categories. -/
structure CopshFunctor (A B : SmallCat.{u}) where
  obj : Copsh A → Copsh B
  map : ∀ {F G : Copsh A}, CopshHom F G → CopshHom (obj F) (obj G)
  map_id : ∀ F : Copsh A, map (CopshHom.id F) = CopshHom.id (obj F)
  map_comp : ∀ {F G H : Copsh A} (φ : CopshHom F G) (ψ : CopshHom G H),
    map (CopshHom.comp φ ψ) = CopshHom.comp (map φ) (map ψ)

/-- Composition of functors between copresheaf categories. -/
def CopshFunctor.comp {A B C : SmallCat.{u}}
    (L : CopshFunctor A B) (M : CopshFunctor B C) : CopshFunctor A C where
  obj F := M.obj (L.obj F)
  map φ := M.map (L.map φ)
  map_id F := by rw [L.map_id, M.map_id]
  map_comp φ ψ := by rw [L.map_comp, M.map_comp]

/-- A natural transformation between functors `A^< → B^<`. -/
structure CopshNatTrans {A B : SmallCat.{u}} (L M : CopshFunctor A B) where
  app : ∀ F : Copsh A, CopshHom (L.obj F) (M.obj F)
  naturality : ∀ {F G : Copsh A} (φ : CopshHom F G),
    CopshHom.comp (L.map φ) (app G) = CopshHom.comp (app F) (M.map φ)

/-- A natural isomorphism between functors `A^< → B^<`. -/
structure CopshNatIso {A B : SmallCat.{u}} (L M : CopshFunctor A B) where
  hom : CopshNatTrans L M
  inv : CopshNatTrans M L
  hom_inv_id : ∀ F : Copsh A, CopshHom.comp (hom.app F) (inv.app F) = CopshHom.id (L.obj F)
  inv_hom_id : ∀ F : Copsh A, CopshHom.comp (inv.app F) (hom.app F) = CopshHom.id (M.obj F)

/-- Universal property of a small coproduct in `A^<`. -/
def IsCopshCoproduct {A : SmallCat.{u}} {I : Type u} (F : I → Copsh A)
    (S : Copsh A) (ι : ∀ i : I, CopshHom (F i) S) : Prop :=
  ∀ (T : Copsh A) (g : ∀ i : I, CopshHom (F i) T),
    ∃! h : CopshHom S T, ∀ i : I, CopshHom.comp (ι i) h = g i

/-- Universal property of a coequalizer in `A^<`. -/
def IsCopshCoequalizer {A : SmallCat.{u}} {F G : Copsh A}
    (φ ψ : CopshHom F G) (Q : Copsh A) (q : CopshHom G Q) : Prop :=
  CopshHom.comp φ q = CopshHom.comp ψ q ∧
  ∀ (T : Copsh A) (h : CopshHom G T),
    CopshHom.comp φ h = CopshHom.comp ψ h →
    ∃! u : CopshHom Q T, CopshHom.comp q u = h

/-- A functor `L : A^< → B^<` is cocontinuous if it preserves all small coproducts and all
coequalizers (hence all small colimits). -/
def IsCocontinuous {A B : SmallCat.{u}} (L : CopshFunctor A B) : Prop :=
  (∀ (I : Type u) (F : I → Copsh A) (S : Copsh A) (ι : ∀ i : I, CopshHom (F i) S),
    IsCopshCoproduct F S ι →
    IsCopshCoproduct (fun i => L.obj (F i)) (L.obj S) (fun i => L.map (ι i))) ∧
  (∀ (F G : Copsh A) (φ ψ : CopshHom F G) (Q : Copsh A) (q : CopshHom G Q),
    IsCopshCoequalizer φ ψ Q q →
    IsCopshCoequalizer (L.map φ) (L.map ψ) (L.obj Q) (L.map q))

/-- Profunctor composition `(Q ⊗_B P)(a, c) = ∫^b Q(b, c) × P(a, b)` as a quotient. -/
inductive ProfCompRel {A B C : SmallCat.{u}}
    (Q : Profunctor B C) (P : Profunctor A B) (a : A.Obj) (c : C.Obj) :
    (Σ b : B.Obj, Q.obj b c × P.obj a b) → (Σ b : B.Obj, Q.obj b c × P.obj a b) → Prop
  | step {b b' : B.Obj} (g : B.Hom b b') (q : Q.obj b' c) (p : P.obj a b) :
      ProfCompRel Q P a c ⟨b, Q.lmap g q, p⟩ ⟨b', q, P.rmap g p⟩

/-- Composition `Q ⊗_B P : A ↛ C` of profunctors `P : A ↛ B` and `Q : B ↛ C`. -/
def profComp {A B C : SmallCat.{u}} (Q : Profunctor B C) (P : Profunctor A B) :
    Profunctor A C where
  obj a c := Quot (ProfCompRel Q P a c)
  lmap f := Quot.lift (fun ⟨b, q, p⟩ => Quot.mk _ ⟨b, q, P.lmap f p⟩) (by
    intro _ _ h
    cases h with
    | step g q p =>
      dsimp only
      rw [P.lr_comm]
      exact Quot.sound (ProfCompRel.step g q (P.lmap f p)))
  rmap h := Quot.lift (fun ⟨b, q, p⟩ => Quot.mk _ ⟨b, Q.rmap h q, p⟩) (by
    intro _ _ hr
    cases hr with
    | step g q p =>
      dsimp only
      rw [← Q.lr_comm]
      exact Quot.sound (ProfCompRel.step g (Q.rmap h q) p))
  lmap_id a c x := by
    refine Quot.inductionOn x ?_
    rintro ⟨b, q, p⟩
    change Quot.mk (ProfCompRel Q P a c) ⟨b, q, P.lmap (A.id a) p⟩ =
      Quot.mk (ProfCompRel Q P a c) ⟨b, q, p⟩
    rw [P.lmap_id]
  lmap_comp f g x := by
    refine Quot.inductionOn x ?_
    rintro ⟨b, q, p⟩
    change Quot.mk (ProfCompRel Q P _ _) ⟨b, q, P.lmap (A.comp f g) p⟩ =
      Quot.mk (ProfCompRel Q P _ _) ⟨b, q, P.lmap f (P.lmap g p)⟩
    rw [P.lmap_comp]
  rmap_id a c x := by
    refine Quot.inductionOn x ?_
    rintro ⟨b, q, p⟩
    change Quot.mk (ProfCompRel Q P a c) ⟨b, Q.rmap (C.id c) q, p⟩ =
      Quot.mk (ProfCompRel Q P a c) ⟨b, q, p⟩
    rw [Q.rmap_id]
  rmap_comp f g x := by
    refine Quot.inductionOn x ?_
    rintro ⟨b, q, p⟩
    change Quot.mk (ProfCompRel Q P _ _) ⟨b, Q.rmap (C.comp f g) q, p⟩ =
      Quot.mk (ProfCompRel Q P _ _) ⟨b, Q.rmap g (Q.rmap f q), p⟩
    rw [Q.rmap_comp]
  lr_comm f g x := by
    refine Quot.inductionOn x ?_
    rintro ⟨b, q, p⟩
    rfl

/-- Evaluation of a functor `L : A^< → B^<` along the contravariant Yoneda embedding `h^-`. -/
def evalYonedaSet {A B : SmallCat.{u}} (L : CopshFunctor A B) : Profunctor A B where
  obj a b := (L.obj (yonedaCopsh A a)).obj b
  lmap f x := (L.map (yonedaCopshMap f)).app _ x
  rmap g x := (L.obj (yonedaCopsh A _)).map g x
  lmap_id a b x := by
    have hid : yonedaCopshMap (A.id a) = CopshHom.id (yonedaCopsh A a) := by
      simp only [yonedaCopshMap, CopshHom.id]
      congr 1; funext a' g; exact A.id_comp g
    rw [hid, L.map_id]; rfl
  lmap_comp f g x := by
    have hcomp : yonedaCopshMap (A.comp f g) =
        CopshHom.comp (yonedaCopshMap g) (yonedaCopshMap f) := by
      simp only [yonedaCopshMap, CopshHom.comp]
      congr 1; funext a' h; exact A.comp_assoc f g h
    rw [hcomp, L.map_comp]; rfl
  rmap_id a b x := (L.obj (yonedaCopsh A a)).map_id b x
  rmap_comp f g x := (L.obj (yonedaCopsh A _)).map_comp f g x
  lr_comm f g x := (L.map (yonedaCopshMap f)).naturality g x

/-- Predicate that `L : A^< → B^<` is the left Kan extension of `P : A ↛ B` along `h^-`. -/
def IsLeftKanOf {A B : SmallCat.{u}} (P : Profunctor A B) (L : CopshFunctor A B) : Prop :=
  IsCocontinuous L ∧ Nonempty (ProfIso (evalYonedaSet L) P)

/-! ### Part 2: Obstruction for external cocontinuous functors in the topos `Set × Set` -/

/-- A functor on the Boolean Grothendieck topos `E = Set × Set` (`Type u × Type u`). -/
structure SetProdFunctor where
  obj : (Type u × Type u) → (Type u × Type u)
  map : ∀ {X Y : Type u × Type u},
    (X.1 → Y.1) × (X.2 → Y.2) → ((obj X).1 → (obj Y).1) × ((obj X).2 → (obj Y).2)
  map_id : ∀ X : Type u × Type u,
    map (X := X) (Y := X) (fun (x : X.1) => x, fun (y : X.2) => y) =
      (fun (x : (obj X).1) => x, fun (y : (obj X).2) => y)
  map_comp : ∀ {X Y Z : Type u × Type u}
    (f : (X.1 → Y.1) × (X.2 → Y.2)) (g : (Y.1 → Z.1) × (Y.2 → Z.2)),
    map (g.1 ∘ f.1, g.2 ∘ f.2) = ((map g).1 ∘ (map f).1, (map g).2 ∘ (map f).2)

/-- Natural isomorphism between endofunctors on `Set × Set`. -/
structure SetProdNatIso (F G : SetProdFunctor.{u}) where
  hom : ∀ X : Type u × Type u, ((F.obj X).1 → (G.obj X).1) × ((F.obj X).2 → (G.obj X).2)
  inv : ∀ X : Type u × Type u, ((G.obj X).1 → (F.obj X).1) × ((G.obj X).2 → (F.obj X).2)
  hom_inv : ∀ X : Type u × Type u, ((inv X).1 ∘ (hom X).1 = fun x => x) ∧ ((inv X).2 ∘ (hom X).2 = fun x => x)
  inv_hom : ∀ X : Type u × Type u, ((hom X).1 ∘ (inv X).1 = fun x => x) ∧ ((hom X).2 ∘ (inv X).2 = fun x => x)
  naturality : ∀ {X Y : Type u × Type u} (f : (X.1 → Y.1) × (X.2 → Y.2)),
    ((hom Y).1 ∘ (F.map f).1 = (G.map f).1 ∘ (hom X).1) ∧
    ((hom Y).2 ∘ (F.map f).2 = (G.map f).2 ∘ (hom X).2)

/-- An endofunctor `F` on `Set × Set` is externally cocontinuous if it has a right adjoint
(equivalently preserves all small colimits in `Set × Set`). -/
def IsSetProdLeftAdjoint (F : SetProdFunctor.{u}) : Prop :=
  ∃ (R : SetProdFunctor.{u}),
    ∀ (X Y : Type u × Type u),
      Nonempty ((((F.obj X).1 → Y.1) × ((F.obj X).2 → Y.2)) ≃
        ((X.1 → (R.obj Y).1) × (X.2 → (R.obj Y).2)))

/-- The product functor `(P_0 × -, P_1 × -)` induced by an internal profunctor
`P = (P_0, P_1) ∈ (Set × Set)^{1^op × 1}`. -/
def setProdTensor (P : Type u × Type u) : SetProdFunctor.{u} where
  obj X := (P.1 × X.1, P.2 × X.2)
  map f := (fun (p, x) => (p, f.1 x), fun (p, x) => (p, f.2 x))
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Part 3: General internal categories and `E`-indexed cocontinuous functors in a base category -/

/-- A category `E` with chosen pullbacks and pullback-stable coequalizers (satisfied by every
elementary topos and every Grothendieck topos). -/
structure BaseCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  -- Chosen pullbacks
  pb : ∀ {X Y Z : Obj}, Hom X Z → Hom Y Z → Obj
  pbFst : ∀ {X Y Z : Obj} (f : Hom X Z) (g : Hom Y Z), Hom (pb f g) X
  pbSnd : ∀ {X Y Z : Obj} (f : Hom X Z) (g : Hom Y Z), Hom (pb f g) Y
  pbComm : ∀ {X Y Z : Obj} (f : Hom X Z) (g : Hom Y Z),
    comp (pbFst f g) f = comp (pbSnd f g) g
  pbLift : ∀ {W X Y Z : Obj} {f : Hom X Z} {g : Hom Y Z}
    (h₁ : Hom W X) (h₂ : Hom W Y), comp h₁ f = comp h₂ g → Hom W (pb f g)
  pbLift_fst : ∀ {W X Y Z : Obj} {f : Hom X Z} {g : Hom Y Z}
    (h₁ : Hom W X) (h₂ : Hom W Y) (w : comp h₁ f = comp h₂ g),
    comp (pbLift h₁ h₂ w) (pbFst f g) = h₁
  pbLift_snd : ∀ {W X Y Z : Obj} {f : Hom X Z} {g : Hom Y Z}
    (h₁ : Hom W X) (h₂ : Hom W Y) (w : comp h₁ f = comp h₂ g),
    comp (pbLift h₁ h₂ w) (pbSnd f g) = h₂
  pb_ext : ∀ {W X Y Z : Obj} {f : Hom X Z} {g : Hom Y Z}
    (k₁ k₂ : Hom W (pb f g)),
    comp k₁ (pbFst f g) = comp k₂ (pbFst f g) →
    comp k₁ (pbSnd f g) = comp k₂ (pbSnd f g) → k₁ = k₂
  -- Chosen coequalizers
  coeq : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Obj
  coeqPi : ∀ {X Y : Obj} (f g : Hom X Y), Hom Y (coeq f g)
  coeqComm : ∀ {X Y : Obj} (f g : Hom X Y), comp f (coeqPi f g) = comp g (coeqPi f g)
  coeqDesc : ∀ {X Y Z : Obj} {f g : Hom X Y} (h : Hom Y Z),
    comp f h = comp g h → Hom (coeq f g) Z
  coeqPi_desc : ∀ {X Y Z : Obj} {f g : Hom X Y} (h : Hom Y Z) (w : comp f h = comp g h),
    comp (coeqPi f g) (coeqDesc h w) = h
  coeq_ext : ∀ {X Y Z : Obj} {f g : Hom X Y} (k₁ k₂ : Hom (coeq f g) Z),
    comp (coeqPi f g) k₁ = comp (coeqPi f g) k₂ → k₁ = k₂
  -- Pullback stability of coequalizers (universal coequalizers)
  coeq_stable : ∀ {X Y Q Z W : Obj} (f g : Hom X Y) (q : Hom Y Q) (h : Hom Q Z) (u : Hom W Z)
    (hfg : comp f q = comp g q),
    (∀ (T : Obj) (k : Hom Y T), comp f k = comp g k → ∃! r : Hom Q T, comp q r = k) →
    let q' : Hom (pb u (comp q h)) (pb u h) :=
      pbLift (pbFst u (comp q h)) (comp (pbSnd u (comp q h)) q)
        (by rw [pbComm, comp_assoc])
    let f' : Hom (pb u (comp f (comp q h))) (pb u (comp q h)) :=
      pbLift (pbFst u (comp f (comp q h))) (comp (pbSnd u (comp f (comp q h))) f)
        (by rw [pbComm, comp_assoc])
    let g' : Hom (pb u (comp f (comp q h))) (pb u (comp q h)) :=
      pbLift (pbFst u (comp f (comp q h))) (comp (pbSnd u (comp f (comp q h))) g)
        (by rw [pbComm, comp_assoc, ← comp_assoc f q h, hfg, comp_assoc])
    ∀ (T : Obj) (k : Hom (pb u (comp q h)) T),
      comp f' k = comp g' k → ∃! r : Hom (pb u h) T, comp q' r = k

/-- An internal category `A` in `E`. -/
structure InternalCat (E : BaseCat.{u}) where
  obj : E.Obj
  mor : E.Obj
  dom : E.Hom mor obj
  cod : E.Hom mor obj
  id : E.Hom obj mor
  comp : E.Hom (E.pb dom cod) mor
  id_dom : E.comp id dom = E.id obj
  id_cod : E.comp id cod = E.id obj
  comp_dom : E.comp comp dom = E.comp (E.pbSnd dom cod) dom
  comp_cod : E.comp comp cod = E.comp (E.pbFst dom cod) cod
  id_comp : E.comp (E.pbLift (E.comp cod id) (E.id mor)
      (by rw [E.comp_assoc, id_dom, E.comp_id, E.id_comp])) comp = E.id mor
  comp_id : E.comp (E.pbLift (E.id mor) (E.comp dom id)
      (by rw [E.comp_assoc, id_cod, E.comp_id, E.id_comp])) comp = E.id mor
  comp_assoc :
    E.comp
      (E.pbLift
        (E.pbFst dom (E.comp (E.pbFst dom cod) cod))
        (E.comp (E.pbSnd dom (E.comp (E.pbFst dom cod) cod)) comp)
        (by rw [E.comp_assoc, comp_cod, ← E.pbComm]))
      comp =
    E.comp
      (E.pbLift
        (E.comp
          (E.pbLift
            (E.pbFst dom (E.comp (E.pbFst dom cod) cod))
            (E.comp (E.pbSnd dom (E.comp (E.pbFst dom cod) cod)) (E.pbFst dom cod))
            (by rw [E.comp_assoc, ← E.pbComm]))
          comp)
        (E.comp (E.pbSnd dom (E.comp (E.pbFst dom cod) cod)) (E.pbSnd dom cod))
        (by rw [E.comp_assoc, comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc]))
      comp

/-- An internal copresheaf `F ∈ E^A` on an internal category `A` in `E`. -/
structure InternalCopsh (E : BaseCat.{u}) (A : InternalCat E) where
  val : E.Obj
  proj : E.Hom val A.obj
  act : E.Hom (E.pb A.dom proj) val
  act_proj : E.comp act proj = E.comp (E.pbFst A.dom proj) A.cod
  act_id : E.comp (E.pbLift (E.comp proj A.id) (E.id val)
      (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp])) act = E.id val
  act_comp :
    E.comp
      (E.pbLift
        (E.pbFst A.dom (E.comp (E.pbFst A.dom proj) A.cod))
        (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj) A.cod)) act)
        (by rw [E.comp_assoc, act_proj, ← E.pbComm]))
      act =
    E.comp
      (E.pbLift
        (E.comp
          (E.pbLift
            (E.pbFst A.dom (E.comp (E.pbFst A.dom proj) A.cod))
            (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj) A.cod)) (E.pbFst A.dom proj))
            (by rw [E.comp_assoc, ← E.pbComm]))
          A.comp)
        (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj) A.cod)) (E.pbSnd A.dom proj))
        (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc]))
      act

/-- A morphism of internal copresheaves on `A`. -/
structure InternalCopshHom {E : BaseCat.{u}} {A : InternalCat E}
    (F G : InternalCopsh E A) where
  hom : E.Hom F.val G.val
  proj_comm : E.comp hom G.proj = F.proj
  act_comm :
    E.comp F.act hom =
    E.comp (E.pbLift (E.pbFst A.dom F.proj) (E.comp (E.pbSnd A.dom F.proj) hom)
      (by rw [E.comp_assoc, proj_comm, E.pbComm])) G.act

/-- An internal profunctor `P ∈ E^{A^op × B}` from `A` to `B` in `E`. -/
structure InternalProf (E : BaseCat.{u}) (A B : InternalCat E) where
  val : E.Obj
  s : E.Hom val A.obj
  t : E.Hom val B.obj
  ract : E.Hom (E.pb s A.cod) val
  lact : E.Hom (E.pb B.dom t) val
  ract_s : E.comp ract s = E.comp (E.pbSnd s A.cod) A.dom
  ract_t : E.comp ract t = E.comp (E.pbFst s A.cod) t
  lact_s : E.comp lact s = E.comp (E.pbSnd B.dom t) s
  lact_t : E.comp lact t = E.comp (E.pbFst B.dom t) B.cod
  ract_id : E.comp (E.pbLift (E.id val) (E.comp s A.id)
      (by rw [E.comp_assoc, A.id_cod, E.comp_id, E.id_comp])) ract = E.id val
  ract_comp :
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd s A.cod) A.dom) A.cod) ract)
        (E.pbSnd (E.comp (E.pbSnd s A.cod) A.dom) A.cod)
        (by rw [E.comp_assoc, ract_s, E.pbComm]))
      ract =
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd s A.cod) A.dom) A.cod) (E.pbFst s A.cod))
        (E.comp
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd s A.cod) A.dom) A.cod) (E.pbSnd s A.cod))
            (E.pbSnd (E.comp (E.pbSnd s A.cod) A.dom) A.cod)
            (by rw [E.comp_assoc, E.pbComm]))
          A.comp)
        (by rw [E.comp_assoc, E.comp_assoc, A.comp_cod, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm]))
      ract
  lact_id : E.comp (E.pbLift (E.comp t B.id) (E.id val)
      (by rw [E.comp_assoc, B.id_dom, E.comp_id, E.id_comp])) lact = E.id val
  lact_comp :
    E.comp
      (E.pbLift
        (E.pbFst B.dom (E.comp (E.pbFst B.dom t) B.cod))
        (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom t) B.cod)) lact)
        (by rw [E.comp_assoc, lact_t, ← E.pbComm]))
      lact =
    E.comp
      (E.pbLift
        (E.comp
          (E.pbLift
            (E.pbFst B.dom (E.comp (E.pbFst B.dom t) B.cod))
            (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom t) B.cod)) (E.pbFst B.dom t))
            (by rw [E.comp_assoc, ← E.pbComm]))
          B.comp)
        (E.comp (E.pbSnd B.dom (E.comp (E.pbFst B.dom t) B.cod)) (E.pbSnd B.dom t))
        (by rw [E.comp_assoc, B.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc]))
      lact
  lr_comm :
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd B.dom t) s) A.cod) lact)
        (E.pbSnd (E.comp (E.pbSnd B.dom t) s) A.cod)
        (by rw [E.comp_assoc, lact_s, E.pbComm]))
      ract =
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd B.dom t) s) A.cod) (E.pbFst B.dom t))
        (E.comp
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd B.dom t) s) A.cod) (E.pbSnd B.dom t))
            (E.pbSnd (E.comp (E.pbSnd B.dom t) s) A.cod)
            (by rw [E.comp_assoc, E.pbComm]))
          ract)
        (by rw [E.comp_assoc, E.comp_assoc, ract_t, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm]))
      lact

/-- A morphism of internal profunctors `P → Q` in `E^{A^op × B}`. -/
structure InternalProfHom {E : BaseCat.{u}} {A B : InternalCat E}
    (P Q : InternalProf E A B) where
  hom : E.Hom P.val Q.val
  s_comm : E.comp hom Q.s = P.s
  t_comm : E.comp hom Q.t = P.t
  ract_comm :
    E.comp P.ract hom =
    E.comp (E.pbLift (E.comp (E.pbFst P.s A.cod) hom) (E.pbSnd P.s A.cod)
      (by rw [E.comp_assoc, s_comm, E.pbComm])) Q.ract
  lact_comm :
    E.comp P.lact hom =
    E.comp (E.pbLift (E.pbFst B.dom P.t) (E.comp (E.pbSnd B.dom P.t) hom)
      (by rw [E.comp_assoc, t_comm, E.pbComm])) Q.lact

/-- Isomorphism of internal profunctors in `E^{A^op × B}`. -/
structure InternalProfIso {E : BaseCat.{u}} {A B : InternalCat E}
    (P Q : InternalProf E A B) where
  hom : InternalProfHom P Q
  inv : InternalProfHom Q P
  hom_inv_id : E.comp hom.hom inv.hom = E.id P.val
  inv_hom_id : E.comp inv.hom hom.hom = E.id Q.val

/-- An internal `A^op`-diagram in `E^B`, i.e., an object of `(E^B)^{B^*(A^op)}`:
an internal copresheaf `G ∈ E^B` equipped with a `B`-invariant map `s : G → A_0` and a
`B`-equivariant right `A`-action. -/
structure InternalOpDiagramInCopsh (E : BaseCat.{u}) (A B : InternalCat E) where
  copsh : InternalCopsh E B
  s : E.Hom copsh.val A.obj
  s_inv : E.comp copsh.act s = E.comp (E.pbSnd B.dom copsh.proj) s
  ract : E.Hom (E.pb s A.cod) copsh.val
  ract_s : E.comp ract s = E.comp (E.pbSnd s A.cod) A.dom
  ract_proj : E.comp ract copsh.proj = E.comp (E.pbFst s A.cod) copsh.proj
  ract_id : E.comp (E.pbLift (E.id copsh.val) (E.comp s A.id)
      (by rw [E.comp_assoc, A.id_cod, E.comp_id, E.id_comp])) ract = E.id copsh.val
  ract_comp :
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd s A.cod) A.dom) A.cod) ract)
        (E.pbSnd (E.comp (E.pbSnd s A.cod) A.dom) A.cod)
        (by rw [E.comp_assoc, ract_s, E.pbComm]))
      ract =
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd s A.cod) A.dom) A.cod) (E.pbFst s A.cod))
        (E.comp
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd s A.cod) A.dom) A.cod) (E.pbSnd s A.cod))
            (E.pbSnd (E.comp (E.pbSnd s A.cod) A.dom) A.cod)
            (by rw [E.comp_assoc, E.pbComm]))
          A.comp)
        (by rw [E.comp_assoc, E.comp_assoc, A.comp_cod, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm]))
      ract
  ract_equiv :
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd B.dom copsh.proj) s) A.cod) copsh.act)
        (E.pbSnd (E.comp (E.pbSnd B.dom copsh.proj) s) A.cod)
        (by rw [E.comp_assoc, s_inv, E.pbComm]))
      ract =
    E.comp
      (E.pbLift
        (E.comp (E.pbFst (E.comp (E.pbSnd B.dom copsh.proj) s) A.cod) (E.pbFst B.dom copsh.proj))
        (E.comp
          (E.pbLift
            (E.comp (E.pbFst (E.comp (E.pbSnd B.dom copsh.proj) s) A.cod)
              (E.pbSnd B.dom copsh.proj))
            (E.pbSnd (E.comp (E.pbSnd B.dom copsh.proj) s) A.cod)
            (by rw [E.comp_assoc, E.pbComm]))
          ract)
        (by rw [E.comp_assoc, E.comp_assoc, ract_proj, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_fst, E.comp_assoc, E.pbComm]))
      copsh.act

/-- Canonical transposition `E^{A^op × B} → (E^B)^{B^*(A^op)}`. -/
def internalProfToOpDiag {E : BaseCat.{u}} {A B : InternalCat E}
    (P : InternalProf E A B) : InternalOpDiagramInCopsh E A B where
  copsh :=
    { val := P.val
      proj := P.t
      act := P.lact
      act_proj := P.lact_t
      act_id := P.lact_id
      act_comp := P.lact_comp }
  s := P.s
  s_inv := P.lact_s
  ract := P.ract
  ract_s := P.ract_s
  ract_proj := P.ract_t
  ract_id := P.ract_id
  ract_comp := P.ract_comp
  ract_equiv := P.lr_comm

/-- An object of the `E`-indexed category `(E^A)(I) = (E/I)^{I^* A}` at stage `I : E.Obj`:
an internal copresheaf `F ∈ E^A` equipped with an `A`-invariant map `idx : F.val → I`. -/
structure IndexedCopsh (E : BaseCat.{u}) (A : InternalCat E) (I : E.Obj) where
  copsh : InternalCopsh E A
  idx : E.Hom copsh.val I
  idx_act : E.comp copsh.act idx = E.comp (E.pbSnd A.dom copsh.proj) idx

/-- A morphism in the fiber `(E^A)(I)`. -/
structure IndexedCopshHom {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (F G : IndexedCopsh E A I) where
  toCopshHom : InternalCopshHom F.copsh G.copsh
  idx_comm : E.comp toCopshHom.hom G.idx = F.idx

/-- Identity morphism in `(E^A)(I)`. -/
def IndexedCopshHom.id {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (F : IndexedCopsh E A I) : IndexedCopshHom F F where
  toCopshHom :=
    { hom := E.id F.copsh.val
      proj_comm := E.id_comp F.copsh.proj
      act_comm := by
        rw [E.comp_id]
        have hlift : E.pbLift (E.pbFst A.dom F.copsh.proj)
            (E.comp (E.pbSnd A.dom F.copsh.proj) (E.id F.copsh.val))
            (by rw [E.comp_assoc, E.id_comp, E.pbComm]) = E.id _ := by
          apply E.pb_ext
          · rw [E.pbLift_fst, E.id_comp]
          · rw [E.pbLift_snd, E.comp_id, E.id_comp]
        rw [hlift, E.id_comp] }
  idx_comm := E.id_comp F.idx

/-- Composition of morphisms in `(E^A)(I)`. -/
def IndexedCopshHom.comp {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    {F G H : IndexedCopsh E A I}
    (φ : IndexedCopshHom F G) (ψ : IndexedCopshHom G H) : IndexedCopshHom F H where
  toCopshHom :=
    { hom := E.comp φ.toCopshHom.hom ψ.toCopshHom.hom
      proj_comm := by rw [E.comp_assoc, ψ.toCopshHom.proj_comm, φ.toCopshHom.proj_comm]
      act_comm := by
        rw [← E.comp_assoc, φ.toCopshHom.act_comm, E.comp_assoc, ψ.toCopshHom.act_comm,
          ← E.comp_assoc]
        congr 1
        apply E.pb_ext
        · rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst, E.pbLift_fst]
        · rw [E.comp_assoc, E.pbLift_snd, ← E.comp_assoc, E.pbLift_snd, E.pbLift_snd,
            E.comp_assoc] }
  idx_comm := by rw [E.comp_assoc, ψ.idx_comm, φ.idx_comm]

/-- Isomorphism in the fiber `(E^A)(I)`. -/
structure IndexedCopshIso {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    (F G : IndexedCopsh E A I) where
  hom : IndexedCopshHom F G
  inv : IndexedCopshHom G F
  hom_inv_id : E.comp hom.toCopshHom.hom inv.toCopshHom.hom = E.id F.copsh.val
  inv_hom_id : E.comp inv.toCopshHom.hom hom.toCopshHom.hom = E.id G.copsh.val

/-- Internal coproduct functor `Σ_u : (E^A)(I) → (E^A)(J)` along `u : I → J`. -/
abbrev indexedSigma {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    (u : E.Hom I J) (F : IndexedCopsh E A I) : IndexedCopsh E A J where
  copsh := F.copsh
  idx := E.comp F.idx u
  idx_act := by rw [← E.comp_assoc, F.idx_act, E.comp_assoc]

/-- Action of `Σ_u` on morphisms. -/
def indexedSigmaMap {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    (u : E.Hom I J) {F G : IndexedCopsh E A I} (φ : IndexedCopshHom F G) :
    IndexedCopshHom (indexedSigma u F) (indexedSigma u G) where
  toCopshHom := φ.toCopshHom
  idx_comm := by rw [← E.comp_assoc, φ.idx_comm]

/-- Pullback reindexing functor `u^* : (E^A)(J) → (E^A)(I)` along `u : I → J`. -/
abbrev indexedReindex {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    (u : E.Hom I J) (G : IndexedCopsh E A J) : IndexedCopsh E A I :=
  let proj' : E.Hom (E.pb u G.idx) A.obj := E.comp (E.pbSnd u G.idx) G.copsh.proj
  let toG : E.Hom (E.pb A.dom proj') (E.pb A.dom G.copsh.proj) :=
    E.pbLift (E.pbFst A.dom proj') (E.comp (E.pbSnd A.dom proj') (E.pbSnd u G.idx))
      (by rw [E.comp_assoc, E.pbComm])
  let act' : E.Hom (E.pb A.dom proj') (E.pb u G.idx) :=
    E.pbLift
      (E.comp (E.pbSnd A.dom proj') (E.pbFst u G.idx))
      (E.comp toG G.copsh.act)
      (by
        dsimp only [toG]
        rw [E.comp_assoc, E.comp_assoc, G.idx_act, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd,
          E.comp_assoc, ← E.pbComm u G.idx])
  have hact_proj : E.comp act' proj' = E.comp (E.pbFst A.dom proj') A.cod := by
    dsimp only [act', proj', toG]
    rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, G.copsh.act_proj, ← E.comp_assoc, E.pbLift_fst]
  have hact_id : E.comp (E.pbLift (E.comp proj' A.id) (E.id (E.pb u G.idx))
      (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp])) act' = E.id (E.pb u G.idx) := by
    dsimp only [act', proj', toG]
    apply E.pb_ext
    · rw [E.comp_assoc, E.pbLift_fst, ← E.comp_assoc, E.pbLift_snd, E.id_comp]
    · rw [E.comp_assoc, E.pbLift_snd, ← E.comp_assoc]
      have h : E.comp (E.pbLift (E.comp (E.comp (E.pbSnd u G.idx) G.copsh.proj) A.id) (E.id (E.pb u G.idx))
          (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp]))
          (E.pbLift (E.pbFst A.dom (E.comp (E.pbSnd u G.idx) G.copsh.proj))
            (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd u G.idx) G.copsh.proj)) (E.pbSnd u G.idx))
            (by rw [E.comp_assoc, E.pbComm])) =
          E.comp (E.pbSnd u G.idx) (E.pbLift (E.comp G.copsh.proj A.id) (E.id G.copsh.val)
            (by rw [E.comp_assoc, A.id_dom, E.comp_id, E.id_comp])) := by
        apply E.pb_ext
        · rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst, E.comp_assoc, E.comp_assoc, E.pbLift_fst]
        · rw [E.comp_assoc, E.pbLift_snd, ← E.comp_assoc, E.pbLift_snd, E.id_comp,
            E.comp_assoc, E.pbLift_snd, E.comp_id]
      rw [h, E.comp_assoc, G.copsh.act_id, E.comp_id, E.id_comp]
  have hact_comp :
      E.comp
        (E.pbLift
          (E.pbFst A.dom (E.comp (E.pbFst A.dom proj') A.cod))
          (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj') A.cod)) act')
          (by rw [E.comp_assoc, hact_proj, ← E.pbComm]))
        act' =
      E.comp
        (E.pbLift
          (E.comp
            (E.pbLift
              (E.pbFst A.dom (E.comp (E.pbFst A.dom proj') A.cod))
              (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj') A.cod)) (E.pbFst A.dom proj'))
              (by rw [E.comp_assoc, ← E.pbComm]))
            A.comp)
          (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom proj') A.cod)) (E.pbSnd A.dom proj'))
          (by rw [E.comp_assoc, A.comp_dom, ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbComm, E.comp_assoc]))
        act' := by
    let p2 := E.pb A.dom (E.comp (E.pbFst A.dom proj') A.cod)
    let f2 : E.Hom p2 A.mor := E.pbFst A.dom (E.comp (E.pbFst A.dom proj') A.cod)
    let s2 : E.Hom p2 (E.pb A.dom proj') := E.pbSnd A.dom (E.comp (E.pbFst A.dom proj') A.cod)
    apply E.pb_ext
    · dsimp only [act']
      rw [E.comp_assoc, E.pbLift_fst, ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _),
        E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
      rw [E.comp_assoc, E.pbLift_fst, ← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _),
        E.pbLift_snd, E.comp_assoc]
    · dsimp only [act']
      simp only [E.comp_assoc, E.pbLift_snd]
      simp only [← E.comp_assoc]
      let lift2 : E.Hom p2 (E.pb A.dom (E.comp (E.pbFst A.dom G.copsh.proj) A.cod)) :=
        E.pbLift f2 (E.comp s2 toG)
          (by rw [E.comp_assoc, ← E.comp_assoc toG (E.pbFst A.dom G.copsh.proj), E.pbLift_fst,
            ← E.pbComm])
      have hL : E.comp (E.pbLift f2 (E.comp s2 act') (by rw [E.comp_assoc, hact_proj, ← E.pbComm]))
          toG =
          E.comp lift2 (E.pbLift (E.pbFst A.dom (E.comp (E.pbFst A.dom G.copsh.proj) A.cod))
            (E.comp (E.pbSnd A.dom (E.comp (E.pbFst A.dom G.copsh.proj) A.cod)) G.copsh.act)
            (by rw [E.comp_assoc, G.copsh.act_proj, ← E.pbComm])) := by
        apply E.pb_ext
        · rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst, E.comp_assoc, E.pbLift_fst, E.pbLift_fst]
        · simp only [E.comp_assoc, E.pbLift_snd, lift2, toG]
          calc
            E.comp (E.pbLift f2 (E.comp s2 act') _) (E.comp (E.pbSnd A.dom proj') (E.pbSnd u G.idx))
              = E.comp (E.comp (E.pbLift f2 (E.comp s2 act') _) (E.pbSnd A.dom proj')) (E.pbSnd u G.idx) := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp s2 act') (E.pbSnd u G.idx) := by rw [E.pbLift_snd]
            _ = E.comp s2 (E.comp act' (E.pbSnd u G.idx)) := E.comp_assoc _ _ _
            _ = E.comp s2 (E.comp toG G.copsh.act) := by rw [E.pbLift_snd]
            _ = E.comp (E.comp s2 toG) G.copsh.act := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbLift f2 (E.comp s2 toG) _) (E.pbSnd _ _)) G.copsh.act := by rw [E.pbLift_snd]
            _ = E.comp (E.pbLift f2 (E.comp s2 toG) _) (E.comp (E.pbSnd _ _) G.copsh.act) := E.comp_assoc _ _ _
      rw [hL, E.comp_assoc, G.copsh.act_comp, ← E.comp_assoc]
      congr 1
      apply E.pb_ext
      · simp only [E.comp_assoc, E.pbLift_fst, lift2, toG]
        rw [← E.comp_assoc (E.pbLift f2 (E.comp s2 toG) _) (E.pbLift _ _ _)]
        congr 1
        apply E.pb_ext
        · simp only [E.comp_assoc, E.pbLift_fst]; rfl
        · simp only [E.comp_assoc, E.pbLift_snd]
          rw [← E.comp_assoc (E.pbLift f2 (E.comp s2 toG) _) (E.pbSnd _ _), E.pbLift_snd,
            E.comp_assoc, E.pbLift_fst]
      · simp only [E.comp_assoc, E.pbLift_snd, lift2, toG]
        rw [← E.comp_assoc (E.pbLift f2 (E.comp s2 toG) _) (E.pbSnd _ _), E.pbLift_snd,
          E.comp_assoc, E.pbLift_snd, ← E.comp_assoc]
        symm
        calc
          E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.dom proj') (E.pbSnd u G.idx))
            = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd A.dom proj')) (E.pbSnd u G.idx) := (E.comp_assoc _ _ _).symm
          _ = E.comp (E.comp s2 (E.pbSnd A.dom proj')) (E.pbSnd u G.idx) := by rw [E.pbLift_snd]
  { copsh :=
      { val := E.pb u G.idx
        proj := proj'
        act := act'
        act_proj := hact_proj
        act_id := hact_id
        act_comp := hact_comp }
    idx := E.pbFst u G.idx
    idx_act := E.pbLift_fst _ _ _ }

/-- Action of `u^*` on morphisms in `(E^A)(J)`. -/
def indexedReindexMap {E : BaseCat.{u}} {A : InternalCat E} {I J : E.Obj}
    (u : E.Hom I J) {F G : IndexedCopsh E A J} (φ : IndexedCopshHom F G) :
    IndexedCopshHom (indexedReindex u F) (indexedReindex u G) where
  toCopshHom :=
    { hom := E.pbLift (E.pbFst u F.idx) (E.comp (E.pbSnd u F.idx) φ.toCopshHom.hom)
        (by rw [E.comp_assoc, φ.idx_comm, E.pbComm])
      proj_comm := by
        show E.comp (E.pbLift (E.pbFst u F.idx) (E.comp (E.pbSnd u F.idx) φ.toCopshHom.hom) _)
            (E.comp (E.pbSnd u G.idx) G.copsh.proj) = E.comp (E.pbSnd u F.idx) F.copsh.proj
        rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, φ.toCopshHom.proj_comm]
      act_comm := by
        apply E.pb_ext
        · rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst, E.comp_assoc, E.pbLift_fst,
            ← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbLift_fst]
        · simp only [indexedReindex, E.comp_assoc, E.pbLift_snd]
          calc
            E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd u F.idx) φ.toCopshHom.hom)
              = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd u F.idx)) φ.toCopshHom.hom := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbLift _ _ _) F.copsh.act) φ.toCopshHom.hom := by rw [E.pbLift_snd]
            _ = E.comp (E.pbLift _ _ _) (E.comp F.copsh.act φ.toCopshHom.hom) := E.comp_assoc _ _ _
            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := by rw [φ.toCopshHom.act_comm]
            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := (E.comp_assoc _ _ _).symm
            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := by
                  congr 1
                  apply E.pb_ext
                  · simp only [E.comp_assoc, E.pbLift_fst]
                  · simp only [E.comp_assoc, E.pbLift_snd]
                    symm
                    calc
                      E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd _ _) (E.pbSnd u G.idx))
                        = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd _ _)) (E.pbSnd u G.idx) := (E.comp_assoc _ _ _).symm
                      _ = E.comp (E.comp (E.pbSnd _ _) (E.pbLift _ _ _)) (E.pbSnd u G.idx) := by rw [E.pbLift_snd]
                      _ = E.comp (E.pbSnd _ _) (E.comp (E.pbLift _ _ _) (E.pbSnd u G.idx)) := E.comp_assoc _ _ _
                      _ = E.comp (E.pbSnd _ _) (E.comp (E.pbSnd u F.idx) φ.toCopshHom.hom) := by rw [E.pbLift_snd]
                      _ = E.comp (E.comp (E.pbSnd _ _) (E.pbSnd u F.idx)) φ.toCopshHom.hom := (E.comp_assoc _ _ _).symm
                      _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd A.dom F.copsh.proj)) φ.toCopshHom.hom := by rw [E.pbLift_snd]
                      _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.dom F.copsh.proj) φ.toCopshHom.hom) := E.comp_assoc _ _ _
            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := E.comp_assoc _ _ _ }
  idx_comm := E.pbLift_fst _ _ _

/-- Universal property of a fiberwise coequalizer in `(E^A)(I)`. -/
def IsIndexedCoequalizer {E : BaseCat.{u}} {A : InternalCat E} {I : E.Obj}
    {K F Q : IndexedCopsh E A I}
    (φ ψ : IndexedCopshHom K F) (q : IndexedCopshHom F Q) : Prop :=
  IndexedCopshHom.comp φ q = IndexedCopshHom.comp ψ q ∧
  ∀ (T : IndexedCopsh E A I) (h : IndexedCopshHom F T),
    IndexedCopshHom.comp φ h = IndexedCopshHom.comp ψ h →
    ∃! r : IndexedCopshHom Q T, IndexedCopshHom.comp q r = h

/-- An `E`-indexed cocontinuous functor `Φ : E^A → E^B`:
a family of functors `Φ_I : (E^A)(I) → (E^B)(I)` preserving pullback reindexing `u^*`
(pseudofunctorially), internal coproducts `Σ_u`, and fiberwise coequalizers. -/
structure IndexedCoCont (E : BaseCat.{u}) (A B : InternalCat E) where
  obj : ∀ I : E.Obj, IndexedCopsh E A I → IndexedCopsh E B I
  map : ∀ {I : E.Obj} {F G : IndexedCopsh E A I},
    IndexedCopshHom F G → IndexedCopshHom (obj I F) (obj I G)
  map_id : ∀ {I : E.Obj} (F : IndexedCopsh E A I),
    map (IndexedCopshHom.id F) = IndexedCopshHom.id (obj I F)
  map_comp : ∀ {I : E.Obj} {F G H : IndexedCopsh E A I}
    (φ : IndexedCopshHom F G) (ψ : IndexedCopshHom G H),
    map (IndexedCopshHom.comp φ ψ) = IndexedCopshHom.comp (map φ) (map ψ)
  reindexIso : ∀ {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J),
    IndexedCopshIso (obj I (indexedReindex u G)) (indexedReindex u (obj J G))
  reindexIso_nat : ∀ {I J : E.Obj} (u : E.Hom I J) {F G : IndexedCopsh E A J}
    (φ : IndexedCopshHom F G),
    IndexedCopshHom.comp (map (indexedReindexMap u φ)) (reindexIso u G).hom =
    IndexedCopshHom.comp (reindexIso u F).hom (indexedReindexMap u (map φ))
  reindexIso_id : ∀ {I : E.Obj} (F : IndexedCopsh E A I),
    E.comp (reindexIso (E.id I) F).hom.toCopshHom.hom (E.pbSnd (E.id I) (obj I F).idx) =
    (map
      { toCopshHom :=
          { hom := E.pbSnd (E.id I) F.idx
            proj_comm := rfl
            act_comm := by rw [E.pbLift_snd] }
        idx_comm := by rw [← E.pbComm, E.comp_id] }).toCopshHom.hom
  reindexIso_comp : ∀ {I J K : E.Obj} (u : E.Hom I J) (v : E.Hom J K)
    (G : IndexedCopsh E A K),
    let α : IndexedCopshHom (indexedReindex u (indexedReindex v G))
        (indexedReindex (E.comp u v) G) :=
      { toCopshHom :=
          { hom := E.pbLift (E.pbFst u _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx))
              (by rw [E.comp_assoc, ← E.pbComm v G.idx, ← E.comp_assoc, ← E.comp_assoc, E.pbComm u _, E.comp_assoc])
            proj_comm := by
              show E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd (E.comp u v) G.idx) G.copsh.proj) =
                E.comp (E.pbSnd u (indexedReindex v G).idx) (E.comp (E.pbSnd v G.idx) G.copsh.proj)
              rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc]
            act_comm := by
              apply E.pb_ext
              · simp only [indexedReindex, E.comp_assoc, E.pbLift_fst]
                rw [← E.comp_assoc (E.pbLift _ _ _) (E.pbSnd _ _), E.pbLift_snd,
                  E.comp_assoc, E.pbLift_fst]
              · simp only [indexedReindex, E.comp_assoc, E.pbLift_snd]
                calc
                  E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx))
                    = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd u _)) (E.pbSnd v G.idx) := (E.comp_assoc _ _ _).symm
                  _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) (E.pbSnd v G.idx) := by rw [E.pbLift_snd]
                  _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) (E.pbSnd v G.idx)) := E.comp_assoc _ _ _
                  _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := by rw [E.pbLift_snd]
                  _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := (E.comp_assoc _ _ _).symm
                  _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbLift _ _ _)) G.copsh.act := by
                        congr 1
                        apply E.pb_ext
                        · simp only [E.comp_assoc, E.pbLift_fst]
                        · simp only [E.comp_assoc, E.pbLift_snd]
                          symm
                          calc
                            E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd _ _) (E.pbSnd (E.comp u v) G.idx))
                              = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd _ _)) (E.pbSnd (E.comp u v) G.idx) := (E.comp_assoc _ _ _).symm
                            _ = E.comp (E.comp (E.pbSnd _ _) (E.pbLift _ _ _)) (E.pbSnd (E.comp u v) G.idx) := by rw [E.pbLift_snd]
                            _ = E.comp (E.pbSnd _ _) (E.comp (E.pbLift _ _ _) (E.pbSnd (E.comp u v) G.idx)) := E.comp_assoc _ _ _
                            _ = E.comp (E.pbSnd _ _) (E.comp (E.pbSnd u _) (E.pbSnd v G.idx)) := by rw [E.pbLift_snd]
                            _ = E.comp (E.comp (E.pbSnd _ _) (E.pbSnd u _)) (E.pbSnd v G.idx) := (E.comp_assoc _ _ _).symm
                            _ = E.comp (E.comp (E.pbLift _ _ _) (E.pbSnd A.dom (E.comp (E.pbSnd v G.idx) G.copsh.proj))) (E.pbSnd v G.idx) := by rw [E.pbLift_snd]
                            _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd v G.idx) G.copsh.proj)) (E.pbSnd v G.idx)) := E.comp_assoc _ _ _
                  _ = E.comp (E.pbLift _ _ _) (E.comp (E.pbLift _ _ _) G.copsh.act) := E.comp_assoc _ _ _ }
        idx_comm := E.pbLift_fst _ _ _ }
    E.comp
      (E.comp (map α).toCopshHom.hom (reindexIso (E.comp u v) G).hom.toCopshHom.hom)
      (E.pbSnd (E.comp u v) (obj K G).idx) =
    E.comp
      (E.comp (reindexIso u (indexedReindex v G)).hom.toCopshHom.hom
        (indexedReindexMap u (reindexIso v G).hom).toCopshHom.hom)
      (E.comp (E.pbSnd u _) (E.pbSnd v (obj K G).idx))
  sigmaIso : ∀ {I J : E.Obj} (u : E.Hom I J) (F : IndexedCopsh E A I),
    IndexedCopshIso (obj J (indexedSigma u F)) (indexedSigma u (obj I F))
  sigmaIso_nat : ∀ {I J : E.Obj} (u : E.Hom I J) {F G : IndexedCopsh E A I}
    (φ : IndexedCopshHom F G),
    IndexedCopshHom.comp (map (indexedSigmaMap u φ)) (sigmaIso u G).hom =
    IndexedCopshHom.comp (sigmaIso u F).hom (indexedSigmaMap u (map φ))
  sigmaIso_unit : ∀ {I J : E.Obj} (u : E.Hom I J) (F : IndexedCopsh E A I),
    E.comp
      (E.comp (map
        { toCopshHom :=
            { hom := E.pbLift F.idx (E.id F.copsh.val) (E.id_comp _).symm
              proj_comm := by
                show E.comp (E.pbLift F.idx (E.id F.copsh.val) _)
                    (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj) = F.copsh.proj
                rw [← E.comp_assoc, E.pbLift_snd, E.id_comp]
              act_comm := by
                apply E.pb_ext
                · simp only [indexedReindex, E.comp_assoc, E.pbLift_fst]
                  rw [← E.comp_assoc, E.pbLift_snd, E.comp_assoc, E.pbLift_fst, F.idx_act]
                · simp only [indexedReindex, E.comp_assoc, E.pbLift_snd, E.comp_id]
                  rw [← E.comp_assoc]
                  have hid :
                      E.comp
                        (E.pbLift (E.pbFst A.dom F.copsh.proj)
                          (E.comp (E.pbSnd A.dom F.copsh.proj)
                            (E.pbLift F.idx (E.id F.copsh.val) (E.id_comp _).symm))
                          (by rw [E.comp_assoc, ← E.comp_assoc (E.pbLift _ _ _), E.pbLift_snd, E.id_comp, E.pbComm]))
                        (E.pbLift (E.pbFst A.dom (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj))
                          (E.comp (E.pbSnd A.dom (E.comp (E.pbSnd u (E.comp F.idx u)) F.copsh.proj))
                            (E.pbSnd u (E.comp F.idx u)))
                          (by rw [E.comp_assoc, E.pbComm])) = E.id (E.pb A.dom F.copsh.proj) := by
                    apply E.pb_ext
                    · rw [E.comp_assoc, E.pbLift_fst, E.pbLift_fst, E.id_comp]
                    · exact
                        (E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_assoc _ _ _).symm.trans <|
                        (congrArg (fun m => E.comp m _) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_assoc _ _ _).trans <|
                        (congrArg (E.comp _) (E.pbLift_snd _ _ _)).trans <|
                        (E.comp_id _).trans (E.id_comp _).symm
                  rw [hid, E.id_comp] }
          idx_comm := E.pbLift_fst _ _ _ }).toCopshHom.hom
        (reindexIso u (indexedSigma u F)).hom.toCopshHom.hom)
      (E.pbSnd u (obj J (indexedSigma u F)).idx) =
    (sigmaIso u F).inv.toCopshHom.hom
  preservesCoeq : ∀ {I : E.Obj} {K F Q : IndexedCopsh E A I}
    (φ ψ : IndexedCopshHom K F) (q : IndexedCopshHom F Q),
    IsIndexedCoequalizer φ ψ q →
    IsIndexedCoequalizer (map φ) (map ψ) (map q)

/-- An `E`-indexed natural transformation `η : Φ ⟹ Ψ` between `E`-indexed cocontinuous
functors. -/
structure IndexedNatTrans {E : BaseCat.{u}} {A B : InternalCat E}
    (Φ Ψ : IndexedCoCont E A B) where
  app : ∀ (I : E.Obj) (F : IndexedCopsh E A I), IndexedCopshHom (Φ.obj I F) (Ψ.obj I F)
  naturality : ∀ {I : E.Obj} {F G : IndexedCopsh E A I} (φ : IndexedCopshHom F G),
    IndexedCopshHom.comp (Φ.map φ) (app I G) = IndexedCopshHom.comp (app I F) (Ψ.map φ)
  reindex_compat : ∀ {I J : E.Obj} (u : E.Hom I J) (G : IndexedCopsh E A J),
    IndexedCopshHom.comp (app I (indexedReindex u G)) (Ψ.reindexIso u G).hom =
    IndexedCopshHom.comp (Φ.reindexIso u G).hom (indexedReindexMap u (app J G))
  sigma_compat : ∀ {I J : E.Obj} (u : E.Hom I J) (F : IndexedCopsh E A I),
    IndexedCopshHom.comp (app J (indexedSigma u F)) (Ψ.sigmaIso u F).hom =
    IndexedCopshHom.comp (Φ.sigmaIso u F).hom (indexedSigmaMap u (app I F))

/-- An `E`-indexed natural isomorphism between `E`-indexed cocontinuous functors. -/
structure IndexedNatIso {E : BaseCat.{u}} {A B : InternalCat E}
    (Φ Ψ : IndexedCoCont E A B) where
  hom : IndexedNatTrans Φ Ψ
  inv : IndexedNatTrans Ψ Φ
  hom_inv_id : ∀ (I : E.Obj) (F : IndexedCopsh E A I),
    IndexedCopshHom.comp (hom.app I F) (inv.app I F) = IndexedCopshHom.id (Φ.obj I F)
  inv_hom_id : ∀ (I : E.Obj) (F : IndexedCopsh E A I),
    IndexedCopshHom.comp (inv.app I F) (hom.app I F) = IndexedCopshHom.id (Ψ.obj I F)

/-- The generic Yoneda object `Y_A = (A_1 → A_0, dom : A_1 → A_0)` in `(E^A)(A_0)`. -/
def genericYoneda (E : BaseCat.{u}) (A : InternalCat E) :
    IndexedCopsh E A A.obj where
  copsh :=
    { val := A.mor
      proj := A.cod
      act := A.comp
      act_proj := A.comp_cod
      act_id := A.id_comp
      act_comp := A.comp_assoc }
  idx := A.dom
  idx_act := A.comp_dom

/-- Main theorem for MathOverflow 84807:
1. Over `Set`, profunctors `A ↛ B` are naturally equivalent to `Fun(A^op, B^<)` and to
   cocontinuous functors `CoCont(A^<, B^<)` via left Kan extension along `h^-`, respecting
   profunctor composition `Q ⊗ P`.
2. In a general topos `E`, naive external cocontinuous functors `E^A → E^B` do NOT recover
   `E^{A^op × B}`: even in the Boolean topos `Set × Set` with `A = B = 1`, there is an external
   left-adjoint (cocontinuous) automorphism not naturally isomorphic to `P × (-)` for any `P`.
3. For any base category `E` with pullbacks and pullback-stable coequalizers (including every
   elementary or Grothendieck topos) and any internal categories `A, B` in `E`, internal
   profunctors `E^{A^op × B}` are canonically equivalent to `(E^B)^{B^*(A^op)}` AND admit a
   full, faithful, and essentially surjective equivalence with `E`-indexed cocontinuous functors
   `IndexedCoCont E A B` recovering `P` via evaluation at the generic Yoneda object `Y_A`. -/
theorem main :
    -- Part 1: Classical Set-based profunctor equivalences and composition compatibility
    (∀ (A B : SmallCat.{u}),
      Function.Bijective (@curryProf A B) ∧
      (∀ P Q : Profunctor A B, Function.Bijective (@curryProfHom A B P Q)) ∧
      (∃ (Φ : Profunctor A B → CopshFunctor A B)
         (Φ_map : ∀ {P Q : Profunctor A B}, ProfHom P Q → CopshNatTrans (Φ P) (Φ Q)),
        (∀ P : Profunctor A B, IsLeftKanOf P (Φ P)) ∧
        (∀ (L : CopshFunctor A B), IsCocontinuous L →
          Nonempty (CopshNatIso (Φ (evalYonedaSet L)) L)) ∧
        (∀ (P Q : Profunctor A B), Function.Bijective (@Φ_map P Q)) ∧
        (∀ (C : SmallCat.{u}) (ΦBC : Profunctor B C → CopshFunctor B C)
           (ΦAC : Profunctor A C → CopshFunctor A C),
          (∀ Q : Profunctor B C, IsLeftKanOf Q (ΦBC Q)) →
          (∀ R : Profunctor A C, IsLeftKanOf R (ΦAC R)) →
          ∀ (P : Profunctor A B) (Q : Profunctor B C),
            Nonempty (CopshNatIso (ΦAC (profComp Q P)) (CopshFunctor.comp (Φ P) (ΦBC Q)))))) ∧
    -- Part 2: Obstruction for external cocontinuous functors in E = Set × Set (A = B = 1)
    (∃ F : SetProdFunctor.{u},
      IsSetProdLeftAdjoint F ∧ ∀ P : Type u × Type u, IsEmpty (SetProdNatIso F (setProdTensor P))) ∧
    -- Part 3: General internal profunctors in any BaseCat E (including every elementary topos)
    (∀ (E : BaseCat.{u}) (A B : InternalCat E),
      Function.Bijective (@internalProfToOpDiag E A B) ∧
      (∃ (Φ : InternalProf E A B → IndexedCoCont E A B)
         (Φ_map : ∀ {P Q : InternalProf E A B}, InternalProfHom P Q → IndexedNatTrans (Φ P) (Φ Q))
         (Ψ : IndexedCoCont E A B → InternalProf E A B),
        (∀ P : InternalProf E A B,
          Nonempty (InternalProfIso (Ψ (Φ P)) P)) ∧
        (∀ F : IndexedCoCont E A B,
          Nonempty (IndexedNatIso (Φ (Ψ F)) F)) ∧
        (∀ P Q : InternalProf E A B, Function.Bijective (@Φ_map P Q)) ∧
        (∀ (F : IndexedCoCont E A B),
          (Ψ F).val = (F.obj A.obj (genericYoneda E A)).copsh.val ∧
          HEq (Ψ F).s (F.obj A.obj (genericYoneda E A)).idx ∧
          HEq (Ψ F).t (F.obj A.obj (genericYoneda E A)).copsh.proj))) := by
  sorry

end OMA.S_mo_84807
