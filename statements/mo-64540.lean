import Mathlib.Logic.Basic

/-!
# MO-64540: DG vs. Abelian Quotients

Let `D` be a pretriangulated dg category equipped with a `t`-structure whose
heart is an abelian category `A`, let `S ⊂ A` be a Serre (in particular,
localizing) subcategory, and let `C ⊂ D` be the full subcategory of objects
whose `t`-structure cohomologies lie in `S`.

We formalize the complete answer (Miyachi's localization theorem for
`t`-structures together with Drinfeld's dg quotient compatibility and the
necessity of the Serre hypothesis):

1. **Multiplicative systems**: `C` is a triangulated subcategory compatible
   with the `t`-structure, the class `S_C` of morphisms in `T = H⁰(D)` with
   cone in `C` is characterized cohomologically and forms a right
   multiplicative system in `T`, and the class `S_S` of morphisms in `A`
   with kernel and cokernel in `S` forms a right multiplicative system in `A`.
2. **Induced `t`-structure and heart equivalence**: The Verdier quotient
   `T / C = T[S_C⁻¹]` inherits a `t`-structure from `T`, and the induced
   functor `A / S → (T / C)^♡` is an equivalence of categories (functorial,
   annihilating `S`, full, faithful, and essentially surjective).
3. **DG quotient transfer**: Using the actual localization categories `A / S`
   and `(T / C)^♡`, any dg quotient `D / C` whose homotopy category heart is
   equivalent to `(T / C)^♡` (as in Drinfeld's theorem `H⁰(D / C) ≃ H⁰(D) / H⁰(C)`)
   has heart equivalent to `A / S`.
4. **Sharpness of the Serre hypothesis**: In `Ab`, the subcategory of
   `2`-torsion groups is closed under isomorphisms, subobjects, and quotients
   but not extensions, witnessing that closure under extensions is essential.
-/

namespace OMA.S_mo_64540

universe u

-- ============================================================================
-- 1. Categories, Isomorphisms, and Calculus of Right Fractions
-- ============================================================================

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f

def IsIso (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

def CatIso (C : Cat.{u}) (X Y : C.Obj) : Prop :=
  ∃ f : C.Hom X Y, IsIso C f

def IsMonic (C : Cat.{u}) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (u v : C.Hom Z X), C.comp m u = C.comp m v → u = v

def IsEpic (C : Cat.{u}) {X Y : C.Obj} (e : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (u v : C.Hom Y Z), C.comp u e = C.comp v e → u = v

/-- A right multiplicative system in a category `C` (Gabriel-Zisman / Verdier). -/
structure RightMultSys (C : Cat.{u}) (S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop where
  id_mem : ∀ X, S (C.id X)
  comp_mem : ∀ {X Y Z} {g : C.Hom Y Z} {f : C.Hom X Y}, S g → S f → S (C.comp g f)
  ore : ∀ {X Y Y'} (f : C.Hom X Y) (s : C.Hom Y' Y), S s →
    ∃ (P : C.Obj) (s' : C.Hom P X) (f' : C.Hom P Y'), S s' ∧ C.comp s f' = C.comp f s'
  equalizer : ∀ {X Y Z} (f₁ f₂ : C.Hom X Y) (s : C.Hom Y Z),
    S s → C.comp s f₁ = C.comp s f₂ →
    ∃ (W : C.Obj) (t : C.Hom W X), S t ∧ C.comp f₁ t = C.comp f₂ t

/-- A right roof `X ←s— W —f→ Y` with `s ∈ S`. -/
structure RightRoof (C : Cat.{u}) (S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (X Y : C.Obj) where
  apex : C.Obj
  s : C.Hom apex X
  hs : S s
  f : C.Hom apex Y

/-- Equivalence of right roofs in `C[S⁻¹]`. -/
def RoofEquiv (C : Cat.{u}) (S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {X Y : C.Obj} (r₁ r₂ : RightRoof C S X Y) : Prop :=
  ∃ (Z : C.Obj) (u₁ : C.Hom Z r₁.apex) (u₂ : C.Hom Z r₂.apex),
    C.comp r₁.s u₁ = C.comp r₂.s u₂ ∧ S (C.comp r₁.s u₁) ∧
    C.comp r₁.f u₁ = C.comp r₂.f u₂

/-- Morphisms in the right localization `C[S⁻¹]`. -/
def FracHom (C : Cat.{u}) (S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (X Y : C.Obj) : Type u :=
  Quot (RoofEquiv C S (X := X) (Y := Y))

def fracMk (C : Cat.{u}) (S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {X Y : C.Obj} (r : RightRoof C S X Y) : FracHom C S X Y :=
  Quot.mk _ r

def fracOfHom (C : Cat.{u}) {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) {X Y : C.Obj} (f : C.Hom X Y) : FracHom C S X Y :=
  fracMk C S ⟨X, C.id X, hS.id_mem X, f⟩

/-- Relational composition on `FracHom`: `γ` is the composite `β ∘ α` in `C[S⁻¹]`. -/
def FracCompRel (C : Cat.{u}) (S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {X Y Z : C.Obj} (β : FracHom C S Y Z) (α : FracHom C S X Y)
    (γ : FracHom C S X Z) : Prop :=
  ∃ (r₁ : RightRoof C S X Y) (r₂ : RightRoof C S Y Z)
    (P : C.Obj) (s' : C.Hom P r₁.apex) (f' : C.Hom P r₂.apex)
    (hs' : S (C.comp r₁.s s')),
    α = fracMk C S r₁ ∧ β = fracMk C S r₂ ∧
    C.comp r₂.s f' = C.comp r₁.f s' ∧
    γ = fracMk C S ⟨P, C.comp r₁.s s', hs', C.comp r₂.f f'⟩

/-- Isomorphism in the localization `C[S⁻¹]`. -/
def FracIso (C : Cat.{u}) {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) (X Y : C.Obj) : Prop :=
  ∃ (α : FracHom C S X Y) (β : FracHom C S Y X),
    FracCompRel C S β α (fracOfHom C hS (C.id X)) ∧
    FracCompRel C S α β (fracOfHom C hS (C.id Y))

/-- Category structure on `C[S⁻¹]` whose composition satisfies `FracCompRel`. -/
structure LocCatData (C : Cat.{u}) {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (hS : RightMultSys C S) where
  comp : ∀ {X Y Z : C.Obj}, FracHom C S Y Z → FracHom C S X Y → FracHom C S X Z
  comp_rel : ∀ {X Y Z : C.Obj} (β : FracHom C S Y Z) (α : FracHom C S X Y),
    FracCompRel C S β α (comp β α)
  comp_assoc : ∀ {W X Y Z : C.Obj} (γ : FracHom C S Y Z) (β : FracHom C S X Y)
    (α : FracHom C S W X), comp (comp γ β) α = comp γ (comp β α)
  id_comp : ∀ {X Y : C.Obj} (α : FracHom C S X Y),
    comp (fracOfHom C hS (C.id Y)) α = α
  comp_id : ∀ {X Y : C.Obj} (α : FracHom C S X Y),
    comp α (fracOfHom C hS (C.id X)) = α

/-- The localization category `C[S⁻¹]` built from `LocCatData`. -/
def LocCatData.toCat {C : Cat.{u}} {S : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    {hS : RightMultSys C S} (L : LocCatData C hS) : Cat.{u} where
  Obj := C.Obj
  Hom := FracHom C S
  id := fun X => fracOfHom C hS (C.id X)
  comp := L.comp
  comp_assoc := L.comp_assoc
  id_comp := L.id_comp
  comp_id := L.comp_id

/-- The full subcategory of `C` on objects satisfying `P`. -/
def FullSubCat (C : Cat.{u}) (P : C.Obj → Prop) : Cat.{u} where
  Obj := { X : C.Obj // P X }
  Hom := fun X Y => C.Hom X.1 Y.1
  id := fun X => C.id X.1
  comp := fun g f => C.comp g f
  comp_assoc := fun h g f => C.comp_assoc h g f
  id_comp := fun f => C.id_comp f
  comp_id := fun f => C.comp_id f

/-- A functor between two categories. -/
structure CatFunctor (C D : Cat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Equivalence of categories (full, faithful, and essentially surjective functor). -/
def IsCatEquiv {C D : Cat.{u}} (F : CatFunctor C D) : Prop :=
  (∀ X Y (g : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = g) ∧
  (∀ X Y (f₁ f₂ : C.Hom X Y), F.map f₁ = F.map f₂ → f₁ = f₂) ∧
  (∀ Y : D.Obj, ∃ X : C.Obj, CatIso D (F.obj X) Y)

-- ============================================================================
-- 2. Preadditive and Abelian Categories, Serre Subcategories
-- ============================================================================

structure PreAddCat extends Cat.{u} where
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)

structure AbelianCat extends PreAddCat.{u} where
  zeroObj : Obj
  toZero : ∀ X, Hom X zeroObj
  fromZero : ∀ X, Hom zeroObj X
  zero_hom_unique : ∀ {X} (f : Hom X zeroObj), f = toZero X
  from_zero_unique : ∀ {X} (f : Hom zeroObj X), f = fromZero X
  biprod : Obj → Obj → Obj
  inl : ∀ X Y, Hom X (biprod X Y)
  inr : ∀ X Y, Hom Y (biprod X Y)
  fst : ∀ X Y, Hom (biprod X Y) X
  snd : ∀ X Y, Hom (biprod X Y) Y
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = zero Y X
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = zero X Y
  biprod_id : ∀ X Y, add (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biprod X Y)
  ker : ∀ {X Y}, Hom X Y → Obj
  kerIncl : ∀ {X Y} (f : Hom X Y), Hom (ker f) X
  ker_comp : ∀ {X Y} (f : Hom X Y), comp f (kerIncl f) = zero (ker f) Y
  ker_lift : ∀ {X Y Z} (f : Hom X Y) (u : Hom Z X), comp f u = zero Z Y →
    ∃ v : Hom Z (ker f), comp (kerIncl f) v = u
  ker_monic : ∀ {X Y} (f : Hom X Y), IsMonic toCat (kerIncl f)
  coker : ∀ {X Y}, Hom X Y → Obj
  cokerProj : ∀ {X Y} (f : Hom X Y), Hom Y (coker f)
  coker_comp : ∀ {X Y} (f : Hom X Y), comp (cokerProj f) f = zero X (coker f)
  coker_desc : ∀ {X Y Z} (f : Hom X Y) (u : Hom Y Z), comp u f = zero X Z →
    ∃ v : Hom (coker f) Z, comp v (cokerProj f) = u
  coker_epic : ∀ {X Y} (f : Hom X Y), IsEpic toCat (cokerProj f)
  /-- Abelianness: the canonical map `coim(f) → im(f)` is an isomorphism. -/
  coim_iso_im : ∀ {X Y} (f : Hom X Y),
    ∃ φ : Hom (coker (kerIncl f)) (ker (cokerProj f)),
      IsIso toCat φ ∧
      comp (kerIncl (cokerProj f)) (comp φ (cokerProj (kerIncl f))) = f

/-- Exactness of `X —f→ Y —g→ Z` in an abelian category: `g ∘ f = 0` and the
    induced map `X → ker(g)` is an epimorphism (equivalently `im(f) = ker(g)`). -/
def ExactAt (A : AbelianCat.{u}) {X Y Z : A.Obj}
    (f : A.Hom X Y) (g : A.Hom Y Z) : Prop :=
  A.comp g f = A.zero X Z ∧
  ∀ (u : A.Hom X (A.ker g)), A.comp (A.kerIncl g) u = f → IsEpic A.toCat u

/-- A short exact sequence `0 → X —f→ Y —g→ Z → 0` in an abelian category. -/
def ShortExact (A : AbelianCat.{u}) {X Y Z : A.Obj}
    (f : A.Hom X Y) (g : A.Hom Y Z) : Prop :=
  IsMonic A.toCat f ∧ IsEpic A.toCat g ∧ ExactAt A f g

/-- A Serre subcategory of an abelian category `A` (in particular, any
    localizing subcategory is a Serre subcategory). -/
structure SerreSubcat (A : AbelianCat.{u}) (S : A.Obj → Prop) : Prop where
  zero_mem : S A.zeroObj
  iso_closed : ∀ {X Y}, CatIso A.toCat X Y → S X → S Y
  sub_closed : ∀ {X Y} (m : A.Hom X Y), IsMonic A.toCat m → S Y → S X
  quot_closed : ∀ {X Y} (e : A.Hom X Y), IsEpic A.toCat e → S X → S Y
  ext_closed : ∀ {X Y Z} (f : A.Hom X Y) (g : A.Hom Y Z),
    ShortExact A f g → S X → S Z → S Y

/-- The multiplicative system `S_S` of morphisms in `A` with kernel and cokernel in `S`. -/
def serreMult (A : AbelianCat.{u}) (S : A.Obj → Prop) {X Y : A.Obj}
    (f : A.Hom X Y) : Prop :=
  S (A.ker f) ∧ S (A.coker f)

-- ============================================================================
-- 3. Triangulated Categories, `t`-Structures, and Hearts
-- ============================================================================

structure TriangulatedCat extends PreAddCat.{u} where
  zeroObj : Obj
  toZero : ∀ X, Hom X zeroObj
  fromZero : ∀ X, Hom zeroObj X
  zero_hom_unique : ∀ {X} (f : Hom X zeroObj), f = toZero X
  from_zero_unique : ∀ {X} (f : Hom zeroObj X), f = fromZero X
  shift : Obj → Obj
  unshift : Obj → Obj
  shift_unshift : ∀ X, shift (unshift X) = X
  unshift_shift : ∀ X, unshift (shift X) = X
  shiftMap : ∀ {X Y}, Hom X Y → Hom (shift X) (shift Y)
  unshiftMap : ∀ {X Y}, Hom X Y → Hom (unshift X) (unshift Y)
  shiftMap_id : ∀ X, shiftMap (id X) = id (shift X)
  shiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftMap (comp g f) = comp (shiftMap g) (shiftMap f)
  shiftMap_add : ∀ {X Y} (f g : Hom X Y),
    shiftMap (add f g) = add (shiftMap f) (shiftMap g)
  unshiftMap_shiftMap : ∀ {X Y} (f : Hom X Y),
    cast (congrArg₂ Hom (unshift_shift X) (unshift_shift Y)) (unshiftMap (shiftMap f)) = f
  shiftMap_unshiftMap : ∀ {X Y} (f : Hom X Y),
    cast (congrArg₂ Hom (shift_unshift X) (shift_unshift Y)) (shiftMap (unshiftMap f)) = f
  DistTri : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom Z (shift X) → Prop
  tr0_iso : ∀ {X Y Z X' Y' Z'} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
    {f' : Hom X' Y'} {g' : Hom Y' Z'} {h' : Hom Z' (shift X')}
    (u : Hom X X') (v : Hom Y Y') (w : Hom Z Z'),
    IsIso toCat u → IsIso toCat v → IsIso toCat w →
    comp v f = comp f' u → comp w g = comp g' v → comp (shiftMap u) h = comp h' w →
    DistTri f g h → DistTri f' g' h'
  tr1_id : ∀ X, DistTri (id X) (toZero X) (fromZero (shift X))
  tr1_cone : ∀ {X Y} (f : Hom X Y),
    ∃ (Z : Obj) (g : Hom Y Z) (h : Hom Z (shift X)), DistTri f g h
  tr2_rot : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h ↔ DistTri g h (neg (shiftMap f))
  tr3_mor : ∀ {X Y Z X' Y' Z'} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
    {f' : Hom X' Y'} {g' : Hom Y' Z'} {h' : Hom Z' (shift X')}
    (u : Hom X X') (v : Hom Y Y'),
    DistTri f g h → DistTri f' g' h' → comp v f = comp f' u →
    ∃ w : Hom Z Z', comp w g = comp g' v ∧ comp (shiftMap u) h = comp h' w

/-- Iterated forward shift `X[n]` for `n : Nat`. -/
def shiftNat (T : TriangulatedCat.{u}) : Nat → T.Obj → T.Obj
  | 0, X => X
  | n + 1, X => T.shift (shiftNat T n X)

/-- Iterated backward shift `X[-n]` for `n : Nat`. -/
def unshiftNat (T : TriangulatedCat.{u}) : Nat → T.Obj → T.Obj
  | 0, X => X
  | n + 1, X => T.unshift (unshiftNat T n X)

/-- Iterated shift `X[n]` for `n : Int`. -/
def shiftN (T : TriangulatedCat.{u}) : Int → T.Obj → T.Obj
  | Int.ofNat n, X => shiftNat T n X
  | Int.negSucc n, X => unshiftNat T (n + 1) X

def shiftNatMap (T : TriangulatedCat.{u}) : ∀ (n : Nat) {X Y : T.Obj},
    T.Hom X Y → T.Hom (shiftNat T n X) (shiftNat T n Y)
  | 0, _, _, f => f
  | n + 1, _, _, f => T.shiftMap (shiftNatMap T n f)

def unshiftNatMap (T : TriangulatedCat.{u}) : ∀ (n : Nat) {X Y : T.Obj},
    T.Hom X Y → T.Hom (unshiftNat T n X) (unshiftNat T n Y)
  | 0, _, _, f => f
  | n + 1, _, _, f => T.unshiftMap (unshiftNatMap T n f)

def shiftNMap (T : TriangulatedCat.{u}) : ∀ (n : Int) {X Y : T.Obj},
    T.Hom X Y → T.Hom (shiftN T n X) (shiftN T n Y)
  | Int.ofNat n, _, _, f => shiftNatMap T n f
  | Int.negSucc n, _, _, f => unshiftNatMap T (n + 1) f

/-- A `t`-structure on a triangulated category `T` together with its abelian
    heart `A` and cohomological functor `H⁰ : T → A`. -/
structure TStructureWithHeart (T : TriangulatedCat.{u}) where
  le0 : T.Obj → Prop
  ge0 : T.Obj → Prop
  le0_iso : ∀ {X Y}, CatIso T.toCat X Y → le0 X → le0 Y
  ge0_iso : ∀ {X Y}, CatIso T.toCat X Y → ge0 X → ge0 Y
  le0_shift : ∀ {X}, le0 X → le0 (T.shift X)
  ge0_unshift : ∀ {X}, ge0 X → ge0 (T.unshift X)
  orth : ∀ {X Y}, le0 X → ge0 Y → ∀ f : T.Hom X (T.unshift Y), f = T.zero X (T.unshift Y)
  tauLe0 : T.Obj → T.Obj
  tauGe1 : T.Obj → T.Obj
  truncLe0 : ∀ X, T.Hom (tauLe0 X) X
  truncGe1 : ∀ X, T.Hom X (tauGe1 X)
  truncConn : ∀ X, T.Hom (tauGe1 X) (T.shift (tauLe0 X))
  tauLe0_mem : ∀ X, le0 (tauLe0 X)
  tauGe1_mem : ∀ X, ge0 (T.shift (tauGe1 X))
  trunc_tri : ∀ X, T.DistTri (truncLe0 X) (truncGe1 X) (truncConn X)
  /-- The heart `A` as an abelian category with full embedding into `T^♡`. -/
  heart : AbelianCat.{u}
  inclObj : heart.Obj → T.Obj
  inclMap : ∀ {A B}, heart.Hom A B → T.Hom (inclObj A) (inclObj B)
  incl_id : ∀ A, inclMap (heart.id A) = T.id (inclObj A)
  incl_comp : ∀ {A B C} (g : heart.Hom B C) (f : heart.Hom A B),
    inclMap (heart.comp g f) = T.comp (inclMap g) (inclMap f)
  incl_zero : ∀ A B, inclMap (heart.zero A B) = T.zero (inclObj A) (inclObj B)
  incl_le0 : ∀ A, le0 (inclObj A)
  incl_ge0 : ∀ A, ge0 (inclObj A)
  incl_full : ∀ {A B} (f : T.Hom (inclObj A) (inclObj B)), ∃ g : heart.Hom A B, inclMap g = f
  incl_faithful : ∀ {A B} (g₁ g₂ : heart.Hom A B), inclMap g₁ = inclMap g₂ → g₁ = g₂
  /-- The `0`-th cohomology functor `H⁰ : T → A`. -/
  H0Obj : T.Obj → heart.Obj
  H0Map : ∀ {X Y}, T.Hom X Y → heart.Hom (H0Obj X) (H0Obj Y)
  H0_id : ∀ X, H0Map (T.id X) = heart.id (H0Obj X)
  H0_comp : ∀ {X Y Z} (g : T.Hom Y Z) (f : T.Hom X Y),
    H0Map (T.comp g f) = heart.comp (H0Map g) (H0Map f)
  H0_exact : ∀ {X Y Z} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)},
    T.DistTri f g h → ExactAt heart (H0Map f) (H0Map g)
  H0_leNeg1_zero : ∀ {X}, le0 (T.unshift X) → CatIso heart.toCat (H0Obj X) heart.zeroObj
  H0_ge1_zero : ∀ {X}, ge0 (T.shift X) → CatIso heart.toCat (H0Obj X) heart.zeroObj
  H0_incl_obj : ∀ A, H0Obj (inclObj A) = A
  H0_incl_map : ∀ {A B} (f : heart.Hom A B),
    cast (congrArg₂ heart.Hom (H0_incl_obj A) (H0_incl_obj B)) (H0Map (inclMap f)) = f
  /-- For `X ∈ T^{≤ 0}`, truncation `τ_{≤ -1} X → X → incl(H⁰ X)` is a distinguished triangle
      and every map from `X` to the heart factors through `X → incl(H⁰ X)`. -/
  truncH0 : ∀ {X}, le0 X →
    ∃ (Y : T.Obj) (a : T.Hom Y X) (p : T.Hom X (inclObj (H0Obj X)))
      (c : T.Hom (inclObj (H0Obj X)) (T.shift Y)),
      le0 (T.unshift Y) ∧ T.DistTri a p c ∧
      (∀ (A : heart.Obj) (f : T.Hom X (inclObj A)),
        ∃ g : heart.Hom (H0Obj X) A, f = T.comp (inclMap g) p)

/-- Degree-`n` cohomology `H^n(X) = H⁰(X[n])` in the heart. -/
def HnObj {T : TriangulatedCat.{u}} (t : TStructureWithHeart T) (n : Int) (X : T.Obj) :
    t.heart.Obj :=
  t.H0Obj (shiftN T n X)

def HnMap {T : TriangulatedCat.{u}} (t : TStructureWithHeart T) (n : Int) {X Y : T.Obj}
    (f : T.Hom X Y) : t.heart.Hom (HnObj t n X) (HnObj t n Y) :=
  t.H0Map (shiftNMap T n f)

/-- The full subcategory `C ⊂ T` of objects whose cohomologies lie in `S`. -/
def cohomSubcat {T : TriangulatedCat.{u}} (t : TStructureWithHeart T)
    (S : t.heart.Obj → Prop) (X : T.Obj) : Prop :=
  ∀ n : Int, S (HnObj t n X)

/-- Morphisms in `T` whose cone lies in `C`. -/
def coneInC {T : TriangulatedCat.{u}} (C : T.Obj → Prop) {X Y : T.Obj}
    (s : T.Hom X Y) : Prop :=
  ∃ (W : T.Obj) (g : T.Hom Y W) (h : T.Hom W (T.shift X)), T.DistTri s g h ∧ C W

-- ============================================================================
-- 4. Concrete Category of Abelian Groups (for Serre Sharpness Counterexample)
-- ============================================================================

structure AbGrp where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

structure AbHom (G H : AbGrp.{u}) where
  toFun : G.Carrier → H.Carrier
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)

def AbShortExact {G H K : AbGrp.{u}} (f : AbHom G H) (g : AbHom H K) : Prop :=
  (∀ x y, f.toFun x = f.toFun y → x = y) ∧
  (∀ z, ∃ y, g.toFun y = z) ∧
  (∀ y, g.toFun y = K.zero ↔ ∃ x, f.toFun x = y)

-- ============================================================================
-- 5. Main Theorem (MO-64540)
-- ============================================================================

theorem main :
    -- Parts 1, 2, and 3: For any triangulated category `T` with a `t`-structure
    -- of heart `A` and any Serre subcategory `S ⊂ A`, let `C = {X | ∀ n, Hⁿ(X) ∈ S}`.
    -- Then `C` is a `t`-compatible triangulated subcategory, `S_C` and `S_S` are
    -- right multiplicative systems, `T / C` inherits a `t`-structure, the induced
    -- functor `A / S → (T / C)^♡` is an equivalence of categories, and this
    -- equivalence transfers along any equivalence with a dg quotient heart.
    (∀ (T : TriangulatedCat.{u}) (t : TStructureWithHeart T)
      (S : t.heart.Obj → Prop) (_hS : SerreSubcat t.heart S),
      let C := cohomSubcat t S
      let SC := @coneInC T C
      let SS := @serreMult t.heart S
      -- (1a) `C` is a `t`-compatible triangulated subcategory:
      (C T.zeroObj ∧
       (∀ X, C X → C (T.shift X) ∧ C (T.unshift X)) ∧
       (∀ {X Y Z} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)},
         T.DistTri f g h → C X → C Z → C Y) ∧
       (∀ X, C X → C (t.tauLe0 X) ∧ C (t.tauGe1 X))) ∧
      -- (1b) Cohomological characterization of `S_C`:
      (∀ {X Y} (s : T.Hom X Y),
        SC s ↔ ∀ n : Int, S (t.heart.ker (HnMap t n s)) ∧ S (t.heart.coker (HnMap t n s))) ∧
      -- (1c) `S_C` and `S_S` are right multiplicative systems:
      ∃ (hSC : RightMultSys T.toCat SC) (hSS : RightMultSys t.heart.toCat SS),
        -- (2a) Induced `t`-structure on `T / C`:
        let le0Q : T.Obj → Prop := fun X => ∃ U, t.le0 U ∧ FracIso T.toCat hSC X U
        let ge0Q : T.Obj → Prop := fun X => ∃ V, t.ge0 V ∧ FracIso T.toCat hSC X V
        let heartQ : T.Obj → Prop := fun X => le0Q X ∧ ge0Q X
        (∀ X Y, le0Q X → ge0Q Y → ∀ α : FracHom T.toCat SC X (T.unshift Y),
          α = fracOfHom T.toCat hSC (T.zero X (T.unshift Y))) ∧
        (∀ X, le0Q X → le0Q (T.shift X)) ∧
        (∀ X, ge0Q X → ge0Q (T.unshift X)) ∧
        (∀ X, le0Q (t.tauLe0 X) ∧ ge0Q (T.shift (t.tauGe1 X))) ∧
        -- (2b) Induced functor `Q̄ : A / S → (T / C)^♡` is an equivalence:
        (∃ (Qbar : ∀ {A B : t.heart.Obj}, FracHom t.heart.toCat SS A B →
            FracHom T.toCat SC (t.inclObj A) (t.inclObj B)),
          (∀ A, heartQ (t.inclObj A)) ∧
          (∀ A, S A → FracIso T.toCat hSC (t.inclObj A) T.zeroObj) ∧
          (∀ A, Qbar (fracOfHom t.heart.toCat hSS (t.heart.id A)) =
            fracOfHom T.toCat hSC (T.id (t.inclObj A))) ∧
          (∀ {A B C'} (β : FracHom t.heart.toCat SS B C') (α : FracHom t.heart.toCat SS A B)
            (γ : FracHom t.heart.toCat SS A C'),
            FracCompRel t.heart.toCat SS β α γ →
            FracCompRel T.toCat SC (Qbar β) (Qbar α) (Qbar γ)) ∧
          -- Full:
          (∀ A B (φ : FracHom T.toCat SC (t.inclObj A) (t.inclObj B)),
            ∃ α : FracHom t.heart.toCat SS A B, Qbar α = φ) ∧
          -- Faithful:
          (∀ A B (α β : FracHom t.heart.toCat SS A B), Qbar α = Qbar β → α = β) ∧
          -- Essentially surjective onto `(T / C)^♡`:
          (∀ X, heartQ X → FracIso T.toCat hSC X (t.inclObj (t.H0Obj X)))) ∧
        -- (3) Category-level equivalence `A / S ≃ (T / C)^♡` and DG quotient transfer:
        (∃ (LA : LocCatData t.heart.toCat hSS) (LT : LocCatData T.toCat hSC),
          let AQ := LA.toCat
          let DQ := FullSubCat LT.toCat heartQ
          ∃ F : CatFunctor AQ DQ,
            (∀ A, (F.obj A).1 = t.inclObj A) ∧
            IsCatEquiv F ∧
            (∀ (DGQ : Cat.{u}) (E : CatFunctor DQ DGQ),
              IsCatEquiv E →
              ∃ G : CatFunctor AQ DGQ, IsCatEquiv G))) ∧
    -- Part 4: Necessity of the Serre (extension-closure) hypothesis in `Ab`.
    (let is2Tors : AbGrp.{u} → Prop := fun G => ∀ x : G.Carrier, G.add x x = G.zero
     (∀ (G H : AbGrp.{u}) (f : AbHom G H),
       (∀ x y, f.toFun x = f.toFun y → x = y) → is2Tors H → is2Tors G) ∧
     (∀ (G H : AbGrp.{u}) (f : AbHom G H),
       (∀ y, ∃ x, f.toFun x = y) → is2Tors G → is2Tors H) ∧
     (∃ (G H K : AbGrp.{u}) (f : AbHom G H) (g : AbHom H K),
       AbShortExact f g ∧ is2Tors G ∧ is2Tors K ∧ ¬ is2Tors H)) := by
  sorry

end OMA.S_mo_64540
