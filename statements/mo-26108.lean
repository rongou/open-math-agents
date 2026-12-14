import Mathlib.Init

namespace OMA.S_mo_26108

universe u

/-!
# Ring Objects in Cartesian Categories and Hopf Rings (mo-26108)

Reference: https://mathoverflow.net/questions/26108

Motivated by commutative ring objects in the category of cocommutative coalgebras
(Hopf rings), we formalize commutative ring objects, internal modules, internal ideals,
kernels of ring-object homomorphisms, and universal localizations in an arbitrary
cartesian category `CartCat`:
1. Internal arithmetic and Hopf-ring laws in any cartesian category: zero absorption
   `mul ∘ ⟨zero ∘ !, id⟩ = zero ∘ !`, involution `neg ∘ neg = id`, and the explicit
   diagonal Hopf-ring distributivity diagram using `Δ = diag C X`.
2. Generalized-element (Yoneda) bijection: `CommRingObj C X` is in canonical
   bijection with natural commutative ring structures `NatCommRing C X` on the
   representable functor `Hom(-, X)`.
3. Internal modules and ideals: every `CommRingObj C X` is a module over itself
   (`ModuleObj C R X` with `smul = R.mul`), and the equalizer kernel of any
   `RingObjHom` with the zero morphism carries a canonical `IdealObj C R E.obj E.inc`
   structure.
4. Universal internal localization: any two localizations of `R` at a predicate `U` on
   generalized elements are canonically isomorphic as commutative ring objects.
5. Non-vacuity witness: the cartesian category of types `typeCartCat` carries `Int`
   as a `CommRingObj`.
-/

/-- A cartesian category (category with a terminal object and binary products). -/
structure CartCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  term : Obj
  toTerm : ∀ X, Hom X term
  toTerm_unique : ∀ {X} (f : Hom X term), f = toTerm X
  prod : Obj → Obj → Obj
  fst : ∀ X Y, Hom (prod X Y) X
  snd : ∀ X Y, Hom (prod X Y) Y
  pair : ∀ {T X Y}, Hom T X → Hom T Y → Hom T (prod X Y)
  fst_pair : ∀ {T X Y} (f : Hom T X) (g : Hom T Y), comp (fst X Y) (pair f g) = f
  snd_pair : ∀ {T X Y} (f : Hom T X) (g : Hom T Y), comp (snd X Y) (pair f g) = g
  pair_unique : ∀ {T X Y} (h : Hom T (prod X Y)),
    pair (comp (fst X Y) h) (comp (snd X Y) h) = h

/-- Product of two morphisms `f × g` in a cartesian category. -/
def prodMap (C : CartCat.{u}) {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) : C.Hom (C.prod X₁ X₂) (C.prod Y₁ Y₂) :=
  C.pair (C.comp f (C.fst X₁ X₂)) (C.comp g (C.snd X₁ X₂))

/-- Diagonal morphism `Δ_X = ⟨id_X, id_X⟩` (in cocommutative coalgebras, comultiplication). -/
def diag (C : CartCat.{u}) (X : C.Obj) : C.Hom X (C.prod X X) :=
  C.pair (C.id X) (C.id X)

/-- Symmetry twist `τ : X × Y → Y × X`. -/
def swap (C : CartCat.{u}) (X Y : C.Obj) : C.Hom (C.prod X Y) (C.prod Y X) :=
  C.pair (C.snd X Y) (C.fst X Y)

/-- A monomorphism in a cartesian category. -/
def IsMono (C : CartCat.{u}) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {T : C.Obj} (f g : C.Hom T X), C.comp m f = C.comp m g → f = g

/-- A commutative ring object structure on an object `X` in a cartesian category `C`. -/
structure CommRingObj (C : CartCat.{u}) (X : C.Obj) where
  add : C.Hom (C.prod X X) X
  zero : C.Hom C.term X
  neg : C.Hom X X
  mul : C.Hom (C.prod X X) X
  one : C.Hom C.term X
  add_assoc :
    C.comp add (prodMap C add (C.id X)) =
    C.comp add (C.pair (C.comp (C.fst X X) (C.fst (C.prod X X) X))
      (C.comp add (C.pair (C.comp (C.snd X X) (C.fst (C.prod X X) X))
        (C.snd (C.prod X X) X))))
  add_comm : C.comp add (swap C X X) = add
  zero_add : C.comp add (C.pair (C.comp zero (C.toTerm X)) (C.id X)) = C.id X
  add_neg : C.comp add (C.pair (C.id X) neg) = C.comp zero (C.toTerm X)
  mul_assoc :
    C.comp mul (prodMap C mul (C.id X)) =
    C.comp mul (C.pair (C.comp (C.fst X X) (C.fst (C.prod X X) X))
      (C.comp mul (C.pair (C.comp (C.snd X X) (C.fst (C.prod X X) X))
        (C.snd (C.prod X X) X))))
  mul_comm : C.comp mul (swap C X X) = mul
  one_mul : C.comp mul (C.pair (C.comp one (C.toTerm X)) (C.id X)) = C.id X
  right_distrib :
    C.comp mul (prodMap C add (C.id X)) =
    C.comp add (C.pair
      (C.comp mul (C.pair (C.comp (C.fst X X) (C.fst (C.prod X X) X))
        (C.snd (C.prod X X) X)))
      (C.comp mul (C.pair (C.comp (C.snd X X) (C.fst (C.prod X X) X))
        (C.snd (C.prod X X) X))))

/-- Homomorphism of commutative ring objects in `C`. -/
structure RingObjHom {C : CartCat.{u}} {X Y : C.Obj}
    (R : CommRingObj C X) (S : CommRingObj C Y) where
  toHom : C.Hom X Y
  map_add : C.comp toHom R.add = C.comp S.add (prodMap C toHom toHom)
  map_zero : C.comp toHom R.zero = S.zero
  map_mul : C.comp toHom R.mul = C.comp S.mul (prodMap C toHom toHom)
  map_one : C.comp toHom R.one = S.one

/-- An ordinary commutative ring structure on a type `A`. -/
structure OrdinaryCommRing (A : Type u) where
  add : A → A → A
  zero : A
  neg : A → A
  mul : A → A → A
  one : A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

/-- A natural commutative ring structure on the representable functor `Hom(-, X)`. -/
structure NatCommRing (C : CartCat.{u}) (X : C.Obj) where
  ringAt : ∀ T : C.Obj, OrdinaryCommRing (C.Hom T X)
  precomp_add : ∀ {T' T} (α : C.Hom T' T) (f g : C.Hom T X),
    C.comp ((ringAt T).add f g) α = (ringAt T').add (C.comp f α) (C.comp g α)
  precomp_zero : ∀ {T' T} (α : C.Hom T' T),
    C.comp (ringAt T).zero α = (ringAt T').zero
  precomp_neg : ∀ {T' T} (α : C.Hom T' T) (f : C.Hom T X),
    C.comp ((ringAt T).neg f) α = (ringAt T').neg (C.comp f α)
  precomp_mul : ∀ {T' T} (α : C.Hom T' T) (f g : C.Hom T X),
    C.comp ((ringAt T).mul f g) α = (ringAt T').mul (C.comp f α) (C.comp g α)
  precomp_one : ∀ {T' T} (α : C.Hom T' T),
    C.comp (ringAt T).one α = (ringAt T').one

/-- Internal left module over a commutative ring object `R` on an object `M` in `C`. -/
structure ModuleObj {C : CartCat.{u}} {X : C.Obj} (R : CommRingObj C X) (M : C.Obj) where
  add : C.Hom (C.prod M M) M
  zero : C.Hom C.term M
  neg : C.Hom M M
  smul : C.Hom (C.prod X M) M
  add_assoc :
    C.comp add (prodMap C add (C.id M)) =
    C.comp add (C.pair (C.comp (C.fst M M) (C.fst (C.prod M M) M))
      (C.comp add (C.pair (C.comp (C.snd M M) (C.fst (C.prod M M) M))
        (C.snd (C.prod M M) M))))
  add_comm : C.comp add (swap C M M) = add
  zero_add : C.comp add (C.pair (C.comp zero (C.toTerm M)) (C.id M)) = C.id M
  add_neg : C.comp add (C.pair (C.id M) neg) = C.comp zero (C.toTerm M)
  smul_assoc :
    C.comp smul (prodMap C R.mul (C.id M)) =
    C.comp smul (C.pair (C.comp (C.fst X X) (C.fst (C.prod X X) M))
      (C.comp smul (C.pair (C.comp (C.snd X X) (C.fst (C.prod X X) M))
        (C.snd (C.prod X X) M))))
  one_smul : C.comp smul (C.pair (C.comp R.one (C.toTerm M)) (C.id M)) = C.id M
  smul_add :
    C.comp smul (prodMap C (C.id X) add) =
    C.comp add (C.pair
      (C.comp smul (C.pair (C.fst X (C.prod M M))
        (C.comp (C.fst M M) (C.snd X (C.prod M M)))))
      (C.comp smul (C.pair (C.fst X (C.prod M M))
        (C.comp (C.snd M M) (C.snd X (C.prod M M))))))
  add_smul :
    C.comp smul (prodMap C R.add (C.id M)) =
    C.comp add (C.pair
      (C.comp smul (C.pair (C.comp (C.fst X X) (C.fst (C.prod X X) M))
        (C.snd (C.prod X X) M)))
      (C.comp smul (C.pair (C.comp (C.snd X X) (C.fst (C.prod X X) M))
        (C.snd (C.prod X X) M))))

/-- An internal ideal of `R` carried by a monomorphism `inc : I → X`. -/
structure IdealObj {C : CartCat.{u}} {X : C.Obj} (R : CommRingObj C X)
    (I : C.Obj) (inc : C.Hom I X) where
  mod : ModuleObj R I
  inc_mono : IsMono C inc
  inc_add : C.comp inc mod.add = C.comp R.add (prodMap C inc inc)
  inc_zero : C.comp inc mod.zero = R.zero
  inc_smul : C.comp inc mod.smul = C.comp R.mul (prodMap C (C.id X) inc)

/-- An equalizer of two parallel morphisms `f, g : X → Y` in `C`. -/
structure Equalizer (C : CartCat.{u}) {X Y : C.Obj} (f g : C.Hom X Y) where
  obj : C.Obj
  inc : C.Hom obj X
  condition : C.comp f inc = C.comp g inc
  lift : ∀ {T : C.Obj} (h : C.Hom T X), C.comp f h = C.comp g h → C.Hom T obj
  fac : ∀ {T : C.Obj} (h : C.Hom T X) (hh : C.comp f h = C.comp g h),
    C.comp inc (lift h hh) = h
  uniq : ∀ {T : C.Obj} (h : C.Hom T X) (hh : C.comp f h = C.comp g h) (k : C.Hom T obj),
    C.comp inc k = h → k = lift h hh

/-- A generalized element `s : T → X` is invertible in `S` under a ring homomorphism `φ : R → S`
if `φ ∘ s` has a multiplicative inverse in `Hom(T, Y)`. -/
def MapsToUnit {C : CartCat.{u}} {X Y : C.Obj} {R : CommRingObj C X} {S : CommRingObj C Y}
    (φ : RingObjHom R S) {T : C.Obj} (s : C.Hom T X) : Prop :=
  ∃ inv : C.Hom T Y,
    C.comp S.mul (C.pair (C.comp φ.toHom s) inv) = C.comp S.one (C.toTerm T)

/-- Universal internal localization of `R` at a predicate `U` on generalized elements. -/
structure Localization {C : CartCat.{u}} {X : C.Obj} (R : CommRingObj C X)
    (U : ∀ {T : C.Obj}, C.Hom T X → Prop) where
  targetObj : C.Obj
  target : CommRingObj C targetObj
  toLoc : RingObjHom R target
  inverts : ∀ {T : C.Obj} (s : C.Hom T X), U s → MapsToUnit toLoc s
  desc : ∀ {Y : C.Obj} (S : CommRingObj C Y) (φ : RingObjHom R S),
    (∀ {T : C.Obj} (s : C.Hom T X), U s → MapsToUnit φ s) →
    RingObjHom target S
  desc_comp : ∀ {Y : C.Obj} (S : CommRingObj C Y) (φ : RingObjHom R S)
    (hφ : ∀ {T : C.Obj} (s : C.Hom T X), U s → MapsToUnit φ s),
    C.comp (desc S φ hφ).toHom toLoc.toHom = φ.toHom
  desc_uniq : ∀ {Y : C.Obj} (S : CommRingObj C Y) (φ : RingObjHom R S)
    (hφ : ∀ {T : C.Obj} (s : C.Hom T X), U s → MapsToUnit φ s)
    (ψ : RingObjHom target S),
    C.comp ψ.toHom toLoc.toHom = φ.toHom → ψ.toHom = (desc S φ hφ).toHom

/-- The cartesian category of types `Type`. -/
def typeCartCat : CartCat.{1} where
  Obj := Type
  Hom X Y := ULift.{1} (X → Y)
  id _ := ⟨fun x => x⟩
  comp f g := ⟨fun x => f.down (g.down x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  term := PUnit
  toTerm _ := ⟨fun _ => PUnit.unit⟩
  toTerm_unique _ := rfl
  prod X Y := X × Y
  fst _ _ := ⟨fun p => p.1⟩
  snd _ _ := ⟨fun p => p.2⟩
  pair f g := ⟨fun t => (f.down t, g.down t)⟩
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_unique _ := rfl

/-- Explicit Hopf-ring distributivity diagram using the diagonal `Δ = diag C X`. -/
def HopfRingDistrib {C : CartCat.{u}} {X : C.Obj} (R : CommRingObj C X) : Prop :=
  let XX := C.prod X X
  let dup : C.Hom (C.prod XX X) (C.prod XX XX) := prodMap C (C.id XX) (diag C X)
  let x₁ : C.Hom (C.prod XX XX) X := C.comp (C.fst X X) (C.fst XX XX)
  let x₂ : C.Hom (C.prod XX XX) X := C.comp (C.snd X X) (C.fst XX XX)
  let z₁ : C.Hom (C.prod XX XX) X := C.comp (C.fst X X) (C.snd XX XX)
  let z₂ : C.Hom (C.prod XX XX) X := C.comp (C.snd X X) (C.snd XX XX)
  let shuf : C.Hom (C.prod XX XX) (C.prod XX XX) := C.pair (C.pair x₁ z₁) (C.pair x₂ z₂)
  C.comp R.mul (prodMap C R.add (C.id X)) =
    C.comp R.add (C.comp (prodMap C R.mul R.mul) (C.comp shuf dup))

theorem main :
    (∀ (C : CartCat.{0}) (X : C.Obj) (R : CommRingObj C X),
      (C.comp R.mul (C.pair (C.comp R.zero (C.toTerm X)) (C.id X)) =
        C.comp R.zero (C.toTerm X)) ∧
      (C.comp R.neg R.neg = C.id X) ∧
      HopfRingDistrib R) ∧
    (∀ (C : CartCat.{0}) (X : C.Obj),
      ∃ (toNat : CommRingObj C X → NatCommRing C X)
        (ofNat : NatCommRing C X → CommRingObj C X),
        (∀ R, ofNat (toNat R) = R) ∧
        (∀ N, toNat (ofNat N) = N)) ∧
    (∀ (C : CartCat.{0}) (X : C.Obj) (R : CommRingObj C X),
      ∃ M : ModuleObj R X, M.smul = R.mul) ∧
    (∀ (C : CartCat.{0}) (X Y : C.Obj) (R : CommRingObj C X) (S : CommRingObj C Y)
      (φ : RingObjHom R S) (E : Equalizer C φ.toHom (C.comp S.zero (C.toTerm X))),
      Nonempty (IdealObj R E.obj E.inc)) ∧
    (∀ (C : CartCat.{0}) (X : C.Obj) (R : CommRingObj C X)
      (U : ∀ {T : C.Obj}, C.Hom T X → Prop)
      (L₁ L₂ : Localization R U),
      ∃ (f : RingObjHom L₁.target L₂.target) (g : RingObjHom L₂.target L₁.target),
        C.comp g.toHom f.toHom = C.id L₁.targetObj ∧
        C.comp f.toHom g.toHom = C.id L₂.targetObj) ∧
    (Nonempty (CommRingObj typeCartCat Int)) := by
  sorry

end OMA.S_mo_26108
