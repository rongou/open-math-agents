import Mathlib.Logic.Basic

/-!
# MO-483387: Full subcategories of stable ∞-categories closed under all shifts

Formalizes the three structural characterizations of pointed categories `C`
equipped with a zero object and a suspension autoequivalence `Σ : C ≃ C`
(with inverse `Ω = Σ⁻¹`), without assuming fibers or cofibers:

1. **Full shift-closed subcategories**: Every full subcategory of a pointed
   shift-invertible category containing the zero object and closed under `Σ`
   and `Ω` canonically inherits a pointed shift-invertible structure.
2. **Canonical spectral enrichment & equivalence**: Every pointed
   shift-invertible category `C` admits a canonical enrichment in graded
   mapping spectra `Map_n(X, Y) := Hom_C(X, Σ^n Y)` with associative, unital,
   zero-preserving graded composition and shift bijections
   `Map_n(X, Σ Y) ≃ Map_{n+1}(X, Y)`. Conversely, every spectrally enriched
   category `E` admitting a zero object and a shift-representing
   autoequivalence `(Σ, Ω)` has an underlying pointed shift-invertible category
   `E_0`, and the two constructions are mutually inverse up to canonical
   graded-spectrum isomorphism `Map_0(X, Σ^n Y) ≃ Map_n(X, Y)`.
3. **Fully faithful embedding into spectral presheaves**: Every pointed
   shift-invertible category `C` embeds fully faithfully via the spectral
   Yoneda functor `y : C ↪ PSh^Sp(C)` (explicit bijection
   `SpecPresheafHom (y X) (y Y) ≃ Hom_C(X, Y)` compatible with `id` and
   `comp`), preserving `0`, `Σ`, and `Ω` up to canonical isomorphism.
-/

namespace OMA.S_mo_483387

/-- A pointed category equipped with a zero object and a suspension
autoequivalence `(Σ, Ω)` (not necessarily admitting fibers or cofibers). -/
structure PointedShiftCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  zero : Obj
  toZero : ∀ X, Hom X zero
  fromZero : ∀ X, Hom zero X
  toZero_unique : ∀ {X} (f : Hom X zero), f = toZero X
  fromZero_unique : ∀ {X} (f : Hom zero X), f = fromZero X
  suspObj : Obj → Obj
  suspMap : ∀ {X Y}, Hom X Y → Hom (suspObj X) (suspObj Y)
  susp_id : ∀ X, suspMap (id X) = id (suspObj X)
  susp_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    suspMap (comp g f) = comp (suspMap g) (suspMap f)
  loopObj : Obj → Obj
  loopMap : ∀ {X Y}, Hom X Y → Hom (loopObj X) (loopObj Y)
  loop_id : ∀ X, loopMap (id X) = id (loopObj X)
  loop_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    loopMap (comp g f) = comp (loopMap g) (loopMap f)
  unit : ∀ X, Hom X (loopObj (suspObj X))
  unitInv : ∀ X, Hom (loopObj (suspObj X)) X
  unit_inv : ∀ X, comp (unitInv X) (unit X) = id X
  inv_unit : ∀ X, comp (unit X) (unitInv X) = id (loopObj (suspObj X))
  unit_nat : ∀ {X Y} (f : Hom X Y),
    comp (loopMap (suspMap f)) (unit X) = comp (unit Y) f
  counit : ∀ X, Hom (suspObj (loopObj X)) X
  counitInv : ∀ X, Hom X (suspObj (loopObj X))
  counit_inv : ∀ X, comp (counit X) (counitInv X) = id X
  inv_counit : ∀ X, comp (counitInv X) (counit X) = id (suspObj (loopObj X))
  counit_nat : ∀ {X Y} (f : Hom X Y),
    comp f (counit X) = comp (counit Y) (suspMap (loopMap f))

/-- Iterated suspension `Σ^n X` in a `PointedShiftCat`. -/
def iterSusp (C : PointedShiftCat) : Nat → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => C.suspObj (iterSusp C n X)

/-- A full subcategory of `S` containing `0` and closed under `Σ` and `Ω`. -/
structure FullShiftSubcat (S : PointedShiftCat) where
  P : S.Obj → Prop
  zero_mem : P S.zero
  susp_mem : ∀ {X}, P X → P (S.suspObj X)
  loop_mem : ∀ {X}, P X → P (S.loopObj X)

/-- A spectrally enriched category (graded pointed mapping sets `Map X Y n`
with associative, unital, zero-preserving composition) equipped with a zero
object and a suspension/loop autoequivalence representing the spectrum shift
`Map X (Σ Y) n ≃ Map X Y (n + 1)`. -/
structure SpecEnrichedCat where
  Obj : Type
  Map : Obj → Obj → Nat → Type
  pt : ∀ X Y n, Map X Y n
  id : ∀ X, Map X X 0
  comp : ∀ {X Y Z m n}, Map Y Z n → Map X Y m → Map X Z (n + m)
  id_comp : ∀ {X Y m} (f : Map X Y m),
    cast (congrArg (Map X Y) (Nat.zero_add m)) (comp (id Y) f) = f
  comp_id : ∀ {X Y n} (f : Map X Y n), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z m n k}
    (h : Map Y Z k) (g : Map X Y n) (f : Map W X m),
    comp h (comp g f) =
      cast (congrArg (Map W Z) (Nat.add_assoc k n m)) (comp (comp h g) f)
  comp_pt_left : ∀ {X Y Z m n} (f : Map X Y m), comp (pt Y Z n) f = pt X Z (n + m)
  comp_pt_right : ∀ {X Y Z m n} (g : Map Y Z n), comp g (pt X Y m) = pt X Z (n + m)
  zero : Obj
  toZero_unique : ∀ {X n} (f : Map X zero n), f = pt X zero n
  fromZero_unique : ∀ {X n} (f : Map zero X n), f = pt zero X n
  suspObj : Obj → Obj
  suspMap : ∀ {X Y n}, Map X Y n → Map (suspObj X) (suspObj Y) n
  susp_id : ∀ X, suspMap (id X) = id (suspObj X)
  susp_comp : ∀ {X Y Z m n} (g : Map Y Z n) (f : Map X Y m),
    suspMap (comp g f) = comp (suspMap g) (suspMap f)
  loopObj : Obj → Obj
  loopMap : ∀ {X Y n}, Map X Y n → Map (loopObj X) (loopObj Y) n
  loop_id : ∀ X, loopMap (id X) = id (loopObj X)
  loop_comp : ∀ {X Y Z m n} (g : Map Y Z n) (f : Map X Y m),
    loopMap (comp g f) = comp (loopMap g) (loopMap f)
  unit : ∀ X, Map X (loopObj (suspObj X)) 0
  unitInv : ∀ X, Map (loopObj (suspObj X)) X 0
  unit_inv : ∀ X, comp (unitInv X) (unit X) = id X
  inv_unit : ∀ X, comp (unit X) (unitInv X) = id (loopObj (suspObj X))
  unit_nat : ∀ {X Y} (f : Map X Y 0),
    comp (loopMap (suspMap f)) (unit X) = comp (unit Y) f
  counit : ∀ X, Map (suspObj (loopObj X)) X 0
  counitInv : ∀ X, Map X (suspObj (loopObj X)) 0
  counit_inv : ∀ X, comp (counit X) (counitInv X) = id X
  inv_counit : ∀ X, comp (counitInv X) (counit X) = id (suspObj (loopObj X))
  counit_nat : ∀ {X Y} (f : Map X Y 0),
    comp f (counit X) = comp (counit Y) (suspMap (loopMap f))
  shiftFwd : ∀ {X Y n}, Map X (suspObj Y) n → Map X Y (n + 1)
  shiftBwd : ∀ {X Y n}, Map X Y (n + 1) → Map X (suspObj Y) n
  shift_bwd_fwd : ∀ {X Y n} (f : Map X (suspObj Y) n), shiftBwd (shiftFwd f) = f
  shift_fwd_bwd : ∀ {X Y n} (f : Map X Y (n + 1)), shiftFwd (shiftBwd f) = f
  shift_nat_left : ∀ {W X Y m n} (g : Map X (suspObj Y) n) (f : Map W X m),
    shiftFwd (comp g f) =
      cast (congrArg (Map W Y) (Nat.succ_add n m)) (comp (shiftFwd g) f)

/-- Iterated suspension `Σ^n X` in a `SpecEnrichedCat`. -/
def specIterSusp (E : SpecEnrichedCat) : Nat → E.Obj → E.Obj
  | 0, X => X
  | n + 1, X => E.suspObj (specIterSusp E n X)

/-- A spectrally enriched presheaf on a `PointedShiftCat`: a graded pointed
family `val A n` with a graded contravariant action `gmap` of `Hom_C(A, Σ^m B)`
sending `val B n` to `val A (n + m)`. -/
structure SpecPresheaf (C : PointedShiftCat) where
  val : C.Obj → Nat → Type
  pt : ∀ A n, val A n
  gmap : ∀ {A B m n}, C.Hom A (iterSusp C m B) → val B n → val A (n + m)
  gmap_id : ∀ A n (x : val A n), gmap (m := 0) (C.id A) x = x
  gmap_comp : ∀ {A B D n} (g : C.Hom B D) (f : C.Hom A B) (x : val D n),
    gmap (m := 0) (C.comp g f) x = gmap (m := 0) f (gmap (m := 0) g x)
  gmap_pt : ∀ {A B m n} (f : C.Hom A (iterSusp C m B)),
    gmap f (pt B n) = pt A (n + m)

/-- A spectrally enriched natural transformation of spectral presheaves on `C`. -/
structure SpecPresheafHom {C : PointedShiftCat} (F G : SpecPresheaf C) where
  app : ∀ A n, F.val A n → G.val A n
  nat : ∀ {A B m n} (f : C.Hom A (iterSusp C m B)) (x : F.val B n),
    app A (n + m) (F.gmap f x) = G.gmap f (app B n x)
  pres_pt : ∀ A n, app A n (F.pt A n) = G.pt A n

/-- Pointwise isomorphism of spectral presheaves on `C`. -/
def SpecPresheafIso {C : PointedShiftCat} (F G : SpecPresheaf C) : Prop :=
  ∃ (φ : SpecPresheafHom F G) (ψ : SpecPresheafHom G F),
    (∀ A n x, ψ.app A n (φ.app A n x) = x) ∧
    (∀ A n y, φ.app A n (ψ.app A n y) = y)

/-- Pointwise shift `(Σ F)(A)_n := F(A)_{n+1}` of a spectral presheaf. -/
def shiftPresheaf {C : PointedShiftCat} (F : SpecPresheaf C) : SpecPresheaf C where
  val := fun A n => F.val A (n + 1)
  pt := fun A n => F.pt A (n + 1)
  gmap := fun {A _ m n} f x =>
    cast (congrArg (F.val A) (Nat.succ_add n m)) (F.gmap f x)
  gmap_id := fun A n x => F.gmap_id A (n + 1) x
  gmap_comp := fun g f x => F.gmap_comp g f x
  gmap_pt := fun {A _ m n} f => by
    have h := F.gmap_pt (n := n + 1) f
    rw [h]
    exact (fun {k1 k2} (heq : k1 = k2) => by cases heq; rfl :
      ∀ {k1 k2} (heq : k1 = k2), cast (congrArg (F.val A) heq) (F.pt A k1) = F.pt A k2)
      (Nat.succ_add n m)

/-- Zero spectral presheaf `(0)(A)_n := PUnit`. -/
def zeroPresheaf (C : PointedShiftCat) : SpecPresheaf C where
  val := fun _ _ => PUnit
  pt := fun _ _ => PUnit.unit
  gmap := fun _ _ => PUnit.unit
  gmap_id := fun _ _ _ => rfl
  gmap_comp := fun _ _ _ => rfl
  gmap_pt := fun _ => rfl

/-- Main theorem (MO-483387):
1. (Full shift-closed subcategories) For any `PointedShiftCat` `S` and any
   `FullShiftSubcat S` `U`, the full subcategory on `{ X // U.P X }` admits a
   `PointedShiftCat` structure with identical `Hom` sets, `id`, `comp`, `zero`,
   `suspObj`, and `loopObj`.
2. (Canonical spectral enrichment & equivalence)
   (a) Every `PointedShiftCat` `C` canonically yields a `SpecEnrichedCat` `E`
       with `E.Obj = C.Obj`, `E.Map X Y n = C.Hom X (iterSusp C n Y)` (so
       `E.Map X Y 0 = C.Hom X Y`), and `E.suspObj = C.suspObj`.
   (b) Conversely, every `SpecEnrichedCat` `E` yields an underlying
       `PointedShiftCat` `C` with `C.Obj = E.Obj`, `C.Hom X Y = E.Map X Y 0`,
       and `C.suspObj = E.suspObj`, together with canonical bijections
       `E.Map X (specIterSusp E n Y) 0 ≃ E.Map X Y n` for all `X, Y, n`.
3. (Fully faithful embedding into spectral presheaves closed under shifts)
   For every `PointedShiftCat` `C`, there is a spectral Yoneda assignment
   `y : C.Obj → SpecPresheaf C` such that:
   (a) `y` is fully faithful: for all `X, Y`, there is an explicit bijection
       `SpecPresheafHom (y X) (y Y) ≃ C.Hom X Y` sending identity to identity
       and composition to composition;
   (b) `y C.zero` is isomorphic to `zeroPresheaf C`;
   (c) `y (C.suspObj X)` is isomorphic to `shiftPresheaf (y X)` for all `X`,
       and `shiftPresheaf (y (C.loopObj X))` is isomorphic to `y X` for all `X`. -/
theorem main :
    (∀ (S : PointedShiftCat) (U : FullShiftSubcat S),
      ∃ (C : PointedShiftCat) (hObj : C.Obj = { X : S.Obj // U.P X }),
        ∀ (X Y : { X : S.Obj // U.P X }),
          ∃ (toS : C.Hom (cast hObj.symm X) (cast hObj.symm Y) → S.Hom X.1 Y.1)
            (ofS : S.Hom X.1 Y.1 → C.Hom (cast hObj.symm X) (cast hObj.symm Y)),
            (∀ f, ofS (toS f) = f) ∧ (∀ g, toS (ofS g) = g)) ∧
    (∀ C : PointedShiftCat,
      ∃ (E : SpecEnrichedCat) (hObj : E.Obj = C.Obj),
        (∀ X Y n, E.Map (cast hObj.symm X) (cast hObj.symm Y) n =
          C.Hom X (iterSusp C n Y)) ∧
        (∀ X, E.suspObj (cast hObj.symm X) = cast hObj.symm (C.suspObj X))) ∧
    (∀ E : SpecEnrichedCat,
      ∃ (C : PointedShiftCat) (hObj : C.Obj = E.Obj)
        (toSpec : ∀ X Y n, E.Map X (specIterSusp E n Y) 0 → E.Map X Y n)
        (ofSpec : ∀ X Y n, E.Map X Y n → E.Map X (specIterSusp E n Y) 0),
        (∀ X Y, C.Hom (cast hObj.symm X) (cast hObj.symm Y) = E.Map X Y 0) ∧
        (∀ X, C.suspObj (cast hObj.symm X) = cast hObj.symm (E.suspObj X)) ∧
        (∀ X Y n f, ofSpec X Y n (toSpec X Y n f) = f) ∧
        (∀ X Y n g, toSpec X Y n (ofSpec X Y n g) = g)) ∧
    (∀ C : PointedShiftCat,
      ∃ (y : C.Obj → SpecPresheaf C)
        (toHom : ∀ {X Y}, SpecPresheafHom (y X) (y Y) → C.Hom X Y)
        (ofHom : ∀ {X Y}, C.Hom X Y → SpecPresheafHom (y X) (y Y)),
        (∀ {X Y} (α : SpecPresheafHom (y X) (y Y)), ofHom (toHom α) = α) ∧
        (∀ {X Y} (f : C.Hom X Y), toHom (ofHom f) = f) ∧
        (∀ X A n x, (ofHom (C.id X)).app A n x = x) ∧
        (∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y) A n x,
          (ofHom (C.comp g f)).app A n x = (ofHom g).app A n ((ofHom f).app A n x)) ∧
        SpecPresheafIso (y C.zero) (zeroPresheaf C) ∧
        (∀ X, SpecPresheafIso (y (C.suspObj X)) (shiftPresheaf (y X))) ∧
        (∀ X, SpecPresheafIso (shiftPresheaf (y (C.loopObj X))) (y X))) := by
  sorry

end OMA.S_mo_483387
