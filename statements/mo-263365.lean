import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_263365

/-!
# Drinfeld Quotient of Strict Finite I-Cell DG-Categories (MO-263365)

Given a commutative ring `R`, Tabuada's Morita (and Dwyer-Kan) model structure
on small dg-categories over `R` has generating cofibrations `I` consisting of:
- `Q : empty -> A` (freely adjoining a new isolated object), and
- `P(n) : S(n) -> D(n)` (freely adjoining a degree `n - 1` morphism with
  prescribed closed degree `n` boundary).

A strict finite `I`-cell dg-category `H` is obtained from an initial (empty)
dg-category by finitely many pushouts along `I`. Given any full dg-inclusion
`G -> H` (determined by a decidable subset of objects `inG : H.Obj -> Bool`),
Drinfeld's explicit dg-quotient `H / G` is obtained by freely adjoining a
degree `-1` endomorphism `h_x` with `d(h_x) = id_x` for each object `x` of `G`.

We formalize small dg-categories over a commutative ring `R`, strict finite
`I`-cell chains via exact categorical pushouts along `Q` and `P(n)`, and
Drinfeld quotients via their universal property, and prove that `H / G` is
itself a strict finite `I`-cell with exact cell count, contracting every object
of `G`, together with concrete positive and negative non-degeneracy witnesses
over `Int`.
-/

/-- Commutative ring data (constructive, lightweight). -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Koszul sign `(-1)^n` in `R`. -/
def signPow (R : CommRingData) (n : Int) : R.Carrier :=
  if n % 2 = 0 then R.one else R.neg R.one

/-- Standard ring of integers as `CommRingData`. -/
def intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-! ### Small DG-Categories and DG-Functors -/

/-- Raw data of a small dg-category over `R` (total Z-graded Hom modules). -/
structure RawDgCat (R : CommRingData) where
  Obj : Type
  Hom : Obj → Obj → Type
  zero : ∀ x y, Hom x y
  add : ∀ {x y}, Hom x y → Hom x y → Hom x y
  neg : ∀ {x y}, Hom x y → Hom x y
  smul : ∀ {x y}, R.Carrier → Hom x y → Hom x y
  proj : ∀ {x y}, Int → Hom x y → Hom x y
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  d : ∀ {x y}, Hom x y → Hom x y

/-- Homogeneity of a morphism in cohomological degree `n`. -/
def RawDgCat.IsHomog {R : CommRingData} (C : RawDgCat R) {x y : C.Obj}
    (n : Int) (f : C.Hom x y) : Prop :=
  C.proj n f = f

/-- Full axioms of a small dg-category over `R`. -/
structure IsDgCat {R : CommRingData} (C : RawDgCat R) : Prop where
  add_assoc : ∀ {x y} (f g h : C.Hom x y), C.add (C.add f g) h = C.add f (C.add g h)
  zero_add : ∀ {x y} (f : C.Hom x y), C.add (C.zero x y) f = f
  add_zero : ∀ {x y} (f : C.Hom x y), C.add f (C.zero x y) = f
  add_comm : ∀ {x y} (f g : C.Hom x y), C.add f g = C.add g f
  add_left_neg : ∀ {x y} (f : C.Hom x y), C.add (C.neg f) f = C.zero x y
  smul_add : ∀ {x y} (r : R.Carrier) (f g : C.Hom x y),
    C.smul r (C.add f g) = C.add (C.smul r f) (C.smul r g)
  add_smul : ∀ {x y} (r s : R.Carrier) (f : C.Hom x y),
    C.smul (R.add r s) f = C.add (C.smul r f) (C.smul s f)
  mul_smul : ∀ {x y} (r s : R.Carrier) (f : C.Hom x y),
    C.smul (R.mul r s) f = C.smul r (C.smul s f)
  one_smul : ∀ {x y} (f : C.Hom x y), C.smul R.one f = f
  proj_add : ∀ {x y} (n : Int) (f g : C.Hom x y),
    C.proj n (C.add f g) = C.add (C.proj n f) (C.proj n g)
  proj_smul : ∀ {x y} (n : Int) (r : R.Carrier) (f : C.Hom x y),
    C.proj n (C.smul r f) = C.smul r (C.proj n f)
  proj_idem : ∀ {x y} (n : Int) (f : C.Hom x y), C.proj n (C.proj n f) = C.proj n f
  proj_orth : ∀ {x y} (m n : Int) (f : C.Hom x y), m ≠ n → C.proj m (C.proj n f) = C.zero x y
  deg_ext : ∀ {x y} (f g : C.Hom x y), (∀ n, C.proj n f = C.proj n g) → f = g
  comp_assoc : ∀ {w x y z} (f : C.Hom y z) (g : C.Hom x y) (h : C.Hom w x),
    C.comp (C.comp f g) h = C.comp f (C.comp g h)
  id_comp : ∀ {x y} (f : C.Hom x y), C.comp (C.id y) f = f
  comp_id : ∀ {x y} (f : C.Hom x y), C.comp f (C.id x) = f
  id_homog : ∀ x, C.IsHomog 0 (C.id x)
  comp_add_left : ∀ {x y z} (f₁ f₂ : C.Hom y z) (g : C.Hom x y),
    C.comp (C.add f₁ f₂) g = C.add (C.comp f₁ g) (C.comp f₂ g)
  comp_add_right : ∀ {x y z} (f : C.Hom y z) (g₁ g₂ : C.Hom x y),
    C.comp f (C.add g₁ g₂) = C.add (C.comp f g₁) (C.comp f g₂)
  comp_smul_left : ∀ {x y z} (r : R.Carrier) (f : C.Hom y z) (g : C.Hom x y),
    C.comp (C.smul r f) g = C.smul r (C.comp f g)
  comp_smul_right : ∀ {x y z} (r : R.Carrier) (f : C.Hom y z) (g : C.Hom x y),
    C.comp f (C.smul r g) = C.smul r (C.comp f g)
  comp_homog : ∀ {x y z} (m n : Int) (f : C.Hom y z) (g : C.Hom x y),
    C.IsHomog m f → C.IsHomog n g → C.IsHomog (m + n) (C.comp f g)
  d_add : ∀ {x y} (f g : C.Hom x y), C.d (C.add f g) = C.add (C.d f) (C.d g)
  d_smul : ∀ {x y} (r : R.Carrier) (f : C.Hom x y), C.d (C.smul r f) = C.smul r (C.d f)
  d_homog : ∀ {x y} (n : Int) (f : C.Hom x y), C.IsHomog n f → C.IsHomog (n + 1) (C.d f)
  d_comp : ∀ {x y z} (m : Int) (f : C.Hom y z) (g : C.Hom x y),
    C.IsHomog m f →
    C.d (C.comp f g) = C.add (C.comp (C.d f) g) (C.smul (signPow R m) (C.comp f (C.d g)))
  d_d : ∀ {x y} (f : C.Hom x y), C.d (C.d f) = C.zero x y

/-- Raw data of a dg-functor between raw dg-categories. -/
structure RawDgFunctor {R : CommRingData} (C D : RawDgCat R) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)

/-- Axioms of a dg-functor. -/
structure IsDgFunctor {R : CommRingData} {C D : RawDgCat R} (F : RawDgFunctor C D) : Prop where
  map_add : ∀ {x y} (f g : C.Hom x y), F.map (C.add f g) = D.add (F.map f) (F.map g)
  map_smul : ∀ {x y} (r : R.Carrier) (f : C.Hom x y), F.map (C.smul r f) = D.smul r (F.map f)
  map_proj : ∀ {x y} (n : Int) (f : C.Hom x y), F.map (C.proj n f) = D.proj n (F.map f)
  map_id : ∀ x, F.map (C.id x) = D.id (F.obj x)
  map_comp : ∀ {x y z} (f : C.Hom y z) (g : C.Hom x y),
    F.map (C.comp f g) = D.comp (F.map f) (F.map g)
  map_d : ∀ {x y} (f : C.Hom x y), F.map (C.d f) = D.d (F.map f)

/-- Bundled dg-functor. -/
abbrev DgFunctor {R : CommRingData} (C D : RawDgCat R) : Type :=
  { F : RawDgFunctor C D // IsDgFunctor F }

/-- Composition of raw dg-functors. -/
def compRawDgFunctor {R : CommRingData} {A B C : RawDgCat R}
    (G : RawDgFunctor B C) (F : RawDgFunctor A B) : RawDgFunctor A C where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)

/-- Composition of bundled dg-functors. -/
def compDgFunctor {R : CommRingData} {A B C : RawDgCat R}
    (G : DgFunctor B C) (F : DgFunctor A B) : DgFunctor A C :=
  ⟨compRawDgFunctor G.val F.val, {
    map_add := fun f g => by dsimp [compRawDgFunctor]; rw [F.property.map_add, G.property.map_add]
    map_smul := fun r f => by dsimp [compRawDgFunctor]; rw [F.property.map_smul, G.property.map_smul]
    map_proj := fun n f => by dsimp [compRawDgFunctor]; rw [F.property.map_proj, G.property.map_proj]
    map_id := fun x => by dsimp [compRawDgFunctor]; rw [F.property.map_id, G.property.map_id]
    map_comp := fun f g => by dsimp [compRawDgFunctor]; rw [F.property.map_comp, G.property.map_comp]
    map_d := fun f => by dsimp [compRawDgFunctor]; rw [F.property.map_d, G.property.map_d]
  }⟩

/-! ### Generating Cofibrations `I` and Strict Finite I-Cell DG-Categories -/

/-- Initial (empty) dg-category universal property. -/
def IsInitialDgCat {R : CommRingData} (C : RawDgCat R) : Prop :=
  (C.Obj → False) ∧
  ∀ (D : RawDgCat R), IsDgCat D → ∃ F : DgFunctor C D, ∀ G : DgFunctor C D, G = F

/-- Pushout universal property of `Q : empty -> A` (freely adjoining one object `newObj`). -/
def IsAttachObjPushout {R : CommRingData} (C C' : RawDgCat R)
    (incl : DgFunctor C C') (newObj : C'.Obj) : Prop :=
  ∀ (D : RawDgCat R), IsDgCat D →
    ∃ e : Equiv (DgFunctor C' D) (DgFunctor C D × D.Obj),
      ∀ F, e.toFun F = (compDgFunctor F incl, F.val.obj newObj)

/-- Universal cone for a `P(deg + 1) : S(deg + 1) -> D(deg + 1)` pushout into `D`. -/
structure AttachMorCone {R : CommRingData} (C : RawDgCat R)
    (src tgt : C.Obj) (deg : Int) (z : C.Hom src tgt) (D : RawDgCat R) where
  base : DgFunctor C D
  img : D.Hom (base.val.obj src) (base.val.obj tgt)
  img_homog : D.IsHomog deg img
  img_d : D.d img = base.val.map z

/-- Canonical restriction map for a `P(deg + 1)` pushout. -/
def attachMorRestrict {R : CommRingData} {C C' D : RawDgCat R}
    (incl : DgFunctor C C') (src tgt : C.Obj) (deg : Int) (z : C.Hom src tgt)
    (newMor : C'.Hom (incl.val.obj src) (incl.val.obj tgt))
    (hnew_homog : C'.IsHomog deg newMor) (hnew_d : C'.d newMor = incl.val.map z)
    (F : DgFunctor C' D) : AttachMorCone C src tgt deg z D where
  base := compDgFunctor F incl
  img := F.val.map newMor
  img_homog := by
    dsimp [RawDgCat.IsHomog, compDgFunctor, compRawDgFunctor]
    rw [← F.property.map_proj, hnew_homog]
  img_d := by
    dsimp [compDgFunctor, compRawDgFunctor]
    rw [← F.property.map_d, hnew_d]

/-- Pushout universal property of `P(deg + 1) : S(deg + 1) -> D(deg + 1)`. -/
def IsAttachMorPushout {R : CommRingData} (C C' : RawDgCat R)
    (incl : DgFunctor C C') (src tgt : C.Obj) (deg : Int) (z : C.Hom src tgt)
    (newMor : C'.Hom (incl.val.obj src) (incl.val.obj tgt))
    (hnew_homog : C'.IsHomog deg newMor) (hnew_d : C'.d newMor = incl.val.map z) : Prop :=
  ∀ (D : RawDgCat R), IsDgCat D →
    ∃ e : Equiv (DgFunctor C' D) (AttachMorCone C src tgt deg z D),
      ∀ F, e.toFun F = attachMorRestrict incl src tgt deg z newMor hnew_homog hnew_d F

/-- A strict finite `I`-cell presentation of a small dg-category `C`:
    built from an initial dg-category by finitely many pushouts along `Q` and `P(n)`. -/
inductive FiniteICellChain {R : CommRingData} : RawDgCat R → Type 1 where
  | empty (C : RawDgCat R) (hcat : IsDgCat C) (hinit : IsInitialDgCat C) :
      FiniteICellChain C
  | attachObj {C C' : RawDgCat R} (chain : FiniteICellChain C)
      (hcat' : IsDgCat C') (incl : DgFunctor C C') (newObj : C'.Obj)
      (hpush : IsAttachObjPushout C C' incl newObj) :
      FiniteICellChain C'
  | attachMor {C C' : RawDgCat R} (chain : FiniteICellChain C)
      (hcat' : IsDgCat C') (incl : DgFunctor C C')
      (src tgt : C.Obj) (deg : Int) (z : C.Hom src tgt)
      (hz_homog : C.IsHomog (deg + 1) z) (hz_closed : C.d z = C.zero src tgt)
      (newMor : C'.Hom (incl.val.obj src) (incl.val.obj tgt))
      (hnew_homog : C'.IsHomog deg newMor)
      (hnew_d : C'.d newMor = incl.val.map z)
      (hpush : IsAttachMorPushout C C' incl src tgt deg z newMor hnew_homog hnew_d) :
      FiniteICellChain C'

/-- Total number of `I`-cell attachments (object cells + morphism cells). -/
def FiniteICellChain.cellCount {R : CommRingData} :
    {C : RawDgCat R} → FiniteICellChain C → Nat
  | _, .empty _ _ _ => 0
  | _, .attachObj chain _ _ _ _ => chain.cellCount + 1
  | _, .attachMor chain _ _ _ _ _ _ _ _ _ _ _ _ => chain.cellCount + 1

/-- Number of object cells (`Q`-attachments) in a strict finite `I`-cell chain. -/
def FiniteICellChain.objCount {R : CommRingData} :
    {C : RawDgCat R} → FiniteICellChain C → Nat
  | _, .empty _ _ _ => 0
  | _, .attachObj chain _ _ _ _ => chain.objCount + 1
  | _, .attachMor chain _ _ _ _ _ _ _ _ _ _ _ _ => chain.objCount

/-- Number of objects selected by `inG : C.Obj -> Bool` along a strict finite `I`-cell chain. -/
def FiniteICellChain.countSelected {R : CommRingData} :
    {C : RawDgCat R} → FiniteICellChain C → (C.Obj → Bool) → Nat
  | _, .empty _ _ _, _ => 0
  | _, .attachObj chain _ incl newObj _, inG =>
      chain.countSelected (fun x => inG (incl.val.obj x)) + (if inG newObj then 1 else 0)
  | _, .attachMor chain _ incl _ _ _ _ _ _ _ _ _ _, inG =>
      chain.countSelected (fun x => inG (incl.val.obj x))

/-! ### Drinfeld Quotient Universal Property -/

/-- Universal Drinfeld cone: a dg-functor `H -> D` together with contracting
    degree `-1` endomorphisms `h_x` (`d h_x = id_{F x}`) for every `x` with `inG x = true`. -/
structure DrinfeldCone {R : CommRingData} (H : RawDgCat R)
    (inG : H.Obj → Bool) (D : RawDgCat R) where
  base : DgFunctor H D
  contract : ∀ (x : H.Obj), inG x = true → D.Hom (base.val.obj x) (base.val.obj x)
  contract_homog : ∀ (x : H.Obj) (hx : inG x = true),
    D.IsHomog (-1) (contract x hx)
  contract_d : ∀ (x : H.Obj) (hx : inG x = true),
    D.d (contract x hx) = D.id (base.val.obj x)

/-- Canonical restriction map for a Drinfeld quotient. -/
def drinfeldRestrict {R : CommRingData} {H Q D : RawDgCat R}
    (incl : DgFunctor H Q) (inG : H.Obj → Bool)
    (eps : ∀ (x : H.Obj), inG x = true → Q.Hom (incl.val.obj x) (incl.val.obj x))
    (heps_homog : ∀ x hx, Q.IsHomog (-1) (eps x hx))
    (heps_d : ∀ x hx, Q.d (eps x hx) = Q.id (incl.val.obj x))
    (F : DgFunctor Q D) : DrinfeldCone H inG D where
  base := compDgFunctor F incl
  contract := fun x hx => F.val.map (eps x hx)
  contract_homog := fun x hx => by
    dsimp [RawDgCat.IsHomog, compDgFunctor, compRawDgFunctor]
    rw [← F.property.map_proj, heps_homog x hx]
  contract_d := fun x hx => by
    dsimp [compDgFunctor, compRawDgFunctor]
    rw [← F.property.map_d, heps_d x hx, F.property.map_id]

/-- Exact universal property of Drinfeld's dg-quotient `H / G` for a full
    dg-subcategory determined by `inG : H.Obj -> Bool`. -/
def IsDrinfeldQuotient {R : CommRingData} (H Q : RawDgCat R)
    (incl : DgFunctor H Q) (inG : H.Obj → Bool)
    (eps : ∀ (x : H.Obj), inG x = true → Q.Hom (incl.val.obj x) (incl.val.obj x)) : Prop :=
  ∃ (heps_homog : ∀ x hx, Q.IsHomog (-1) (eps x hx))
    (heps_d : ∀ x hx, Q.d (eps x hx) = Q.id (incl.val.obj x)),
    ∀ (D : RawDgCat R), IsDgCat D →
      ∃ e : Equiv (DgFunctor Q D) (DrinfeldCone H inG D),
        ∀ F, e.toFun F = drinfeldRestrict incl inG eps heps_homog heps_d F

/-! ### Concrete Negative Witness: Infinite Discrete DG-Category over `Int` -/

/-- Infinite-object discrete dg-category over `Int` with `Obj = Nat`. -/
def natDiscreteRawDgCat : RawDgCat intRing where
  Obj := Nat
  Hom := fun m n => { v : Int // m ≠ n → v = 0 }
  zero := fun _ _ => ⟨0, fun _ => rfl⟩
  add := fun f g => ⟨f.val + g.val, fun h => by rw [f.property h, g.property h]; rfl⟩
  neg := fun f => ⟨-f.val, fun h => by rw [f.property h]; rfl⟩
  smul := fun (r : Int) f => ⟨r * f.val, fun h => by rw [f.property h, Int.mul_zero]⟩
  proj := fun k f => ⟨if k = 0 then f.val else 0, fun h => by split; exact f.property h; rfl⟩
  id := fun _ => ⟨1, fun h => False.elim (h rfl)⟩
  comp := fun {x y z} f g =>
    ⟨f.val * g.val, fun hxz => by
      by_cases hxy : x = y
      · subst hxy
        rw [f.property hxz, Int.zero_mul]
      · rw [g.property hxy, Int.mul_zero]⟩
  d := fun _ => ⟨0, fun _ => rfl⟩

/-! ### Main Theorem -/

/--
**MO-263365 (Drinfeld Quotient of Strict Finite I-Cell DG-Categories)**:

1. **Strict finite I-cell closure, universal property, and contractibility**:
   For any commutative ring `R`, any strict finite `I`-cell dg-category `H`
   (witnessed by `chain : FiniteICellChain H`), and any full dg-subcategory
   `inG : H.Obj -> Bool`, there exists a Drinfeld dg-quotient `Q` of `H` by `G`
   (with quotient dg-functor `incl : DgFunctor H Q` and contracting degree `-1`
   endomorphisms `eps`) such that:
   - `Q` is itself a strict finite `I`-cell dg-category (`chainQ : FiniteICellChain Q`)
     with `chainQ.objCount = chain.objCount` and
     `chainQ.cellCount = chain.cellCount + chain.countSelected inG`;
   - `(Q, incl, eps)` satisfies the exact Drinfeld quotient universal property
     `IsDrinfeldQuotient H Q incl inG eps`;
   - Every object `x` with `inG x = true` is contractible in `Q`: for every
     `y : Q.Obj` and every degree `k : Int`, every closed homogeneous morphism
     `incl x -> y` or `y -> incl x` is a coboundary.
2. **Positive non-degeneracy witness (`A_2 / {0}` over `Int`)**:
   There exists a strict finite `I`-cell dg-category `H` over `Int` with two
   distinct objects `x₀ ≠ x₁`, a nonzero closed degree-0 morphism `g : x₀ -> x₁`,
   and a full dg-subcategory `inG` with `inG x₀ = true` and `inG x₁ = false`,
   such that in ANY Drinfeld quotient `(Q, incl, eps)` of `(H, inG)`,
   `incl x₀` is contractible while `incl x₁` is NOT contractible.
3. **Negative non-degeneracy witness (necessity of finiteness)**:
   `natDiscreteRawDgCat` is a genuine small dg-category over `Int`, and no
   dg-functor from any strict finite `I`-cell dg-category over `Int` into
   `natDiscreteRawDgCat` is surjective on objects (so `natDiscreteRawDgCat`
   admits no `FiniteICellChain`).
-/
theorem main :
    (∀ (R : CommRingData) (H : RawDgCat R) (chain : FiniteICellChain H)
        (inG : H.Obj → Bool),
      ∃ (Q : RawDgCat R) (incl : DgFunctor H Q)
        (eps : ∀ (x : H.Obj), inG x = true → Q.Hom (incl.val.obj x) (incl.val.obj x)),
        IsDgCat Q ∧
        (∃ chainQ : FiniteICellChain Q,
          chainQ.objCount = chain.objCount ∧
          chainQ.cellCount = chain.cellCount + chain.countSelected inG) ∧
        IsDrinfeldQuotient H Q incl inG eps ∧
        (∀ (x : H.Obj), inG x = true → ∀ (y : Q.Obj) (k : Int),
          (∀ u : Q.Hom (incl.val.obj x) y,
            Q.IsHomog k u → Q.d u = Q.zero (incl.val.obj x) y →
            ∃ v : Q.Hom (incl.val.obj x) y, Q.IsHomog (k - 1) v ∧ Q.d v = u) ∧
          (∀ u : Q.Hom y (incl.val.obj x),
            Q.IsHomog k u → Q.d u = Q.zero y (incl.val.obj x) →
            ∃ v : Q.Hom y (incl.val.obj x), Q.IsHomog (k - 1) v ∧ Q.d v = u))) ∧
    (∃ (H : RawDgCat intRing) (_ : FiniteICellChain H)
        (x₀ x₁ : H.Obj) (g : H.Hom x₀ x₁) (inG : H.Obj → Bool),
      x₀ ≠ x₁ ∧
      H.IsHomog 0 g ∧ H.d g = H.zero x₀ x₁ ∧ g ≠ H.zero x₀ x₁ ∧
      inG x₀ = true ∧ inG x₁ = false ∧
      ∀ (Q : RawDgCat intRing) (incl : DgFunctor H Q)
        (eps : ∀ (x : H.Obj), inG x = true → Q.Hom (incl.val.obj x) (incl.val.obj x)),
        IsDgCat Q → IsDrinfeldQuotient H Q incl inG eps →
        (∃ e : Q.Hom (incl.val.obj x₀) (incl.val.obj x₀),
          Q.IsHomog (-1) e ∧ Q.d e = Q.id (incl.val.obj x₀)) ∧
        (¬ ∃ e : Q.Hom (incl.val.obj x₁) (incl.val.obj x₁),
          Q.IsHomog (-1) e ∧ Q.d e = Q.id (incl.val.obj x₁))) ∧
    (IsDgCat natDiscreteRawDgCat ∧
      ∀ (H : RawDgCat intRing), FiniteICellChain H →
        ∀ (F : DgFunctor H natDiscreteRawDgCat),
          ∃ n : Nat, ∀ x : H.Obj, F.val.obj x ≠ n) := by
  sorry

end OMA.S_mo_263365
