import Mathlib.Logic.Basic

/-!
# Categorical Definition of Graded (Coloured) Algebras (MO 261454)

Formalizes the Grothendieck-fibration and braided-monoidal framework for
graded (coloured) algebras over an `R`-linear symmetric monoidal category `C`:

1. **Category `GrCat C` and Strict Grothendieck Fibration**: Objects are pairs
   `(A, G)` of a commutative additive monoid `A` and a family `G : A -> C.Obj`;
   morphisms `(f, phi) : (A, G) -> (B, H)` consist of a monoid homomorphism
   `f : A -> B` and a family `phi_a : G a -> H (f a)`. The forgetful functor
   `GrCat C -> AbM` is a strict Grothendieck fibration whose cartesian lifts
   are `(f, id)` with strictly functorial pullback `f^* H = H o f`.
2. **Symmetric Monoidal Structure on `GrCat C`**: The external tensor product
   `(A, G) x (B, H) = (A x B, (a, b) |-> G a (x) H b)` with unit `(1, I)` makes
   `GrCat C` a symmetric monoidal category (associator, unitors, and symmetry
   satisfying pentagon, triangle, hexagon, and involution laws).
3. **Graded Algebras as Monoids in `GrCat C`**: Monoids in `GrCat C` lying over
   the addition `+ : A x A -> A` and zero `0 : 1 -> A` of `A` correspond
   bijectively to `A`-graded algebras `(G, gamma, eta)` in `C`.
4. **Scalar 2-Cells and Commutation Factors (Bourbaki / Scheunert)**: The
   `R`-scalar 2-cells `rho : u => v` (`u = rho . v`) compose vertically and
   horizontally via multiplication in `R` and satisfy the interchange law.
   Any bicharacter `eps : A x A -> R^x` automatically satisfies `eps(a, 0) = 1`
   and `eps(0, b) = 1`, induces a twisted braiding `tau^eps_{a,b} = eps(a,b) . tau`
   satisfying both hexagon identities (and symmetry iff `eps(a,b) * eps(b,a) = 1`),
   and makes `eps`-commutativity of an `A`-graded algebra equivalent to
   commutativity under `tau^eps` (forcing `eps(a,b) * eps(b,a) = 1` whenever
   `gamma_{a,b}` is `R`-faithful).
-/

namespace OMA.S_mo_261454

/-- A commutative ring (providing the base scalars `R`). -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A commutative additive monoid (an object of `AbM`). -/
structure CommAddMon where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a

/-- A homomorphism of commutative additive monoids (a morphism of `AbM`). -/
structure MonHom (A B : CommAddMon) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Identity monoid homomorphism. -/
def MonHom.id (A : CommAddMon) : MonHom A A where
  toFun a := a
  map_zero := rfl
  map_add _ _ := rfl

/-- Composition of monoid homomorphisms. -/
def MonHom.comp {A B C : CommAddMon} (g : MonHom B C) (f : MonHom A B) : MonHom A C where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add a b := by rw [f.map_add, g.map_add]

/-- The trivial one-element commutative monoid `1` in `AbM`. -/
def unitMon : CommAddMon where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl

/-- Product of two commutative monoids in `AbM`. -/
def prodMon (A B : CommAddMon) : CommAddMon where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  add_assoc x y z := by
    show (A.add (A.add x.1 y.1) z.1, B.add (B.add x.2 y.2) z.2) =
      (A.add x.1 (A.add y.1 z.1), B.add x.2 (B.add y.2 z.2))
    rw [A.add_assoc, B.add_assoc]
  add_comm x y := by
    show (A.add x.1 y.1, B.add x.2 y.2) = (A.add y.1 x.1, B.add y.2 x.2)
    rw [A.add_comm, B.add_comm]
  zero_add x := by
    show (A.add A.zero x.1, B.add B.zero x.2) = x
    rw [A.zero_add, B.zero_add]

/-- Addition as a monoid homomorphism `A x A -> A` (valid since `A` is commutative). -/
def addMonHom (A : CommAddMon) : MonHom (prodMon A A) A where
  toFun x := A.add x.1 x.2
  map_zero := A.zero_add A.zero
  map_add x y := by
    show A.add (A.add x.1 y.1) (A.add x.2 y.2) = A.add (A.add x.1 x.2) (A.add y.1 y.2)
    rw [A.add_assoc, ← A.add_assoc y.1 x.2 y.2, A.add_comm y.1 x.2,
        A.add_assoc x.2 y.1 y.2, ← A.add_assoc]

/-- Zero as a monoid homomorphism `1 -> A`. -/
def zeroMonHom (A : CommAddMon) : MonHom unitMon A where
  toFun _ := A.zero
  map_zero := rfl
  map_add _ _ := (A.zero_add A.zero).symm

/-- Swap isomorphism `A x B -> B x A` in `AbM`. -/
def swapMonHom (A B : CommAddMon) : MonHom (prodMon A B) (prodMon B A) where
  toFun x := (x.2, x.1)
  map_zero := rfl
  map_add _ _ := rfl

/-- Associator isomorphism `(A x B) x C -> A x (B x C)` in `AbM`. -/
def assocMonHom (A B C : CommAddMon) :
    MonHom (prodMon (prodMon A B) C) (prodMon A (prodMon B C)) where
  toFun x := (x.1.1, (x.1.2, x.2))
  map_zero := rfl
  map_add _ _ := rfl

/-- Left unitor isomorphism `1 x A -> A` in `AbM`. -/
def leftUnitMonHom (A : CommAddMon) : MonHom (prodMon unitMon A) A where
  toFun x := x.2
  map_zero := rfl
  map_add _ _ := rfl

/-- Right unitor isomorphism `A x 1 -> A` in `AbM`. -/
def rightUnitMonHom (A : CommAddMon) : MonHom (prodMon A unitMon) A where
  toFun x := x.1
  map_zero := rfl
  map_add _ _ := rfl

/-- Product of two monoid homomorphisms. -/
def prodMapMonHom {A1 A2 B1 B2 : CommAddMon} (f : MonHom A1 B1) (g : MonHom A2 B2) :
    MonHom (prodMon A1 A2) (prodMon B1 B2) where
  toFun x := (f.toFun x.1, g.toFun x.2)
  map_zero := by
    show (f.toFun A1.zero, g.toFun A2.zero) = (B1.zero, B2.zero)
    rw [f.map_zero, g.map_zero]
  map_add x y := by
    show (f.toFun (A1.add x.1 y.1), g.toFun (A2.add x.2 y.2)) =
      (B1.add (f.toFun x.1) (f.toFun y.1), B2.add (g.toFun x.2) (g.toFun y.2))
    rw [f.map_add, g.map_add]

/-- An `R`-linear symmetric monoidal category `C`. -/
structure SymMonLinearCat (R : CommRingData) where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  -- R-scalar action on morphisms
  smul : ∀ {X Y : Obj}, R.Carrier → Hom X Y → Hom X Y
  one_smul : ∀ {X Y : Obj} (f : Hom X Y), smul R.one f = f
  mul_smul : ∀ {X Y : Obj} (r s : R.Carrier) (f : Hom X Y),
    smul (R.mul r s) f = smul r (smul s f)
  comp_smul : ∀ {X Y Z : Obj} (r : R.Carrier) (g : Hom Y Z) (f : Hom X Y),
    comp g (smul r f) = smul r (comp g f)
  smul_comp : ∀ {X Y Z : Obj} (r : R.Carrier) (g : Hom Y Z) (f : Hom X Y),
    comp (smul r g) f = smul r (comp g f)
  -- Symmetric monoidal structure
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {X1 X2 Y1 Y2 : Obj}, Hom X1 Y1 → Hom X2 Y2 → Hom (tensor X1 X2) (tensor Y1 Y2)
  tensorHom_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensor X Y)
  tensorHom_comp : ∀ {X1 X2 Y1 Y2 Z1 Z2 : Obj}
    (g1 : Hom Y1 Z1) (g2 : Hom Y2 Z2) (f1 : Hom X1 Y1) (f2 : Hom X2 Y2),
    comp (tensorHom g1 g2) (tensorHom f1 f2) = tensorHom (comp g1 f1) (comp g2 f2)
  smul_tensorHom : ∀ {X1 X2 Y1 Y2 : Obj} (r : R.Carrier) (f1 : Hom X1 Y1) (f2 : Hom X2 Y2),
    tensorHom (smul r f1) f2 = smul r (tensorHom f1 f2)
  tensorHom_smul : ∀ {X1 X2 Y1 Y2 : Obj} (r : R.Carrier) (f1 : Hom X1 Y1) (f2 : Hom X2 Y2),
    tensorHom f1 (smul r f2) = smul r (tensorHom f1 f2)
  assoc : ∀ X Y Z : Obj, Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  assoc_inv : ∀ X Y Z : Obj, Hom (tensor X (tensor Y Z)) (tensor (tensor X Y) Z)
  assoc_hom_inv : ∀ X Y Z : Obj, comp (assoc_inv X Y Z) (assoc X Y Z) = id _
  assoc_inv_hom : ∀ X Y Z : Obj, comp (assoc X Y Z) (assoc_inv X Y Z) = id _
  assoc_nat : ∀ {X1 Y1 Z1 X2 Y2 Z2 : Obj}
    (f : Hom X1 X2) (g : Hom Y1 Y2) (h : Hom Z1 Z2),
    comp (assoc X2 Y2 Z2) (tensorHom (tensorHom f g) h) =
      comp (tensorHom f (tensorHom g h)) (assoc X1 Y1 Z1)
  leftUnitor : ∀ X : Obj, Hom (tensor unit X) X
  rightUnitor : ∀ X : Obj, Hom (tensor X unit) X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (leftUnitor Y) (tensorHom (id unit) f) = comp f (leftUnitor X)
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (rightUnitor Y) (tensorHom f (id unit)) = comp f (rightUnitor X)
  pentagon : ∀ W X Y Z : Obj,
    comp (assoc W X (tensor Y Z)) (assoc (tensor W X) Y Z) =
      comp (tensorHom (id W) (assoc X Y Z))
        (comp (assoc W (tensor X Y) Z) (tensorHom (assoc W X Y) (id Z)))
  triangle : ∀ X Y : Obj,
    comp (tensorHom (id X) (leftUnitor Y)) (assoc X unit Y) =
      tensorHom (rightUnitor X) (id Y)
  braid : ∀ X Y : Obj, Hom (tensor X Y) (tensor Y X)
  braid_nat : ∀ {X1 Y1 X2 Y2 : Obj} (f : Hom X1 X2) (g : Hom Y1 Y2),
    comp (braid X2 Y2) (tensorHom f g) = comp (tensorHom g f) (braid X1 Y1)
  braid_inv : ∀ X Y : Obj, comp (braid Y X) (braid X Y) = id (tensor X Y)
  hexagon1 : ∀ X Y Z : Obj,
    comp (assoc Y Z X) (comp (braid X (tensor Y Z)) (assoc X Y Z)) =
      comp (tensorHom (id Y) (braid X Z))
        (comp (assoc Y X Z) (tensorHom (braid X Y) (id Z)))
  hexagon2 : ∀ X Y Z : Obj,
    comp (assoc_inv Z X Y) (comp (braid (tensor X Y) Z) (assoc_inv X Y Z)) =
      comp (tensorHom (braid X Z) (id Y))
        (comp (assoc_inv X Z Y) (tensorHom (id X) (braid Y Z)))

/-- An object of `Gr.C`: a commutative monoid `A` together with an `A`-graded
    family `G : A -> C.Obj`. -/
structure GrObj {R : CommRingData} (C : SymMonLinearCat R) where
  grade : CommAddMon
  obj : grade.Carrier → C.Obj

/-- A morphism `(f, phi) : (A, G) -> (B, H)` in `Gr.C`. -/
structure GrHom {R : CommRingData} {C : SymMonLinearCat R} (X Y : GrObj C) where
  gradeHom : MonHom X.grade Y.grade
  hom : ∀ a : X.grade.Carrier, C.Hom (X.obj a) (Y.obj (gradeHom.toFun a))

/-- Identity morphism in `Gr.C`. -/
def GrHom.id {R : CommRingData} {C : SymMonLinearCat R} (X : GrObj C) : GrHom X X where
  gradeHom := MonHom.id X.grade
  hom a := C.id (X.obj a)

/-- Composition of morphisms in `Gr.C`. -/
def GrHom.comp {R : CommRingData} {C : SymMonLinearCat R} {X Y Z : GrObj C}
    (g : GrHom Y Z) (f : GrHom X Y) : GrHom X Z where
  gradeHom := MonHom.comp g.gradeHom f.gradeHom
  hom a := C.comp (g.hom (f.gradeHom.toFun a)) (f.hom a)

/-- Pullback (reindexing) `f^* H` of a graded object along a monoid homomorphism `f`. -/
def pullbackGrObj {R : CommRingData} {C : SymMonLinearCat R}
    {A : CommAddMon} (Y : GrObj C) (f : MonHom A Y.grade) : GrObj C where
  grade := A
  obj a := Y.obj (f.toFun a)

/-- The canonical lift `(f, id) : (A, f^* Y) -> Y` in `Gr.C`. -/
def pullbackGrLift {R : CommRingData} {C : SymMonLinearCat R}
    {A : CommAddMon} (Y : GrObj C) (f : MonHom A Y.grade) :
    GrHom (pullbackGrObj Y f) Y where
  gradeHom := f
  hom a := C.id (Y.obj (f.toFun a))

/-- Cartesianness of a morphism `u : X -> Y` in `Gr.C` over `GrObj.grade : Gr.C -> AbM`. -/
def IsCartesian {R : CommRingData} {C : SymMonLinearCat R} {X Y : GrObj C}
    (u : GrHom X Y) : Prop :=
  ∀ (Z : GrObj C) (v : GrHom Z Y) (h : MonHom Z.grade X.grade),
    MonHom.comp u.gradeHom h = v.gradeHom →
    ∃ w : GrHom Z X,
      w.gradeHom = h ∧ GrHom.comp u w = v ∧
      ∀ w' : GrHom Z X, w'.gradeHom = h → GrHom.comp u w' = v → w' = w

/-- External tensor product on `Gr.C`: `(A, G) (x) (B, H) = (A x B, (a,b) |-> G a (x) H b)`. -/
def grTensorObj {R : CommRingData} {C : SymMonLinearCat R} (X Y : GrObj C) : GrObj C where
  grade := prodMon X.grade Y.grade
  obj p := C.tensor (X.obj p.1) (Y.obj p.2)

/-- External tensor product on morphisms of `Gr.C`. -/
def grTensorHom {R : CommRingData} {C : SymMonLinearCat R} {X1 X2 Y1 Y2 : GrObj C}
    (f : GrHom X1 Y1) (g : GrHom X2 Y2) : GrHom (grTensorObj X1 X2) (grTensorObj Y1 Y2) where
  gradeHom := prodMapMonHom f.gradeHom g.gradeHom
  hom p := C.tensorHom (f.hom p.1) (g.hom p.2)

/-- Unit object `(1, I)` of `Gr.C`. -/
def grUnitObj {R : CommRingData} (C : SymMonLinearCat R) : GrObj C where
  grade := unitMon
  obj _ := C.unit

/-- Associator in `Gr.C`. -/
def grAssoc {R : CommRingData} {C : SymMonLinearCat R} (X Y Z : GrObj C) :
    GrHom (grTensorObj (grTensorObj X Y) Z) (grTensorObj X (grTensorObj Y Z)) where
  gradeHom := assocMonHom X.grade Y.grade Z.grade
  hom p := C.assoc (X.obj p.1.1) (Y.obj p.1.2) (Z.obj p.2)

/-- Left unitor in `Gr.C`. -/
def grLeftUnitor {R : CommRingData} {C : SymMonLinearCat R} (X : GrObj C) :
    GrHom (grTensorObj (grUnitObj C) X) X where
  gradeHom := leftUnitMonHom X.grade
  hom p := C.leftUnitor (X.obj p.2)

/-- Right unitor in `Gr.C`. -/
def grRightUnitor {R : CommRingData} {C : SymMonLinearCat R} (X : GrObj C) :
    GrHom (grTensorObj X (grUnitObj C)) X where
  gradeHom := rightUnitMonHom X.grade
  hom p := C.rightUnitor (X.obj p.1)

/-- Symmetry braiding in `Gr.C`. -/
def grBraid {R : CommRingData} {C : SymMonLinearCat R} (X Y : GrObj C) :
    GrHom (grTensorObj X Y) (grTensorObj Y X) where
  gradeHom := swapMonHom X.grade Y.grade
  hom p := C.braid (X.obj p.1) (Y.obj p.2)

/-- A monoid in `Gr.C` on `(A, G)` lying over the monoid addition `+ : A x A -> A`
    and zero `0 : 1 -> A`. -/
structure GrMonoid {R : CommRingData} {C : SymMonLinearCat R} (X : GrObj C) where
  mul : GrHom (grTensorObj X X) X
  unit : GrHom (grUnitObj C) X
  mul_grade : mul.gradeHom = addMonHom X.grade
  unit_grade : unit.gradeHom = zeroMonHom X.grade
  mul_assoc : GrHom.comp mul (grTensorHom mul (GrHom.id X)) =
    GrHom.comp (GrHom.comp mul (grTensorHom (GrHom.id X) mul)) (grAssoc X X X)
  left_unit : GrHom.comp mul (grTensorHom unit (GrHom.id X)) = grLeftUnitor X
  right_unit : GrHom.comp mul (grTensorHom (GrHom.id X) unit) = grRightUnitor X

/-- Direct (componentwise) definition of an `A`-graded algebra in `C`. -/
structure GradedAlgebra {R : CommRingData} {C : SymMonLinearCat R}
    (A : CommAddMon) (G : A.Carrier → C.Obj) where
  gamma : ∀ a b : A.Carrier, C.Hom (C.tensor (G a) (G b)) (G (A.add a b))
  eta : C.Hom C.unit (G A.zero)
  assoc : ∀ a b c : A.Carrier,
    C.comp (gamma (A.add a b) c) (C.tensorHom (gamma a b) (C.id (G c))) =
      Eq.ndrec (motive := fun x => C.Hom (C.tensor (C.tensor (G a) (G b)) (G c)) (G x))
        (C.comp (C.comp (gamma a (A.add b c)) (C.tensorHom (C.id (G a)) (gamma b c)))
          (C.assoc (G a) (G b) (G c)))
        (A.add_assoc a b c).symm
  left_unit : ∀ a : A.Carrier,
    C.comp (gamma A.zero a) (C.tensorHom eta (C.id (G a))) =
      Eq.ndrec (motive := fun x => C.Hom (C.tensor C.unit (G a)) (G x))
        (C.leftUnitor (G a))
        (A.zero_add a).symm
  right_unit : ∀ a : A.Carrier,
    C.comp (gamma a A.zero) (C.tensorHom (C.id (G a)) eta) =
      Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) C.unit) (G x))
        (C.rightUnitor (G a))
        (by rw [A.add_comm, A.zero_add])

/-- Scalar 2-cell `rho : u => v` in `C`, defined by `u = rho . v`. -/
def ScalarTwoCell {R : CommRingData} (C : SymMonLinearCat R) {X Y : C.Obj}
    (rho : R.Carrier) (u v : C.Hom X Y) : Prop :=
  u = C.smul rho v

/-- An invertible element of `R`. -/
def IsUnitScalar (R : CommRingData) (r : R.Carrier) : Prop :=
  ∃ rinv : R.Carrier, R.mul r rinv = R.one

/-- A commutation factor (bicharacter) `eps : A x A -> R^x` (Bourbaki / Scheunert). -/
structure CommutationFactor (R : CommRingData) (A : CommAddMon) where
  eps : A.Carrier → A.Carrier → R.Carrier
  isUnit : ∀ a b, IsUnitScalar R (eps a b)
  add_right : ∀ a b1 b2, eps a (A.add b1 b2) = R.mul (eps a b1) (eps a b2)
  add_left : ∀ a1 a2 b, eps (A.add a1 a2) b = R.mul (eps a1 b) (eps a2 b)

/-- The `eps`-twisted braiding on `A`-graded components: `tau^eps_{a,b} = eps(a,b) . tau`. -/
def twistedBraid {R : CommRingData} (C : SymMonLinearCat R) {A : CommAddMon}
    (G : A.Carrier → C.Obj) (cf : CommutationFactor R A) (a b : A.Carrier) :
    C.Hom (C.tensor (G a) (G b)) (C.tensor (G b) (G a)) :=
  C.smul (cf.eps a b) (C.braid (G a) (G b))

/-- An `A`-graded algebra is `eps`-commutative if `gamma_{a,b} = eps(a,b) . (gamma_{b,a} o tau)`
    (equivalently `eps(a,b)` is a 2-cell `gamma_{a,b} => gamma_{b,a} o tau`). -/
def IsEpsCommutative {R : CommRingData} {C : SymMonLinearCat R}
    {A : CommAddMon} {G : A.Carrier → C.Obj}
    (alg : GradedAlgebra A G) (cf : CommutationFactor R A) : Prop :=
  ∀ a b : A.Carrier,
    ScalarTwoCell C (cf.eps a b)
      (alg.gamma a b)
      (Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
        (C.comp (alg.gamma b a) (C.braid (G a) (G b)))
        (A.add_comm b a))

/-- A morphism `u` is `R`-faithful if scalar multiplication on `u` is injective. -/
def IsScalarFaithful {R : CommRingData} (C : SymMonLinearCat R) {X Y : C.Obj}
    (u : C.Hom X Y) : Prop :=
  ∀ r s : R.Carrier, C.smul r u = C.smul s u → r = s

/-- Main theorem for MO 261454 (Categorical definition of graded algebras):
    (1) `Gr.C -> AbM` is a strict Grothendieck fibration with cartesian lifts
        `(f, id)` and strictly functorial reindexing `f^*`.
    (2) `Gr.C` is a symmetric monoidal category under external tensor product
        (pentagon, triangle, hexagon, and symmetry involution hold).
    (3) For every `X = (A, G)` in `Gr.C`, `GrMonoid X` is in explicit bijection
        with `GradedAlgebra A G`.
    (4) Scalar 2-cells `u = rho . v` satisfy vertical/horizontal composition and
        interchange; every commutation factor `eps` satisfies `eps(a,0) = 1 = eps(0,b)`,
        its twisted braiding `tau^eps` satisfies both hexagon identities (and is
        an involution iff `eps(a,b) * eps(b,a) = 1`), `eps`-commutativity is
        equivalent to commutativity under `tau^eps`, and on any `R`-faithful
        component `gamma_{a,b}` it forces `eps(a,b) * eps(b,a) = 1`. -/
theorem main :
    ∀ (R : CommRingData) (C : SymMonLinearCat R),
      -- (1) Strict Grothendieck fibration Gr.C -> AbM
      ((∀ (A : CommAddMon) (Y : GrObj C) (f : MonHom A Y.grade),
          IsCartesian (pullbackGrLift Y f)) ∧
       (∀ (Y : GrObj C), pullbackGrObj Y (MonHom.id Y.grade) = Y) ∧
       (∀ (A B : CommAddMon) (Y : GrObj C) (f : MonHom A B) (g : MonHom B Y.grade),
          pullbackGrObj Y (MonHom.comp g f) = pullbackGrObj (pullbackGrObj Y g) f)) ∧
      -- (2) Symmetric monoidal coherence on Gr.C
      ((∀ W X Y Z : GrObj C,
          GrHom.comp (grAssoc W X (grTensorObj Y Z)) (grAssoc (grTensorObj W X) Y Z) =
            GrHom.comp (grTensorHom (GrHom.id W) (grAssoc X Y Z))
              (GrHom.comp (grAssoc W (grTensorObj X Y) Z)
                (grTensorHom (grAssoc W X Y) (GrHom.id Z)))) ∧
       (∀ X Y : GrObj C,
          GrHom.comp (grTensorHom (GrHom.id X) (grLeftUnitor Y))
            (grAssoc X (grUnitObj C) Y) =
            grTensorHom (grRightUnitor X) (GrHom.id Y)) ∧
       (∀ X Y : GrObj C,
          GrHom.comp (grBraid Y X) (grBraid X Y) = GrHom.id (grTensorObj X Y)) ∧
       (∀ X Y Z : GrObj C,
          GrHom.comp (grAssoc Y Z X)
            (GrHom.comp (grBraid X (grTensorObj Y Z)) (grAssoc X Y Z)) =
            GrHom.comp (grTensorHom (GrHom.id Y) (grBraid X Z))
              (GrHom.comp (grAssoc Y X Z) (grTensorHom (grBraid X Y) (GrHom.id Z))))) ∧
      -- (3) Bijection between monoids in Gr.C over (+, 0) and A-graded algebras
      (∀ (X : GrObj C),
        ∃ (toAlg : GrMonoid X → GradedAlgebra X.grade X.obj)
          (ofAlg : GradedAlgebra X.grade X.obj → GrMonoid X),
          (∀ m, ofAlg (toAlg m) = m) ∧ (∀ a, toAlg (ofAlg a) = a)) ∧
      -- (4) Scalar 2-cells and commutation factors
      ((∀ {X Y Z : C.Obj} {r1 r2 s1 s2 : R.Carrier}
          {u1 v1 w1 : C.Hom Y Z} {u2 v2 w2 : C.Hom X Y},
          ScalarTwoCell C r1 u1 v1 → ScalarTwoCell C s1 v1 w1 →
          ScalarTwoCell C r2 u2 v2 → ScalarTwoCell C s2 v2 w2 →
          ScalarTwoCell C (R.mul r1 s1) u1 w1 ∧
          ScalarTwoCell C (R.mul (R.mul r1 r2) (R.mul s1 s2))
            (C.comp u1 u2) (C.comp w1 w2) ∧
          ScalarTwoCell C (R.mul (R.mul r1 s1) (R.mul r2 s2))
            (C.comp u1 u2) (C.comp w1 w2)) ∧
       (∀ (A : CommAddMon) (G : A.Carrier → C.Obj) (cf : CommutationFactor R A),
         (∀ a : A.Carrier, cf.eps a A.zero = R.one ∧ cf.eps A.zero a = R.one) ∧
         (∀ a b c : A.Carrier,
           C.comp (C.assoc (G b) (G c) (G a))
             (C.comp (C.smul (cf.eps a (A.add b c)) (C.braid (G a) (C.tensor (G b) (G c))))
               (C.assoc (G a) (G b) (G c))) =
             C.comp (C.tensorHom (C.id (G b)) (twistedBraid C G cf a c))
               (C.comp (C.assoc (G b) (G a) (G c))
                 (C.tensorHom (twistedBraid C G cf a b) (C.id (G c))))) ∧
         (∀ a b c : A.Carrier,
           C.comp (C.assoc_inv (G c) (G a) (G b))
             (C.comp (C.smul (cf.eps (A.add a b) c) (C.braid (C.tensor (G a) (G b)) (G c)))
               (C.assoc_inv (G a) (G b) (G c))) =
             C.comp (C.tensorHom (twistedBraid C G cf a c) (C.id (G b)))
               (C.comp (C.assoc_inv (G a) (G c) (G b))
                 (C.tensorHom (C.id (G a)) (twistedBraid C G cf b c)))) ∧
         (∀ a b : A.Carrier,
           C.comp (twistedBraid C G cf b a) (twistedBraid C G cf a b) =
             C.smul (R.mul (cf.eps b a) (cf.eps a b)) (C.id (C.tensor (G a) (G b)))) ∧
         (∀ alg : GradedAlgebra A G,
           (IsEpsCommutative alg cf ↔
             ∀ a b : A.Carrier,
               alg.gamma a b =
                 Eq.ndrec (motive := fun x => C.Hom (C.tensor (G a) (G b)) (G x))
                   (C.comp (alg.gamma b a) (twistedBraid C G cf a b))
                   (A.add_comm b a)) ∧
           (IsEpsCommutative alg cf →
             ∀ a b : A.Carrier, IsScalarFaithful C (alg.gamma a b) →
               R.mul (cf.eps a b) (cf.eps b a) = R.one)))) := by
  sorry

end OMA.S_mo_261454
