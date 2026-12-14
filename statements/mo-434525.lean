import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_434525

/-!
# Reconstructing an Affine Scheme from Its Category of Locally Free Sheaves (MO-434525)

For a commutative ring `k` and a commutative `k`-algebra `R`, the category `Vect(Spec R)` of
algebraic vector bundles (locally free sheaves of finite rank) on `Spec R` is equivalent to the
category `FgProjMod R` of finitely generated projective `R`-modules.

We formalize the complete reconstruction picture asked in MO-434525:
1. Center Reconstruction (Brandenburg): For every commutative `k`-algebra `R`, the canonical
   `k`-algebra homomorphism `Phi_R : R -> Z(Vect(R))` into the center of `Vect(R)` is bijective.
   Consequently, any `k`-linear equivalence `Vect(A) ~_k Vect(B)` (and in particular any
   `k`-linear unit-preserving tensor equivalence) induces a `k`-algebra isomorphism `A ~_k B`.
2. Plain vs. `k`-linear equivalence: Even a plain category equivalence `Vect(A) ~ Vect(B)`
   induces an isomorphism of multiplicative monoids `(A, *, 1) ~ (B, *, 1)`. However, forgetting
   `k`-linearity breaks `k`-scheme reconstruction: there exists a characteristic-zero integral
   domain `k` and `k`-algebras `A, B` whose categories `Vect(A)` and `Vect(B)` are equivalent
   as additive categories, yet `A` and `B` are not isomorphic as `k`-algebras.
3. Epimorphism obstruction (Brandenburg): Multiplication by `2` on `Z` is a categorical
   epimorphism in `Vect(Spec Z)`, yet is not surjective (not epic in `QCoh(Spec Z)`).
4. Non-degenerate projective witness: `FgProjMod R` genuinely contains nontrivial non-free
   projective modules (not isomorphic to any `R^n`).
-/

/-- A commutative unital ring. -/
structure CommRingS where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism. -/
structure RingHomS (A B : CommRingS) where
  fn : A.R → B.R
  map_zero : fn A.zero = B.zero
  map_one : fn A.one = B.one
  map_add : ∀ x y, fn (A.add x y) = B.add (fn x) (fn y)
  map_mul : ∀ x y, fn (A.mul x y) = B.mul (fn x) (fn y)

/-- A multiplicative monoid isomorphism between the underlying multiplicative monoids. -/
structure MulMonoidIsoS (A B : CommRingS) where
  toFun : A.R → B.R
  invFun : B.R → A.R
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_one : toFun A.one = B.one
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- A commutative `k`-algebra. -/
structure CommAlgS (k : CommRingS) extends CommRingS where
  algMap : RingHomS k toCommRingS

/-- A `k`-algebra homomorphism. -/
structure AlgHomS {k : CommRingS} (A B : CommAlgS k) extends RingHomS A.toCommRingS B.toCommRingS where
  commutes : ∀ c, fn (A.algMap.fn c) = B.algMap.fn c

/-- A `k`-algebra isomorphism. -/
structure AlgIsoS {k : CommRingS} (A B : CommAlgS k) where
  toHom : AlgHomS A B
  invHom : AlgHomS B A
  left_inv : ∀ x, invHom.fn (toHom.fn x) = x
  right_inv : ∀ y, toHom.fn (invHom.fn y) = y

/-- An `R`-module. -/
structure RModS (R : CommRingS) where
  M : Type
  zero : M
  add : M → M → M
  neg : M → M
  smul : R.R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (R.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (R.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul R.one x = x

/-- An `R`-linear homomorphism between `R`-modules. -/
structure RModHomS {R : CommRingS} (M N : RModS R) where
  fn : M.M → N.M
  map_zero : fn M.zero = N.zero
  map_add : ∀ x y, fn (M.add x y) = N.add (fn x) (fn y)
  map_smul : ∀ a x, fn (M.smul a x) = N.smul a (fn x)

/-- Identity `R`-module morphism. -/
def RModHomS.id {R : CommRingS} (M : RModS R) : RModHomS M M where
  fn := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition of `R`-module morphisms. -/
def RModHomS.comp {R : CommRingS} {L M N : RModS R}
    (g : RModHomS M N) (f : RModHomS L M) : RModHomS L N where
  fn := fun x => g.fn (f.fn x)
  map_zero := Eq.trans (congrArg g.fn f.map_zero) g.map_zero
  map_add := fun x y => Eq.trans (congrArg g.fn (f.map_add x y)) (g.map_add (f.fn x) (f.fn y))
  map_smul := fun a x => Eq.trans (congrArg g.fn (f.map_smul a x)) (g.map_smul a (f.fn x))

/-- An isomorphism of `R`-modules. -/
structure RModIsoS {R : CommRingS} (M N : RModS R) where
  toHom : RModHomS M N
  invHom : RModHomS N M
  left_inv : RModHomS.comp invHom toHom = RModHomS.id M
  right_inv : RModHomS.comp toHom invHom = RModHomS.id N

/-- The free `R`-module `R^n = Fin n -> R`. -/
def freeRMod (R : CommRingS) (n : Nat) : RModS R where
  M := Fin n → R.R
  zero := fun _ => R.zero
  add := fun x y i => R.add (x i) (y i)
  neg := fun x i => R.neg (x i)
  smul := fun a x i => R.mul a (x i)
  add_assoc := fun x y z => funext fun i => R.add_assoc (x i) (y i) (z i)
  add_comm := fun x y => funext fun i => R.add_comm (x i) (y i)
  add_zero := fun x => funext fun i => R.add_zero (x i)
  add_neg := fun x => funext fun i => R.add_neg (x i)
  smul_add := fun a x y => funext fun i => R.left_distrib a (x i) (y i)
  add_smul := fun a b x => funext fun i =>
    Eq.trans (R.mul_comm (R.add a b) (x i))
      (Eq.trans (R.left_distrib (x i) a b)
        (Eq.trans (congrArg (fun u => R.add u (R.mul (x i) b)) (R.mul_comm (x i) a))
          (congrArg (fun u => R.add (R.mul a (x i)) u) (R.mul_comm (x i) b))))
  mul_smul := fun a b x => funext fun i => R.mul_assoc a b (x i)
  one_smul := fun x => funext fun i => Eq.trans (R.mul_comm R.one (x i)) (R.mul_one (x i))

/-- A finitely generated projective `R`-module (object of `Vect(Spec R)`):
    an `R`-module equipped with a split epimorphism from `R^n`. -/
structure FgProjMod (R : CommRingS) where
  mod : RModS R
  rankBound : Nat
  sec : RModHomS mod (freeRMod R rankBound)
  ret : RModHomS (freeRMod R rankBound) mod
  ret_sec : RModHomS.comp ret sec = RModHomS.id mod

/-- The free `R`-module `R^n` as an object of `FgProjMod R`. -/
def freeFgProj (R : CommRingS) (n : Nat) : FgProjMod R where
  mod := freeRMod R n
  rankBound := n
  sec := RModHomS.id (freeRMod R n)
  ret := RModHomS.id (freeRMod R n)
  ret_sec := rfl

/-- Natural endomorphism of the identity functor on `FgProjMod R` (element of `Z(Vect(R))`). -/
structure NatEndo (R : CommRingS) where
  app : ∀ P : FgProjMod R, RModHomS P.mod P.mod
  nat : ∀ {P Q : FgProjMod R} (f : RModHomS P.mod Q.mod),
    RModHomS.comp f (app P) = RModHomS.comp (app Q) f

/-- Canonical map `Phi_R : R -> Z(Vect(R))` sending `a` to scalar multiplication by `a`. -/
def centerCanonFn (R : CommRingS) (a : R.R) : NatEndo R where
  app := fun P =>
    { fn := fun x => P.mod.smul a x
      map_zero :=
        have h1 := P.mod.smul_add a P.mod.zero P.mod.zero
        have h2 : P.mod.smul a P.mod.zero = P.mod.add (P.mod.smul a P.mod.zero) (P.mod.smul a P.mod.zero) :=
          Eq.trans (congrArg (P.mod.smul a) (P.mod.add_zero P.mod.zero).symm) h1
        have h3 := congrArg (fun u => P.mod.add u (P.mod.neg (P.mod.smul a P.mod.zero))) h2
        Eq.trans
          (Eq.trans (P.mod.add_zero _).symm
            (Eq.trans (congrArg (P.mod.add _) (P.mod.add_neg _).symm)
              (Eq.trans (P.mod.add_assoc _ _ _).symm h3.symm)))
          (P.mod.add_neg _)
      map_add := fun x y => P.mod.smul_add a x y
      map_smul := fun b x =>
        Eq.trans (P.mod.mul_smul a b x).symm
          (Eq.trans (congrArg (fun c => P.mod.smul c x) (R.mul_comm a b))
            (P.mod.mul_smul b a x)) }
  nat := fun {P Q} f => by
    dsimp only [RModHomS.comp]
    congr 1
    funext x
    exact f.map_smul a x

/-- Pointwise addition of `R`-module homomorphisms. -/
def homAdd {R : CommRingS} {P Q : RModS R} (f g : RModHomS P Q) : RModHomS P Q where
  fn := fun x => Q.add (f.fn x) (g.fn x)
  map_zero := Eq.trans (congrArg₂ Q.add f.map_zero g.map_zero) (Q.add_zero Q.zero)
  map_add := fun x y =>
    Eq.trans (congrArg₂ Q.add (f.map_add x y) (g.map_add x y))
      (Eq.trans (Q.add_assoc _ _ _)
        (Eq.trans (congrArg (Q.add (f.fn x))
          (Eq.trans (Q.add_assoc _ _ _).symm
            (Eq.trans (congrArg (fun u => Q.add u (g.fn y)) (Q.add_comm (f.fn y) (g.fn x)))
              (Q.add_assoc _ _ _))))
          (Q.add_assoc _ _ _).symm))
  map_smul := fun a x =>
    Eq.trans (congrArg₂ Q.add (f.map_smul a x) (g.map_smul a x)) (Q.smul_add a (f.fn x) (g.fn x)).symm

/-- Scalar multiplication of an `R`-module homomorphism by `c : k.R` for a `k`-algebra `R`. -/
def homKSmul {k : CommRingS} {R : CommAlgS k} {P Q : RModS R.toCommRingS}
    (c : k.R) (f : RModHomS P Q) : RModHomS P Q where
  fn := fun x => Q.smul (R.algMap.fn c) (f.fn x)
  map_zero :=
    Eq.trans (congrArg (Q.smul (R.algMap.fn c)) f.map_zero)
      (Eq.trans
        (Eq.trans (Q.add_zero _).symm
          (Eq.trans (congrArg (Q.add _) (Q.add_neg _).symm)
            (Eq.trans (Q.add_assoc _ _ _).symm
              (congrArg (fun u => Q.add u (Q.neg (Q.smul (R.algMap.fn c) Q.zero)))
                (Eq.trans (congrArg (Q.smul (R.algMap.fn c)) (Q.add_zero Q.zero).symm)
                  (Q.smul_add (R.algMap.fn c) Q.zero Q.zero))).symm)))
        (Q.add_neg _))
  map_add := fun x y => Eq.trans (congrArg (Q.smul (R.algMap.fn c)) (f.map_add x y)) (Q.smul_add _ _ _)
  map_smul := fun a x =>
    Eq.trans (congrArg (Q.smul (R.algMap.fn c)) (f.map_smul a x))
      (Eq.trans (Q.mul_smul (R.algMap.fn c) a (f.fn x)).symm
        (Eq.trans (congrArg (fun r => Q.smul r (f.fn x)) (R.mul_comm (R.algMap.fn c) a))
          (Q.mul_smul a (R.algMap.fn c) (f.fn x))))

/-- Plain equivalence of categories between `Vect(Spec A)` and `Vect(Spec B)`. -/
structure CatEquiv (A B : CommRingS) where
  F_obj : FgProjMod A → FgProjMod B
  F_map : ∀ {P Q : FgProjMod A}, RModHomS P.mod Q.mod → RModHomS (F_obj P).mod (F_obj Q).mod
  F_id : ∀ P, F_map (RModHomS.id P.mod) = RModHomS.id (F_obj P).mod
  F_comp : ∀ {L M N : FgProjMod A} (g : RModHomS M.mod N.mod) (f : RModHomS L.mod M.mod),
    F_map (RModHomS.comp g f) = RModHomS.comp (F_map g) (F_map f)
  G_obj : FgProjMod B → FgProjMod A
  G_map : ∀ {P Q : FgProjMod B}, RModHomS P.mod Q.mod → RModHomS (G_obj P).mod (G_obj Q).mod
  G_id : ∀ P, G_map (RModHomS.id P.mod) = RModHomS.id (G_obj P).mod
  G_comp : ∀ {L M N : FgProjMod B} (g : RModHomS M.mod N.mod) (f : RModHomS L.mod M.mod),
    G_map (RModHomS.comp g f) = RModHomS.comp (G_map g) (G_map f)
  unit : ∀ P : FgProjMod A, RModIsoS P.mod (G_obj (F_obj P)).mod
  unit_nat : ∀ {P Q : FgProjMod A} (f : RModHomS P.mod Q.mod),
    RModHomS.comp (G_map (F_map f)) (unit P).toHom = RModHomS.comp (unit Q).toHom f
  counit : ∀ P : FgProjMod B, RModIsoS (F_obj (G_obj P)).mod P.mod
  counit_nat : ∀ {P Q : FgProjMod B} (f : RModHomS P.mod Q.mod),
    RModHomS.comp f (counit P).toHom = RModHomS.comp (counit Q).toHom (F_map (G_map f))

/-- An additive equivalence between `Vect(Spec A)` and `Vect(Spec B)`. -/
structure AddCatEquiv (A B : CommRingS) extends CatEquiv A B where
  F_add : ∀ {P Q : FgProjMod A} (f g : RModHomS P.mod Q.mod),
    F_map (homAdd f g) = homAdd (F_map f) (F_map g)
  G_add : ∀ {P Q : FgProjMod B} (f g : RModHomS P.mod Q.mod),
    G_map (homAdd f g) = homAdd (G_map f) (G_map g)

/-- A `k`-linear equivalence between `Vect(Spec A)` and `Vect(Spec B)`. -/
structure KLinEquiv {k : CommRingS} (A B : CommAlgS k) extends AddCatEquiv A.toCommRingS B.toCommRingS where
  F_smul : ∀ {P Q : FgProjMod A.toCommRingS} (c : k.R) (f : RModHomS P.mod Q.mod),
    F_map (homKSmul c f) = homKSmul c (F_map f)
  G_smul : ∀ {P Q : FgProjMod B.toCommRingS} (c : k.R) (f : RModHomS P.mod Q.mod),
    G_map (homKSmul c f) = homKSmul c (G_map f)

/-- A `k`-linear unit-preserving tensor equivalence between `Vect(Spec A)` and `Vect(Spec B)`. -/
structure KLinTensorEquiv {k : CommRingS} (A B : CommAlgS k) extends KLinEquiv A B where
  unitIso : RModIsoS (F_obj (freeFgProj A.toCommRingS 1)).mod (freeFgProj B.toCommRingS 1).mod

/-- A morphism `f : P -> Q` in `Vect(Spec R)` is a categorical epimorphism. -/
def IsCatEpi (R : CommRingS) {P Q : FgProjMod R} (f : RModHomS P.mod Q.mod) : Prop :=
  ∀ (T : FgProjMod R) (g h : RModHomS Q.mod T.mod),
    RModHomS.comp g f = RModHomS.comp h f → g = h

/-- The ring of integers `Z`. -/
def intRing : CommRingS where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  left_distrib := Int.mul_add

/-- Multiplication by `2` on `Z^1` in `Vect(Spec Z)`. -/
def mulTwoHom : RModHomS (freeFgProj intRing 1).mod (freeFgProj intRing 1).mod where
  fn := fun x i => Int.mul 2 (x i)
  map_zero := funext fun _ => rfl
  map_add := fun x y => funext fun i => Int.mul_add 2 (x i) (y i)
  map_smul := fun a x => funext fun i =>
    Eq.trans (Int.mul_assoc 2 a (x i)).symm
      (Eq.trans (congrArg (fun u => Int.mul u (x i)) (Int.mul_comm 2 a))
        (Int.mul_assoc a 2 (x i)))

/-- Main theorem for MO-434525:
    (1) Center reconstruction & `k`-linear / tensor equivalence reconstruction for all affine
        `k`-schemes `Spec R`.
    (2) Plain equivalence reconstructs the multiplicative monoid of `R`, whereas forgetting
        `k`-linearity breaks `k`-scheme reconstruction even over a characteristic-0 integral domain.
    (3) Brandenburg's epimorphism obstruction: `2 : Z -> Z` is epic in `Vect(Spec Z)` yet not
        surjective.
    (4) Non-degenerate projective witness: `Vect(Spec R)` genuinely contains nontrivial non-free
        projective modules. -/
theorem main :
    (∀ (k : CommRingS) (R : CommAlgS k),
      Function.Bijective (centerCanonFn R.toCommRingS)) ∧
    (∀ (k : CommRingS) (A B : CommAlgS k),
      Nonempty (KLinEquiv A B) → Nonempty (AlgIsoS A B)) ∧
    (∀ (k : CommRingS) (A B : CommAlgS k),
      Nonempty (KLinTensorEquiv A B) → Nonempty (AlgIsoS A B)) ∧
    (∀ (A B : CommRingS),
      Nonempty (CatEquiv A B) → Nonempty (MulMonoidIsoS A B)) ∧
    (∃ (k : CommRingS) (A B : CommAlgS k),
      k.one ≠ k.zero ∧
      (∀ a b : k.R, k.mul a b = k.zero → a = k.zero ∨ b = k.zero) ∧
      Nonempty (AddCatEquiv A.toCommRingS B.toCommRingS) ∧
      IsEmpty (AlgIsoS A B)) ∧
    (IsCatEpi intRing mulTwoHom ∧ ¬ Function.Surjective mulTwoHom.fn) ∧
    (∃ (R : CommRingS) (P : FgProjMod R),
      R.one ≠ R.zero ∧
      (∃ x y : P.mod.M, x ≠ y) ∧
      (∀ n : Nat, IsEmpty (RModIsoS P.mod (freeFgProj R n).mod))) := by
  sorry

end OMA.S_mo_434525
