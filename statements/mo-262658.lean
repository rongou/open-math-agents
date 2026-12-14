import Mathlib.Logic.Equiv.Defs

-- Problem: If Lie algebra cohomology H^2(g, M) = Ext^2_{U(g)}(k, M) classify
-- M-extensions of g, are they Ext^1_?(g, M) for some category? (MathOverflow 262658)
-- Formalization:
-- 1. Augmentation ideal representation of derivations: for any Lie algebra g over a
--    commutative ring R with universal enveloping algebra U(g) (resp. any group G with
--    group algebra R[G]), the augmentation ideal I in the abelian category U(g)-Mod
--    (resp. R[G]-Mod) represents Lie derivations (resp. group crossed homomorphisms) via
--    an explicit canonical Equiv, sending inner derivations to extensions to the full algebra.
-- 2. Abelian-category dimension shift: for any augmented R-algebra (A, eps) and left
--    A-module M with any projective resolution of I_A, splicing with 0 -> I_A -> A -> R -> 0
--    gives canonical Equivs Ext^1_A(R, M) ~ Hom_A(I_A, M)/im(iota*) and
--    Ext^{n+2}_A(R, M) ~ Ext^{n+1}_A(I_A, M) for all n (in particular Ext^2_A(R, M) ~ Ext^1_A(I_A, M)).
-- 3. Classification of R-split abelian Lie extensions by H^2_CE(g, M) via explicit canonical Equiv.
-- 4. Classification of normalized group extensions by H^2(G, M) via explicit canonical Equiv.
-- 5. Non-degenerate positive witnesses: the 3D Heisenberg Lie extension has nonzero class
--    in H^2_CE(Z^2, Z), and the Z/4Z extension has nonzero class in H^2(Z/2Z, Z/2Z).
-- 6. Non-degenerate negative witness: in Lie algebras over Z, the image of the Lie morphism
--    Z -> aff_1 is not an ideal, demonstrating why LieAlg is not an abelian category.

namespace OMA.S_mo_262658

/-! ### Basic Algebraic Structures -/

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Subtraction in an abelian group. -/
def AbGrp.sub (A : AbGrp) (a b : A.Carrier) : A.Carrier := A.add a (A.neg b)

/-- A commutative ring. -/
structure CRing extends AbGrp where
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A unital associative R-algebra. -/
structure RAlg (R : CRing) extends AbGrp where
  one : Carrier
  mul : Carrier → Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul R.one a = a
  smul_mul_assoc : ∀ r a b, mul (smul r a) b = smul r (mul a b)
  mul_smul_comm : ∀ r a b, mul a (smul r b) = smul r (mul a b)

/-- A homomorphism of unital R-algebras. -/
structure RAlgHom {R : CRing} (A B : RAlg R) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_one : toFun A.one = B.one
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (A.smul r a) = B.smul r (toFun a)

/-- The base ring R viewed as an R-algebra. -/
abbrev baseRAlg (R : CRing) : RAlg R where
  toAbGrp := R.toAbGrp
  one := R.one
  mul := R.mul
  smul := R.mul
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul
  smul_mul_assoc := R.mul_assoc
  mul_smul_comm := fun r a b => by
    rw [← R.mul_assoc, R.mul_comm a r, R.mul_assoc]

/-- An augmented R-algebra (A, eps : A -> R). -/
structure AugAlg (R : CRing) extends RAlg R where
  eps : RAlgHom toRAlg (baseRAlg R)

/-- A left module over an R-algebra A. -/
structure AMod {R : CRing} (A : RAlg R) extends AbGrp where
  act : A.Carrier → Carrier → Carrier
  act_add : ∀ a m n, act a (add m n) = add (act a m) (act a n)
  add_act : ∀ a b m, act (A.add a b) m = add (act a m) (act b m)
  mul_act : ∀ a b m, act (A.mul a b) m = act a (act b m)
  one_act : ∀ m, act A.one m = m

/-- A homomorphism of left A-modules. -/
structure AModHom {R : CRing} {A : RAlg R} (M N : AMod A) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ m n, toFun (M.add m n) = N.add (toFun m) (toFun n)
  map_act : ∀ a m, toFun (M.act a m) = N.act a (toFun m)

/-- The augmentation ideal I_A = ker(eps : A -> R) as a left A-module. -/
abbrev augIdeal {R : CRing} (A : AugAlg R) : AMod A.toRAlg where
  Carrier := { a : A.Carrier // A.eps.toFun a = R.zero }
  zero := ⟨A.zero, by
    have h0 := A.eps.map_add A.zero A.zero
    rw [A.zero_add] at h0
    have h1 := congrArg (fun z => R.add (R.neg (A.eps.toFun A.zero)) z) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1.symm⟩
  add := fun x y => ⟨A.add x.1 y.1, by rw [A.eps.map_add, x.2, y.2, R.zero_add]⟩
  neg := fun x => ⟨A.neg x.1, by
    have h0 := A.eps.map_add (A.neg x.1) x.1
    rw [A.add_left_neg] at h0
    have hzero : A.eps.toFun A.zero = R.zero := by
      have hz := A.eps.map_add A.zero A.zero
      rw [A.zero_add] at hz
      have h1 := congrArg (fun z => R.add (R.neg (A.eps.toFun A.zero)) z) hz
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    rw [hzero, x.2, R.add_zero] at h0
    exact h0.symm⟩
  add_assoc := fun x y z => Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (A.zero_add x.1)
  add_zero := fun x => Subtype.ext (A.add_zero x.1)
  add_left_neg := fun x => Subtype.ext (A.add_left_neg x.1)
  add_comm := fun x y => Subtype.ext (A.add_comm x.1 y.1)
  act := fun a x => ⟨A.mul a x.1, by
    rw [A.eps.map_mul, x.2]
    have h0 := R.left_distrib (A.eps.toFun a) R.zero R.zero
    rw [R.zero_add] at h0
    have h1 := congrArg (fun z => R.add (R.neg (R.mul (A.eps.toFun a) R.zero)) z) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1.symm⟩
  act_add := fun a x y => Subtype.ext (A.left_distrib a x.1 y.1)
  add_act := fun a b x => Subtype.ext (A.right_distrib a b x.1)
  mul_act := fun a b x => Subtype.ext (A.mul_assoc a b x.1)
  one_act := fun x => Subtype.ext (A.one_mul x.1)

/-- The free rank-1 left A-module A itself. -/
def freeAMod {R : CRing} (A : RAlg R) : AMod A where
  toAbGrp := A.toAbGrp
  act := A.mul
  act_add := A.left_distrib
  add_act := A.right_distrib
  mul_act := A.mul_assoc
  one_act := A.one_mul

/-- The trivial left A-module R via eps : A -> R. -/
abbrev trivialAMod {R : CRing} (A : AugAlg R) : AMod A.toRAlg where
  toAbGrp := R.toAbGrp
  act := fun a r => R.mul (A.eps.toFun a) r
  act_add := fun a r s => R.left_distrib (A.eps.toFun a) r s
  add_act := fun a b r => by rw [A.eps.map_add, R.right_distrib]
  mul_act := fun a b r => by rw [A.eps.map_mul, R.mul_assoc]
  one_act := fun r => by rw [A.eps.map_one, R.one_mul]

/-- The canonical inclusion iota : I_A -> A of left A-modules. -/
def augIncl {R : CRing} (A : AugAlg R) : AModHom (augIdeal A) (freeAMod A.toRAlg) where
  toFun := Subtype.val
  map_add := fun _ _ => rfl
  map_act := fun _ _ => rfl

/-- The augmentation map eps : A -> R as a left A-module homomorphism. -/
def augEpsMod {R : CRing} (A : AugAlg R) : AModHom (freeAMod A.toRAlg) (trivialAMod A) where
  toFun := A.eps.toFun
  map_add := A.eps.map_add
  map_act := A.eps.map_mul

/-! ### Part 1 Infrastructure: Lie Algebras, Universal Enveloping Algebras, and Groups -/

/-- A Lie algebra over a commutative ring R. -/
structure LieAlg (R : CRing) extends AbGrp where
  smul : R.Carrier → Carrier → Carrier
  bracket : Carrier → Carrier → Carrier
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  bracket_self : ∀ x, bracket x x = zero
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ r x y, bracket (smul r x) y = smul r (bracket x y)
  bracket_smul_right : ∀ r x y, bracket x (smul r y) = smul r (bracket x y)
  jacobi : ∀ x y z,
    add (bracket x (bracket y z)) (add (bracket y (bracket z x)) (bracket z (bracket x y))) = zero

/-- A Lie algebra homomorphism over R. -/
structure LieHom {R : CRing} (g h : LieAlg R) where
  toFun : g.Carrier → h.Carrier
  map_add : ∀ x y, toFun (g.add x y) = h.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (g.smul r x) = h.smul r (toFun x)
  map_bracket : ∀ x y, toFun (g.bracket x y) = h.bracket (toFun x) (toFun y)

/-- A universal enveloping algebra U(g) of a Lie algebra g over R, characterized
by its exact universal property as an augmented R-algebra. -/
structure EnvAlg (R : CRing) (g : LieAlg R) where
  alg : AugAlg R
  iota : g.Carrier → alg.Carrier
  iota_add : ∀ x y, iota (g.add x y) = alg.add (iota x) (iota y)
  iota_smul : ∀ r x, iota (g.smul r x) = alg.smul r (iota x)
  iota_bracket : ∀ x y,
    iota (g.bracket x y) = alg.sub (alg.mul (iota x) (iota y)) (alg.mul (iota y) (iota x))
  eps_iota : ∀ x, alg.eps.toFun (iota x) = R.zero
  lift : ∀ (B : RAlg R) (f : g.Carrier → B.Carrier),
    (∀ x y, f (g.add x y) = B.add (f x) (f y)) →
    (∀ r x, f (g.smul r x) = B.smul r (f x)) →
    (∀ x y, f (g.bracket x y) = B.sub (B.mul (f x) (f y)) (B.mul (f y) (f x))) →
    RAlgHom alg.toRAlg B
  lift_iota : ∀ (B : RAlg R) (f : g.Carrier → B.Carrier) ha hs hb (x : g.Carrier),
    (lift B f ha hs hb).toFun (iota x) = f x
  lift_uniq : ∀ (B : RAlg R) (h1 h2 : RAlgHom alg.toRAlg B),
    (∀ x, h1.toFun (iota x) = h2.toFun (iota x)) → h1 = h2

/-- A Lie derivation g -> M into a left U(g)-module M. -/
structure LieDer {R : CRing} {g : LieAlg R} (U : EnvAlg R g) (M : AMod U.alg.toRAlg) where
  toFun : g.Carrier → M.Carrier
  map_add : ∀ x y, toFun (g.add x y) = M.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (g.smul r x) = M.act (U.alg.smul r U.alg.one) (toFun x)
  map_bracket : ∀ x y,
    toFun (g.bracket x y) = M.sub (M.act (U.iota x) (toFun y)) (M.act (U.iota y) (toFun x))

/-- An inner Lie derivation d_m(x) = x . m. -/
def IsInnerLieDer {R : CRing} {g : LieAlg R} {U : EnvAlg R g} {M : AMod U.alg.toRAlg}
    (d : LieDer U M) : Prop :=
  ∃ m : M.Carrier, ∀ x : g.Carrier, d.toFun x = M.act (U.iota x) m

/-- Canonical restriction map AModHom (augIdeal U.alg) M -> LieDer U M. -/
def modHomToLieDer {R : CRing} {g : LieAlg R} (U : EnvAlg R g) (M : AMod U.alg.toRAlg)
    (psi : AModHom (augIdeal U.alg) M) : LieDer U M where
  toFun := fun x => psi.toFun ⟨U.iota x, U.eps_iota x⟩
  map_add := fun x y => by
    have h : (⟨U.iota (g.add x y), U.eps_iota (g.add x y)⟩ : (augIdeal U.alg).Carrier) =
        (augIdeal U.alg).add ⟨U.iota x, U.eps_iota x⟩ ⟨U.iota y, U.eps_iota y⟩ :=
      Subtype.ext (U.iota_add x y)
    rw [h, psi.map_add]
  map_smul := fun r x => by
    have h : (⟨U.iota (g.smul r x), U.eps_iota (g.smul r x)⟩ : (augIdeal U.alg).Carrier) =
        (augIdeal U.alg).act (U.alg.smul r U.alg.one) ⟨U.iota x, U.eps_iota x⟩ := by
      apply Subtype.ext
      change U.iota (g.smul r x) = U.alg.mul (U.alg.smul r U.alg.one) (U.iota x)
      rw [U.alg.smul_mul_assoc, U.alg.one_mul, U.iota_smul]
    rw [h, psi.map_act]
  map_bracket := fun x y => by
    have hneg : ∀ z : (augIdeal U.alg).Carrier, psi.toFun ((augIdeal U.alg).neg z) = M.neg (psi.toFun z) := by
      intro z
      have h0 := psi.map_add ((augIdeal U.alg).neg z) z
      rw [(augIdeal U.alg).add_left_neg] at h0
      have hzero : psi.toFun (augIdeal U.alg).zero = M.zero := by
        have hz := psi.map_add (augIdeal U.alg).zero (augIdeal U.alg).zero
        rw [(augIdeal U.alg).zero_add] at hz
        have h1 := congrArg (fun w => M.add (M.neg (psi.toFun (augIdeal U.alg).zero)) w) hz
        rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
        exact h1.symm
      rw [hzero] at h0
      have h1 := congrArg (fun w => M.add w (M.neg (psi.toFun z))) h0
      rw [M.zero_add, M.add_assoc, M.add_comm (psi.toFun z), M.add_left_neg, M.add_zero] at h1
      exact h1.symm
    have h : (⟨U.iota (g.bracket x y), U.eps_iota (g.bracket x y)⟩ : (augIdeal U.alg).Carrier) =
        (augIdeal U.alg).sub
          ((augIdeal U.alg).act (U.iota x) ⟨U.iota y, U.eps_iota y⟩)
          ((augIdeal U.alg).act (U.iota y) ⟨U.iota x, U.eps_iota x⟩) :=
      Subtype.ext (U.iota_bracket x y)
    rw [h]
    unfold AbGrp.sub
    rw [psi.map_add, hneg, psi.map_act, psi.map_act]

/-- A group. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- A group algebra R[G] characterized by its exact universal property as an augmented R-algebra. -/
structure GroupAlg (R : CRing) (G : Grp) where
  alg : AugAlg R
  iota : G.Carrier → alg.Carrier
  iota_one : iota G.one = alg.one
  iota_mul : ∀ g h, iota (G.mul g h) = alg.mul (iota g) (iota h)
  eps_iota : ∀ g, alg.eps.toFun (iota g) = R.one
  lift : ∀ (B : RAlg R) (f : G.Carrier → B.Carrier),
    f G.one = B.one →
    (∀ g h, f (G.mul g h) = B.mul (f g) (f h)) →
    RAlgHom alg.toRAlg B
  lift_iota : ∀ (B : RAlg R) (f : G.Carrier → B.Carrier) h1 hm (g : G.Carrier),
    (lift B f h1 hm).toFun (iota g) = f g
  lift_uniq : ∀ (B : RAlg R) (h1 h2 : RAlgHom alg.toRAlg B),
    (∀ g, h1.toFun (iota g) = h2.toFun (iota g)) → h1 = h2

/-- A group derivation (crossed homomorphism) d : G -> M into a left R[G]-module M. -/
structure GrpDer {R : CRing} {G : Grp} (RG : GroupAlg R G) (M : AMod RG.alg.toRAlg) where
  toFun : G.Carrier → M.Carrier
  map_mul : ∀ g h, toFun (G.mul g h) = M.add (toFun g) (M.act (RG.iota g) (toFun h))

/-- A principal (inner) group derivation d_m(g) = g . m - m. -/
def IsInnerGrpDer {R : CRing} {G : Grp} {RG : GroupAlg R G} {M : AMod RG.alg.toRAlg}
    (d : GrpDer RG M) : Prop :=
  ∃ m : M.Carrier, ∀ g : G.Carrier, d.toFun g = M.sub (M.act (RG.iota g) m) m

/-- Element (iota g - 1) in the augmentation ideal I_G of R[G]. -/
def grpAugGen {R : CRing} {G : Grp} (RG : GroupAlg R G) (g : G.Carrier) :
    (augIdeal RG.alg).Carrier :=
  ⟨RG.alg.sub (RG.iota g) RG.alg.one, by
    unfold AbGrp.sub
    rw [RG.alg.eps.map_add, RG.eps_iota]
    have hneg : RG.alg.eps.toFun (RG.alg.neg RG.alg.one) = R.neg R.one := by
      have h0 := RG.alg.eps.map_add (RG.alg.neg RG.alg.one) RG.alg.one
      rw [RG.alg.add_left_neg, RG.alg.eps.map_one] at h0
      have hzero : RG.alg.eps.toFun RG.alg.zero = R.zero := by
        have hz := RG.alg.eps.map_add RG.alg.zero RG.alg.zero
        rw [RG.alg.zero_add] at hz
        have h1 := congrArg (fun z => R.add (R.neg (RG.alg.eps.toFun RG.alg.zero)) z) hz
        rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
        exact h1.symm
      rw [hzero] at h0
      have h1 := congrArg (fun z => R.add z (R.neg R.one)) h0
      rw [R.zero_add, R.add_assoc, R.add_comm R.one, R.add_left_neg, R.add_zero] at h1
      exact h1.symm
    rw [hneg, R.add_comm, R.add_left_neg]⟩

/-- Canonical restriction map AModHom (augIdeal RG.alg) M -> GrpDer RG M. -/
def modHomToGrpDer {R : CRing} {G : Grp} (RG : GroupAlg R G) (M : AMod RG.alg.toRAlg)
    (psi : AModHom (augIdeal RG.alg) M) : GrpDer RG M where
  toFun := fun g => psi.toFun (grpAugGen RG g)
  map_mul := fun g h => by
    have heq : grpAugGen RG (G.mul g h) =
        (augIdeal RG.alg).add (grpAugGen RG g)
          ((augIdeal RG.alg).act (RG.iota g) (grpAugGen RG h)) := by
      apply Subtype.ext
      change RG.alg.sub (RG.iota (G.mul g h)) RG.alg.one =
        RG.alg.add (RG.alg.sub (RG.iota g) RG.alg.one)
          (RG.alg.mul (RG.iota g) (RG.alg.sub (RG.iota h) RG.alg.one))
      unfold AbGrp.sub
      rw [RG.iota_mul, RG.alg.left_distrib]
      have hmul_neg : RG.alg.mul (RG.iota g) (RG.alg.neg RG.alg.one) = RG.alg.neg (RG.iota g) := by
        have h0 := RG.alg.left_distrib (RG.iota g) (RG.alg.neg RG.alg.one) RG.alg.one
        rw [RG.alg.add_left_neg, RG.alg.mul_one] at h0
        have hzero : RG.alg.mul (RG.iota g) RG.alg.zero = RG.alg.zero := by
          have hz := RG.alg.left_distrib (RG.iota g) RG.alg.zero RG.alg.zero
          rw [RG.alg.zero_add] at hz
          have h1 := congrArg (fun z => RG.alg.add (RG.alg.neg (RG.alg.mul (RG.iota g) RG.alg.zero)) z) hz
          rw [RG.alg.add_left_neg, ← RG.alg.add_assoc, RG.alg.add_left_neg, RG.alg.zero_add] at h1
          exact h1.symm
        rw [hzero] at h0
        have h1 := congrArg (fun z => RG.alg.add z (RG.alg.neg (RG.iota g))) h0
        rw [RG.alg.zero_add, RG.alg.add_assoc, RG.alg.add_comm (RG.iota g),
          RG.alg.add_left_neg, RG.alg.add_zero] at h1
        exact h1.symm
      rw [hmul_neg]
      have hrearr : ∀ u v w : RG.alg.Carrier,
          RG.alg.add (RG.alg.add u w) (RG.alg.add v (RG.alg.neg u)) = RG.alg.add v w := fun u v w => by
        rw [RG.alg.add_comm u w, RG.alg.add_assoc w u, RG.alg.add_comm v (RG.alg.neg u),
          ← RG.alg.add_assoc u (RG.alg.neg u), RG.alg.add_comm u (RG.alg.neg u),
          RG.alg.add_left_neg, RG.alg.zero_add, RG.alg.add_comm]
      exact (hrearr (RG.iota g) (RG.alg.mul (RG.iota g) (RG.iota h)) (RG.alg.neg RG.alg.one)).symm
    rw [heq, psi.map_add, psi.map_act]

/-- Composition of A-module homomorphisms. -/
def AModHom.comp {R : CRing} {A : RAlg R} {L M N : AMod A}
    (f : AModHom L M) (g : AModHom M N) : AModHom L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_act := fun a x => by rw [f.map_act, g.map_act]

/-! ### Part 2 Infrastructure: Resolutions and Dimension Shift Ext^i_A(R, M) ~ Ext^{i-1}_A(I_A, M) -/

/-- A chain resolution P_bullet -> N -> 0 of a left A-module N. -/
structure Resolution {R : CRing} {A : RAlg R} (N : AMod A) where
  obj : Nat → AMod A
  aug : AModHom (obj 0) N
  d : (n : Nat) → AModHom (obj (n + 1)) (obj n)
  aug_sec : N.Carrier → (obj 0).Carrier
  aug_sec_eq : ∀ y : N.Carrier, aug.toFun (aug_sec y) = y
  exact_zero : ∀ x : (obj 0).Carrier, aug.toFun x = N.zero ↔ ∃ y : (obj 1).Carrier, (d 0).toFun y = x
  d_comp : ∀ (n : Nat) (x : (obj (n + 2)).Carrier), (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero
  exact_pos : ∀ (n : Nat) (x : (obj (n + 1)).Carrier),
    (d n).toFun x = (obj n).zero → ∃ y : (obj (n + 2)).Carrier, (d (n + 1)).toFun y = x

/-- Splicing a resolution P_bullet -> I_A -> 0 with 0 -> I_A -> A -> R -> 0
yields a resolution of the trivial A-module R. -/
def spliceResolution {R : CRing} (A : AugAlg R) (P : Resolution (augIdeal A)) :
    Resolution (trivialAMod A) where
  obj := fun n => match n with | 0 => freeAMod A.toRAlg | k + 1 => P.obj k
  aug := augEpsMod A
  d := fun n => match n with
    | 0 => AModHom.comp P.aug (augIncl A)
    | k + 1 => P.d k
  aug_sec := fun r => A.smul r A.one
  aug_sec_eq := fun r => by
    change A.eps.toFun (A.smul r A.one) = r
    rw [A.eps.map_smul, A.eps.map_one]
    exact R.mul_one r
  exact_zero := fun a => by
    constructor
    · intro ha
      exact ⟨P.aug_sec ⟨a, ha⟩, congrArg Subtype.val (P.aug_sec_eq ⟨a, ha⟩)⟩
    · rintro ⟨x, rfl⟩
      exact (P.aug.toFun x).2
  d_comp := fun n x => by
    cases n with
    | zero =>
      change (P.aug.toFun ((P.d 0).toFun x)).1 = A.zero
      have h0 : P.aug.toFun ((P.d 0).toFun x) = (augIdeal A).zero :=
        (P.exact_zero ((P.d 0).toFun x)).mpr ⟨x, rfl⟩
      exact congrArg Subtype.val h0
    | succ k =>
      exact P.d_comp k x
  exact_pos := fun n x hx => by
    cases n with
    | zero =>
      have h0 : P.aug.toFun x = (augIdeal A).zero := Subtype.ext hx
      exact (P.exact_zero x).mp h0
    | succ k =>
      exact P.exact_pos k x hx

/-- n-cocycles in Hom_A(P_n, M) for a resolution P of N. -/
def ResCocycle {R : CRing} {A : RAlg R} {N : AMod A} (P : Resolution N) (M : AMod A) (n : Nat) : Type :=
  { f : AModHom (P.obj n) M // ∀ x : (P.obj (n + 1)).Carrier, f.toFun ((P.d n).toFun x) = M.zero }

/-- Cohomologous relation on (n+1)-cocycles modulo coboundaries from degree n. -/
def ResCohom {R : CRing} {A : RAlg R} {N : AMod A} (P : Resolution N) (M : AMod A) (n : Nat)
    (f g : ResCocycle P M (n + 1)) : Prop :=
  ∃ h : AModHom (P.obj n) M, ∀ x : (P.obj (n + 1)).Carrier,
    M.sub (f.1.toFun x) (g.1.toFun x) = h.toFun ((P.d n).toFun x)

/-- Ext^{n+1} computed from a resolution P of N as cocycles modulo coboundaries. -/
def ResExt {R : CRing} {A : RAlg R} {N : AMod A} (P : Resolution N) (M : AMod A) (n : Nat) : Type :=
  Quot (ResCohom P M n)

/-- Quotient of Hom_A(I_A, M) by morphisms extending along iota : I_A -> A. -/
def HomAugRel {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg)
    (f g : AModHom (augIdeal A) M) : Prop :=
  ∃ h : AModHom (freeAMod A.toRAlg) M, ∀ x : (augIdeal A).Carrier,
    M.sub (f.toFun x) (g.toFun x) = h.toFun x.1

def HomAugQuot {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg) : Type :=
  Quot (HomAugRel A M)

/-- Canonical degree-1 map HomAugQuot A M -> ResExt (spliceResolution A P) M 0. -/
def homAugToExt1 {R : CRing} (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg) :
    HomAugQuot A M → ResExt (spliceResolution A P) M 0 :=
  Quot.lift
    (fun f => Quot.mk _ ⟨AModHom.comp P.aug f, fun x => by
      change f.toFun (P.aug.toFun ((P.d 0).toFun x)) = M.zero
      have h0 : P.aug.toFun ((P.d 0).toFun x) = (augIdeal A).zero :=
        (P.exact_zero ((P.d 0).toFun x)).mpr ⟨x, rfl⟩
      rw [h0]
      have hz := f.map_add (augIdeal A).zero (augIdeal A).zero
      rw [(augIdeal A).zero_add] at hz
      have h1 := congrArg (fun w => M.add (M.neg (f.toFun (augIdeal A).zero)) w) hz
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm⟩)
    (fun _ _ ⟨h, hh⟩ => Quot.sound ⟨h, fun x => hh (P.aug.toFun x)⟩)

/-- Canonical dimension-shift map ResExt P M n -> ResExt (spliceResolution A P) M (n + 1). -/
def shiftExtMap {R : CRing} (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg)
    (n : Nat) : ResExt P M n → ResExt (spliceResolution A P) M (n + 1) :=
  Quot.lift (fun f => Quot.mk _ f) (fun _ _ h => Quot.sound h)

/-! ### Part 3 Infrastructure: Lie Algebra H^2_CE(g, M) and Abelian Extensions -/

/-- A g-module over a Lie algebra g (R-module with Lie action). -/
structure LieMod {R : CRing} (g : LieAlg R) extends AbGrp where
  smul : R.Carrier → Carrier → Carrier
  act : g.Carrier → Carrier → Carrier
  smul_add : ∀ r m n, smul r (add m n) = add (smul r m) (smul r n)
  add_smul : ∀ r s m, smul (R.add r s) m = add (smul r m) (smul s m)
  mul_smul : ∀ r s m, smul (R.mul r s) m = smul r (smul s m)
  one_smul : ∀ m, smul R.one m = m
  act_add_left : ∀ x y m, act (g.add x y) m = add (act x m) (act y m)
  act_add_right : ∀ x m n, act x (add m n) = add (act x m) (act x n)
  act_smul_left : ∀ r x m, act (g.smul r x) m = smul r (act x m)
  act_smul_right : ∀ r x m, act x (smul r m) = smul r (act x m)
  act_bracket : ∀ x y m, act (g.bracket x y) m = add (act x (act y m)) (neg (act y (act x m)))

/-- A Chevalley-Eilenberg 2-cocycle omega : g x g -> M. -/
structure LieCocycle2 {R : CRing} (g : LieAlg R) (M : LieMod g) where
  toFun : g.Carrier → g.Carrier → M.Carrier
  alt : ∀ x, toFun x x = M.zero
  add_left : ∀ x y z, toFun (g.add x y) z = M.add (toFun x z) (toFun y z)
  add_right : ∀ x y z, toFun x (g.add y z) = M.add (toFun x y) (toFun x z)
  smul_left : ∀ r x y, toFun (g.smul r x) y = M.smul r (toFun x y)
  smul_right : ∀ r x y, toFun x (g.smul r y) = M.smul r (toFun x y)
  cocycle : ∀ x y z,
    M.add (M.sub (M.act x (toFun y z)) (toFun (g.bracket y z) x))
      (M.add (M.sub (M.act y (toFun z x)) (toFun (g.bracket z x) y))
        (M.sub (M.act z (toFun x y)) (toFun (g.bracket x y) z))) = M.zero

/-- An R-linear map g -> M (a 1-cochain). -/
structure LieCochain1 {R : CRing} (g : LieAlg R) (M : LieMod g) where
  toFun : g.Carrier → M.Carrier
  map_add : ∀ x y, toFun (g.add x y) = M.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (g.smul r x) = M.smul r (toFun x)

/-- Cohomologous relation on Chevalley-Eilenberg 2-cocycles. -/
def LieCohom2 {R : CRing} {g : LieAlg R} {M : LieMod g} (w1 w2 : LieCocycle2 g M) : Prop :=
  ∃ a : LieCochain1 g M, ∀ x y,
    M.sub (w1.toFun x y) (w2.toFun x y) =
      M.sub (M.sub (M.act x (a.toFun y)) (M.act y (a.toFun x))) (a.toFun (g.bracket x y))

/-- Second Chevalley-Eilenberg Lie cohomology H^2_CE(g, M). -/
def LieH2 {R : CRing} (g : LieAlg R) (M : LieMod g) : Type :=
  Quot (@LieCohom2 R g M)

/-- An R-split abelian Lie algebra extension 0 -> M -> (M x g) -> g -> 0
with Lie bracket extending the abelian ideal M and the given g-module action. -/
structure LieExt {R : CRing} (g : LieAlg R) (M : LieMod g) where
  bracket : (M.Carrier × g.Carrier) → (M.Carrier × g.Carrier) → (M.Carrier × g.Carrier)
  proj_bracket : ∀ p q, (bracket p q).2 = g.bracket p.2 q.2
  ideal_left : ∀ m1 m2, bracket (m1, g.zero) (m2, g.zero) = (M.zero, g.zero)
  action_compat : ∀ x m, bracket (M.zero, x) (m, g.zero) = (M.act x m, g.zero)
  bracket_self : ∀ p, bracket p p = (M.zero, g.zero)
  bracket_add_left : ∀ p q r,
    bracket (M.add p.1 q.1, g.add p.2 q.2) r =
      (M.add (bracket p r).1 (bracket q r).1, g.add (bracket p r).2 (bracket q r).2)
  bracket_add_right : ∀ p q r,
    bracket p (M.add q.1 r.1, g.add q.2 r.2) =
      (M.add (bracket p q).1 (bracket p r).1, g.add (bracket p q).2 (bracket p r).2)
  bracket_smul_left : ∀ c p q,
    bracket (M.smul c p.1, g.smul c p.2) q = (M.smul c (bracket p q).1, g.smul c (bracket p q).2)
  bracket_smul_right : ∀ c p q,
    bracket p (M.smul c q.1, g.smul c q.2) = (M.smul c (bracket p q).1, g.smul c (bracket p q).2)
  jacobi : ∀ p q r,
    (M.add (bracket p (bracket q r)).1
      (M.add (bracket q (bracket r p)).1 (bracket r (bracket p q)).1),
     g.add (bracket p (bracket q r)).2
      (g.add (bracket q (bracket r p)).2 (bracket r (bracket p q)).2)) = (M.zero, g.zero)

/-- Equivalence of abelian Lie extensions via a morphism fixing M and inducing id on g. -/
def LieExtEquiv {R : CRing} {g : LieAlg R} {M : LieMod g} (E1 E2 : LieExt g M) : Prop :=
  ∃ a : LieCochain1 g M, ∀ p q,
    let phi : M.Carrier × g.Carrier → M.Carrier × g.Carrier :=
      fun u => (M.add u.1 (a.toFun u.2), u.2)
    phi (E1.bracket p q) = E2.bracket (phi p) (phi q)

/-- Equivalence classes of R-split abelian Lie extensions of g by M. -/
def LieExtClass {R : CRing} (g : LieAlg R) (M : LieMod g) : Type :=
  Quot (@LieExtEquiv R g M)

/-- Canonical curvature 2-cocycle extracted from an abelian Lie extension. -/
def lieExtToCocycleFun {R : CRing} {g : LieAlg R} {M : LieMod g} (E : LieExt g M)
    (x y : g.Carrier) : M.Carrier :=
  (E.bracket (M.zero, x) (M.zero, y)).1

/-! ### Part 4 Infrastructure: Group H^2(G, M) and Group Extensions -/

/-- A left G-module. -/
structure GrpMod (G : Grp) extends AbGrp where
  act : G.Carrier → Carrier → Carrier
  act_add : ∀ g m n, act g (add m n) = add (act g m) (act g n)
  one_act : ∀ m, act G.one m = m
  mul_act : ∀ g h m, act (G.mul g h) m = act g (act h m)

/-- A normalized group 2-cocycle w : G x G -> M. -/
structure GrpCocycle2 (G : Grp) (M : GrpMod G) where
  toFun : G.Carrier → G.Carrier → M.Carrier
  norm_left : ∀ g, toFun G.one g = M.zero
  norm_right : ∀ g, toFun g G.one = M.zero
  cocycle : ∀ x y z,
    M.add (M.act x (toFun y z)) (toFun x (G.mul y z)) =
      M.add (toFun x y) (toFun (G.mul x y) z)

/-- Normalized 1-cochain a : G -> M with a(1) = 0. -/
structure GrpCochain1 (G : Grp) (M : GrpMod G) where
  toFun : G.Carrier → M.Carrier
  map_one : toFun G.one = M.zero

/-- Cohomologous relation on normalized group 2-cocycles. -/
def GrpCohom2 {G : Grp} {M : GrpMod G} (w1 w2 : GrpCocycle2 G M) : Prop :=
  ∃ a : GrpCochain1 G M, ∀ x y,
    M.sub (w1.toFun x y) (w2.toFun x y) =
      M.sub (M.add (M.act x (a.toFun y)) (a.toFun x)) (a.toFun (G.mul x y))

/-- Second group cohomology H^2(G, M). -/
def GrpH2 (G : Grp) (M : GrpMod G) : Type :=
  Quot (@GrpCohom2 G M)

/-- A normalized group extension 0 -> M -> (M x G) -> G -> 1 with given G-action on M. -/
structure GrpExt (G : Grp) (M : GrpMod G) where
  mul : (M.Carrier × G.Carrier) → (M.Carrier × G.Carrier) → (M.Carrier × G.Carrier)
  mul_assoc : ∀ p q r, mul (mul p q) r = mul p (mul q r)
  one_mul : ∀ p, mul (M.zero, G.one) p = p
  mul_one : ∀ p, mul p (M.zero, G.one) = p
  proj_mul : ∀ p q, (mul p q).2 = G.mul p.2 q.2
  normal_mul : ∀ m1 m2 g1 g2,
    mul (m1, g1) (m2, g2) =
      (M.add (M.add m1 (M.act g1 m2)) (mul (M.zero, g1) (M.zero, g2)).1, G.mul g1 g2)

/-- Equivalence of normalized group extensions via a homomorphism fixing M and inducing id on G. -/
def GrpExtEquiv {G : Grp} {M : GrpMod G} (E1 E2 : GrpExt G M) : Prop :=
  ∃ a : GrpCochain1 G M, ∀ p q,
    let phi : M.Carrier × G.Carrier → M.Carrier × G.Carrier :=
      fun u => (M.add u.1 (a.toFun u.2), u.2)
    phi (E1.mul p q) = E2.mul (phi p) (phi q)

/-- Equivalence classes of normalized group extensions of G by M. -/
def GrpExtClass (G : Grp) (M : GrpMod G) : Type :=
  Quot (@GrpExtEquiv G M)

/-- Canonical factor set extracted from a normalized group extension. -/
def grpExtToCocycleFun {G : Grp} {M : GrpMod G} (E : GrpExt G M)
    (x y : G.Carrier) : M.Carrier :=
  (E.mul (M.zero, x) (M.zero, y)).1

/-! ### Parts 5 & 6 Infrastructure: Concrete Witnesses (Heisenberg, Z/4Z, aff_1) -/

/-- The commutative ring of integers Z. -/
abbrev intCRing : CRing where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  one := 1
  mul := Int.mul
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- The abelian Lie algebra Z^2 over Z. -/
abbrev abelianZ2Lie : LieAlg intCRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_zero := fun a => Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  add_left_neg := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  smul := fun r p => (r * p.1, r * p.2)
  bracket := fun _ _ => (0, 0)
  smul_add := fun r x y => Prod.ext (Int.mul_add r x.1 y.1) (Int.mul_add r x.2 y.2)
  add_smul := fun r s x => Prod.ext (Int.add_mul r s x.1) (Int.add_mul r s x.2)
  mul_smul := fun r s x => Prod.ext (Int.mul_assoc r s x.1) (Int.mul_assoc r s x.2)
  one_smul := fun x => Prod.ext (Int.one_mul x.1) (Int.one_mul x.2)
  bracket_self := fun _ => rfl
  bracket_add_left := fun _ _ _ => rfl
  bracket_add_right := fun _ _ _ => rfl
  bracket_smul_left := fun r _ _ => Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  bracket_smul_right := fun r _ _ => Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  jacobi := fun _ _ _ => rfl

/-- The trivial Z^2-module Z. -/
abbrev trivialZLieMod : LieMod abelianZ2Lie where
  toAbGrp := intCRing.toAbGrp
  smul := Int.mul
  act := fun _ _ => 0
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul
  act_add_left := fun _ _ _ => rfl
  act_add_right := fun _ _ _ => rfl
  act_smul_left := fun r _ _ => (Int.mul_zero r).symm
  act_smul_right := fun r _ _ => (Int.mul_zero r).symm
  act_bracket := fun _ _ _ => rfl

/-- The zero Chevalley-Eilenberg 2-cocycle on Z^2 with values in Z. -/
def zeroLieCocycle : LieCocycle2 abelianZ2Lie trivialZLieMod where
  toFun := fun _ _ => 0
  alt := fun _ => rfl
  add_left := fun _ _ _ => rfl
  add_right := fun _ _ _ => rfl
  smul_left := fun r _ _ => (Int.mul_zero r).symm
  smul_right := fun r _ _ => (Int.mul_zero r).symm
  cocycle := fun _ _ _ => rfl

/-- The symplectic Heisenberg 2-cocycle w((a1, b1), (a2, b2)) = a1*b2 - b1*a2. -/
def heisenbergCocycle : LieCocycle2 abelianZ2Lie trivialZLieMod where
  toFun := fun p q => p.1 * q.2 + -(p.2 * q.1)
  alt := fun p => by
    rw [Int.mul_comm p.2 p.1, Int.add_comm, Int.add_left_neg]
  add_left := fun x y z => by
    change (x.1 + y.1) * z.2 + -((x.2 + y.2) * z.1) =
      (x.1 * z.2 + -(x.2 * z.1)) + (y.1 * z.2 + -(y.2 * z.1))
    rw [Int.add_mul, Int.add_mul, Int.neg_add, Int.add_assoc, ← Int.add_assoc (y.1 * z.2),
      Int.add_comm (y.1 * z.2), Int.add_assoc (-(x.2 * z.1)), ← Int.add_assoc]
  add_right := fun x y z => by
    change x.1 * (y.2 + z.2) + -(x.2 * (y.1 + z.1)) =
      (x.1 * y.2 + -(x.2 * y.1)) + (x.1 * z.2 + -(x.2 * z.1))
    rw [Int.mul_add, Int.mul_add, Int.neg_add, Int.add_assoc, ← Int.add_assoc (x.1 * z.2),
      Int.add_comm (x.1 * z.2), Int.add_assoc (-(x.2 * y.1)), ← Int.add_assoc]
  smul_left := fun r x y => by
    change (r * x.1) * y.2 + -((r * x.2) * y.1) = r * (x.1 * y.2 + -(x.2 * y.1))
    rw [Int.mul_add, Int.mul_neg, Int.mul_assoc, Int.mul_assoc]
  smul_right := fun r x y => by
    change x.1 * (r * y.2) + -(x.2 * (r * y.1)) = r * (x.1 * y.2 + -(x.2 * y.1))
    rw [Int.mul_add, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm x.1 r, Int.mul_assoc,
      ← Int.mul_assoc x.2 r, Int.mul_comm x.2 r, Int.mul_assoc]
  cocycle := fun x y z => by
    change (0 + -(0 * x.2 + -(0 * x.1))) +
      ((0 + -(0 * y.2 + -(0 * y.1))) + (0 + -(0 * z.2 + -(0 * z.1)))) = 0
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]
    rfl

/-- The cyclic group Z/2Z on Bool with xor. -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := fun b => b
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl

/-- The trivial Z/2Z-module Z/2Z. -/
def trivialZ2Mod : GrpMod z2Grp where
  Carrier := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  act := fun _ m => m
  act_add := fun _ _ _ => rfl
  one_act := fun _ => rfl
  mul_act := fun _ _ _ => rfl

/-- The zero group 2-cocycle on Z/2Z. -/
def zeroGrpCocycle : GrpCocycle2 z2Grp trivialZ2Mod where
  toFun := fun _ _ => false
  norm_left := fun _ => rfl
  norm_right := fun _ => rfl
  cocycle := fun _ _ _ => rfl

/-- The non-split Z/4Z carry 2-cocycle w(b1, b2) = b1 && b2 on Z/2Z. -/
def z4GrpCocycle : GrpCocycle2 z2Grp trivialZ2Mod where
  toFun := fun a b => a && b
  norm_left := fun _ => rfl
  norm_right := fun a => by cases a <;> rfl
  cocycle := fun x y z => by cases x <;> cases y <;> cases z <;> rfl

/-- The 1-dimensional abelian Lie algebra Z over Z. -/
abbrev z1Lie : LieAlg intCRing where
  toAbGrp := intCRing.toAbGrp
  smul := Int.mul
  bracket := fun _ _ => 0
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul
  bracket_self := fun _ => rfl
  bracket_add_left := fun _ _ _ => rfl
  bracket_add_right := fun _ _ _ => rfl
  bracket_smul_left := fun r _ _ => (Int.mul_zero r).symm
  bracket_smul_right := fun r _ _ => (Int.mul_zero r).symm
  jacobi := fun _ _ _ => rfl

/-- The 2-dimensional non-abelian affine Lie algebra aff_1 over Z
with bracket [(a1, b1), (a2, b2)] = (0, a1*b2 - a2*b1). -/
abbrev aff1Lie : LieAlg intCRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_zero := fun a => Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  add_left_neg := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  smul := fun r p => (r * p.1, r * p.2)
  bracket := fun p q => (0, p.1 * q.2 + -(q.1 * p.2))
  smul_add := fun r x y => Prod.ext (Int.mul_add r x.1 y.1) (Int.mul_add r x.2 y.2)
  add_smul := fun r s x => Prod.ext (Int.add_mul r s x.1) (Int.add_mul r s x.2)
  mul_smul := fun r s x => Prod.ext (Int.mul_assoc r s x.1) (Int.mul_assoc r s x.2)
  one_smul := fun x => Prod.ext (Int.one_mul x.1) (Int.one_mul x.2)
  bracket_self := fun p => Prod.ext rfl (by rw [Int.add_comm, Int.add_left_neg])
  bracket_add_left := fun x y z => Prod.ext rfl (by
    change (x.1 + y.1) * z.2 + -(z.1 * (x.2 + y.2)) =
      (x.1 * z.2 + -(z.1 * x.2)) + (y.1 * z.2 + -(z.1 * y.2))
    rw [Int.add_mul, Int.mul_add, Int.neg_add, Int.add_assoc, ← Int.add_assoc (y.1 * z.2),
      Int.add_comm (y.1 * z.2), Int.add_assoc (-(z.1 * x.2)), ← Int.add_assoc])
  bracket_add_right := fun x y z => Prod.ext rfl (by
    change x.1 * (y.2 + z.2) + -((y.1 + z.1) * x.2) =
      (x.1 * y.2 + -(y.1 * x.2)) + (x.1 * z.2 + -(z.1 * x.2))
    rw [Int.mul_add, Int.add_mul, Int.neg_add, Int.add_assoc, ← Int.add_assoc (x.1 * z.2),
      Int.add_comm (x.1 * z.2), Int.add_assoc (-(y.1 * x.2)), ← Int.add_assoc])
  bracket_smul_left := fun r x y => Prod.ext (Int.mul_zero r).symm (by
    change (r * x.1) * y.2 + -(y.1 * (r * x.2)) = r * (x.1 * y.2 + -(y.1 * x.2))
    rw [Int.mul_add, Int.mul_neg, Int.mul_assoc, ← Int.mul_assoc y.1 r, Int.mul_comm y.1 r, Int.mul_assoc])
  bracket_smul_right := fun r x y => Prod.ext (Int.mul_zero r).symm (by
    change x.1 * (r * y.2) + -((r * y.1) * x.2) = r * (x.1 * y.2 + -(y.1 * x.2))
    rw [Int.mul_add, Int.mul_neg, ← Int.mul_assoc x.1 r, Int.mul_comm x.1 r, Int.mul_assoc,
      Int.mul_assoc r y.1])
  jacobi := fun x y z => Prod.ext rfl (by
    change (x.1 * (y.1 * z.2 + -(z.1 * y.2)) + -(0 * x.2)) +
      ((y.1 * (z.1 * x.2 + -(x.1 * z.2)) + -(0 * y.2)) +
       (z.1 * (x.1 * y.2 + -(y.1 * x.2)) + -(0 * z.2))) = 0
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]
    change (x.1 * (y.1 * z.2 + -(z.1 * y.2)) + 0) +
      ((y.1 * (z.1 * x.2 + -(x.1 * z.2)) + 0) +
       (z.1 * (x.1 * y.2 + -(y.1 * x.2)) + 0)) = 0
    rw [Int.add_zero, Int.add_zero, Int.add_zero,
      Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_neg,
      ← Int.mul_assoc x.1 y.1, ← Int.mul_assoc x.1 z.1,
      ← Int.mul_assoc y.1 z.1, ← Int.mul_assoc y.1 x.1,
      ← Int.mul_assoc z.1 x.1, ← Int.mul_assoc z.1 y.1,
      Int.mul_comm y.1 x.1, Int.mul_comm z.1 x.1, Int.mul_comm z.1 y.1]
    have h1 : x.1 * y.1 * z.2 + -(x.1 * z.1 * y.2) +
        (y.1 * z.1 * x.2 + -(x.1 * y.1 * z.2) + (x.1 * z.1 * y.2 + -(y.1 * z.1 * x.2))) = 0 := by
      have cancel : ∀ a b c : Int, (a + -b) + ((c + -a) + (b + -c)) = 0 := fun a b c => by
        rw [Int.add_comm c (-a), Int.add_assoc (-a) c, ← Int.add_assoc c b,
          Int.add_comm c b, Int.add_assoc b c, Int.add_comm c (-c), Int.add_left_neg, Int.add_zero,
          Int.add_assoc a (-b), Int.add_comm (-b), Int.add_assoc (-a) b (-b),
          Int.add_comm b (-b), Int.add_left_neg, Int.add_zero, Int.add_comm, Int.add_left_neg]
      exact cancel (x.1 * y.1 * z.2) (x.1 * z.1 * y.2) (y.1 * z.1 * x.2)
    exact h1)

/-- The canonical inclusion Z -> aff_1 sending a |-> (a, 0). -/
def z1ToAff1 : LieHom z1Lie aff1Lie where
  toFun := fun a => (a, 0)
  map_add := fun _ _ => rfl
  map_smul := fun r _ => Prod.ext rfl (Int.mul_zero r).symm
  map_bracket := fun x y => Prod.ext rfl (by
    change 0 = x * 0 + -(y * 0)
    rw [Int.mul_zero, Int.mul_zero]
    rfl)

/-- Predicate that the image of a Lie algebra homomorphism is an ideal. -/
def ImageIsIdeal {R : CRing} {g h : LieAlg R} (f : LieHom g h) : Prop :=
  ∀ (x : g.Carrier) (y : h.Carrier), ∃ z : g.Carrier, f.toFun z = h.bracket (f.toFun x) y

/-- Main theorem for MO 262658:
1. Augmentation ideal representation of derivations:
   - For any Lie algebra g with universal enveloping algebra U(g) and U(g)-module M,
     modHomToLieDer gives a canonical Equiv AModHom (augIdeal U.alg) M ~ LieDer U M,
     under which inner derivations correspond exactly to morphisms extending to U(g).
   - For any group G with group algebra R[G] and R[G]-module M,
     modHomToGrpDer gives a canonical Equiv AModHom (augIdeal RG.alg) M ~ GrpDer RG M,
     under which principal derivations correspond exactly to morphisms extending to R[G].
2. Abelian-category dimension shift:
   - For any augmented R-algebra A, left A-module M, and resolution P of I_A in A-Mod,
     homAugToExt1 is a bijection HomAugQuot A M ~ ResExt (spliceResolution A P) M 0,
     and for every n, shiftExtMap is a bijection
     ResExt P M n ~ ResExt (spliceResolution A P) M (n + 1)
     (in particular Ext^2_A(R, M) ~ Ext^1_A(I_A, M)).
3. Classification of abelian Lie extensions:
   - For any Lie algebra g and g-module M, there is a canonical Equiv
     LieExtClass g M ~ LieH2 g M bound to lieExtToCocycleFun.
4. Classification of group extensions:
   - For any group G and G-module M, there is a canonical Equiv
     GrpExtClass G M ~ GrpH2 G M bound to grpExtToCocycleFun.
5. Non-degenerate positive witnesses:
   - The Heisenberg 2-cocycle represents a nonzero class in LieH2 abelianZ2Lie trivialZLieMod.
   - The Z/4Z carry 2-cocycle represents a nonzero class in GrpH2 z2Grp trivialZ2Mod.
6. Non-degenerate negative witness:
   - The image of z1ToAff1 : z1Lie -> aff1Lie is not an ideal (¬ ImageIsIdeal z1ToAff1). -/
theorem main :
    (∀ (R : CRing) (g : LieAlg R) (U : EnvAlg R g) (M : AMod U.alg.toRAlg),
      ∃ e : AModHom (augIdeal U.alg) M ≃ LieDer U M,
        (∀ psi, e psi = modHomToLieDer U M psi) ∧
        (∀ psi, IsInnerLieDer (e psi) ↔
          ∃ h : AModHom (freeAMod U.alg.toRAlg) M,
            ∀ x : (augIdeal U.alg).Carrier, psi.toFun x = h.toFun x.1)) ∧
    (∀ (R : CRing) (G : Grp) (RG : GroupAlg R G) (M : AMod RG.alg.toRAlg),
      ∃ e : AModHom (augIdeal RG.alg) M ≃ GrpDer RG M,
        (∀ psi, e psi = modHomToGrpDer RG M psi) ∧
        (∀ psi, IsInnerGrpDer (e psi) ↔
          ∃ h : AModHom (freeAMod RG.alg.toRAlg) M,
            ∀ x : (augIdeal RG.alg).Carrier, psi.toFun x = h.toFun x.1)) ∧
    (∀ (R : CRing) (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg),
      (∃ e1 : HomAugQuot A M ≃ ResExt (spliceResolution A P) M 0,
        ∀ q, e1 q = homAugToExt1 A P M q) ∧
      (∀ n : Nat, ∃ en : ResExt P M n ≃ ResExt (spliceResolution A P) M (n + 1),
        ∀ q, en q = shiftExtMap A P M n q)) ∧
    (∀ (R : CRing) (g : LieAlg R) (M : LieMod g),
      ∃ e : LieExtClass g M ≃ LieH2 g M,
        ∀ E : LieExt g M, ∃ w : LieCocycle2 g M,
          w.toFun = lieExtToCocycleFun E ∧ e (Quot.mk _ E) = Quot.mk _ w) ∧
    (∀ (G : Grp) (M : GrpMod G),
      ∃ e : GrpExtClass G M ≃ GrpH2 G M,
        ∀ E : GrpExt G M, ∃ w : GrpCocycle2 G M,
          w.toFun = grpExtToCocycleFun E ∧ e (Quot.mk _ E) = Quot.mk _ w) ∧
    (Quot.mk (@LieCohom2 intCRing abelianZ2Lie trivialZLieMod) heisenbergCocycle ≠
      Quot.mk (@LieCohom2 intCRing abelianZ2Lie trivialZLieMod) zeroLieCocycle ∧
     Quot.mk (@GrpCohom2 z2Grp trivialZ2Mod) z4GrpCocycle ≠
      Quot.mk (@GrpCohom2 z2Grp trivialZ2Mod) zeroGrpCocycle ∧
     ¬ ImageIsIdeal z1ToAff1) := by
  sorry

end OMA.S_mo_262658
