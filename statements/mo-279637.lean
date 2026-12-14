import Mathlib.Init

/-!
# Punctured Torus in Homotopy Type Theory and pi_1(S_{1,1}) = Z * Z (MathOverflow 279637)

In Homotopy Type Theory, the closed torus `T^2` is obtained by attaching a 2-cell `D^2`
to the wedge of two circles `S^1 v S^1` along the commutator map `a b a^{-1} b^{-1}`.
Puncturing the torus removes the interior of `D^2`, leaving the punctured 2-cell
`D^2 \ {0} ~ S^1` attached along the boundary loop `c ~ a b a^{-1} b^{-1}`.

We formalize:
1. Reduced words `FreeWord` on two generators `a, b` with free cancellation `mulRed`,
   forming the free product `Z * Z` certified by the categorical coproduct universal
   property `IsFreeProductZZ`.
2. The 1-truncated HoTT loop-groupoid presentations of the wedge `S^1 v S^1` (`WedgeRel`),
   the punctured torus `S_{1,1}` (`PuncTorusRel`, with boundary loop `c ~ a b a^{-1} b^{-1}`),
   and the closed torus `T^2` (`TorusRel`, killing `c ~ 1`).
3. The deformation retraction isomorphism `pi_1(S_{1,1}) ~= pi_1(S^1 v S^1)`.
4. The encode-decode isomorphism `pi_1(S_{1,1}) ~= Z * Z`, mapping `a, b` to the free
   generators and the puncture boundary loop `c` to the non-trivial commutator
   `[a, b] = a b a^{-1} b^{-1} != 1`.
5. Non-abelianness of `pi_1(S_{1,1})`, the isomorphism `pi_1(T^2) ~= Z x Z`, and the
   non-existence of any group isomorphism `pi_1(S_{1,1}) ~= pi_1(T^2)`.
-/

namespace OMA.S_mo_279637

/-- An abstract group structure in `Type`. -/
structure Grp where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- A group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ x y, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- A group isomorphism. -/
structure GrpIso (G H : Grp) where
  toHom : GrpHom G H
  invHom : GrpHom H G
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- The additive group of integers `Z`. -/
def intAddGrp : Grp where
  Carrier := Int
  mul a b := a + b
  one := 0
  inv a := -a
  mul_assoc _ _ _ := by omega
  one_mul _ := by omega
  mul_one _ := by omega
  inv_mul_cancel _ := by omega
  mul_inv_cancel _ := by omega

/-- The direct product of two groups `G x H`. -/
def prodGrp (G H : Grp) : Grp where
  Carrier := G.Carrier × H.Carrier
  mul x y := (G.mul x.1 y.1, H.mul x.2 y.2)
  one := (G.one, H.one)
  inv x := (G.inv x.1, H.inv x.2)
  mul_assoc a b c := Prod.ext (G.mul_assoc a.1 b.1 c.1) (H.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (G.one_mul a.1) (H.one_mul a.2)
  mul_one a := Prod.ext (G.mul_one a.1) (H.mul_one a.2)
  inv_mul_cancel a := Prod.ext (G.inv_mul_cancel a.1) (H.inv_mul_cancel a.2)
  mul_inv_cancel a := Prod.ext (G.mul_inv_cancel a.1) (H.mul_inv_cancel a.2)

/-- Universal property of the free product `Z * Z` (coproduct in `Grp`). -/
def IsFreeProductZZ (F : Grp) (iotaL iotaR : GrpHom intAddGrp F) : Prop :=
  ∀ (H : Grp) (fL fR : GrpHom intAddGrp H),
    ∃ phi : GrpHom F H,
      ((∀ n, phi.toFun (iotaL.toFun n) = fL.toFun n) ∧
       (∀ n, phi.toFun (iotaR.toFun n) = fR.toFun n)) ∧
      ∀ psi : GrpHom F H,
        (∀ n, psi.toFun (iotaL.toFun n) = fL.toFun n) →
        (∀ n, psi.toFun (iotaR.toFun n) = fR.toFun n) →
        ∀ x, psi.toFun x = phi.toFun x

/-- The two free generators of `S^1 v S^1` and `Z * Z`. -/
inductive Gen2 : Type where
  | a : Gen2
  | b : Gen2
  deriving DecidableEq

/-- A signed generator (`sign = true` is `+1`, `sign = false` is `-1`). -/
structure SignedGen where
  gen : Gen2
  sign : Bool
  deriving DecidableEq

/-- Invert a signed generator. -/
def SignedGen.neg (s : SignedGen) : SignedGen :=
  ⟨s.gen, !s.sign⟩

/-- Two signed generators are mutually inverse. -/
def isInversePair (x y : SignedGen) : Bool :=
  decide (x.gen = y.gen) && decide (x.sign ≠ y.sign)

/-- A word in `SignedGen` is reduced if it has no adjacent inverse pairs. -/
def IsReduced : List SignedGen → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => isInversePair x y = false ∧ IsReduced (y :: rest)

/-- Prepend a signed generator with free cancellation. -/
def consRed (x : SignedGen) : List SignedGen → List SignedGen
  | [] => [x]
  | y :: rest => if isInversePair x y then rest else x :: y :: rest

/-- Concatenate two words with free cancellation. -/
def mulRed : List SignedGen → List SignedGen → List SignedGen
  | [], w => w
  | x :: xs, w => consRed x (mulRed xs w)

/-- Reduced words forming the carrier of the free group `F_2 = Z * Z`. -/
def FreeWord : Type :=
  { w : List SignedGen // IsReduced w }

/-- The generator `a` as a reduced word. -/
def freeGenA : FreeWord := ⟨[⟨Gen2.a, true⟩], trivial⟩

/-- The generator `b` as a reduced word. -/
def freeGenB : FreeWord := ⟨[⟨Gen2.b, true⟩], trivial⟩

/-- The commutator `[a, b] = a b a^{-1} b^{-1}` as a reduced word. -/
def freeCommAB : FreeWord :=
  ⟨[⟨Gen2.a, true⟩, ⟨Gen2.b, true⟩, ⟨Gen2.a, false⟩, ⟨Gen2.b, false⟩], by
    exact ⟨rfl, rfl, rfl, trivial⟩⟩

/-- Specification that `F` is the free group on `FreeWord` with multiplication `mulRed`. -/
structure FreeWordGrp (F : Grp) : Prop where
  carrier_eq : F.Carrier = FreeWord
  one_eq : ∀ h : F.Carrier = FreeWord, (h ▸ F.one).1 = []
  mul_eq : ∀ (h : F.Carrier = FreeWord) (u v : FreeWord),
    (h ▸ F.mul (h.symm ▸ u) (h.symm ▸ v)).1 = mulRed u.1 v.1

/-- Homotopy equivalence relation on loops in `S^1 v S^1`. -/
inductive WedgeRel : List SignedGen → List SignedGen → Prop where
  | cancel (u v : List SignedGen) (x : SignedGen) :
      WedgeRel (u ++ [x, x.neg] ++ v) (u ++ v)

/-- Generating loops of the punctured torus `S_{1,1}`: `a`, `b`, and the puncture boundary `c`. -/
inductive PuncGen : Type where
  | a : PuncGen
  | b : PuncGen
  | c : PuncGen
  deriving DecidableEq

/-- A signed generating loop of `S_{1,1}`. -/
structure SignedPuncGen where
  gen : PuncGen
  sign : Bool
  deriving DecidableEq

/-- Invert a signed generator of `S_{1,1}`. -/
def SignedPuncGen.neg (s : SignedPuncGen) : SignedPuncGen :=
  ⟨s.gen, !s.sign⟩

/-- The boundary commutator word `a b a^{-1} b^{-1}` in the punctured torus. -/
def puncCommWord : List SignedPuncGen :=
  [⟨PuncGen.a, true⟩, ⟨PuncGen.b, true⟩, ⟨PuncGen.a, false⟩, ⟨PuncGen.b, false⟩]

/-- Homotopy relation on loops in the punctured torus `S_{1,1}`:
free groupoid cancellations plus the HoTT pushout attaching 2-cell `c ~ a b a^{-1} b^{-1}`. -/
inductive PuncTorusRel : List SignedPuncGen → List SignedPuncGen → Prop where
  | cancel (u v : List SignedPuncGen) (x : SignedPuncGen) :
      PuncTorusRel (u ++ [x, x.neg] ++ v) (u ++ v)
  | attach (u v : List SignedPuncGen) :
      PuncTorusRel (u ++ [⟨PuncGen.c, true⟩] ++ v) (u ++ puncCommWord ++ v)

/-- The fundamental group carrier `pi_1(S_{1,1})`. -/
def PuncTorusLoop : Type := Quot PuncTorusRel

/-- The puncture boundary loop `c` in `pi_1(S_{1,1})`. -/
def puncBoundaryLoop : PuncTorusLoop := Quot.mk PuncTorusRel [⟨PuncGen.c, true⟩]

/-- The loop `a` in `pi_1(S_{1,1})`. -/
def puncLoopA : PuncTorusLoop := Quot.mk PuncTorusRel [⟨PuncGen.a, true⟩]

/-- The loop `b` in `pi_1(S_{1,1})`. -/
def puncLoopB : PuncTorusLoop := Quot.mk PuncTorusRel [⟨PuncGen.b, true⟩]

/-- Homotopy relation on loops in the closed torus `T^2`:
the punctured torus relations plus the 2-cell killing the puncture boundary `c ~ 1`. -/
inductive TorusRel : List SignedPuncGen → List SignedPuncGen → Prop where
  | cancel (u v : List SignedPuncGen) (x : SignedPuncGen) :
      TorusRel (u ++ [x, x.neg] ++ v) (u ++ v)
  | attach (u v : List SignedPuncGen) :
      TorusRel (u ++ [⟨PuncGen.c, true⟩] ++ v) (u ++ puncCommWord ++ v)
  | fillPuncture (u v : List SignedPuncGen) :
      TorusRel (u ++ [⟨PuncGen.c, true⟩] ++ v) (u ++ v)

/-- Specification that `G` is the loop group `Quot R` with multiplication given by concatenation. -/
structure LoopGrp (A : Type) (R : List A → List A → Prop) (G : Grp) : Prop where
  carrier_eq : G.Carrier = Quot R
  one_eq : ∀ h : G.Carrier = Quot R, h ▸ G.one = Quot.mk R []
  mul_eq : ∀ (h : G.Carrier = Quot R) (u v : List A),
    h ▸ G.mul (h.symm ▸ Quot.mk R u) (h.symm ▸ Quot.mk R v) = Quot.mk R (u ++ v)

/-- Main theorem (MathOverflow 279637):
1. `FreeWord` with `mulRed` forms a group `F_2` satisfying the universal property of `Z * Z`.
2. `pi_1(S^1 v S^1)`, `pi_1(S_{1,1})`, and `pi_1(T^2)` carry canonical loop group structures.
3. The punctured torus `S_{1,1}` deformation retracts onto `S^1 v S^1` on `pi_1`.
4. By the HoTT encode-decode method, `pi_1(S_{1,1}) ~= Z * Z`, mapping `a, b` to `freeGenA, freeGenB`
   and the puncture boundary loop `c` to the non-trivial commutator `[a, b] = a b a^{-1} b^{-1} != 1`.
5. `pi_1(S_{1,1})` is non-abelian (`a b != b a`), whereas filling the puncture yields
   `pi_1(T^2) ~= Z x Z` (abelian), so `pi_1(S_{1,1})` is not isomorphic to `pi_1(T^2)`. -/
theorem main :
    ∃ (F_2 G_wedge G_punc G_torus : Grp)
      (hf : FreeWordGrp F_2)
      (hw : LoopGrp SignedGen WedgeRel G_wedge)
      (hp : LoopGrp SignedPuncGen PuncTorusRel G_punc)
      (ht : LoopGrp SignedPuncGen TorusRel G_torus),
      (∃ iotaL iotaR : GrpHom intAddGrp F_2,
        hf.carrier_eq ▸ iotaL.toFun (1 : Int) = freeGenA ∧
        hf.carrier_eq ▸ iotaR.toFun (1 : Int) = freeGenB ∧
        IsFreeProductZZ F_2 iotaL iotaR) ∧
      Nonempty (GrpIso G_punc G_wedge) ∧
      (∃ iso : GrpIso G_punc F_2,
        hf.carrier_eq ▸ iso.toHom.toFun (hp.carrier_eq.symm ▸ puncLoopA) = freeGenA ∧
        hf.carrier_eq ▸ iso.toHom.toFun (hp.carrier_eq.symm ▸ puncLoopB) = freeGenB ∧
        hf.carrier_eq ▸ iso.toHom.toFun (hp.carrier_eq.symm ▸ puncBoundaryLoop) = freeCommAB ∧
        freeCommAB ≠ hf.carrier_eq ▸ F_2.one) ∧
      (G_punc.mul (hp.carrier_eq.symm ▸ puncLoopA) (hp.carrier_eq.symm ▸ puncLoopB) ≠
       G_punc.mul (hp.carrier_eq.symm ▸ puncLoopB) (hp.carrier_eq.symm ▸ puncLoopA)) ∧
      Nonempty (GrpIso G_torus (prodGrp intAddGrp intAddGrp)) ∧
      ¬ Nonempty (GrpIso G_punc G_torus) := by
  sorry

end OMA.S_mo_279637
