import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_304248

/-!
# Maps Between Leray Spectral Sequences (MO-304248)

Given two continuous maps `f_1 : X_1 → Y_1` and `f_2 : X_2 → Y_2`, a commutative square
on global cohomology
```
H^*(Y_1) --f_1^*--> H^*(X_1)
   |                   |
   α                   β
   v                   v
H^*(Y_2) --f_2^*--> H^*(X_2)
```
is **NOT** sufficient to induce a morphism between the Leray spectral sequences of `f_1`
and `f_2` compatible with `(α, β)` — even when `α` and `β` are graded group isomorphisms
(and even when `f_1 = f_2`, or when `α = id` and `β = id`).

We formalize:
1. Positive theory:
   - Topological spaces, continuous maps, and the 0-th Leray presheaf `U ↦ H^0(f^{-1}(U); Int)`:
     any commutative square of continuous maps induces a natural morphism of Leray presheaves
     compatible with restrictions and global `H^0`.
   - First-quadrant double complexes `K`, their total complexes `Tot^•(K)`, the column-index
     Leray filtration `F^p H^n(Tot^•(K))`, its monotonicity, horizontal edge inclusion
     `im(e_H^n) ⊆ F^n H^n`, and the necessary condition that any double-complex morphism
     `Φ : K_1 → K_2` preserves `F^p H^n` for all `p, n`.
2. Main negative answer (homological Leray-filtration obstructions over `Int`):
   - (2A) A concrete double complex `K` (modeling `S^1 × (S^1 ∨ S^2) → S^1`) and graded
     automorphisms `(α, β)` commuting with the global edge map in every degree `n`, where
     `β` fails to preserve `F^1 H^2(Tot^•(K))`, so no double-complex morphism `K → K` can
     induce `β` on `H^2`.
   - (2B) Two concrete double complexes `K_1, K_2` (modeling `S^1 × S^1 → S^1` vs
     `S^1 × S^2 → S^1`) with graded isomorphisms `(α, β)` commuting with the global edge
     maps in every degree `n`, where `F^1 H^2(K_1)` is nonzero while `F^1 H^2(K_2) = 0`,
     so every double-complex morphism `K_1 → K_2` induces the zero map on `H^2` and can
     never induce the isomorphism `β`.
3. Direct refutation of the presheaf remark:
   - Two concrete continuous maps `f_1, f_2 : Fin 3 → Bool` between discrete topological
     spaces together with abelian-group automorphisms `α = id` on `H^0(Bool)` and `β` on
     `H^0(Fin 3)` satisfying `β ∘ f_1^* = f_2^* ∘ α`, yet over the open set `U = {false}`
     the Leray presheaf values `H^0(f_1^{-1}(U))` and `H^0(f_2^{-1}(U))` are not
     isomorphic as abelian groups (rank 2 vs rank 1).
-/

/-! ## Abelian Groups and Homomorphisms -/

structure RawAbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car

structure IsAbGrp (G : RawAbGrp) : Prop where
  add_assoc : ∀ x y z : G.car, G.add (G.add x y) z = G.add x (G.add y z)
  zero_add : ∀ x : G.car, G.add G.zero x = x
  add_neg : ∀ x : G.car, G.add x (G.neg x) = G.zero
  add_comm : ∀ x y : G.car, G.add x y = G.add y x

structure AbHom (G H : RawAbGrp) where
  fn : G.car → H.car

def IsAbHom {G H : RawAbGrp} (f : AbHom G H) : Prop :=
  ∀ x y : G.car, f.fn (G.add x y) = H.add (f.fn x) (f.fn y)

structure AbIso (G H : RawAbGrp) where
  toHom : AbHom G H
  invHom : AbHom H G
  to_isHom : IsAbHom toHom
  inv_isHom : IsAbHom invHom
  left_inv : ∀ x : G.car, invHom.fn (toHom.fn x) = x
  right_inv : ∀ y : H.car, toHom.fn (invHom.fn y) = y

def zeroAbGrp : RawAbGrp where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit

def intAbGrp : RawAbGrp where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg

def fnAbGrp (X : Type) : RawAbGrp where
  car := X → Int
  zero _ := 0
  add f g x := Int.add (f x) (g x)
  neg f x := Int.neg (f x)

/-! ## Topological Spaces, Continuous Maps, and 0-th Leray Presheaf -/

structure TopSpace where
  car : Type
  IsOpen : (car → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (car → Prop) → Prop),
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

def discreteTop (X : Type) : TopSpace where
  car := X
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

structure ContMap (X Y : TopSpace) where
  fn : X.car → Y.car
  cont : ∀ U, Y.IsOpen U → X.IsOpen (fun x => U (fn x))

def OpenSet (Y : TopSpace) : Type :=
  { U : Y.car → Prop // Y.IsOpen U }

def preimageType {X Y : TopSpace} (f : ContMap X Y) (U : OpenSet Y) : Type :=
  { x : X.car // U.1 (f.fn x) }

def lerayPresheaf0 {X Y : TopSpace} (f : ContMap X Y) (U : OpenSet Y) : RawAbGrp :=
  fnAbGrp (preimageType f U)

def lerayRes0 {X Y : TopSpace} (f : ContMap X Y) {U V : OpenSet Y}
    (hUV : ∀ y, V.1 y → U.1 y) :
    AbHom (lerayPresheaf0 f U) (lerayPresheaf0 f V) where
  fn s x := s ⟨x.1, hUV (f.fn x.1) x.2⟩

def globalH0 (X : TopSpace) : RawAbGrp :=
  fnAbGrp X.car

def globalPullbackH0 {X Y : TopSpace} (f : ContMap X Y) :
    AbHom (globalH0 Y) (globalH0 X) where
  fn s x := s (f.fn x)

/-! ## Cochain Complexes, Cohomology, Double Complexes, and Leray Filtration -/

structure CochainCpx where
  obj : Nat → RawAbGrp
  isAb : ∀ n : Nat, IsAbGrp (obj n)
  d : ∀ n : Nat, AbHom (obj n) (obj (n + 1))
  d_hom : ∀ n : Nat, IsAbHom (d n)
  d_sq : ∀ (n : Nat) (x : (obj n).car), (d (n + 1)).fn ((d n).fn x) = (obj (n + 2)).zero

structure CochainMap (A B : CochainCpx) where
  f : ∀ n : Nat, AbHom (A.obj n) (B.obj n)
  f_hom : ∀ n : Nat, IsAbHom (f n)
  comm : ∀ (n : Nat) (x : (A.obj n).car),
    (B.d n).fn ((f n).fn x) = (f (n + 1)).fn ((A.d n).fn x)

def IsCocycle (A : CochainCpx) (n : Nat) (x : (A.obj n).car) : Prop :=
  (A.d n).fn x = (A.obj (n + 1)).zero

def Cocycle (A : CochainCpx) (n : Nat) : Type :=
  { x : (A.obj n).car // IsCocycle A n x }

inductive CohomRel (A : CochainCpx) : ∀ n : Nat, Cocycle A n → Cocycle A n → Prop
  | coboundary {n : Nat} (x y : Cocycle A (n + 1)) (b : (A.obj n).car) :
      (A.obj (n + 1)).add x.1 ((A.obj (n + 1)).neg y.1) = (A.d n).fn b →
      CohomRel A (n + 1) x y

def Cohom (A : CochainCpx) (n : Nat) : Type :=
  Quot (CohomRel A n)

def cohomClass (A : CochainCpx) (n : Nat) (x : Cocycle A n) : Cohom A n :=
  Quot.mk (CohomRel A n) x

def cohomZero (A : CochainCpx) (n : Nat) (hz : IsCocycle A n (A.obj n).zero) : Cohom A n :=
  cohomClass A n ⟨(A.obj n).zero, hz⟩

structure DoubleCpx where
  obj : Nat → Nat → RawAbGrp
  isAb : ∀ p q : Nat, IsAbGrp (obj p q)
  dh : ∀ p q : Nat, AbHom (obj p q) (obj (p + 1) q)
  dv : ∀ p q : Nat, AbHom (obj p q) (obj p (q + 1))
  dh_hom : ∀ p q : Nat, IsAbHom (dh p q)
  dv_hom : ∀ p q : Nat, IsAbHom (dv p q)
  dh_sq : ∀ (p q : Nat) (x : (obj p q).car),
    (dh (p + 1) q).fn ((dh p q).fn x) = (obj (p + 2) q).zero
  dv_sq : ∀ (p q : Nat) (x : (obj p q).car),
    (dv p (q + 1)).fn ((dv p q).fn x) = (obj p (q + 2)).zero
  comm : ∀ (p q : Nat) (x : (obj p q).car),
    (dh p (q + 1)).fn ((dv p q).fn x) = (dv (p + 1) q).fn ((dh p q).fn x)

structure DoubleCpxMap (K L : DoubleCpx) where
  f : ∀ p q : Nat, AbHom (K.obj p q) (L.obj p q)
  f_hom : ∀ p q : Nat, IsAbHom (f p q)
  comm_h : ∀ (p q : Nat) (x : (K.obj p q).car),
    (L.dh p q).fn ((f p q).fn x) = (f (p + 1) q).fn ((K.dh p q).fn x)
  comm_v : ∀ (p q : Nat) (x : (K.obj p q).car),
    (L.dv p q).fn ((f p q).fn x) = (f p (q + 1)).fn ((K.dv p q).fn x)

def row0Cpx (K : DoubleCpx) : CochainCpx where
  obj p := K.obj p 0
  isAb p := K.isAb p 0
  d p := K.dh p 0
  d_hom p := K.dh_hom p 0
  d_sq p := K.dh_sq p 0

def totGrp (K : DoubleCpx) (n : Nat) : RawAbGrp where
  car := ∀ p q : Nat, p + q = n → (K.obj p q).car
  zero p q _ := (K.obj p q).zero
  add x y p q h := (K.obj p q).add (x p q h) (y p q h)
  neg x p q h := (K.obj p q).neg (x p q h)

def signedApply (G : RawAbGrp) (p : Nat) (x : G.car) : G.car :=
  if p % 2 = 0 then x else G.neg x

def totDiffFn (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) : (totGrp K (n + 1)).car :=
  fun p q h =>
    let hTerm : (K.obj p q).car :=
      match p, h with
      | 0, _ => (K.obj 0 q).zero
      | p' + 1, h =>
        (K.dh p' q).fn (x p' q (Nat.succ_inj.mp (Eq.trans (Nat.succ_add p' q).symm h)))
    let vTerm : (K.obj p q).car :=
      match q, h with
      | 0, _ => (K.obj p 0).zero
      | q' + 1, h =>
        signedApply (K.obj p (q' + 1)) p ((K.dv p q').fn (x p q' (Nat.succ_inj.mp h)))
    (K.obj p q).add hTerm vTerm

def totDiff (K : DoubleCpx) (n : Nat) : AbHom (totGrp K n) (totGrp K (n + 1)) :=
  ⟨totDiffFn K n⟩

def mkTotCpx (K : DoubleCpx)
    (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero) :
    CochainCpx where
  obj := totGrp K
  isAb := hAb
  d := totDiff K
  d_hom := hHom
  d_sq := hSq

def IsFilteredElem (K : DoubleCpx) (p n : Nat) (x : (totGrp K n).car) : Prop :=
  ∀ (i j : Nat) (h : i + j = n), i < p → x i j h = (K.obj i j).zero

def InLerayFilt (K : DoubleCpx)
    (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
    (p n : Nat) (c : Cohom (mkTotCpx K hAb hHom hSq) n) : Prop :=
  ∃ x : Cocycle (mkTotCpx K hAb hHom hSq) n,
    IsFilteredElem K p n x.1 ∧ cohomClass (mkTotCpx K hAb hHom hSq) n x = c

def InducesOnCohom {K L : DoubleCpx} (Φ : DoubleCpxMap K L)
    (hAbK : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHomK : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSqK : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
    (hAbL : ∀ n : Nat, IsAbGrp (totGrp L n))
    (hHomL : ∀ n : Nat, IsAbHom (totDiff L n))
    (hSqL : ∀ (n : Nat) (x : (totGrp L n).car),
      (totDiff L (n + 1)).fn ((totDiff L n).fn x) = (totGrp L (n + 2)).zero)
    (n : Nat)
    (β : Cohom (mkTotCpx K hAbK hHomK hSqK) n → Cohom (mkTotCpx L hAbL hHomL hSqL) n) : Prop :=
  ∀ c : Cocycle (mkTotCpx K hAbK hHomK hSqK) n,
    ∃ hcL : IsCocycle (mkTotCpx L hAbL hHomL hSqL) n (fun p q h => (Φ.f p q).fn (c.1 p q h)),
      β (cohomClass (mkTotCpx K hAbK hHomK hSqK) n c) =
        cohomClass (mkTotCpx L hAbL hHomL hSqL) n ⟨fun p q h => (Φ.f p q).fn (c.1 p q h), hcL⟩

/-! ## Main Theorem Statement -/

def part1_leray_filtration_and_functoriality : Prop :=
  -- (1A) Topological square induces a natural morphism of 0-th Leray presheaves
  (∀ (X1 Y1 X2 Y2 : TopSpace) (f1 : ContMap X1 Y1) (f2 : ContMap X2 Y2)
     (gX : ContMap X2 X1) (gY : ContMap Y2 Y1),
    (∀ x : X2.car, f1.fn (gX.fn x) = gY.fn (f2.fn x)) →
    ∃ (η : ∀ U : OpenSet Y1,
        AbHom (lerayPresheaf0 f1 U)
              (lerayPresheaf0 f2 ⟨fun y => U.1 (gY.fn y), gY.cont U.1 U.2⟩)),
      (∀ U, IsAbHom (η U)) ∧
      (∀ (U V : OpenSet Y1) (hUV : ∀ y, V.1 y → U.1 y) (s : (lerayPresheaf0 f1 U).car),
        (lerayRes0 f2 (U := ⟨fun y => U.1 (gY.fn y), gY.cont U.1 U.2⟩)
                      (V := ⟨fun y => V.1 (gY.fn y), gY.cont V.1 V.2⟩)
                      (fun y hy => hUV (gY.fn y) hy)).fn ((η U).fn s) =
          (η V).fn ((lerayRes0 f1 hUV).fn s))) ∧
  -- (1B) Double-complex Leray filtration: existence, monotonicity, and preservation under DoubleCpxMap
  (∀ (K : DoubleCpx),
    ∃ (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
      (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
      (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
        (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero),
      (∀ n c, InLerayFilt K hAb hHom hSq 0 n c) ∧
      (∀ p n c, InLerayFilt K hAb hHom hSq (p + 1) n c → InLerayFilt K hAb hHom hSq p n c)) ∧
  (∀ (K L : DoubleCpx) (Φ : DoubleCpxMap K L)
     (hAbK : ∀ n : Nat, IsAbGrp (totGrp K n))
     (hHomK : ∀ n : Nat, IsAbHom (totDiff K n))
     (hSqK : ∀ (n : Nat) (x : (totGrp K n).car),
       (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
     (hAbL : ∀ n : Nat, IsAbGrp (totGrp L n))
     (hHomL : ∀ n : Nat, IsAbHom (totDiff L n))
     (hSqL : ∀ (n : Nat) (x : (totGrp L n).car),
       (totDiff L (n + 1)).fn ((totDiff L n).fn x) = (totGrp L (n + 2)).zero)
     (n : Nat)
     (β : Cohom (mkTotCpx K hAbK hHomK hSqK) n → Cohom (mkTotCpx L hAbL hHomL hSqL) n),
    InducesOnCohom Φ hAbK hHomK hSqK hAbL hHomL hSqL n β →
    ∀ p c, InLerayFilt K hAbK hHomK hSqK p n c →
      InLerayFilt L hAbL hHomL hSqL p n (β c))

def part2_global_cohomology_does_not_preserve_leray_filtration : Prop :=
  -- (2A) Same-map counterexample: commutative square of graded bijections (α, β) on K
  -- whose β breaks the Leray filtration F^1 H^2 and cannot come from any DoubleCpxMap K K
  (∃ (K : DoubleCpx)
     (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
     (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
     (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
       (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
     (fStar : ∀ n : Nat, Cohom (row0Cpx K) n → Cohom (mkTotCpx K hAb hHom hSq) n)
     (α : ∀ n : Nat, Cohom (row0Cpx K) n ≃ Cohom (row0Cpx K) n)
     (β : ∀ n : Nat, Cohom (mkTotCpx K hAb hHom hSq) n ≃ Cohom (mkTotCpx K hAb hHom hSq) n),
    -- fStar is the genuine horizontal edge map from row 0 (with dv = 0 on row 0)
    (∀ (n : Nat) (z : Cocycle (row0Cpx K) n),
      ∃ hz : IsCocycle (mkTotCpx K hAb hHom hSq) n
        (fun p q h => match q, h with
          | 0, h => Eq.rec (motive := fun r _ => (K.obj r 0).car) z.1 (Eq.trans (Nat.add_zero p).symm h).symm
          | _ + 1, _ => (K.obj p _).zero),
        fStar n (cohomClass (row0Cpx K) n z) = cohomClass (mkTotCpx K hAb hHom hSq) n ⟨_, hz⟩) ∧
    -- Global cohomology square commutes in every degree n
    (∀ (n : Nat) (y : Cohom (row0Cpx K) n), (β n) (fStar n y) = fStar n ((α n) y)) ∧
    -- Yet β 2 breaks the Leray filtration F^1 H^2
    (∃ c : Cohom (mkTotCpx K hAb hHom hSq) 2,
      InLerayFilt K hAb hHom hSq 1 2 c ∧ ¬ InLerayFilt K hAb hHom hSq 1 2 ((β 2) c)) ∧
    -- Consequently, no DoubleCpxMap K K can induce β 2
    (∀ Φ : DoubleCpxMap K K, ¬ InducesOnCohom Φ hAb hHom hSq hAb hHom hSq 2 (β 2))) ∧
  -- (2B) Distinct-maps counterexample: K_1 and K_2 have isomorphic global cohomology with
  -- commuting square (α, β) in every degree, yet every DoubleCpxMap K_1 K_2 induces 0 on H^2
  (∃ (K1 K2 : DoubleCpx)
     (hAb1 : ∀ n : Nat, IsAbGrp (totGrp K1 n))
     (hHom1 : ∀ n : Nat, IsAbHom (totDiff K1 n))
     (hSq1 : ∀ (n : Nat) (x : (totGrp K1 n).car),
       (totDiff K1 (n + 1)).fn ((totDiff K1 n).fn x) = (totGrp K1 (n + 2)).zero)
     (hAb2 : ∀ n : Nat, IsAbGrp (totGrp K2 n))
     (hHom2 : ∀ n : Nat, IsAbHom (totDiff K2 n))
     (hSq2 : ∀ (n : Nat) (x : (totGrp K2 n).car),
       (totDiff K2 (n + 1)).fn ((totDiff K2 n).fn x) = (totGrp K2 (n + 2)).zero)
     (f1Star : ∀ n : Nat, Cohom (row0Cpx K1) n → Cohom (mkTotCpx K1 hAb1 hHom1 hSq1) n)
     (f2Star : ∀ n : Nat, Cohom (row0Cpx K2) n → Cohom (mkTotCpx K2 hAb2 hHom2 hSq2) n)
     (α : ∀ n : Nat, Cohom (row0Cpx K1) n ≃ Cohom (row0Cpx K2) n)
     (β : ∀ n : Nat, Cohom (mkTotCpx K1 hAb1 hHom1 hSq1) n ≃ Cohom (mkTotCpx K2 hAb2 hHom2 hSq2) n)
     (hz2 : IsCocycle (mkTotCpx K2 hAb2 hHom2 hSq2) 2 ((totGrp K2 2).zero)),
    (∀ (n : Nat) (z : Cocycle (row0Cpx K1) n),
      ∃ hz : IsCocycle (mkTotCpx K1 hAb1 hHom1 hSq1) n
        (fun p q h => match q, h with
          | 0, h => Eq.rec (motive := fun r _ => (K1.obj r 0).car) z.1 (Eq.trans (Nat.add_zero p).symm h).symm
          | _ + 1, _ => (K1.obj p _).zero),
        f1Star n (cohomClass (row0Cpx K1) n z) = cohomClass (mkTotCpx K1 hAb1 hHom1 hSq1) n ⟨_, hz⟩) ∧
    (∀ (n : Nat) (z : Cocycle (row0Cpx K2) n),
      ∃ hz : IsCocycle (mkTotCpx K2 hAb2 hHom2 hSq2) n
        (fun p q h => match q, h with
          | 0, h => Eq.rec (motive := fun r _ => (K2.obj r 0).car) z.1 (Eq.trans (Nat.add_zero p).symm h).symm
          | _ + 1, _ => (K2.obj p _).zero),
        f2Star n (cohomClass (row0Cpx K2) n z) = cohomClass (mkTotCpx K2 hAb2 hHom2 hSq2) n ⟨_, hz⟩) ∧
    (∀ (n : Nat) (y : Cohom (row0Cpx K1) n), (β n) (f1Star n y) = f2Star n ((α n) y)) ∧
    -- Every class in F^1 H^2(K_2) is zero, while β 2 sends a filtered class of K_1 to a nonzero class
    (∀ c : Cohom (mkTotCpx K2 hAb2 hHom2 hSq2) 2,
      InLerayFilt K2 hAb2 hHom2 hSq2 1 2 c → c = cohomZero (mkTotCpx K2 hAb2 hHom2 hSq2) 2 hz2) ∧
    (∃ c : Cohom (mkTotCpx K1 hAb1 hHom1 hSq1) 2,
      InLerayFilt K1 hAb1 hHom1 hSq1 1 2 c ∧
      (β 2) c ≠ cohomZero (mkTotCpx K2 hAb2 hHom2 hSq2) 2 hz2) ∧
    -- Hence no DoubleCpxMap K1 K2 can induce β 2
    (∀ Φ : DoubleCpxMap K1 K2, ¬ InducesOnCohom Φ hAb1 hHom1 hSq1 hAb2 hHom2 hSq2 2 (β 2)))

def part3_topological_leray_presheaf_counterexample : Prop :=
  ∃ (f1 f2 : ContMap (discreteTop (Fin 3)) (discreteTop Bool))
    (α : AbIso (globalH0 (discreteTop Bool)) (globalH0 (discreteTop Bool)))
    (β : AbIso (globalH0 (discreteTop (Fin 3))) (globalH0 (discreteTop (Fin 3))))
    (U : OpenSet (discreteTop Bool)),
    -- α is the identity on H^0(Y), β is an abelian-group automorphism of H^0(X)
    (∀ s : (globalH0 (discreteTop Bool)).car, α.toHom.fn s = s) ∧
    -- Global cohomology square commutes on the nose: β ∘ f1^* = f2^* ∘ α
    (∀ s : (globalH0 (discreteTop Bool)).car,
      β.toHom.fn ((globalPullbackH0 f1).fn s) = (globalPullbackH0 f2).fn (α.toHom.fn s)) ∧
    -- Yet the Leray presheaves U ↦ H^0(f_i^{-1}(U)) are NOT isomorphic over U
    IsEmpty (AbIso (lerayPresheaf0 f1 U) (lerayPresheaf0 f2 U))

theorem main :
    part1_leray_filtration_and_functoriality ∧
    part2_global_cohomology_does_not_preserve_leray_filtration ∧
    part3_topological_leray_presheaf_counterexample := by
  sorry

end OMA.S_mo_304248
