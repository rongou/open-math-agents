import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_401067

/-!
# Vertical Edge Morphism of the Hypercohomology E_1 Spectral Sequence (MO-401067)

For a left exact additive functor `F : A → B` and a bounded-below cochain complex
`A^•` in `D^+(A)`, a Cartan-Eilenberg resolution `A^• → I^{•,•}` yields a first-quadrant
double complex `K^{p,q} = F(I^{p,q})` with `E_1^{p,q} = H^q(K^{p,•}) = R^q F(A^p)`
converging to `E^{p+q} = H^{p+q}(Tot^•(K)) = R^{p+q} F(A^•)`.

We formalize:
1. First-quadrant double complexes of abelian groups, the total complex `Tot^•(K)` with
   Koszul signs `(-1)^p` on vertical differentials, its `d_Tot^2 = 0` property, the
   explicit vertical edge morphism `e_V^n : H^n(Tot^•(K)) → E_1^{0,n}` induced by
   column-0 projection `π_0 : Tot^n(K) → K^{0,n}`, its factorization through
   `E_2^{0,n} = ker(d_1^{0,n} : E_1^{0,n} → E_1^{1,n})`, and the companion horizontal
   edge cocycle lift `E_2^{p,0} → H^p(Tot^•(K))`.
2. Derived-category identification: the canonical stupid-truncation cochain map
   `p_0 : A^• → A^0[0]` lifts to the column-0 projection `Tot^•(I^{•,•}) → I^{0,•}`
   compatibly with the resolution augmentation, so applying an additive functor `F`
   identifies `R^n F(p_0)` with the vertical edge morphism `e_V^n`, and `π_0` is
   natural with respect to arbitrary double-complex morphisms.
3. Concrete non-degenerate witnesses over `Int`:
   (a) a double complex where `e_V^1` is nonzero;
   (b) a double complex where `E_1^{0,1}` has a nonzero class outside `im(e_V^1)`,
       exhibiting the strict `E_2^{0,1} ⊂ E_1^{0,1}` obstruction.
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

def abId (G : RawAbGrp) : AbHom G G := ⟨fun x => x⟩

def abComp {G H K : RawAbGrp} (g : AbHom H K) (f : AbHom G H) : AbHom G K :=
  ⟨fun x => g.fn (f.fn x)⟩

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

/-! ## Bounded-Below Cochain Complexes and Cohomology -/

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

/-! ## Degree-0 Concentrated Complex and Stupid Truncation p_0 : A^• → A^0[0] -/

def concZeroCpx (G : RawAbGrp) (hG : IsAbGrp G) : CochainCpx where
  obj n := match n with | 0 => G | _ + 1 => zeroAbGrp
  isAb n := match n with
    | 0 => hG
    | _ + 1 =>
      { add_assoc := fun _ _ _ => rfl
        zero_add := fun _ => rfl
        add_neg := fun _ => rfl
        add_comm := fun _ _ => rfl }
  d n := match n with
    | 0 => ⟨fun _ => PUnit.unit⟩
    | _ + 1 => ⟨fun _ => PUnit.unit⟩
  d_hom n := match n with
    | 0 => fun _ _ => rfl
    | _ + 1 => fun _ _ => rfl
  d_sq n _ := match n with
    | 0 => rfl
    | _ + 1 => rfl

def stupidTruncMap (A : CochainCpx) : CochainMap A (concZeroCpx (A.obj 0) (A.isAb 0)) where
  f n := match n with
    | 0 => abId (A.obj 0)
    | _ + 1 => ⟨fun _ => PUnit.unit⟩
  f_hom n := match n with
    | 0 => fun _ _ => rfl
    | _ + 1 => fun _ _ => rfl
  comm n _ := match n with
    | 0 => rfl
    | _ + 1 => rfl

/-! ## First-Quadrant Double Complexes, Total Complex, and E_1 Page -/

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

def colCpx (K : DoubleCpx) (p : Nat) : CochainCpx where
  obj q := K.obj p q
  isAb q := K.isAb p q
  d q := K.dv p q
  d_hom q := K.dv_hom p q
  d_sq q := K.dv_sq p q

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

def projCol0Fn (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) : (K.obj 0 n).car :=
  x 0 n (Nat.zero_add n)

/-! ## Resolutions and Additive Functors -/

structure Resolution (A : CochainCpx) where
  res : DoubleCpx
  aug : ∀ p : Nat, AbHom (A.obj p) (res.obj p 0)
  aug_hom : ∀ p : Nat, IsAbHom (aug p)
  aug_comm_h : ∀ (p : Nat) (x : (A.obj p).car),
    (res.dh p 0).fn ((aug p).fn x) = (aug (p + 1)).fn ((A.d p).fn x)
  aug_dv_zero : ∀ (p : Nat) (x : (A.obj p).car),
    (res.dv p 0).fn ((aug p).fn x) = (res.obj p 1).zero

structure AddFunctor where
  obj : RawAbGrp → RawAbGrp
  isAb : ∀ {G : RawAbGrp}, IsAbGrp G → IsAbGrp (obj G)
  map : ∀ {G H : RawAbGrp}, AbHom G H → AbHom (obj G) (obj H)
  map_hom : ∀ {G H : RawAbGrp} (f : AbHom G H), IsAbGrp G → IsAbGrp H → IsAbHom f → IsAbHom (map f)
  map_zero : ∀ {G H : RawAbGrp} (f : AbHom G H), IsAbGrp G → IsAbGrp H →
    (∀ x : G.car, f.fn x = H.zero) → ∀ y : (obj G).car, (map f).fn y = (obj H).zero
  map_comp : ∀ {G H K : RawAbGrp} (g : AbHom H K) (f : AbHom G H),
    map (abComp g f) = abComp (map g) (map f)

def applyFunctorDouble (F : AddFunctor) (K : DoubleCpx) : DoubleCpx where
  obj p q := F.obj (K.obj p q)
  isAb p q := F.isAb (K.isAb p q)
  dh p q := F.map (K.dh p q)
  dv p q := F.map (K.dv p q)
  dh_hom p q := F.map_hom (K.dh p q) (K.isAb p q) (K.isAb (p + 1) q) (K.dh_hom p q)
  dv_hom p q := F.map_hom (K.dv p q) (K.isAb p q) (K.isAb p (q + 1)) (K.dv_hom p q)
  dh_sq p q x :=
    Eq.trans
      (congrFun (congrArg AbHom.fn (F.map_comp (K.dh (p + 1) q) (K.dh p q)).symm) x)
      (F.map_zero (abComp (K.dh (p + 1) q) (K.dh p q)) (K.isAb p q) (K.isAb (p + 2) q) (K.dh_sq p q) x)
  dv_sq p q x :=
    Eq.trans
      (congrFun (congrArg AbHom.fn (F.map_comp (K.dv p (q + 1)) (K.dv p q)).symm) x)
      (F.map_zero (abComp (K.dv p (q + 1)) (K.dv p q)) (K.isAb p q) (K.isAb p (q + 2)) (K.dv_sq p q) x)
  comm p q x :=
    Eq.trans
      (congrFun (congrArg AbHom.fn (F.map_comp (K.dh p (q + 1)) (K.dv p q)).symm) x)
      (Eq.trans
        (congrFun (congrArg (fun h => (F.map h).fn)
          (congrArg AbHom.mk (funext (K.comm p q)))) x)
        (congrFun (congrArg AbHom.fn (F.map_comp (K.dv (p + 1) q) (K.dh p q))) x))

/-! ## Main Theorem Statement -/

def part1_total_complex_and_edge_morphisms : Prop :=
  ∀ (K : DoubleCpx),
    ∃ (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
      (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
      (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
        (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero),
      let totK : CochainCpx := mkTotCpx K hAb hHom hSq
      -- Vertical edge morphism induced by column-0 projection π_0 : Tot^•(K) → K^{0,•}
      (∃ (pi0 : CochainMap totK (colCpx K 0)),
        (∀ n x, (pi0.f n).fn x = projCol0Fn K n x) ∧
        ∀ n : Nat,
          ∃ (eV : Cohom totK n → Cohom (colCpx K 0) n)
            (d1 : Cohom (colCpx K 0) n → Cohom (colCpx K 1) n)
            (hz1 : IsCocycle (colCpx K 1) n ((K.obj 1 n).zero)),
            -- Explicit formula on cocycles: e_V([x]) = [x^{0,n}]
            (∀ c : Cocycle totK n,
              ∃ hc0 : IsCocycle (colCpx K 0) n (projCol0Fn K n c.1),
                eV (cohomClass totK n c) = cohomClass (colCpx K 0) n ⟨projCol0Fn K n c.1, hc0⟩) ∧
            -- Explicit formula for d_1^{0,n}: d_1([z]) = [d_h(z)]
            (∀ z : Cocycle (colCpx K 0) n,
              ∃ hz : IsCocycle (colCpx K 1) n ((K.dh 0 n).fn z.1),
                d1 (cohomClass (colCpx K 0) n z) = cohomClass (colCpx K 1) n ⟨(K.dh 0 n).fn z.1, hz⟩) ∧
            -- Vertical edge morphism factors through E_2^{0,n} = ker(d_1^{0,n})
            (∀ c : Cohom totK n, d1 (eV c) = cohomZero (colCpx K 1) n hz1)) ∧
      -- Companion horizontal edge cocycle lift from ker(d_v^{•,0}) ∩ ker(d_h^{•,0}) to Tot^p(K)
      (∀ (p : Nat) (z : (K.obj p 0).car),
        (K.dv p 0).fn z = (K.obj p 1).zero →
        (K.dh p 0).fn z = (K.obj (p + 1) 0).zero →
        ∃ c : Cocycle totK p,
          c.1 p 0 (Nat.add_zero p) = z ∧
          ∀ (p' q' : Nat) (h : p' + q' = p), q' ≠ 0 → c.1 p' q' h = (K.obj p' q').zero)

def part2_derived_truncation_identification : Prop :=
  (∀ (A : CochainCpx) (I : Resolution A) (F : AddFunctor)
     (hAb : ∀ n : Nat, IsAbGrp (totGrp (applyFunctorDouble F I.res) n))
     (hHom : ∀ n : Nat, IsAbHom (totDiff (applyFunctorDouble F I.res) n))
     (hSq : ∀ (n : Nat) (x : (totGrp (applyFunctorDouble F I.res) n).car),
       (totDiff (applyFunctorDouble F I.res) (n + 1)).fn
         ((totDiff (applyFunctorDouble F I.res) n).fn x) =
         (totGrp (applyFunctorDouble F I.res) (n + 2)).zero),
    let totFI : CochainCpx := mkTotCpx (applyFunctorDouble F I.res) hAb hHom hSq
    -- Stupid truncation p_0 : A^• → A^0[0] is compatible with column-0 projection on degree 0
    (∀ (x : (A.obj 0).car),
      ∃ xTot : (totGrp I.res 0).car,
        xTot 0 0 rfl = (I.aug 0).fn x ∧
        projCol0Fn I.res 0 xTot = (I.aug 0).fn (((stupidTruncMap A).f 0).fn x)) ∧
    -- Applying F yields the column-0 projection cochain map Tot^•(F(I)) → F(I^{0,•})
    (∃ (pi0F : CochainMap totFI (colCpx (applyFunctorDouble F I.res) 0)),
      ∀ n x, (pi0F.f n).fn x = projCol0Fn (applyFunctorDouble F I.res) n x)) ∧
  -- Naturality of the column-0 projection under arbitrary double-complex morphisms
  (∀ (K L : DoubleCpx) (φ : DoubleCpxMap K L)
     (hAbK : ∀ n : Nat, IsAbGrp (totGrp K n))
     (hHomK : ∀ n : Nat, IsAbHom (totDiff K n))
     (hSqK : ∀ (n : Nat) (x : (totGrp K n).car),
       (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
     (hAbL : ∀ n : Nat, IsAbGrp (totGrp L n))
     (hHomL : ∀ n : Nat, IsAbHom (totDiff L n))
     (hSqL : ∀ (n : Nat) (x : (totGrp L n).car),
       (totDiff L (n + 1)).fn ((totDiff L n).fn x) = (totGrp L (n + 2)).zero),
    let totK : CochainCpx := mkTotCpx K hAbK hHomK hSqK
    let totL : CochainCpx := mkTotCpx L hAbL hHomL hSqL
    ∃ (totPhi : CochainMap totK totL) (col0Phi : CochainMap (colCpx K 0) (colCpx L 0)),
      (∀ (q : Nat) (y : (K.obj 0 q).car), (col0Phi.f q).fn y = (φ.f 0 q).fn y) ∧
      (∀ (n : Nat) (x : (totGrp K n).car),
        (col0Phi.f n).fn (projCol0Fn K n x) = projCol0Fn L n ((totPhi.f n).fn x)))

def part3_concrete_witnesses : Prop :=
  -- (3A) Nonzero vertical edge morphism e_V^1 : H^1(Tot^•(K)) → E_1^{0,1}
  (∃ (K : DoubleCpx)
     (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
     (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
     (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
       (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
     (eV1 : Cohom (mkTotCpx K hAb hHom hSq) 1 → Cohom (colCpx K 0) 1)
     (hz0 : IsCocycle (colCpx K 0) 1 ((K.obj 0 1).zero)),
    (∀ c : Cocycle (mkTotCpx K hAb hHom hSq) 1,
      ∃ hc0 : IsCocycle (colCpx K 0) 1 (projCol0Fn K 1 c.1),
        eV1 (cohomClass (mkTotCpx K hAb hHom hSq) 1 c) =
          cohomClass (colCpx K 0) 1 ⟨projCol0Fn K 1 c.1, hc0⟩) ∧
    ∃ c : Cohom (mkTotCpx K hAb hHom hSq) 1, eV1 c ≠ cohomZero (colCpx K 0) 1 hz0) ∧
  -- (3B) Strict obstruction E_2^{0,1} ⊂ E_1^{0,1}: nonzero class in E_1^{0,1} not in im(e_V^1)
  (∃ (K : DoubleCpx)
     (hAb : ∀ n : Nat, IsAbGrp (totGrp K n))
     (hHom : ∀ n : Nat, IsAbHom (totDiff K n))
     (hSq : ∀ (n : Nat) (x : (totGrp K n).car),
       (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
     (eV1 : Cohom (mkTotCpx K hAb hHom hSq) 1 → Cohom (colCpx K 0) 1)
     (hz0 : IsCocycle (colCpx K 0) 1 ((K.obj 0 1).zero)),
    (∀ c : Cocycle (mkTotCpx K hAb hHom hSq) 1,
      ∃ hc0 : IsCocycle (colCpx K 0) 1 (projCol0Fn K 1 c.1),
        eV1 (cohomClass (mkTotCpx K hAb hHom hSq) 1 c) =
          cohomClass (colCpx K 0) 1 ⟨projCol0Fn K 1 c.1, hc0⟩) ∧
    ∃ z : Cohom (colCpx K 0) 1,
      z ≠ cohomZero (colCpx K 0) 1 hz0 ∧
      ∀ c : Cohom (mkTotCpx K hAb hHom hSq) 1, eV1 c ≠ z)

theorem main :
    part1_total_complex_and_edge_morphisms ∧
    part2_derived_truncation_identification ∧
    part3_concrete_witnesses := by
  sorry

end OMA.S_mo_401067
