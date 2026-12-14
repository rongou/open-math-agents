import Mathlib.Init

namespace OMA.S_mo_404081

/-!
# Cofiber/Fiber Diagrams and Homotopy Coherence in Chain Complexes (MO 404081)

In a stable infinity-category (modeled concretely here by homological Z-graded
chain complexes of abelian groups), given a homotopy-commutative diagram of
fiber sequences
    X  --f-->  Y  --g-->  Z
    | a        | b        | c
    v          v          v
    X' --f'->  Y' --g'->  Z'
and another map d : X -> X' together with a homotopy tau : f' o d ~ b o f,
the homotopy d ~ a (compatible with tau via a 2-homotopy f' o k ~2 tau) exists
if and only if the pasted degree-1 loop of homotopies
    Omega(d, tau) = c o eta - sigma o f + g' o tau - eta' o d
admits a null-2-homotopy.
-/

/-- An abelian group in universe 0. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x

/-- Subtraction in an abelian group. -/
def abSub (G : AbGroup) (x y : G.Carrier) : G.Carrier :=
  G.add x (G.neg y)

/-- A homomorphism of abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.Carrier → H.Carrier
  map_add : ∀ x y, toFun (G.add x y) = H.add (toFun x) (toFun y)
  map_zero : toFun G.zero = H.zero
  map_neg : ∀ x, toFun (G.neg x) = H.neg (toFun x)

/-- Direct sum of two abelian groups. -/
def abProd (G H : AbGroup) : AbGroup where
  Carrier := G.Carrier × H.Carrier
  zero := (G.zero, H.zero)
  add := fun p q => (G.add p.1 q.1, H.add p.2 q.2)
  neg := fun p => (G.neg p.1, H.neg p.2)
  add_assoc := fun p q r => Prod.ext (G.add_assoc p.1 q.1 r.1) (H.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (G.zero_add p.1) (H.zero_add p.2)
  add_zero := fun p => Prod.ext (G.add_zero p.1) (H.add_zero p.2)
  add_neg := fun p => Prod.ext (G.add_neg p.1) (H.add_neg p.2)
  add_comm := fun p q => Prod.ext (G.add_comm p.1 q.1) (H.add_comm p.2 q.2)

/-- A homological Z-graded chain complex of abelian groups (d_n : C_{n+1} -> C_n). -/
structure ChainComplex where
  obj : Int → AbGroup
  d : ∀ n : Int, AbHom (obj (n + 1)) (obj n)
  d_sq : ∀ (n : Int) (x : (obj (n + 1 + 1)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- A chain map between chain complexes. -/
structure ChainMap (C D : ChainComplex) where
  f : ∀ n : Int, AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Int) (x : (C.obj (n + 1)).Carrier),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Composition of chain maps. -/
def compChainMap {C D E : ChainComplex} (g : ChainMap D E) (f : ChainMap C D) : ChainMap C E where
  f := fun n => {
    toFun := fun x => (g.f n).toFun ((f.f n).toFun x)
    map_add := fun x y => by rw [(f.f n).map_add, (g.f n).map_add]
    map_zero := by rw [(f.f n).map_zero, (g.f n).map_zero]
    map_neg := fun x => by rw [(f.f n).map_neg, (g.f n).map_neg]
  }
  comm := fun n x => by rw [g.comm, f.comm]

/-- A chain homotopy h : u ~ v between chain maps u, v : C -> D. -/
structure ChainHomotopy {C D : ChainComplex} (u v : ChainMap C D) where
  h : ∀ n : Int, AbHom (C.obj n) (D.obj (n + 1))
  eq : ∀ (n : Int) (x : (C.obj (n + 1)).Carrier),
    (D.obj (n + 1)).add ((D.d (n + 1)).toFun ((h (n + 1)).toFun x))
                        ((h n).toFun ((C.d n).toFun x)) =
    abSub (D.obj (n + 1)) ((u.f (n + 1)).toFun x) ((v.f (n + 1)).toFun x)

/-- A 2-homotopy H : h1 ~2 h2 between two degree-1 families of homomorphisms C_n -> D_{n+1}. -/
structure ChainTwoHomotopy {C D : ChainComplex}
    (h1 h2 : ∀ n : Int, AbHom (C.obj n) (D.obj (n + 1))) where
  H : ∀ n : Int, AbHom (C.obj n) (D.obj (n + 1 + 1))
  eq : ∀ (n : Int) (x : (C.obj (n + 1)).Carrier),
    abSub (D.obj (n + 1 + 1))
      ((D.d (n + 1 + 1)).toFun ((H (n + 1)).toFun x))
      ((H n).toFun ((C.d n).toFun x)) =
    abSub (D.obj (n + 1 + 1)) ((h1 (n + 1)).toFun x) ((h2 (n + 1)).toFun x)

/-- Zero degree-1 family of homomorphisms C_n -> D_{n+1}. -/
def zeroDeg1 (C D : ChainComplex) (n : Int) : AbHom (C.obj n) (D.obj (n + 1)) where
  toFun := fun _ => (D.obj (n + 1)).zero
  map_add := fun _ _ => ((D.obj (n + 1)).zero_add _).symm
  map_zero := rfl
  map_neg := fun _ => by
    have h := (D.obj (n + 1)).add_neg (D.obj (n + 1)).zero
    rw [(D.obj (n + 1)).zero_add] at h
    exact h.symm

/-- The homotopy fiber Fib(g) of a chain map g : Y -> Z, with
    Fib(g)_n = Y_n x Z_{n+1} and d_n(y, z) = (d_Y(y), g_{n+1}(y) - d_Z(z)). -/
def homotopyFiber {Y Z : ChainComplex} (g : ChainMap Y Z) : ChainComplex where
  obj := fun n => abProd (Y.obj n) (Z.obj (n + 1))
  d := fun n => {
    toFun := fun p => ((Y.d n).toFun p.1,
      abSub (Z.obj (n + 1)) ((g.f (n + 1)).toFun p.1) ((Z.d (n + 1)).toFun p.2))
    map_add := fun p q => by
      apply Prod.ext
      · exact (Y.d n).map_add p.1 q.1
      · dsimp only [abSub, abProd]
        rw [(g.f (n + 1)).map_add, (Z.d (n + 1)).map_add]
        have hneg : ∀ a b : (Z.obj (n + 1)).Carrier,
            (Z.obj (n + 1)).neg ((Z.obj (n + 1)).add a b) =
            (Z.obj (n + 1)).add ((Z.obj (n + 1)).neg a) ((Z.obj (n + 1)).neg b) := by
          intro a b
          have h1 : (Z.obj (n + 1)).add ((Z.obj (n + 1)).add a b)
                      ((Z.obj (n + 1)).add ((Z.obj (n + 1)).neg a) ((Z.obj (n + 1)).neg b)) =
                    (Z.obj (n + 1)).zero := by
            rw [(Z.obj (n + 1)).add_assoc, ← (Z.obj (n + 1)).add_assoc b,
                (Z.obj (n + 1)).add_comm b, (Z.obj (n + 1)).add_assoc,
                (Z.obj (n + 1)).add_neg, (Z.obj (n + 1)).add_zero, (Z.obj (n + 1)).add_neg]
          have h2 := congrArg ((Z.obj (n + 1)).add ((Z.obj (n + 1)).neg ((Z.obj (n + 1)).add a b))) h1
          rw [← (Z.obj (n + 1)).add_assoc, (Z.obj (n + 1)).add_comm ((Z.obj (n + 1)).neg _),
              (Z.obj (n + 1)).add_neg, (Z.obj (n + 1)).zero_add, (Z.obj (n + 1)).add_zero] at h2
          exact h2.symm
        rw [hneg, (Z.obj (n + 1)).add_assoc, ← (Z.obj (n + 1)).add_assoc ((g.f (n + 1)).toFun q.1),
            (Z.obj (n + 1)).add_comm ((g.f (n + 1)).toFun q.1),
            (Z.obj (n + 1)).add_assoc, ← (Z.obj (n + 1)).add_assoc]
    map_zero := by
      apply Prod.ext
      · exact (Y.d n).map_zero
      · dsimp only [abSub, abProd]
        rw [(g.f (n + 1)).map_zero, (Z.d (n + 1)).map_zero, (Z.obj (n + 1)).add_neg]
    map_neg := fun p => by
      apply Prod.ext
      · exact (Y.d n).map_neg p.1
      · dsimp only [abSub, abProd]
        rw [(g.f (n + 1)).map_neg, (Z.d (n + 1)).map_neg]
        have h1 : (Z.obj (n + 1)).add
                    ((Z.obj (n + 1)).add ((g.f (n + 1)).toFun p.1) ((Z.obj (n + 1)).neg ((Z.d (n + 1)).toFun p.2)))
                    ((Z.obj (n + 1)).add ((Z.obj (n + 1)).neg ((g.f (n + 1)).toFun p.1))
                                         ((Z.obj (n + 1)).neg ((Z.obj (n + 1)).neg ((Z.d (n + 1)).toFun p.2)))) =
                  (Z.obj (n + 1)).zero := by
          rw [(Z.obj (n + 1)).add_assoc, ← (Z.obj (n + 1)).add_assoc ((Z.obj (n + 1)).neg ((Z.d (n + 1)).toFun p.2)),
              (Z.obj (n + 1)).add_comm ((Z.obj (n + 1)).neg ((Z.d (n + 1)).toFun p.2)),
              (Z.obj (n + 1)).add_assoc, (Z.obj (n + 1)).add_neg, (Z.obj (n + 1)).add_zero,
              (Z.obj (n + 1)).add_neg]
        have h2 := congrArg ((Z.obj (n + 1)).add ((Z.obj (n + 1)).neg
          ((Z.obj (n + 1)).add ((g.f (n + 1)).toFun p.1) ((Z.obj (n + 1)).neg ((Z.d (n + 1)).toFun p.2))))) h1
        rw [← (Z.obj (n + 1)).add_assoc, (Z.obj (n + 1)).add_comm ((Z.obj (n + 1)).neg _),
            (Z.obj (n + 1)).add_neg, (Z.obj (n + 1)).zero_add, (Z.obj (n + 1)).add_zero] at h2
        exact h2
  }
  d_sq := fun n p => by
    apply Prod.ext
    · exact Y.d_sq n p.1
    · dsimp only [abSub, abProd]
      rw [(Z.d (n + 1)).map_add, (Z.d (n + 1)).map_neg, Z.d_sq (n + 1) p.2,
          g.comm (n + 1) p.1]
      have hneg0 : (Z.obj (n + 1)).neg (Z.obj (n + 1)).zero = (Z.obj (n + 1)).zero := by
        have h := (Z.obj (n + 1)).add_neg (Z.obj (n + 1)).zero
        rw [(Z.obj (n + 1)).zero_add] at h
        exact h
      rw [hneg0, (Z.obj (n + 1)).add_zero, (Z.obj (n + 1)).add_neg]

/-- Canonical fiber projection f : Fib(g) -> Y. -/
def fiberProj {Y Z : ChainComplex} (g : ChainMap Y Z) : ChainMap (homotopyFiber g) Y where
  f := fun _ => {
    toFun := fun p => p.1
    map_add := fun _ _ => rfl
    map_zero := rfl
    map_neg := fun _ => rfl
  }
  comm := fun _ _ => rfl

/-- Canonical induced map alpha : Fib(g) -> Fib(g') from a homotopy-commutative right square
    sigma : gamma o g ~ g' o beta. -/
def fibInducedMap {Y Z Y' Z' : ChainComplex}
    (g : ChainMap Y Z) (g' : ChainMap Y' Z')
    (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
    (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta)) :
    ChainMap (homotopyFiber g) (homotopyFiber g') where
  f := fun n => {
    toFun := fun p => ((beta.f n).toFun p.1,
      abSub (Z'.obj (n + 1)) ((gamma.f (n + 1)).toFun p.2) ((sigma.h n).toFun p.1))
    map_add := fun p q => by
      apply Prod.ext
      · exact (beta.f n).map_add p.1 q.1
      · dsimp only [abSub, homotopyFiber, abProd]
        rw [(gamma.f (n + 1)).map_add, (sigma.h n).map_add]
        have hneg : ∀ a b : (Z'.obj (n + 1)).Carrier,
            (Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).add a b) =
            (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg a) ((Z'.obj (n + 1)).neg b) := by
          intro a b
          have h1 : (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add a b)
                      ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg a) ((Z'.obj (n + 1)).neg b)) =
                    (Z'.obj (n + 1)).zero := by
            rw [(Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc b,
                (Z'.obj (n + 1)).add_comm b, (Z'.obj (n + 1)).add_assoc,
                (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).add_zero, (Z'.obj (n + 1)).add_neg]
          have h2 := congrArg ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).add a b))) h1
          rw [← (Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg _),
              (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add, (Z'.obj (n + 1)).add_zero] at h2
          exact h2.symm
        rw [hneg, (Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc ((gamma.f (n + 1)).toFun q.2),
            (Z'.obj (n + 1)).add_comm ((gamma.f (n + 1)).toFun q.2),
            (Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc]
    map_zero := by
      apply Prod.ext
      · exact (beta.f n).map_zero
      · dsimp only [abSub, homotopyFiber, abProd]
        rw [(gamma.f (n + 1)).map_zero, (sigma.h n).map_zero, (Z'.obj (n + 1)).add_neg]
    map_neg := fun p => by
      apply Prod.ext
      · exact (beta.f n).map_neg p.1
      · dsimp only [abSub, homotopyFiber, abProd]
        rw [(gamma.f (n + 1)).map_neg, (sigma.h n).map_neg]
        have h1 : (Z'.obj (n + 1)).add
                    ((Z'.obj (n + 1)).add ((gamma.f (n + 1)).toFun p.2) ((Z'.obj (n + 1)).neg ((sigma.h n).toFun p.1)))
                    ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg ((gamma.f (n + 1)).toFun p.2))
                                          ((Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).neg ((sigma.h n).toFun p.1)))) =
                  (Z'.obj (n + 1)).zero := by
          rw [(Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc ((Z'.obj (n + 1)).neg ((sigma.h n).toFun p.1)),
              (Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg ((sigma.h n).toFun p.1)),
              (Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).add_zero,
              (Z'.obj (n + 1)).add_neg]
        have h2 := congrArg ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg
          ((Z'.obj (n + 1)).add ((gamma.f (n + 1)).toFun p.2) ((Z'.obj (n + 1)).neg ((sigma.h n).toFun p.1))))) h1
        rw [← (Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg _),
            (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add, (Z'.obj (n + 1)).add_zero] at h2
        exact h2
  }
  comm := fun n p => by
    apply Prod.ext
    · exact beta.comm n p.1
    · dsimp only [abSub, homotopyFiber, abProd]
      rw [(Z'.d (n + 1)).map_add, (Z'.d (n + 1)).map_neg,
          (gamma.f (n + 1)).map_add, (gamma.f (n + 1)).map_neg, gamma.comm (n + 1) p.2]
      have hsig := sigma.eq n p.1
      dsimp only [compChainMap, abSub] at hsig
      have hneg : ∀ a b : (Z'.obj (n + 1)).Carrier,
          (Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).add a b) =
          (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg a) ((Z'.obj (n + 1)).neg b) := by
        intro a b
        have h1 : (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add a b)
                    ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg a) ((Z'.obj (n + 1)).neg b)) =
                  (Z'.obj (n + 1)).zero := by
          rw [(Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc b,
              (Z'.obj (n + 1)).add_comm b, (Z'.obj (n + 1)).add_assoc,
              (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).add_zero, (Z'.obj (n + 1)).add_neg]
        have h2 := congrArg ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).add a b))) h1
        rw [← (Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg _),
            (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add, (Z'.obj (n + 1)).add_zero] at h2
        exact h2.symm
      have hnn : ∀ a : (Z'.obj (n + 1)).Carrier, (Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).neg a) = a := by
        intro a
        have h1 := (Z'.obj (n + 1)).add_neg ((Z'.obj (n + 1)).neg a)
        have h2 := congrArg ((Z'.obj (n + 1)).add a) h1
        rw [← (Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_neg,
            (Z'.obj (n + 1)).zero_add, (Z'.obj (n + 1)).add_zero] at h2
        exact h2
      rw [hneg, hnn]
      let A := (g'.f (n + 1)).toFun ((beta.f (n + 1)).toFun p.1)
      let B := (gamma.f (n + 1)).toFun ((Z.d (n + 1)).toFun p.2)
      let C := (Z'.d (n + 1)).toFun ((sigma.h (n + 1)).toFun p.1)
      let D := (gamma.f (n + 1)).toFun ((g.f (n + 1)).toFun p.1)
      let E := (sigma.h n).toFun ((Y.d n).toFun p.1)
      change (Z'.obj (n + 1)).add C E = (Z'.obj (n + 1)).add D ((Z'.obj (n + 1)).neg A) at hsig
      have hCE : (Z'.obj (n + 1)).add A C = (Z'.obj (n + 1)).add D ((Z'.obj (n + 1)).neg E) := by
        have h1 := congrArg ((Z'.obj (n + 1)).add A) hsig
        rw [(Z'.obj (n + 1)).add_comm D, ← (Z'.obj (n + 1)).add_assoc A ((Z'.obj (n + 1)).neg A) D,
            (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add] at h1
        have h2 := congrArg (fun z => (Z'.obj (n + 1)).add z ((Z'.obj (n + 1)).neg E)) h1
        rw [(Z'.obj (n + 1)).add_assoc A, (Z'.obj (n + 1)).add_assoc C,
            (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).add_zero] at h2
        exact h2
      calc (Z'.obj (n + 1)).add A ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg B) C)
          = (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add A C) ((Z'.obj (n + 1)).neg B) := by
              rw [(Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg B) C, ← (Z'.obj (n + 1)).add_assoc]
        _ = (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add D ((Z'.obj (n + 1)).neg E)) ((Z'.obj (n + 1)).neg B) := by
              rw [hCE]
        _ = (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add D ((Z'.obj (n + 1)).neg B)) ((Z'.obj (n + 1)).neg E) := by
              rw [(Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg E),
                  ← (Z'.obj (n + 1)).add_assoc]

/-- The pasted homotopy loop Omega(delta, tau)_n : Fib(g)_n -> Z'_{n+1} associated to
    a candidate map delta : Fib(g) -> Fib(g') and a left-square homotopy
    tau : fiberProj g' o delta ~ beta o fiberProj g. -/
def pastedLoop {Y Z Y' Z' : ChainComplex}
    (g : ChainMap Y Z) (g' : ChainMap Y' Z')
    (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
    (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
    (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
    (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g)))
    (n : Int) : AbHom ((homotopyFiber g).obj n) (Z'.obj (n + 1)) where
  toFun := fun p =>
    (Z'.obj (n + 1)).add
      (abSub (Z'.obj (n + 1)) ((gamma.f (n + 1)).toFun p.2) ((sigma.h n).toFun p.1))
      (abSub (Z'.obj (n + 1)) ((g'.f (n + 1)).toFun ((tau.h n).toFun p)) ((delta.f n).toFun p).2)
  map_add := fun p q => by
    have htau := (tau.h n).map_add p q
    have hd : ((delta.f n).toFun (((homotopyFiber g).obj n).add p q)).2 =
              (Z'.obj (n + 1)).add ((delta.f n).toFun p).2 ((delta.f n).toFun q).2 :=
      congrArg Prod.snd ((delta.f n).map_add p q)
    rw [htau, hd]
    dsimp only [abSub, homotopyFiber, abProd]
    rw [(gamma.f (n + 1)).map_add, (sigma.h n).map_add, (g'.f (n + 1)).map_add]
    have hneg : ∀ a b : (Z'.obj (n + 1)).Carrier,
        (Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).add a b) =
        (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg a) ((Z'.obj (n + 1)).neg b) := by
      intro a b
      have h1 : (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add a b)
                  ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg a) ((Z'.obj (n + 1)).neg b)) =
                (Z'.obj (n + 1)).zero := by
        rw [(Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc b,
            (Z'.obj (n + 1)).add_comm b, (Z'.obj (n + 1)).add_assoc,
            (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).add_zero, (Z'.obj (n + 1)).add_neg]
      have h2 := congrArg ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg ((Z'.obj (n + 1)).add a b))) h1
      rw [← (Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg _),
          (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add, (Z'.obj (n + 1)).add_zero] at h2
      exact h2.symm
    have hrearr : ∀ a b c d : (Z'.obj (n + 1)).Carrier,
        (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add a b) ((Z'.obj (n + 1)).add c d) =
        (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add a c) ((Z'.obj (n + 1)).add b d) := by
      intro a b c d
      rw [(Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc b,
          (Z'.obj (n + 1)).add_comm b c, (Z'.obj (n + 1)).add_assoc c, ← (Z'.obj (n + 1)).add_assoc]
    rw [hneg, hneg, hrearr ((gamma.f (n + 1)).toFun p.snd), hrearr ((g'.f (n + 1)).toFun ((tau.h n).toFun p)), hrearr]
  map_zero := by
    have htau := (tau.h n).map_zero
    have hd : ((delta.f n).toFun ((homotopyFiber g).obj n).zero).2 = (Z'.obj (n + 1)).zero :=
      congrArg Prod.snd (delta.f n).map_zero
    rw [htau, hd]
    dsimp only [abSub, homotopyFiber, abProd]
    rw [(gamma.f (n + 1)).map_zero, (sigma.h n).map_zero,
        (g'.f (n + 1)).map_zero, (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add]
  map_neg := fun p => by
    have htau := (tau.h n).map_neg p
    have hd : ((delta.f n).toFun (((homotopyFiber g).obj n).neg p)).2 =
              (Z'.obj (n + 1)).neg ((delta.f n).toFun p).2 :=
      congrArg Prod.snd ((delta.f n).map_neg p)
    rw [htau, hd]
    dsimp only [abSub, homotopyFiber, abProd]
    rw [(gamma.f (n + 1)).map_neg, (sigma.h n).map_neg, (g'.f (n + 1)).map_neg]
    let a := (gamma.f (n + 1)).toFun p.2
    let b := (Z'.obj (n + 1)).neg ((sigma.h n).toFun p.1)
    let c := (g'.f (n + 1)).toFun ((tau.h n).toFun p)
    let d := (Z'.obj (n + 1)).neg ((delta.f n).toFun p).2
    have hrearr : ∀ u v w t : (Z'.obj (n + 1)).Carrier,
        (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add u v) ((Z'.obj (n + 1)).add w t) =
        (Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add u w) ((Z'.obj (n + 1)).add v t) := by
      intro u v w t
      rw [(Z'.obj (n + 1)).add_assoc, ← (Z'.obj (n + 1)).add_assoc v,
          (Z'.obj (n + 1)).add_comm v w, (Z'.obj (n + 1)).add_assoc w, ← (Z'.obj (n + 1)).add_assoc]
    have hsum : (Z'.obj (n + 1)).add
                  ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add a b) ((Z'.obj (n + 1)).add c d))
                  ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg a) ((Z'.obj (n + 1)).neg b))
                                        ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg c) ((Z'.obj (n + 1)).neg d))) =
                (Z'.obj (n + 1)).zero := by
      rw [hrearr, hrearr a b, hrearr c d, (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).add_neg,
          (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add,
          (Z'.obj (n + 1)).zero_add]
    have h2 := congrArg ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).neg
      ((Z'.obj (n + 1)).add ((Z'.obj (n + 1)).add a b) ((Z'.obj (n + 1)).add c d)))) hsum
    rw [← (Z'.obj (n + 1)).add_assoc, (Z'.obj (n + 1)).add_comm ((Z'.obj (n + 1)).neg _),
        (Z'.obj (n + 1)).add_neg, (Z'.obj (n + 1)).zero_add, (Z'.obj (n + 1)).add_zero] at h2
    exact h2

/-- Post-composition of a degree-1 homotopy family h : C_n -> D_{n+1} with a chain map q : D -> E. -/
def postCompDeg1 {C D E : ChainComplex} (q : ChainMap D E)
    (h : ∀ n : Int, AbHom (C.obj n) (D.obj (n + 1))) (n : Int) :
    AbHom (C.obj n) (E.obj (n + 1)) where
  toFun := fun x => (q.f (n + 1)).toFun ((h n).toFun x)
  map_add := fun x y => by rw [(h n).map_add, (q.f (n + 1)).map_add]
  map_zero := by rw [(h n).map_zero, (q.f (n + 1)).map_zero]
  map_neg := fun x => by rw [(h n).map_neg, (q.f (n + 1)).map_neg]

/-- Main theorem (MO 404081):
    (1) General Homotopy-Coherence Theorem: For any chain maps g : Y -> Z, g' : Y' -> Z',
        beta : Y -> Y', gamma : Z -> Z', right-square homotopy sigma : gamma o g ~ g' o beta,
        candidate map delta : Fib(g) -> Fib(g'), and left-square homotopy
        tau : fiberProj g' o delta ~ beta o fiberProj g:
        (a) The pasted homotopy loop Omega = pastedLoop g g' beta gamma sigma delta tau
            is always a degree-1 cycle (d o Omega + Omega o d = 0).
        (b) There exists a chain homotopy k : delta ~ fibInducedMap g g' beta gamma sigma
            together with a left-square 2-homotopy K : fiberProj g' o k ~2 tau
            if and only if the pasted homotopy loop Omega admits a null-2-homotopy
            H : Omega ~2 0.
    (2) Concrete Negative Witness (why the coherence diagram does not automatically commute):
        There exist concrete chain complexes Y, Z, Y', Z', maps g, g', beta, gamma, sigma,
        a candidate delta != fibInducedMap, and a left-square homotopy tau such that
        pastedLoop has NO null-2-homotopy and NO chain homotopy delta ~ fibInducedMap exists.
    (3) Concrete Positive Non-Trivial Witness:
        There exist concrete chain complexes Y, Z, Y', Z', maps g, g', beta, gamma, sigma,
        a candidate delta != fibInducedMap, and a non-zero left-square homotopy tau != 0
        such that pastedLoop admits a null-2-homotopy and hence delta ~ fibInducedMap. -/
theorem main :
    (∀ (Y Z Y' Z' : ChainComplex) (g : ChainMap Y Z) (g' : ChainMap Y' Z')
        (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
        (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
        (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
        (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g))),
      (∀ (n : Int) (x : ((homotopyFiber g).obj (n + 1)).Carrier),
        (Z'.obj (n + 1)).add
          ((Z'.d (n + 1)).toFun ((pastedLoop g g' beta gamma sigma delta tau (n + 1)).toFun x))
          ((pastedLoop g g' beta gamma sigma delta tau n).toFun (((homotopyFiber g).d n).toFun x)) =
        (Z'.obj (n + 1)).zero) ∧
      ((∃ (k : ChainHomotopy delta (fibInducedMap g g' beta gamma sigma)),
          Nonempty (ChainTwoHomotopy (postCompDeg1 (fiberProj g') k.h) tau.h)) ↔
        Nonempty (ChainTwoHomotopy
          (pastedLoop g g' beta gamma sigma delta tau)
          (zeroDeg1 (homotopyFiber g) Z')))) ∧
    (∃ (Y Z Y' Z' : ChainComplex) (g : ChainMap Y Z) (g' : ChainMap Y' Z')
        (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
        (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
        (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
        (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g))),
      ¬ Nonempty (ChainTwoHomotopy
          (pastedLoop g g' beta gamma sigma delta tau)
          (zeroDeg1 (homotopyFiber g) Z')) ∧
      ¬ Nonempty (ChainHomotopy delta (fibInducedMap g g' beta gamma sigma))) ∧
    (∃ (Y Z Y' Z' : ChainComplex) (g : ChainMap Y Z) (g' : ChainMap Y' Z')
        (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
        (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
        (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
        (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g))),
      (∃ (n : Int) (x : ((homotopyFiber g).obj n).Carrier),
        (delta.f n).toFun x ≠ ((fibInducedMap g g' beta gamma sigma).f n).toFun x) ∧
      (∃ (n : Int) (x : ((homotopyFiber g).obj n).Carrier),
        (tau.h n).toFun x ≠ (Y'.obj (n + 1)).zero) ∧
      Nonempty (ChainTwoHomotopy
        (pastedLoop g g' beta gamma sigma delta tau)
        (zeroDeg1 (homotopyFiber g) Z')) ∧
      Nonempty (ChainHomotopy delta (fibInducedMap g g' beta gamma sigma))) := by
  sorry

end OMA.S_mo_404081
