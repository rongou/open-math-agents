/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 463705:
Finitely presentable objects in the categories of algebras of infinity-algebraic theories.
Source: https://mathoverflow.net/questions/463705/finitely-presentable-objects-in-the-categories-of-algebras-of-infty-algebraic
-/

import Mathlib.Init

namespace OMA.S_mo_463705

/-- Concrete abelian group with explicit operations and axioms. -/
structure AbGroup where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : Carrier, add zero x = x
  add_zero : ∀ x : Carrier, add x zero = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  add_comm : ∀ x y : Carrier, add x y = add y x

/-- Subtraction in an abelian group. -/
def abSub (A : AbGroup) (x y : A.Carrier) : A.Carrier :=
  A.add x (A.neg y)

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_zero : toFun A.zero = B.zero
  map_neg : ∀ x : A.Carrier, toFun (A.neg x) = B.neg (toFun x)

/-- Direct product (biproduct) of two abelian groups. -/
def abProd (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  add := fun p q => (A.add p.1 q.1, B.add p.2 q.2)
  zero := (A.zero, B.zero)
  neg := fun p => (A.neg p.1, B.neg p.2)
  add_assoc := fun p q r => Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_zero := fun p => Prod.ext (A.add_zero p.1) (B.add_zero p.2)
  add_left_neg := fun p => Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)
  add_comm := fun p q => Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)

/-- Concrete finite-rank free abelian group Z^r. -/
def finFreeAb (r : Nat) : AbGroup where
  Carrier := Fin r → Int
  add := fun f g j => f j + g j
  zero := fun _ => 0
  neg := fun f j => -(f j)
  add_assoc := fun f g h => funext fun j => Int.add_assoc (f j) (g j) (h j)
  zero_add := fun f => funext fun j => Int.zero_add (f j)
  add_zero := fun f => funext fun j => Int.add_zero (f j)
  add_left_neg := fun f => funext fun j => Int.add_left_neg (f j)
  add_comm := fun f g => funext fun j => Int.add_comm (f j) (g j)

/-- Non-negatively graded chain complex (Dold-Kan / cellular chain model of spaces):
    d_n : C_(n+1) -> C_n satisfying d_n o d_(n+1) = 0. -/
structure ChainComplex where
  obj : Nat → AbGroup
  d : ∀ n : Nat, AbHom (obj (n + 1)) (obj n)
  d_sq : ∀ (n : Nat) (x : (obj (n + 1 + 1)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- Chain map commuting with differentials. -/
structure ChainMap (C D : ChainComplex) where
  f : ∀ n : Nat, AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Homological quasi-isomorphism: induced map on H_n(C) -> H_n(D) is bijective for every n : Nat. -/
def IsQuasiIso {C D : ChainComplex} (f : ChainMap C D) : Prop :=
  -- Degree 0: H_0 = C_0 / im(d_0)
  (∀ x : (C.obj 0).Carrier,
    (∃ u : (D.obj 1).Carrier, (D.d 0).toFun u = (f.f 0).toFun x) →
    ∃ v : (C.obj 1).Carrier, (C.d 0).toFun v = x) ∧
  (∀ y : (D.obj 0).Carrier,
    ∃ (x : (C.obj 0).Carrier) (u : (D.obj 1).Carrier),
      (D.d 0).toFun u = abSub (D.obj 0) y ((f.f 0).toFun x)) ∧
  -- Degrees n + 1 >= 1: H_(n+1) = ker(d_n) / im(d_(n+1))
  (∀ n : Nat,
    (∀ x : (C.obj (n + 1)).Carrier,
      (C.d n).toFun x = (C.obj n).zero →
      (∃ u : (D.obj (n + 1 + 1)).Carrier, (D.d (n + 1)).toFun u = (f.f (n + 1)).toFun x) →
      ∃ v : (C.obj (n + 1 + 1)).Carrier, (C.d (n + 1)).toFun v = x) ∧
    (∀ y : (D.obj (n + 1)).Carrier,
      (D.d n).toFun y = (D.obj n).zero →
      ∃ (x : (C.obj (n + 1)).Carrier) (u : (D.obj (n + 1 + 1)).Carrier),
        (C.d n).toFun x = (C.obj n).zero ∧
        (D.d (n + 1)).toFun u = abSub (D.obj (n + 1)) y ((f.f (n + 1)).toFun x)))

/-- Finite sum of integer values over Fin e (used for graph boundary maps). -/
def intFinSum : ∀ {e : Nat}, (Fin e → Int) → Int
  | 0, _ => 0
  | e + 1, f => intFinSum (fun j : Fin e => f j.castSucc) + f (Fin.last e)

/-- Zero homomorphism between abelian groups. -/
def zeroAbHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_zero := rfl
  map_neg := fun _ => by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

/-- Cellular chain complex of a finite discrete (free) space Fin v: Z^v in degree 0, zero elsewhere. -/
def freeComplex (v : Nat) : ChainComplex where
  obj := fun n => match n with | 0 => finFreeAb v | _ + 1 => finFreeAb 0
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/--
Cellular chain complex of the homotopy coequalizer of two maps s, t : Fin e -> Fin v
between finite discrete (free) spaces:
  C_1 = Z^e  -- (t_* - s_*) -->  C_0 = Z^v,   C_n = 0 for n >= 2.
-/
def coequalizerComplex (v e : Nat) (s t : Fin e → Fin v) : ChainComplex where
  obj := fun n =>
    match n with
    | 0 => finFreeAb v
    | 1 => finFreeAb e
    | _ + 2 => finFreeAb 0
  d := fun n =>
    match n with
    | 0 =>
      { toFun := fun c u =>
          intFinSum (fun j : Fin e => (if t j = u then c j else 0) - (if s j = u then c j else 0))
        map_add := fun c1 c2 => funext fun u => by
          dsimp only [finFreeAb]
          have hadd : ∀ {m : Nat} (f g : Fin m → Int),
              intFinSum (fun j => f j + g j) = intFinSum f + intFinSum g := by
            intro m
            induction m with
            | zero => intro _ _; rfl
            | succ m ih =>
              intro f g
              dsimp only [intFinSum]
              rw [ih]
              omega
          have hpt : (fun j : Fin e =>
              (if t j = u then c1 j + c2 j else 0) - (if s j = u then c1 j + c2 j else 0)) =
              (fun j : Fin e =>
                ((if t j = u then c1 j else 0) - (if s j = u then c1 j else 0)) +
                ((if t j = u then c2 j else 0) - (if s j = u then c2 j else 0))) := by
            funext j
            by_cases ht : t j = u <;> by_cases hs : s j = u <;> simp only [ht, hs, ↓reduceIte] <;> omega
          rw [hpt, hadd]
        map_zero := funext fun u => by
          dsimp only [finFreeAb]
          have hz : ∀ {m : Nat}, intFinSum (fun _ : Fin m => (0 : Int)) = 0 := by
            intro m
            induction m with
            | zero => rfl
            | succ m ih => dsimp only [intFinSum]; rw [ih]; rfl
          have hpt : (fun j : Fin e =>
              (if t j = u then (0 : Int) else 0) - (if s j = u then (0 : Int) else 0)) =
              (fun _ => 0) := by
            funext j
            by_cases ht : t j = u <;> by_cases hs : s j = u <;> simp only [ht, hs, ↓reduceIte] <;> rfl
          rw [hpt, hz]
        map_neg := fun c => funext fun u => by
          dsimp only [finFreeAb]
          have hneg : ∀ {m : Nat} (f : Fin m → Int),
              intFinSum (fun j => -(f j)) = -(intFinSum f) := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ih =>
              intro f
              dsimp only [intFinSum]
              rw [ih]
              omega
          have hpt : (fun j : Fin e =>
              (if t j = u then -(c j) else 0) - (if s j = u then -(c j) else 0)) =
              (fun j : Fin e =>
                -((if t j = u then c j else 0) - (if s j = u then c j else 0))) := by
            funext j
            by_cases ht : t j = u <;> by_cases hs : s j = u <;> simp only [ht, hs, ↓reduceIte] <;> omega
          rw [hpt, hneg] }
    | _ + 1 => zeroAbHom _ _
  d_sq := fun n x => by
    cases n with
    | zero =>
      dsimp only [zeroAbHom, finFreeAb]
      have hz : ∀ {m : Nat}, intFinSum (fun _ : Fin m => (0 : Int)) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => dsimp only [intFinSum]; rw [ih]; rfl
      funext u
      have hpt : (fun j : Fin e =>
          (if t j = u then (0 : Int) else 0) - (if s j = u then (0 : Int) else 0)) =
          (fun _ => 0) := by
        funext j
        by_cases ht : t j = u <;> by_cases hs : s j = u <;> simp only [ht, hs, ↓reduceIte] <;> rfl
      rw [hpt, hz]
    | succ _ => rfl

/--
Homotopy pushout chain complex of a span B <-- f -- A -- g --> C,
modeled by the mapping cone Cone(A --(f, -g)--> B + C):
  P_0 = B_0 + C_0,  P_(n+1) = (B_(n+1) + C_(n+1)) + A_n.
-/
def homotopyPushout {A B C : ChainComplex} (f : ChainMap A B) (g : ChainMap A C) : ChainComplex where
  obj := fun n =>
    match n with
    | 0 => abProd (B.obj 0) (C.obj 0)
    | k + 1 => abProd (abProd (B.obj (k + 1)) (C.obj (k + 1))) (A.obj k)
  d := fun n =>
    match n with
    | 0 =>
      { toFun := fun p =>
          ((B.obj 0).add ((B.d 0).toFun p.1.1) ((f.f 0).toFun p.2),
           abSub (C.obj 0) ((C.d 0).toFun p.1.2) ((g.f 0).toFun p.2))
        map_add := fun p q => Prod.ext
          (by
            dsimp only [abProd]
            rw [(B.d 0).map_add, (f.f 0).map_add]
            rw [(B.obj 0).add_assoc, ← (B.obj 0).add_assoc ((B.d 0).toFun q.1.1),
                (B.obj 0).add_comm ((B.d 0).toFun q.1.1),
                (B.obj 0).add_assoc ((f.f 0).toFun p.2), ← (B.obj 0).add_assoc])
          (by
            dsimp only [abProd, abSub]
            rw [(C.d 0).map_add, (g.f 0).map_add]
            have hneg : ∀ u v : (C.obj 0).Carrier,
                (C.obj 0).neg ((C.obj 0).add u v) = (C.obj 0).add ((C.obj 0).neg u) ((C.obj 0).neg v) := by
              intro u v
              have hsum : (C.obj 0).add
                  ((C.obj 0).add ((C.obj 0).neg u) ((C.obj 0).neg v))
                  ((C.obj 0).add u v) = (C.obj 0).zero := by
                rw [(C.obj 0).add_assoc, ← (C.obj 0).add_assoc ((C.obj 0).neg v),
                    (C.obj 0).add_comm ((C.obj 0).neg v), (C.obj 0).add_assoc u,
                    (C.obj 0).add_left_neg, (C.obj 0).add_zero, (C.obj 0).add_left_neg]
              have h0 := congrArg (fun z => (C.obj 0).add z ((C.obj 0).neg ((C.obj 0).add u v))) hsum
              rw [(C.obj 0).add_assoc, (C.obj 0).add_comm ((C.obj 0).add u v),
                  (C.obj 0).add_left_neg, (C.obj 0).add_zero, (C.obj 0).zero_add] at h0
              exact h0.symm
            rw [hneg, (C.obj 0).add_assoc, ← (C.obj 0).add_assoc ((C.d 0).toFun q.1.2),
                (C.obj 0).add_comm ((C.d 0).toFun q.1.2),
                (C.obj 0).add_assoc ((C.obj 0).neg ((g.f 0).toFun p.2)), ← (C.obj 0).add_assoc])
        map_zero := Prod.ext
          (by
            dsimp only [abProd]
            rw [(B.d 0).map_zero, (f.f 0).map_zero, (B.obj 0).zero_add])
          (by
            dsimp only [abProd, abSub]
            rw [(C.d 0).map_zero, (g.f 0).map_zero, (C.obj 0).zero_add]
            have h := (C.obj 0).add_left_neg (C.obj 0).zero
            rw [(C.obj 0).add_zero] at h
            exact h)
        map_neg := fun p => Prod.ext
          (by
            dsimp only [abProd]
            rw [(B.d 0).map_neg, (f.f 0).map_neg]
            have hneg : ∀ u v : (B.obj 0).Carrier,
                (B.obj 0).neg ((B.obj 0).add u v) = (B.obj 0).add ((B.obj 0).neg u) ((B.obj 0).neg v) := by
              intro u v
              have hsum : (B.obj 0).add
                  ((B.obj 0).add ((B.obj 0).neg u) ((B.obj 0).neg v))
                  ((B.obj 0).add u v) = (B.obj 0).zero := by
                rw [(B.obj 0).add_assoc, ← (B.obj 0).add_assoc ((B.obj 0).neg v),
                    (B.obj 0).add_comm ((B.obj 0).neg v), (B.obj 0).add_assoc u,
                    (B.obj 0).add_left_neg, (B.obj 0).add_zero, (B.obj 0).add_left_neg]
              have h0 := congrArg (fun z => (B.obj 0).add z ((B.obj 0).neg ((B.obj 0).add u v))) hsum
              rw [(B.obj 0).add_assoc, (B.obj 0).add_comm ((B.obj 0).add u v),
                  (B.obj 0).add_left_neg, (B.obj 0).add_zero, (B.obj 0).zero_add] at h0
              exact h0.symm
            exact (hneg _ _).symm)
          (by
            dsimp only [abProd, abSub]
            rw [(C.d 0).map_neg, (g.f 0).map_neg]
            have hneg : ∀ u v : (C.obj 0).Carrier,
                (C.obj 0).neg ((C.obj 0).add u v) = (C.obj 0).add ((C.obj 0).neg u) ((C.obj 0).neg v) := by
              intro u v
              have hsum : (C.obj 0).add
                  ((C.obj 0).add ((C.obj 0).neg u) ((C.obj 0).neg v))
                  ((C.obj 0).add u v) = (C.obj 0).zero := by
                rw [(C.obj 0).add_assoc, ← (C.obj 0).add_assoc ((C.obj 0).neg v),
                    (C.obj 0).add_comm ((C.obj 0).neg v), (C.obj 0).add_assoc u,
                    (C.obj 0).add_left_neg, (C.obj 0).add_zero, (C.obj 0).add_left_neg]
              have h0 := congrArg (fun z => (C.obj 0).add z ((C.obj 0).neg ((C.obj 0).add u v))) hsum
              rw [(C.obj 0).add_assoc, (C.obj 0).add_comm ((C.obj 0).add u v),
                  (C.obj 0).add_left_neg, (C.obj 0).add_zero, (C.obj 0).zero_add] at h0
              exact h0.symm
            exact (hneg _ _).symm) }
    | k + 1 =>
      { toFun := fun p =>
          (((B.obj (k + 1)).add ((B.d (k + 1)).toFun p.1.1) ((f.f (k + 1)).toFun p.2),
            abSub (C.obj (k + 1)) ((C.d (k + 1)).toFun p.1.2) ((g.f (k + 1)).toFun p.2)),
           (A.obj k).neg ((A.d k).toFun p.2))
        map_add := fun p q => Prod.ext
          (Prod.ext
            (by
              dsimp only [abProd]
              rw [(B.d (k + 1)).map_add, (f.f (k + 1)).map_add]
              rw [(B.obj (k + 1)).add_assoc, ← (B.obj (k + 1)).add_assoc ((B.d (k + 1)).toFun q.1.1),
                  (B.obj (k + 1)).add_comm ((B.d (k + 1)).toFun q.1.1),
                  (B.obj (k + 1)).add_assoc ((f.f (k + 1)).toFun p.2), ← (B.obj (k + 1)).add_assoc])
            (by
              dsimp only [abProd, abSub]
              rw [(C.d (k + 1)).map_add, (g.f (k + 1)).map_add]
              have hneg : ∀ u v : (C.obj (k + 1)).Carrier,
                  (C.obj (k + 1)).neg ((C.obj (k + 1)).add u v) =
                  (C.obj (k + 1)).add ((C.obj (k + 1)).neg u) ((C.obj (k + 1)).neg v) := by
                intro u v
                have hsum : (C.obj (k + 1)).add
                    ((C.obj (k + 1)).add ((C.obj (k + 1)).neg u) ((C.obj (k + 1)).neg v))
                    ((C.obj (k + 1)).add u v) = (C.obj (k + 1)).zero := by
                  rw [(C.obj (k + 1)).add_assoc, ← (C.obj (k + 1)).add_assoc ((C.obj (k + 1)).neg v),
                      (C.obj (k + 1)).add_comm ((C.obj (k + 1)).neg v), (C.obj (k + 1)).add_assoc u,
                      (C.obj (k + 1)).add_left_neg, (C.obj (k + 1)).add_zero, (C.obj (k + 1)).add_left_neg]
                have h0 := congrArg (fun z => (C.obj (k + 1)).add z ((C.obj (k + 1)).neg ((C.obj (k + 1)).add u v))) hsum
                rw [(C.obj (k + 1)).add_assoc, (C.obj (k + 1)).add_comm ((C.obj (k + 1)).add u v),
                    (C.obj (k + 1)).add_left_neg, (C.obj (k + 1)).add_zero, (C.obj (k + 1)).zero_add] at h0
                exact h0.symm
              rw [hneg, (C.obj (k + 1)).add_assoc, ← (C.obj (k + 1)).add_assoc ((C.d (k + 1)).toFun q.1.2),
                  (C.obj (k + 1)).add_comm ((C.d (k + 1)).toFun q.1.2),
                  (C.obj (k + 1)).add_assoc ((C.obj (k + 1)).neg ((g.f (k + 1)).toFun p.2)),
                  ← (C.obj (k + 1)).add_assoc]))
          (by
            dsimp only [abProd]
            rw [(A.d k).map_add]
            have hneg : ∀ u v : (A.obj k).Carrier,
                (A.obj k).neg ((A.obj k).add u v) = (A.obj k).add ((A.obj k).neg u) ((A.obj k).neg v) := by
              intro u v
              have hsum : (A.obj k).add
                  ((A.obj k).add ((A.obj k).neg u) ((A.obj k).neg v))
                  ((A.obj k).add u v) = (A.obj k).zero := by
                rw [(A.obj k).add_assoc, ← (A.obj k).add_assoc ((A.obj k).neg v),
                    (A.obj k).add_comm ((A.obj k).neg v), (A.obj k).add_assoc u,
                    (A.obj k).add_left_neg, (A.obj k).add_zero, (A.obj k).add_left_neg]
              have h0 := congrArg (fun z => (A.obj k).add z ((A.obj k).neg ((A.obj k).add u v))) hsum
              rw [(A.obj k).add_assoc, (A.obj k).add_comm ((A.obj k).add u v),
                  (A.obj k).add_left_neg, (A.obj k).add_zero, (A.obj k).zero_add] at h0
              exact h0.symm
            exact hneg _ _)
        map_zero := Prod.ext
          (Prod.ext
            (by
              dsimp only [abProd]
              rw [(B.d (k + 1)).map_zero, (f.f (k + 1)).map_zero, (B.obj (k + 1)).zero_add])
            (by
              dsimp only [abProd, abSub]
              rw [(C.d (k + 1)).map_zero, (g.f (k + 1)).map_zero, (C.obj (k + 1)).zero_add]
              have h := (C.obj (k + 1)).add_left_neg (C.obj (k + 1)).zero
              rw [(C.obj (k + 1)).add_zero] at h
              exact h))
          (by
            dsimp only [abProd]
            rw [(A.d k).map_zero]
            have h := (A.obj k).add_left_neg (A.obj k).zero
            rw [(A.obj k).add_zero] at h
            exact h)
        map_neg := fun p => Prod.ext
          (Prod.ext
            (by
              dsimp only [abProd]
              rw [(B.d (k + 1)).map_neg, (f.f (k + 1)).map_neg]
              have hneg : ∀ u v : (B.obj (k + 1)).Carrier,
                  (B.obj (k + 1)).neg ((B.obj (k + 1)).add u v) =
                  (B.obj (k + 1)).add ((B.obj (k + 1)).neg u) ((B.obj (k + 1)).neg v) := by
                intro u v
                have hsum : (B.obj (k + 1)).add
                    ((B.obj (k + 1)).add ((B.obj (k + 1)).neg u) ((B.obj (k + 1)).neg v))
                    ((B.obj (k + 1)).add u v) = (B.obj (k + 1)).zero := by
                  rw [(B.obj (k + 1)).add_assoc, ← (B.obj (k + 1)).add_assoc ((B.obj (k + 1)).neg v),
                      (B.obj (k + 1)).add_comm ((B.obj (k + 1)).neg v), (B.obj (k + 1)).add_assoc u,
                      (B.obj (k + 1)).add_left_neg, (B.obj (k + 1)).add_zero, (B.obj (k + 1)).add_left_neg]
                have h0 := congrArg (fun z => (B.obj (k + 1)).add z ((B.obj (k + 1)).neg ((B.obj (k + 1)).add u v))) hsum
                rw [(B.obj (k + 1)).add_assoc, (B.obj (k + 1)).add_comm ((B.obj (k + 1)).add u v),
                    (B.obj (k + 1)).add_left_neg, (B.obj (k + 1)).add_zero, (B.obj (k + 1)).zero_add] at h0
                exact h0.symm
              exact (hneg _ _).symm)
            (by
              dsimp only [abProd, abSub]
              rw [(C.d (k + 1)).map_neg, (g.f (k + 1)).map_neg]
              have hneg : ∀ u v : (C.obj (k + 1)).Carrier,
                  (C.obj (k + 1)).neg ((C.obj (k + 1)).add u v) =
                  (C.obj (k + 1)).add ((C.obj (k + 1)).neg u) ((C.obj (k + 1)).neg v) := by
                intro u v
                have hsum : (C.obj (k + 1)).add
                    ((C.obj (k + 1)).add ((C.obj (k + 1)).neg u) ((C.obj (k + 1)).neg v))
                    ((C.obj (k + 1)).add u v) = (C.obj (k + 1)).zero := by
                  rw [(C.obj (k + 1)).add_assoc, ← (C.obj (k + 1)).add_assoc ((C.obj (k + 1)).neg v),
                      (C.obj (k + 1)).add_comm ((C.obj (k + 1)).neg v), (C.obj (k + 1)).add_assoc u,
                      (C.obj (k + 1)).add_left_neg, (C.obj (k + 1)).add_zero, (C.obj (k + 1)).add_left_neg]
                have h0 := congrArg (fun z => (C.obj (k + 1)).add z ((C.obj (k + 1)).neg ((C.obj (k + 1)).add u v))) hsum
                rw [(C.obj (k + 1)).add_assoc, (C.obj (k + 1)).add_comm ((C.obj (k + 1)).add u v),
                    (C.obj (k + 1)).add_left_neg, (C.obj (k + 1)).add_zero, (C.obj (k + 1)).zero_add] at h0
                exact h0.symm
              exact (hneg _ _).symm))
          (by
            dsimp only [abProd]
            rw [(A.d k).map_neg]) }
  d_sq := fun n p => by
    cases n with
    | zero =>
      refine Prod.ext ?_ ?_
      · dsimp only [abProd]
        rw [(B.d 0).map_add, B.d_sq, (B.obj 0).zero_add, f.comm, (f.f 0).map_neg,
            (B.obj 0).add_comm, (B.obj 0).add_left_neg]
      · dsimp only [abProd, abSub]
        rw [(C.d 0).map_add, C.d_sq, (C.obj 0).zero_add, (C.d 0).map_neg, g.comm, (g.f 0).map_neg]
        have hnn : ∀ u : (C.obj 0).Carrier, (C.obj 0).neg ((C.obj 0).neg u) = u := by
          intro u
          have h := congrArg (fun z => (C.obj 0).add z u) ((C.obj 0).add_left_neg ((C.obj 0).neg u))
          rw [(C.obj 0).add_assoc, (C.obj 0).add_left_neg, (C.obj 0).add_zero, (C.obj 0).zero_add] at h
          exact h
        rw [hnn, (C.obj 0).add_left_neg]
    | succ k =>
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · dsimp only [abProd]
        rw [(B.d (k + 1)).map_add, B.d_sq, (B.obj (k + 1)).zero_add, f.comm, (f.f (k + 1)).map_neg,
            (B.obj (k + 1)).add_comm, (B.obj (k + 1)).add_left_neg]
      · dsimp only [abProd, abSub]
        rw [(C.d (k + 1)).map_add, C.d_sq, (C.obj (k + 1)).zero_add, (C.d (k + 1)).map_neg,
            g.comm, (g.f (k + 1)).map_neg]
        have hnn : ∀ u : (C.obj (k + 1)).Carrier, (C.obj (k + 1)).neg ((C.obj (k + 1)).neg u) = u := by
          intro u
          have h := congrArg (fun z => (C.obj (k + 1)).add z u)
            ((C.obj (k + 1)).add_left_neg ((C.obj (k + 1)).neg u))
          rw [(C.obj (k + 1)).add_assoc, (C.obj (k + 1)).add_left_neg,
              (C.obj (k + 1)).add_zero, (C.obj (k + 1)).zero_add] at h
          exact h
        rw [hnn, (C.obj (k + 1)).add_left_neg]
      · dsimp only [abProd]
        rw [(A.d k).map_neg, A.d_sq]
        have hnn : ∀ u : (A.obj k).Carrier, (A.obj k).neg ((A.obj k).neg u) = u := by
          intro u
          have h1 := congrArg (fun z => (A.obj k).add z u) ((A.obj k).add_left_neg ((A.obj k).neg u))
          rw [(A.obj k).add_assoc, (A.obj k).add_left_neg, (A.obj k).add_zero, (A.obj k).zero_add] at h1
          exact h1
        rw [hnn]

/-- Closure of finite discrete (free) spaces under homotopy pushouts, quasi-isomorphisms, and retracts. -/
inductive InPushoutClosure : ChainComplex → Prop where
  | free (v : Nat) : InPushoutClosure (freeComplex v)
  | pushout {A B C : ChainComplex} (f : ChainMap A B) (g : ChainMap A C) :
      InPushoutClosure A → InPushoutClosure B → InPushoutClosure C →
      InPushoutClosure (homotopyPushout f g)
  | qiso {X Y : ChainComplex} (phi : ChainMap X Y) :
      InPushoutClosure X → IsQuasiIso phi → InPushoutClosure Y
  | retract {X Y : ChainComplex} (i : ChainMap Y X) (r : ChainMap X Y) :
      InPushoutClosure X →
      (∀ (n : Nat) (y : (Y.obj n).Carrier), (r.f n).toFun ((i.f n).toFun y) = y) →
      InPushoutClosure Y

/-- Cellular chain complex of the 1-sphere S^1: Z in degrees 0 and 1, zero elsewhere. -/
def sphere1Complex : ChainComplex where
  obj := fun n =>
    match n with
    | 0 => finFreeAb 1
    | 1 => finFreeAb 1
    | _ + 2 => finFreeAb 0
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/-- Cellular chain complex of the 2-sphere S^2: Z in degrees 0 and 2, zero elsewhere. -/
def sphere2Complex : ChainComplex where
  obj := fun n =>
    match n with
    | 0 => finFreeAb 1
    | 1 => finFreeAb 0
    | 2 => finFreeAb 1
    | _ + 3 => finFreeAb 0
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/--
MathOverflow 463705 (Finitely presentable objects in categories of algebras of infinity-algebraic theories):

1. (Vanishing of Higher Homology for Coequalizers of Free Spaces):
   Every homotopy coequalizer of finite discrete (free) spaces Fin e ==> Fin v has vanishing
   homology in all degrees n >= 2, and so does any complex quasi-isomorphic to it.

2. (Counterexample S^2 — Compact / In Pushout Closure, Yet Not a Coequalizer of Free Spaces):
   The 2-sphere S^2 belongs to the closure of finite free spaces under homotopy pushouts
   (InPushoutClosure sphere2Complex, via S^0 -> S^1 -> S^2), yet there exist NO finite free
   spaces Fin e ==> Fin v whose homotopy coequalizer is quasi-isomorphic to S^2 (in either direction).

3. (Positive Witness S^1 — Realized Both as a Coequalizer of Free Spaces and in the Pushout Closure):
   The 1-sphere S^1 is quasi-isomorphic to the homotopy coequalizer of id, id : Fin 1 ==> Fin 1
   and lies in InPushoutClosure.
-/
theorem main :
    (∀ (v e : Nat) (s t : Fin e → Fin v) (X : ChainComplex)
       (phi : ChainMap (coequalizerComplex v e s t) X),
      IsQuasiIso phi →
      ∀ (k : Nat) (y : (X.obj (k + 2)).Carrier),
        (X.d (k + 1)).toFun y = (X.obj (k + 1)).zero →
        ∃ u : (X.obj (k + 3)).Carrier, (X.d (k + 2)).toFun u = y) ∧
    (InPushoutClosure sphere2Complex ∧
     (∀ (v e : Nat) (s t : Fin e → Fin v)
        (phi : ChainMap (coequalizerComplex v e s t) sphere2Complex),
       ¬ IsQuasiIso phi) ∧
     (∀ (v e : Nat) (s t : Fin e → Fin v)
        (psi : ChainMap sphere2Complex (coequalizerComplex v e s t)),
       ¬ IsQuasiIso psi)) ∧
    (InPushoutClosure sphere1Complex ∧
     ∃ (v e : Nat) (s t : Fin e → Fin v)
       (phi : ChainMap (coequalizerComplex v e s t) sphere1Complex),
       IsQuasiIso phi) := by
  sorry

end OMA.S_mo_463705
