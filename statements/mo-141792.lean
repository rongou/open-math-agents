/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 141792: Dualizing Complexes.
Source: https://mathoverflow.net/questions/141792/dualizing-complexes
-/

import Mathlib.Init

namespace OMA.S_mo_141792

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

/-- Z-graded cochain complex with differential d^n : C^n -> C^(n+1) satisfying d^2 = 0. -/
structure CochainComplex where
  obj : Int → AbGroup
  d : ∀ n : Int, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- Cochain map commuting with differentials. -/
structure CochainMap (C D : CochainComplex) where
  f : ∀ n : Int, AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Int) (x : (C.obj n).Carrier),
    (D.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((C.d n).toFun x)

/-- Identity cochain map. -/
def idCochainMap (C : CochainComplex) : CochainMap C C where
  f := fun _ =>
    { toFun := fun x => x
      map_add := fun _ _ => rfl
      map_zero := rfl
      map_neg := fun _ => rfl }
  comm := fun _ _ => rfl

/-- Composition of cochain maps. -/
def compCochainMap {C D E : CochainComplex} (g : CochainMap D E) (f : CochainMap C D) :
    CochainMap C E where
  f := fun n =>
    { toFun := fun x => (g.f n).toFun ((f.f n).toFun x)
      map_add := fun x y => by rw [(f.f n).map_add, (g.f n).map_add]
      map_zero := by rw [(f.f n).map_zero, (g.f n).map_zero]
      map_neg := fun x => by rw [(f.f n).map_neg, (g.f n).map_neg] }
  comm := fun n x => by rw [g.comm, f.comm]

/-- Cohomological quasi-isomorphism: induced map on H^(n+1) = Z^(n+1)/B^(n+1) is bijective for every n : Int. -/
def IsQuasiIso {C D : CochainComplex} (f : CochainMap C D) : Prop :=
  ∀ n : Int,
    (∀ x : (C.obj (n + 1)).Carrier,
      (C.d (n + 1)).toFun x = (C.obj (n + 1 + 1)).zero →
      (∃ u : (D.obj n).Carrier, (D.d n).toFun u = (f.f (n + 1)).toFun x) →
      ∃ v : (C.obj n).Carrier, (C.d n).toFun v = x) ∧
    (∀ y : (D.obj (n + 1)).Carrier,
      (D.d (n + 1)).toFun y = (D.obj (n + 1 + 1)).zero →
      ∃ (x : (C.obj (n + 1)).Carrier) (u : (D.obj n).Carrier),
        (C.d (n + 1)).toFun x = (C.obj (n + 1 + 1)).zero ∧
        (D.d n).toFun u = abSub (D.obj (n + 1)) y ((f.f (n + 1)).toFun x))

/-- Nat-indexed direct system of cochain complexes with transition maps S_n -> S_(n+1). -/
structure DirectSystem where
  obj : Nat → CochainComplex
  step : ∀ n : Nat, CochainMap (obj n) (obj (n + 1))

/-- Iterated transition map S_m -> S_N for m <= N in a direct system. -/
def sysTrans (S : DirectSystem) (m : Nat) :
    ∀ (N : Nat), m ≤ N → CochainMap (S.obj m) (S.obj N)
  | 0, h =>
    match m, h with
    | 0, _ => idCochainMap (S.obj 0)
  | N + 1, h =>
    if heq : m = N + 1 then
      heq ▸ idCochainMap (S.obj (N + 1))
    else
      compCochainMap (S.step N)
        (sysTrans S m N (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)))

/-- Morphism of direct systems of cochain complexes. -/
structure DirectSystemMap (S T : DirectSystem) where
  level : ∀ n : Nat, CochainMap (S.obj n) (T.obj n)
  comm : ∀ (n : Nat) (k : Int) (x : ((S.obj n).obj k).Carrier),
    ((T.step n).f k).toFun (((level n).f k).toFun x) =
    ((level (n + 1)).f k).toFun (((S.step n).f k).toFun x)

/-- Cocone from a direct system S to a target cochain complex L. -/
structure DirectCocone (S : DirectSystem) (L : CochainComplex) where
  inj : ∀ n : Nat, CochainMap (S.obj n) L
  comm : ∀ (n : Nat) (k : Int) (x : ((S.obj n).obj k).Carrier),
    ((inj (n + 1)).f k).toFun (((S.step n).f k).toFun x) = ((inj n).f k).toFun x

/-- Algebraic filtered direct limit predicate: degreewise jointly surjective and kernel-exact. -/
def IsDirectColimit {S : DirectSystem} {L : CochainComplex} (c : DirectCocone S L) : Prop :=
  ∀ k : Int,
    (∀ y : (L.obj k).Carrier,
      ∃ (n : Nat) (x : ((S.obj n).obj k).Carrier), ((c.inj n).f k).toFun x = y) ∧
    (∀ (n : Nat) (x : ((S.obj n).obj k).Carrier),
      ((c.inj n).f k).toFun x = (L.obj k).zero →
      ∃ (N : Nat) (h : n ≤ N),
        ((sysTrans S n N h).f k).toFun x = ((S.obj N).obj k).zero)

/-- Compatibility of a cochain map Phi : LS -> LT with a morphism of direct systems and cocones. -/
def IsColimitMap {S T : DirectSystem} {LS LT : CochainComplex}
    (cS : DirectCocone S LS) (cT : DirectCocone T LT)
    (phi : DirectSystemMap S T) (Phi : CochainMap LS LT) : Prop :=
  ∀ (n : Nat) (k : Int) (x : ((S.obj n).obj k).Carrier),
    (Phi.f k).toFun (((cS.inj n).f k).toFun x) =
    ((cT.inj n).f k).toFun (((phi.level n).f k).toFun x)

/-- Degree-k group of the total Hom cochain complex Hom(P, F): product over i of AbHom(P^i, F^(i+k)). -/
def homObj (P F : CochainComplex) (k : Int) : AbGroup where
  Carrier := ∀ i : Int, AbHom (P.obj i) (F.obj (i + k))
  add := fun a b i =>
    { toFun := fun x => (F.obj (i + k)).add ((a i).toFun x) ((b i).toFun x)
      map_add := fun x y => by
        rw [(a i).map_add, (b i).map_add]
        have h1 := (F.obj (i + k)).add_assoc
        have h2 := (F.obj (i + k)).add_comm
        rw [h1, ← h1 ((a i).toFun y), h2 ((a i).toFun y), h1 ((b i).toFun x), ← h1]
      map_zero := by rw [(a i).map_zero, (b i).map_zero, (F.obj (i + k)).zero_add]
      map_neg := fun x => by
        rw [(a i).map_neg, (b i).map_neg]
        have hsum : (F.obj (i + k)).add
            ((F.obj (i + k)).add ((F.obj (i + k)).neg ((a i).toFun x))
              ((F.obj (i + k)).neg ((b i).toFun x)))
            ((F.obj (i + k)).add ((a i).toFun x) ((b i).toFun x)) =
            (F.obj (i + k)).zero := by
          rw [(F.obj (i + k)).add_assoc,
              ← (F.obj (i + k)).add_assoc ((F.obj (i + k)).neg ((b i).toFun x)),
              (F.obj (i + k)).add_comm ((F.obj (i + k)).neg ((b i).toFun x)),
              (F.obj (i + k)).add_assoc ((a i).toFun x),
              (F.obj (i + k)).add_left_neg, (F.obj (i + k)).add_zero,
              (F.obj (i + k)).add_left_neg]
        have h0 := congrArg (fun z => (F.obj (i + k)).add z
          ((F.obj (i + k)).neg ((F.obj (i + k)).add ((a i).toFun x) ((b i).toFun x)))) hsum
        rw [(F.obj (i + k)).add_assoc,
            (F.obj (i + k)).add_comm ((F.obj (i + k)).add ((a i).toFun x) ((b i).toFun x)),
            (F.obj (i + k)).add_left_neg, (F.obj (i + k)).add_zero,
            (F.obj (i + k)).zero_add] at h0
        exact h0 }
  zero := fun i =>
    { toFun := fun _ => (F.obj (i + k)).zero
      map_add := fun _ _ => ((F.obj (i + k)).zero_add _).symm
      map_zero := rfl
      map_neg := fun _ => by
        have h := (F.obj (i + k)).add_left_neg (F.obj (i + k)).zero
        rw [(F.obj (i + k)).add_zero] at h
        exact h.symm }
  neg := fun a i =>
    { toFun := fun x => (F.obj (i + k)).neg ((a i).toFun x)
      map_add := fun x y => by
        rw [(a i).map_add]
        have hsum : (F.obj (i + k)).add
            ((F.obj (i + k)).add ((F.obj (i + k)).neg ((a i).toFun x))
              ((F.obj (i + k)).neg ((a i).toFun y)))
            ((F.obj (i + k)).add ((a i).toFun x) ((a i).toFun y)) =
            (F.obj (i + k)).zero := by
          rw [(F.obj (i + k)).add_assoc,
              ← (F.obj (i + k)).add_assoc ((F.obj (i + k)).neg ((a i).toFun y)),
              (F.obj (i + k)).add_comm ((F.obj (i + k)).neg ((a i).toFun y)),
              (F.obj (i + k)).add_assoc ((a i).toFun x),
              (F.obj (i + k)).add_left_neg, (F.obj (i + k)).add_zero,
              (F.obj (i + k)).add_left_neg]
        have h0 := congrArg (fun z => (F.obj (i + k)).add z
          ((F.obj (i + k)).neg ((F.obj (i + k)).add ((a i).toFun x) ((a i).toFun y)))) hsum
        rw [(F.obj (i + k)).add_assoc,
            (F.obj (i + k)).add_comm ((F.obj (i + k)).add ((a i).toFun x) ((a i).toFun y)),
            (F.obj (i + k)).add_left_neg, (F.obj (i + k)).add_zero,
            (F.obj (i + k)).zero_add] at h0
        exact h0.symm
      map_zero := by
        rw [(a i).map_zero]
        have h := (F.obj (i + k)).add_left_neg (F.obj (i + k)).zero
        rw [(F.obj (i + k)).add_zero] at h
        exact h
      map_neg := fun x => by rw [(a i).map_neg] }
  add_assoc := fun a b c => funext fun i => by
    refine (AbHom.mk.injEq _ _ _ _ _ _ _ _).mpr (funext fun x => (F.obj (i + k)).add_assoc _ _ _)
  zero_add := fun a => funext fun i => by
    have hext : ∀ (f g : AbHom (P.obj i) (F.obj (i + k))),
        (∀ x, f.toFun x = g.toFun x) → f = g := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; congr; exact funext h
    exact hext _ _ fun x => (F.obj (i + k)).zero_add _
  add_zero := fun a => funext fun i => by
    have hext : ∀ (f g : AbHom (P.obj i) (F.obj (i + k))),
        (∀ x, f.toFun x = g.toFun x) → f = g := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; congr; exact funext h
    exact hext _ _ fun x => (F.obj (i + k)).add_zero _
  add_left_neg := fun a => funext fun i => by
    refine (AbHom.mk.injEq _ _ _ _ _ _ _ _).mpr (funext fun x => (F.obj (i + k)).add_left_neg _)
  add_comm := fun a b => funext fun i => by
    refine (AbHom.mk.injEq _ _ _ _ _ _ _ _).mpr (funext fun x => (F.obj (i + k)).add_comm _ _)

/-- Post-composition map on degree-k total Hom groups induced by a cochain map psi : F -> G. -/
def homPostCompObj (P : CochainComplex) {F G : CochainComplex} (psi : CochainMap F G) (k : Int) :
    AbHom (homObj P F k) (homObj P G k) where
  toFun := fun a i =>
    { toFun := fun x => (psi.f (i + k)).toFun ((a i).toFun x)
      map_add := fun x y => by rw [(a i).map_add, (psi.f (i + k)).map_add]
      map_zero := by rw [(a i).map_zero, (psi.f (i + k)).map_zero]
      map_neg := fun x => by rw [(a i).map_neg, (psi.f (i + k)).map_neg] }
  map_add := fun a b => funext fun i =>
    (AbHom.mk.injEq _ _ _ _ _ _ _ _).mpr (funext fun x => (psi.f (i + k)).map_add _ _)
  map_zero := funext fun i =>
    (AbHom.mk.injEq _ _ _ _ _ _ _ _).mpr (funext fun x => (psi.f (i + k)).map_zero)
  map_neg := fun a => funext fun i =>
    (AbHom.mk.injEq _ _ _ _ _ _ _ _).mpr (funext fun x => (psi.f (i + k)).map_neg _)

/-- Degreewise direct-limit predicate for Hom(P, S_n) -> Hom(P, L). -/
def IsHomColimit (P : CochainComplex) {S : DirectSystem} {L : CochainComplex}
    (c : DirectCocone S L) : Prop :=
  ∀ k : Int,
    (∀ y : (homObj P L k).Carrier,
      ∃ (n : Nat) (x : (homObj P (S.obj n) k).Carrier),
        (homPostCompObj P (c.inj n) k).toFun x = y) ∧
    (∀ (n : Nat) (x : (homObj P (S.obj n) k).Carrier),
      (homPostCompObj P (c.inj n) k).toFun x = (homObj P L k).zero →
      ∃ (N : Nat) (h : n ≤ N),
        (homPostCompObj P (sysTrans S n N h) k).toFun x = (homObj P (S.obj N) k).zero)

/-- Bounded-above finite-rank free cochain complex predicate. -/
def IsBoundedAboveFinFree (P : CochainComplex) : Prop :=
  (∃ BP : Int, ∀ i : Int, BP < i → ∀ x : (P.obj i).Carrier, x = (P.obj i).zero) ∧
  (∀ i : Int, ∃ r : Nat, P.obj i = finFreeAb r)

/-- Uniformly bounded-below direct system predicate. -/
def IsUniformlyBoundedBelow (S : DirectSystem) : Prop :=
  ∃ BF : Int, ∀ (n : Nat) (j : Int), j < BF →
    ∀ x : ((S.obj n).obj j).Carrier, x = ((S.obj n).obj j).zero

/--
MathOverflow 141792 (Dualizing Complexes: Local Duality for Arbitrary Dualizing Complexes):

1. (Hom-Colimit Commutation): For any bounded-above cochain complex P of finite-rank free
   abelian groups and any uniformly bounded-below direct system S with direct limit c : S -> L,
   Hom(P, -) commutes with the filtered direct limit:
   colim_n Hom(P, S_n) -> Hom(P, L) is degreewise an isomorphism (jointly surjective and kernel-exact).

2. (Local Duality Two-Square Descent for Arbitrary Dualizing Complexes):
   In the two canonical commutative squares of the local duality proof for an arbitrary
   (not necessarily balanced) dualizing complex:
     Square 1: f_n : S1_n -> S2_n, p_n : S1_n -> L1, q_n : S2_n -> L2, g : L1 -> L2,
     Square 2: u_n : S2_n -> H_n, q_n : S2_n -> L2, r_n : H_n -> H_L, v : L2 -> H_L,
   with direct limit c2lim : S2 -> L2lim and induced map qlim : L2lim -> L2 (representing lim_n q_n),
   where H_n = Hom(P, S3_n) and H_L = Hom(P, L3) via degreewise canonical identifications
   (with P bounded-above finite-rank free and S3 uniformly bounded-below), if c1 and c3 are direct
   limits and each f_n, u_n, and v is a quasi-isomorphism, then:
     (a) qlim : L2lim -> L2 is a quasi-isomorphism, and
     (b) the canonical local duality morphism g : L1 -> L2
         (representing theta : RGamma_m(M) -> RHom(RHom(M, R), RGamma_m(R)))
         is a quasi-isomorphism.

3. (Non-Degenerate Positive Witness): There exists a concrete non-trivial instance of the
   two-square descent with strictly increasing direct systems and a non-balanced shifted complex
   where all hypotheses hold and the local duality morphism g is a non-zero quasi-isomorphism.

4. (Sharpness / Counterexample Witness): Removing the bounded-above hypothesis on P breaks
   Hom-colimit commutation: there exist an unbounded finite-rank free complex P and a uniformly
   bounded-below direct system S with direct limit c : S -> L such that IsHomColimit P c fails.
-/
theorem main :
    (∀ (P : CochainComplex) (S : DirectSystem) (L : CochainComplex) (c : DirectCocone S L),
      IsBoundedAboveFinFree P →
      IsUniformlyBoundedBelow S →
      IsDirectColimit c →
      IsHomColimit P c) ∧
    (∀ (P : CochainComplex)
       (S1 S2 S3 : DirectSystem)
       (L1 L2 L2lim L3 : CochainComplex)
       (c1 : DirectCocone S1 L1)
       (c2 : DirectCocone S2 L2)
       (c2lim : DirectCocone S2 L2lim)
       (c3 : DirectCocone S3 L3)
       (f : DirectSystemMap S1 S2)
       (g : CochainMap L1 L2)
       (qlim : CochainMap L2lim L2)
       (Hsys : DirectSystem) (HL : CochainComplex)
       (cH : DirectCocone Hsys HL)
       (u : DirectSystemMap S2 Hsys)
       (v : CochainMap L2 HL)
       (eH : ∀ (n : Nat) (k : Int), AbHom ((Hsys.obj n).obj k) (homObj P (S3.obj n) k))
       (eHL : ∀ k : Int, AbHom (HL.obj k) (homObj P L3 k)),
      IsBoundedAboveFinFree P →
      IsUniformlyBoundedBelow S3 →
      IsDirectColimit c1 →
      IsDirectColimit c2lim →
      IsDirectColimit c3 →
      (∀ (n : Nat) (k : Int),
        (∀ x y, (eH n k).toFun x = (eH n k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eH n k).toFun x = y)) →
      (∀ k : Int,
        (∀ x y, (eHL k).toFun x = (eHL k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eHL k).toFun x = y)) →
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eH (n + 1) k).toFun (((Hsys.step n).f k).toFun x) =
        (homPostCompObj P (S3.step n) k).toFun ((eH n k).toFun x)) →
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eHL k).toFun (((cH.inj n).f k).toFun x) =
        (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x)) →
      (∀ (n : Nat) (k : Int) (x : ((S2.obj n).obj k).Carrier),
        (qlim.f k).toFun (((c2lim.inj n).f k).toFun x) = ((c2.inj n).f k).toFun x) →
      IsColimitMap c1 c2 f g →
      IsColimitMap c2 cH u v →
      (∀ n : Nat, IsQuasiIso (f.level n)) →
      (∀ n : Nat, IsQuasiIso (u.level n)) →
      IsQuasiIso v →
      IsQuasiIso qlim ∧ IsQuasiIso g) ∧
    (∃ (P : CochainComplex)
       (S1 S2 S3 : DirectSystem)
       (L1 L2 L2lim L3 : CochainComplex)
       (c1 : DirectCocone S1 L1)
       (c2 : DirectCocone S2 L2)
       (c2lim : DirectCocone S2 L2lim)
       (c3 : DirectCocone S3 L3)
       (f : DirectSystemMap S1 S2)
       (g : CochainMap L1 L2)
       (qlim : CochainMap L2lim L2)
       (Hsys : DirectSystem) (HL : CochainComplex)
       (cH : DirectCocone Hsys HL)
       (u : DirectSystemMap S2 Hsys)
       (v : CochainMap L2 HL)
       (eH : ∀ (n : Nat) (k : Int), AbHom ((Hsys.obj n).obj k) (homObj P (S3.obj n) k))
       (eHL : ∀ k : Int, AbHom (HL.obj k) (homObj P L3 k)),
      IsBoundedAboveFinFree P ∧
      IsUniformlyBoundedBelow S3 ∧
      IsDirectColimit c1 ∧
      IsDirectColimit c2lim ∧
      IsDirectColimit c3 ∧
      (∀ (n : Nat) (k : Int),
        (∀ x y, (eH n k).toFun x = (eH n k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eH n k).toFun x = y)) ∧
      (∀ k : Int,
        (∀ x y, (eHL k).toFun x = (eHL k).toFun y → x = y) ∧
        (∀ y, ∃ x, (eHL k).toFun x = y)) ∧
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eH (n + 1) k).toFun (((Hsys.step n).f k).toFun x) =
        (homPostCompObj P (S3.step n) k).toFun ((eH n k).toFun x)) ∧
      (∀ (n : Nat) (k : Int) (x : ((Hsys.obj n).obj k).Carrier),
        (eHL k).toFun (((cH.inj n).f k).toFun x) =
        (homPostCompObj P (c3.inj n) k).toFun ((eH n k).toFun x)) ∧
      (∀ (n : Nat) (k : Int) (x : ((S2.obj n).obj k).Carrier),
        (qlim.f k).toFun (((c2lim.inj n).f k).toFun x) = ((c2.inj n).f k).toFun x) ∧
      IsColimitMap c1 c2 f g ∧
      IsColimitMap c2 cH u v ∧
      (∀ n : Nat, IsQuasiIso (f.level n)) ∧
      (∀ n : Nat, IsQuasiIso (u.level n)) ∧
      IsQuasiIso v ∧
      (∃ (n : Nat) (k : Int) (y : ((S3.obj (n + 1)).obj k).Carrier),
        ∀ x : ((S3.obj n).obj k).Carrier, ((S3.step n).f k).toFun x ≠ y) ∧
      (∃ (k : Int) (x : (L1.obj k).Carrier), (g.f k).toFun x ≠ (L2.obj k).zero) ∧
      IsQuasiIso qlim ∧
      IsQuasiIso g) ∧
    (∃ (P : CochainComplex) (S : DirectSystem) (L : CochainComplex) (c : DirectCocone S L),
      (∀ i : Int, ∃ r : Nat, P.obj i = finFreeAb r) ∧
      IsUniformlyBoundedBelow S ∧
      IsDirectColimit c ∧
      ¬ IsHomColimit P c) := by
  sorry

end OMA.S_mo_141792
