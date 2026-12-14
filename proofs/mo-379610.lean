import OMAStatements.S_mo_379610

namespace OMA.S_mo_379610.Proof

open OMA.S_mo_379610

/-! ## Section 1: Module, cast, and Hom-complex algebra helpers -/

private theorem q0 {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem q3 {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem q4 {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.sub x x = M.zero :=
  q3 M x

private theorem q5 {K : CRing} (M : KMod K) (x y : M.Carrier)
    (h : M.add x y = M.zero) : x = M.neg y := by
  have h1 := congrArg (fun z => M.add z (M.neg y)) h
  rw [M.add_assoc, q3, q0, M.zero_add] at h1
  exact h1

private theorem q6 {K : CRing} (M : KMod K) : M.neg M.zero = M.zero :=
  (q5 M M.zero M.zero (M.zero_add M.zero)).symm

private theorem q7 {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.sub x M.zero = x := by
  dsimp only [KMod.sub]
  rw [q6, q0]

private theorem q8 {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (q5 M x (M.neg x) (q3 M x)).symm

private theorem q9 {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply q5
  rw [M.add_assoc, ← M.add_assoc (M.neg y) x y, M.add_comm (M.neg y) x,
      M.add_assoc x (M.neg y) y, M.add_left_neg, q0, M.add_left_neg]

private theorem q10 {K : CRing} (M : KMod K) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem q11 {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.add (M.sub x y) y = x := by
  dsimp only [KMod.sub]
  rw [M.add_assoc, M.add_left_neg, q0]

private theorem q12 {K : CRing} (M : KMod K) (x y : M.Carrier)
    (h : M.sub x y = M.zero) : x = y := by
  have h1 := congrArg (fun z => M.add z y) h
  rw [q11, M.zero_add] at h1
  exact h1

private theorem q13 {K : CRing} (M : KMod K) (x y z : M.Carrier) :
    M.add (M.sub x y) (M.sub y z) = M.sub x z := by
  dsimp only [KMod.sub]
  rw [M.add_assoc, ← M.add_assoc (M.neg y) y, M.add_left_neg, M.zero_add]

private theorem q14 {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.neg (M.sub x y) = M.sub y x := by
  dsimp only [KMod.sub]
  rw [q9, q8, M.add_comm]

private theorem q15 {K : CRing} {M N : KMod K} (f : KHom M N) :
    f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

private theorem q16 {K : CRing} {M N : KMod K} (f : KHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply q5
  rw [← f.map_add, M.add_left_neg, q15]

private theorem q17 {K : CRing} {M N : KMod K} (f : KHom M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  dsimp only [KMod.sub]
  rw [f.map_add, q16]

private theorem q18 {K : CRing} (M : KMod K) (c : K.Carrier) :
    M.smul c M.zero = M.zero := by
  have h1 := M.smul_add c M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smul c M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem q19 {K : CRing} (M : KMod K) (c : K.Carrier) (x : M.Carrier) :
    M.smul c (M.neg x) = M.neg (M.smul c x) := by
  apply q5
  rw [← M.smul_add, M.add_left_neg, q18]

private theorem q20 {K : CRing} (M : KMod K) (n : Nat) :
    signSmul M n M.zero = M.zero := by
  dsimp only [signSmul]
  split
  · rfl
  · exact q6 M

private theorem q21 {K : CRing} (M : KMod K) (n : Nat) (x y : M.Carrier) :
    signSmul M n (M.add x y) = M.add (signSmul M n x) (signSmul M n y) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact q9 M x y

private theorem q22 {K : CRing} (M : KMod K) (n : Nat) (x : M.Carrier) :
    signSmul M n (M.neg x) = M.neg (signSmul M n x) := by
  dsimp only [signSmul]
  split
  · rfl
  · rfl

private theorem q23 {K : CRing} (M : KMod K) (n : Nat) (x y : M.Carrier) :
    signSmul M n (M.sub x y) = M.sub (signSmul M n x) (signSmul M n y) := by
  dsimp only [KMod.sub]
  rw [q21, q22]

private theorem q24 {K : CRing} (M : KMod K) (n : Nat) (c : K.Carrier) (x : M.Carrier) :
    signSmul M n (M.smul c x) = M.smul c (signSmul M n x) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact (q19 M c x).symm

private theorem q25 {K : CRing} {M N : KMod K} (f : KHom M N) (n : Nat) (x : M.Carrier) :
    f.toFun (signSmul M n x) = signSmul N n (f.toFun x) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact q16 f x

private theorem q26 {K : CRing} (M : KMod K) (n : Nat) (x : M.Carrier) :
    signSmul M (n + 1) x = M.neg (signSmul M n x) := by
  dsimp only [signSmul]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_pos h]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_pos h1, if_neg h, q8]

private theorem q27 {K : CRing} (M : KMod K) (n : Nat) (x : M.Carrier) :
    signSmul M n (signSmul M n x) = x := by
  dsimp only [signSmul]
  split
  · rfl
  · exact q8 M x

private theorem q28 {K : CRing} (M : KMod K) (p q : Nat) (x : M.Carrier) :
    signSmul M (p + q) x = signSmul M p (signSmul M q x) := by
  dsimp only [signSmul]
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have hpq : (p + q) % 2 = 0 := by omega
    rw [if_pos hpq, if_pos hp, if_pos hq]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    rw [if_neg hpq, if_pos hp, if_neg hq]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    rw [if_neg hpq, if_neg hp, if_pos hq]
  · have hpq : (p + q) % 2 = 0 := by omega
    rw [if_pos hpq, if_neg hp, if_neg hq, q8]

/-! ### `pshCast` helpers -/

private theorem q29 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    (m : Nat) (U : C.Obj) (x : ((F.obj m).sec U).Carrier) :
    pshCast F rfl U x = x := rfl

private theorem q30 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 m3 : Nat} (h12 : m1 = m2) (h23 : m2 = m3) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    pshCast F h23 U (pshCast F h12 U x) = pshCast F (h12.trans h23) U x := by
  subst h12; subst h23; rfl

private theorem q31 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    ((pshCastHom F h).app U).toFun x = pshCast F h U x := by
  subst h; rfl

private theorem q32 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) :
    pshCast F h U ((F.obj m1).sec U).zero = ((F.obj m2).sec U).zero := by
  subst h; rfl

private theorem q33 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x y : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (((F.obj m1).sec U).add x y) =
      ((F.obj m2).sec U).add (pshCast F h U x) (pshCast F h U y) := by
  subst h; rfl

private theorem q34 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (((F.obj m1).sec U).neg x) = ((F.obj m2).sec U).neg (pshCast F h U x) := by
  subst h; rfl

private theorem q35 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x y : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (((F.obj m1).sec U).sub x y) =
      ((F.obj m2).sec U).sub (pshCast F h U x) (pshCast F h U y) := by
  subst h; rfl

private theorem q36 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (k : Nat) (x : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (signSmul ((F.obj m1).sec U) k x) =
      signSmul ((F.obj m2).sec U) k (pshCast F h U x) := by
  subst h; rfl

private theorem q37 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    ((F.d m2).app U).toFun (pshCast F h U x) =
      pshCast F (congrArg (· + 1) h) U (((F.d m1).app U).toFun x) := by
  subst h; rfl

private theorem q38 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (q : PShChainMap F G) {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    ((q.map m2).app U).toFun (pshCast F h U x) =
      pshCast G h U (((q.map m1).app U).toFun x) := by
  subst h; rfl

private theorem q39 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} (f : HomCochain F G p) {n1 n2 : Nat} (h : n1 = n2)
    (U : C.Obj) (x : ((F.obj n1).sec U).Carrier) :
    ((f.comp n2).app U).toFun (pshCast F h U x) =
      pshCast G (congrArg (· + p) h) U (((f.comp n1).app U).toFun x) := by
  subst h; rfl

private theorem q40 {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p : Nat) {q1 q2 : Nat} (hq : q1 = q2) (U : C.Obj)
    (a : ((A.cpx.obj p).sec U).Carrier) (b : ((A.cpx.obj q1).sec U).Carrier) :
    A.mul p q2 U a (pshCast A.cpx hq U b) =
      pshCast A.cpx (congrArg (p + ·) hq) U (A.mul p q1 U a b) := by
  subst hq; rfl

private def q41 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p1 p2 : Nat} (h : p1 = p2) (f : HomCochain F G p1) : HomCochain F G p2 := by
  subst h; exact f

private theorem q42 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p1 p2 : Nat} (h : p1 = p2) (f : HomCochain F G p1)
    (n : Nat) (U : C.Obj) (x : ((F.obj n).sec U).Carrier) :
    (((q41 h f).comp n).app U).toFun x =
      pshCast G (congrArg (n + ·) h) U (((f.comp n).app U).toFun x) := by
  subst h; rfl

/-! ### `HomCochain` arithmetic -/

private def q43 {K : CRing} {C : SmallCat} (F G : PShComplex K C) (p : Nat) :
    HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun _ => ((G.obj (n + p)).sec U).zero
          map_add := fun _ _ => (((G.obj (n + p)).sec U).zero_add _).symm
          map_smul := fun c _ => (q18 ((G.obj (n + p)).sec U) c).symm }
      naturality := fun u _ => (zeroGlobalSec (G.obj (n + p))).compat u }

private def q44 {K : CRing} {C : SmallCat} (F G : PShComplex K C) :
    HomNeg1 F G where
  comp n :=
    { app := fun U =>
        { toFun := fun _ => ((G.obj n).sec U).zero
          map_add := fun _ _ => (((G.obj n).sec U).zero_add _).symm
          map_smul := fun c _ => (q18 ((G.obj n).sec U) c).symm }
      naturality := fun u _ => (zeroGlobalSec (G.obj n)).compat u }

private def q45 {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) : HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun x =>
            ((G.obj (n + p)).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x)
          map_add := fun x y => by
            rw [((f.comp n).app U).map_add, ((g.comp n).app U).map_add, q10]
          map_smul := fun c x => by
            rw [((f.comp n).app U).map_smul, ((g.comp n).app U).map_smul, ((G.obj (n + p)).sec U).smul_add] }
      naturality := fun u x => by
        rw [((G.obj (n + p)).res u).map_add, (f.comp n).naturality u, (g.comp n).naturality u] }

private def q46 {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f : HomCochain F G p) : HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun x => ((G.obj (n + p)).sec U).neg (((f.comp n).app U).toFun x)
          map_add := fun x y => by rw [((f.comp n).app U).map_add, q9]
          map_smul := fun c x => by rw [((f.comp n).app U).map_smul, q19] }
      naturality := fun u x => by rw [q16, (f.comp n).naturality u] }

private def q47 {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (k : Nat) (f : HomCochain F G p) : HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun x => signSmul ((G.obj (n + p)).sec U) k (((f.comp n).app U).toFun x)
          map_add := fun x y => by rw [((f.comp n).app U).map_add, q21]
          map_smul := fun c x => by rw [((f.comp n).app U).map_smul, q24] }
      naturality := fun u x => by rw [q25, (f.comp n).naturality u] }

private def q48 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h1 h2 : HomNeg1 F G) : HomNeg1 F G where
  comp n :=
    { app := fun U =>
        { toFun := fun x =>
            ((G.obj n).sec U).add (((h1.comp n).app U).toFun x) (((h2.comp n).app U).toFun x)
          map_add := fun x y => by
            rw [((h1.comp n).app U).map_add, ((h2.comp n).app U).map_add, q10]
          map_smul := fun c x => by
            rw [((h1.comp n).app U).map_smul, ((h2.comp n).app U).map_smul, ((G.obj n).sec U).smul_add] }
      naturality := fun u x => by
        rw [((G.obj n).res u).map_add, (h1.comp n).naturality u, (h2.comp n).naturality u] }

private def q49 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h : HomNeg1 F G) : HomNeg1 F G where
  comp n :=
    { app := fun U =>
        { toFun := fun x => ((G.obj n).sec U).neg (((h.comp n).app U).toFun x)
          map_add := fun x y => by rw [((h.comp n).app U).map_add, q9]
          map_smul := fun c x => by rw [((h.comp n).app U).map_smul, q19] }
      naturality := fun u x => by rw [q16, (h.comp n).naturality u] }

private theorem q50 {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) :
    HomEq (homDiff (q45 f g)) (q45 (homDiff f) (homDiff g)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (((G.obj (n + p)).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (((G.obj (n + 1 + p)).sec U).add
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))
        (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [((G.d (n + p)).app U).map_add, q33, q21]
  dsimp only [KMod.sub]
  rw [q9, q10]
  rfl

private theorem q51 {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f : HomCochain F G p) :
    HomEq (homDiff (q46 f)) (q46 (homDiff f)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (((G.obj (n + p)).sec U).neg (((f.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (((G.obj (n + 1 + p)).sec U).neg
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [q16, q34, q22]
  change M.add (M.neg (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x)))
      (M.neg (M.neg (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))) =
    M.neg (M.add (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
      (M.neg (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))
  rw [q9]

private theorem q52 {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) :
    HomEq (homDiff (subHomCochain f g)) (subHomCochain (homDiff f) (homDiff g)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (((G.obj (n + p)).sec U).sub (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (((G.obj (n + 1 + p)).sec U).sub
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))
        (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [q17, q35, q23]
  change M.add
      (M.add (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
        (M.neg (((G.d (n + p)).app U).toFun (((g.comp n).app U).toFun x))))
      (M.neg (M.add (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))
        (M.neg (signSmul M p (pshCast G (by omega) U (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))) =
    M.add
      (M.add (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
        (M.neg (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))
      (M.neg (M.add (((G.d (n + p)).app U).toFun (((g.comp n).app U).toFun x))
        (M.neg (signSmul M p (pshCast G (by omega) U (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))))
  rw [q9, q9, q10]

private theorem q53 {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (k : Nat) (f : HomCochain F G p) :
    HomEq (homDiff (q47 k f)) (q47 k (homDiff f)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (signSmul ((G.obj (n + p)).sec U) k (((f.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (signSmul ((G.obj (n + 1 + p)).sec U) k
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [q25, q36]
  have hcomm : signSmul M p (signSmul M k
      (pshCast G (by omega : n + 1 + p = n + (p + 1)) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))) =
    signSmul M k (signSmul M p
      (pshCast G (by omega : n + 1 + p = n + (p + 1)) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))) := by
    rw [← q28, ← q28, Nat.add_comm]
  rw [hcomm, ← q23]
  rfl

private theorem q54 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h1 h2 : HomNeg1 F G) :
    HomEq (homDiffNeg1 (q48 h1 h2)) (q45 (homDiffNeg1 h1) (homDiffNeg1 h2)) := by
  intro n U x
  cases n with
  | zero => rfl
  | succ m =>
    change ((G.obj (m + 1)).sec U).add
        (((G.d m).app U).toFun (((G.obj m).sec U).add (((h1.comp m).app U).toFun x) (((h2.comp m).app U).toFun x)))
        (((G.obj (m + 1)).sec U).add
          (((h1.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))
          (((h2.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))) = _
    rw [((G.d m).app U).map_add, q10]
    rfl

private theorem q55 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h : HomNeg1 F G) :
    HomEq (homDiffNeg1 (q49 h)) (q46 (homDiffNeg1 h)) := by
  intro n U x
  cases n with
  | zero => rfl
  | succ m =>
    change ((G.obj (m + 1)).sec U).add
        (((G.d m).app U).toFun (((G.obj m).sec U).neg (((h.comp m).app U).toFun x)))
        (((G.obj (m + 1)).sec U).neg (((h.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))) = _
    rw [q16, ← q9]
    rfl

private theorem q56 {K : CRing} {C : SmallCat} (F G : PShComplex K C) :
    HomEq (q43 F G 0) (homDiffNeg1 (q44 F G)) := by
  intro n U x
  cases n with
  | zero => rfl
  | succ m =>
    change ((G.obj (m + 1)).sec U).zero =
      ((G.obj (m + 1)).sec U).add (((G.d m).app U).toFun ((G.obj m).sec U).zero) ((G.obj (m + 1)).sec U).zero
    rw [q15, ((G.obj (m + 1)).sec U).zero_add]

private theorem q57 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (hfg : HomEq f g) (hf : IsHomCoboundary f) :
    IsHomCoboundary g := by
  cases p with
  | zero => rcases hf with ⟨u, hu⟩; exact ⟨u, fun n U x => (hfg n U x).symm.trans (hu n U x)⟩
  | succ m => rcases hf with ⟨u, hu⟩; exact ⟨u, fun n U x => (hfg n U x).symm.trans (hu n U x)⟩

private theorem q58 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} (f : HomCochain F G p)
    (hf : ∀ n U x, ((f.comp n).app U).toFun x = ((G.obj (n + p)).sec U).zero) :
    IsHomCoboundary f := by
  cases p with
  | zero => exact ⟨q44 F G, fun n U x => (hf n U x).trans (q56 F G n U x)⟩
  | succ m =>
    refine ⟨q43 F G m, fun n U x => ?_⟩
    rw [hf n U x]
    let M := (G.obj (n + m + 1)).sec U
    change M.zero = M.sub (((G.d (n + m)).app U).toFun ((G.obj (n + m)).sec U).zero)
        (signSmul M m (pshCast G (by omega) U ((G.obj (n + 1 + m)).sec U).zero))
    rw [q15, q32, q20, q4]

private theorem q59 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p}
    (hf : IsHomCoboundary f) (hg : IsHomCoboundary g) :
    IsHomCoboundary (q45 f g) := by
  cases p with
  | zero =>
    rcases hf with ⟨u, hu⟩; rcases hg with ⟨v, hv⟩
    refine ⟨q48 u v, fun n U x => ?_⟩
    change ((G.obj (n + 0)).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x) = _
    rw [hu n U x, hv n U x]; exact (q54 u v n U x).symm
  | succ m =>
    rcases hf with ⟨u, hu⟩; rcases hg with ⟨v, hv⟩
    refine ⟨q45 u v, fun n U x => ?_⟩
    change ((G.obj (n + (m + 1))).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x) = _
    rw [hu n U x, hv n U x]; exact (q50 u v n U x).symm

private theorem q60 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f : HomCochain F G p} (hf : IsHomCoboundary f) :
    IsHomCoboundary (q46 f) := by
  cases p with
  | zero =>
    rcases hf with ⟨u, hu⟩
    refine ⟨q49 u, fun n U x => ?_⟩
    change ((G.obj (n + 0)).sec U).neg (((f.comp n).app U).toFun x) = _
    rw [hu n U x]; exact (q55 u n U x).symm
  | succ m =>
    rcases hf with ⟨u, hu⟩
    refine ⟨q46 u, fun n U x => ?_⟩
    change ((G.obj (n + (m + 1))).sec U).neg (((f.comp n).app U).toFun x) = _
    rw [hu n U x]; exact (q51 u n U x).symm

private theorem q61 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (h : HomEq f g) : HomCohom f g :=
  q58 (subHomCochain f g) (fun n U x => by
    change ((G.obj (n + p)).sec U).sub (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x) = _
    rw [h n U x]; exact q4 _ _)

private theorem q62 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (h : HomCohom f g) : HomCohom g f :=
  q57 (fun n U _ => q14 ((G.obj (n + p)).sec U) _ _) (q60 h)

private theorem q63 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g h : HomCochain F G p} (hfg : HomCohom f g) (hgh : HomCohom g h) :
    HomCohom f h :=
  q57 (fun n U _ => q13 ((G.obj (n + p)).sec U) _ _ _)
    (q59 hfg hgh)

private theorem q64 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (hf : IsHomCocycle f) (hg : IsHomCocycle g) :
    IsHomCocycle (subHomCochain f g) := fun n U x => by
  rw [q52 f g n U x]
  change ((G.obj (n + (p + 1))).sec U).sub (((homDiff f).comp n).app U |>.toFun x)
      (((homDiff g).comp n).app U |>.toFun x) = _
  rw [hf n U x, hg n U x, q4]

private theorem q65 {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {p : Nat} {s t : GlobalSec (F.obj p)} (h : ∀ U, s.val U = t.val U)
    (hs : IsGlobalCoboundary F s) : IsGlobalCoboundary F t := by
  cases p with
  | zero => intro U; rw [← h U]; exact hs U
  | succ m => rcases hs with ⟨u, hu⟩; exact ⟨u, fun U => (h U).symm.trans (hu U)⟩

/-! ### `preComp`, `postComp`, and `evalAtOne` compatibility -/

private theorem q66 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap G H) {p : Nat} (f : HomCochain F G p) :
    HomEq (homDiff (postComp q f)) (postComp q (homDiff f)) := fun n U x => by
  change ((H.obj (n + (p + 1))).sec U).sub
      (((H.d (n + p)).app U).toFun (((q.map (n + p)).app U).toFun (((f.comp n).app U).toFun x)))
      (signSmul ((H.obj (n + (p + 1))).sec U) p
        (pshCast H (by omega : n + 1 + p = n + (p + 1)) U
          (((q.map (n + 1 + p)).app U).toFun (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) =
    ((q.map (n + (p + 1))).app U).toFun
      (((G.obj (n + (p + 1))).sec U).sub
        (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
        (signSmul ((G.obj (n + (p + 1))).sec U) p
          (pshCast G (by omega : n + 1 + p = n + (p + 1)) U
            (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))
  rw [q17, q25, q38 q (by omega : n + 1 + p = n + (p + 1))]
  have hqc : ((H.d (n + p)).app U).toFun (((q.map (n + p)).app U).toFun (((f.comp n).app U).toFun x)) =
      ((q.map (n + (p + 1))).app U).toFun (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x)) :=
    q.comm (n + p) U (((f.comp n).app U).toFun x)
  rw [hqc]

private theorem q67 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap F G) {p : Nat} (g : HomCochain G H p) :
    HomEq (homDiff (preComp q g)) (preComp q (homDiff g)) := fun n U x => by
  change ((H.obj (n + (p + 1))).sec U).sub
      (((H.d (n + p)).app U).toFun (((g.comp n).app U).toFun (((q.map n).app U).toFun x)))
      (signSmul ((H.obj (n + (p + 1))).sec U) p
        (pshCast H (by omega : n + 1 + p = n + (p + 1)) U
          (((g.comp (n + 1)).app U).toFun (((q.map (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) =
    ((H.obj (n + (p + 1))).sec U).sub
      (((H.d (n + p)).app U).toFun (((g.comp n).app U).toFun (((q.map n).app U).toFun x)))
      (signSmul ((H.obj (n + (p + 1))).sec U) p
        (pshCast H (by omega : n + 1 + p = n + (p + 1)) U
          (((g.comp (n + 1)).app U).toFun (((G.d n).app U).toFun (((q.map n).app U).toFun x)))))
  rw [← q.comm n U x]

private theorem q68 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap G H) {p : Nat} {f : HomCochain F G p} (hf : IsHomCocycle f) :
    IsHomCocycle (postComp q f) := fun n U x => by
  rw [q66 q f n U x]
  change ((q.map (n + (p + 1))).app U).toFun (((homDiff f).comp n).app U |>.toFun x) = _
  rw [hf n U x, q15]

private theorem q69 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap F G) {p : Nat} {g : HomCochain G H p} (hg : IsHomCocycle g) :
    IsHomCocycle (preComp q g) := fun n U x => by
  rw [q67 q g n U x]
  exact hg n U (((q.map n).app U).toFun x)

private theorem q70 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap F G) {p : Nat} (g1 g2 : HomCochain G H p) :
    HomEq (preComp q (subHomCochain g1 g2)) (subHomCochain (preComp q g1) (preComp q g2)) :=
  fun _ _ _ => rfl

private theorem q71 {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} (f : HomCochain A.cpx I p) (U : C.Obj) :
    (evalAtOne A I (homDiff f)).val U = (globalDiff I p (evalAtOne A I f)).val U := by
  change pshCast I (by omega : 0 + (p + 1) = p + 1) U
      (((I.obj (0 + (p + 1))).sec U).sub
        (((I.d (0 + p)).app U).toFun (((f.comp 0).app U).toFun (A.unit.val U)))
        (signSmul ((I.obj (0 + (p + 1))).sec U) p
          (pshCast I (by omega : 0 + 1 + p = 0 + (p + 1)) U
            (((f.comp 1).app U).toFun (((A.cpx.d 0).app U).toFun (A.unit.val U)))))) =
    ((I.d p).app U).toFun (pshCast I (by omega : 0 + p = p) U (((f.comp 0).app U).toFun (A.unit.val U)))
  rw [A.d_unit U, q15, q32, q20, q7,
      q37 I (by omega : 0 + p = p) U]

private theorem q72 {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    (h : HomNeg1 A.cpx I) (U : C.Obj) :
    (evalAtOne A I (homDiffNeg1 h)).val U = ((I.obj 0).sec U).zero := by
  change ((h.comp 0).app U).toFun (((A.cpx.d 0).app U).toFun (A.unit.val U)) = _
  rw [A.d_unit U, q15]

private theorem q73 {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} (f g : HomCochain A.cpx I p) (U : C.Obj) :
    (evalAtOne A I (subHomCochain f g)).val U =
      (subGlobalSec (evalAtOne A I f) (evalAtOne A I g)).val U := by
  change pshCast I (by omega : 0 + p = p) U
      (((I.obj (0 + p)).sec U).sub (((f.comp 0).app U).toFun (A.unit.val U))
        (((g.comp 0).app U).toFun (A.unit.val U))) = _
  exact q35 I (by omega : 0 + p = p) U _ _

private theorem q74 {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} {f : HomCochain A.cpx I p} (hf : IsHomCocycle f) :
    IsGlobalCocycle I (evalAtOne A I f) := fun U => by
  rw [← q71 A I f U]
  change pshCast I (by omega : 0 + (p + 1) = p + 1) U
      (((homDiff f).comp 0).app U |>.toFun (A.unit.val U)) = _
  rw [hf 0 U (A.unit.val U), q32]

private theorem q75 {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} {f : HomCochain A.cpx I p} (hf : IsHomCoboundary f) :
    IsGlobalCoboundary I (evalAtOne A I f) := by
  cases p with
  | zero =>
    rcases hf with ⟨h, hh⟩
    intro U
    change ((f.comp 0).app U).toFun (A.unit.val U) = _
    rw [hh 0 U (A.unit.val U)]
    exact q72 A I h U
  | succ m =>
    rcases hf with ⟨h, hh⟩
    refine ⟨evalAtOne A I h, fun U => ?_⟩
    rw [← q71 A I h U]
    change pshCast I (by omega : 0 + (m + 1) = m + 1) U (((f.comp 0).app U).toFun (A.unit.val U)) =
      pshCast I (by omega : 0 + (m + 1) = m + 1) U (((homDiff h).comp 0).app U |>.toFun (A.unit.val U))
    rw [hh 0 U (A.unit.val U)]

private theorem q76 {K : CRing} {C : SmallCat} {A : PShDGA K C}
    {I : PShComplex K C} (q : PShChainMap A.cpx I) {p : Nat}
    {g : HomCochain I I p} (hg : IsHomCoboundary g) :
    IsGlobalCoboundary I (evalAtQOne q g) := by
  apply q75 A I
  cases p with
  | zero =>
    rcases hg with ⟨h, hh⟩
    refine ⟨{ comp := fun n => compPShHom (h.comp n) (q.map (n + 1)) }, fun n U x => ?_⟩
    change ((g.comp n).app U).toFun (((q.map n).app U).toFun x) = _
    rw [hh n U (((q.map n).app U).toFun x)]
    cases n with
    | zero =>
      change ((h.comp 0).app U).toFun (((I.d 0).app U).toFun (((q.map 0).app U).toFun x)) =
        ((h.comp 0).app U).toFun (((q.map 1).app U).toFun (((A.cpx.d 0).app U).toFun x))
      rw [q.comm 0 U x]
    | succ m =>
      change ((I.obj (m + 1)).sec U).add
          (((I.d m).app U).toFun (((h.comp m).app U).toFun (((q.map (m + 1)).app U).toFun x)))
          (((h.comp (m + 1)).app U).toFun (((I.d (m + 1)).app U).toFun (((q.map (m + 1)).app U).toFun x))) =
        ((I.obj (m + 1)).sec U).add
          (((I.d m).app U).toFun (((h.comp m).app U).toFun (((q.map (m + 1)).app U).toFun x)))
          (((h.comp (m + 1)).app U).toFun (((q.map (m + 2)).app U).toFun (((A.cpx.d (m + 1)).app U).toFun x)))
      rw [q.comm (m + 1) U x]
  | succ m =>
    rcases hg with ⟨h, hh⟩
    refine ⟨preComp q h, fun n U x => ?_⟩
    rw [q67 q h n U x]
    exact hh n U (((q.map n).app U).toFun x)

/-! ### Yoneda composition Leibniz rule and coboundary absorption -/

private theorem q77 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} (f : HomCochain G H p) (g : HomCochain F G q) :
    HomEq (homDiff (homComp f g))
      (q45
        (q41 (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g))
        (q47 p (@homComp K C F G H p (q + 1) f (homDiff g)))) := fun n U x => by
  let M := (H.obj (n + (p + q + 1))).sec U
  let t1 : M.Carrier :=
    pshCast H (by omega : n + q + p + 1 = n + (p + q + 1)) U
      (((H.d (n + q + p)).app U).toFun (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x)))
  let t2 : M.Carrier :=
    signSmul M p (pshCast H (by omega : n + q + 1 + p = n + (p + q + 1)) U
      (((f.comp (n + q + 1)).app U).toFun (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))))
  let t3 : M.Carrier :=
    signSmul M (p + q) (pshCast H (by omega : n + 1 + q + p = n + (p + q + 1)) U
      (((f.comp (n + 1 + q)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))
  have hlhs : (((homDiff (homComp f g)).comp n).app U).toFun x = M.sub t1 t3 := by
    change M.sub
        (((H.d (n + (p + q))).app U).toFun
          (((pshCastHom H (by omega : n + q + p = n + (p + q))).app U).toFun
            (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x))))
        (signSmul M (p + q) (pshCast H (by omega : n + 1 + (p + q) = n + (p + q + 1)) U
          (((pshCastHom H (by omega : n + 1 + q + p = n + 1 + (p + q))).app U).toFun
            (((f.comp (n + 1 + q)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))) = _
    rw [q31, q37 H (by omega : n + q + p = n + (p + q)),
        q31, q30]
  have hr1 : (((q41 (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g)).comp n).app U).toFun x =
      M.sub t1 t2 := by
    rw [q42]
    change pshCast H (by omega : n + (p + 1 + q) = n + (p + q + 1)) U
        (((pshCastHom H (by omega : n + q + (p + 1) = n + (p + 1 + q))).app U).toFun
          (((H.obj (n + q + (p + 1))).sec U).sub
            (((H.d (n + q + p)).app U).toFun (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x)))
            (signSmul ((H.obj (n + q + (p + 1))).sec U) p
              (pshCast H (by omega : n + q + 1 + p = n + q + (p + 1)) U
                (((f.comp (n + q + 1)).app U).toFun (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))))))) = _
    rw [q31, q30, q35, q36, q30]
  have hr2 : (((q47 p (homComp f (homDiff g))).comp n).app U).toFun x = M.sub t2 t3 := by
    change signSmul M p
        (((pshCastHom H (by omega : n + (q + 1) + p = n + (p + (q + 1)))).app U).toFun
          (((f.comp (n + (q + 1))).app U).toFun
            (((G.obj (n + (q + 1))).sec U).sub
              (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))
              (signSmul ((G.obj (n + (q + 1))).sec U) q
                (pshCast G (by omega : n + 1 + q = n + (q + 1)) U
                  (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))) = _
    rw [q17, q25, q39 f (by omega : n + 1 + q = n + (q + 1)),
        q31, q35, q36, q30]
    change signSmul M p (M.sub
      (pshCast H (by omega : n + q + 1 + p = n + (p + q + 1)) U
        (((f.comp (n + (q + 1))).app U).toFun (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))))
      (signSmul M q
        (pshCast H (by omega : n + 1 + q + p = n + (p + q + 1)) U
          (((f.comp (n + 1 + q)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))) = M.sub t2 t3
    rw [q23, ← q28]
    rfl
  change (((homDiff (homComp f g)).comp n).app U).toFun x =
    M.add (((q41 (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g)).comp n).app U |>.toFun x)
      (((q47 p (homComp f (homDiff g))).comp n).app U |>.toFun x)
  rw [hlhs, hr1, hr2, q13]

private theorem q78 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} {f : HomCochain G H p} {g : HomCochain F G q}
    (hf : IsHomCocycle f) (hg : IsHomCocycle g) :
    IsHomCocycle (homComp f g) := fun n U x => by
  rw [q77 f g n U x]
  let M := (H.obj (n + (p + q + 1))).sec U
  have h1 : (((q41 (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g)).comp n).app U).toFun x = M.zero := by
    rw [q42]
    change pshCast H (by omega) U (((pshCastHom H (by omega)).app U).toFun
      (((homDiff f).comp (n + q)).app U |>.toFun (((g.comp n).app U).toFun x))) = M.zero
    rw [hf (n + q) U _, q31, q32, q32]
  have h2 : (((q47 p (homComp f (homDiff g))).comp n).app U).toFun x = M.zero := by
    change signSmul M p (((pshCastHom H (by omega)).app U).toFun
      (((f.comp (n + (q + 1))).app U).toFun (((homDiff g).comp n).app U |>.toFun x))) = M.zero
    rw [hg n U x, q15, q31, q32, q20]
  change M.add _ _ = M.zero
  rw [h1, h2, M.zero_add]

private theorem q79 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} {f : HomCochain G H p} {g : HomCochain F G q}
    (hf : IsHomCocycle f) (hg : IsHomCoboundary g) :
    IsHomCoboundary (homComp f g) := by
  cases q with
  | zero =>
    rcases hg with ⟨t, ht⟩
    cases p with
    | zero =>
      refine ⟨{ comp := fun n => compPShHom (f.comp n) (t.comp n) }, fun n U x => ?_⟩
      change ((f.comp n).app U).toFun (((g.comp n).app U).toFun x) = _
      rw [ht n U x]
      cases n with
      | zero => rfl
      | succ m =>
        change ((f.comp (m + 1)).app U).toFun (((G.obj (m + 1)).sec U).add
            (((G.d m).app U).toFun (((t.comp m).app U).toFun x))
            (((t.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))) =
          ((H.obj (m + 1)).sec U).add
            (((H.d m).app U).toFun (((f.comp m).app U).toFun (((t.comp m).app U).toFun x)))
            (((f.comp (m + 1)).app U).toFun (((t.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x)))
        rw [((f.comp (m + 1)).app U).map_add]
        have hfc := q12 ((H.obj (m + 1)).sec U) _ _ (hf m U (((t.comp m).app U).toFun x))
        change ((H.d m).app U).toFun (((f.comp m).app U).toFun (((t.comp m).app U).toFun x)) =
          ((f.comp (m + 1)).app U).toFun (((G.d m).app U).toFun (((t.comp m).app U).toFun x)) at hfc
        rw [hfc]
    | succ m =>
      let u : HomCochain F H m :=
        { comp := fun n => match n with
            | 0 => (q43 F H m).comp 0
            | k + 1 =>
              { app := fun U =>
                  { toFun := fun x =>
                      signSmul ((H.obj (k + 1 + m)).sec U) (m + 1)
                        (pshCast H (by omega : k + (m + 1) = k + 1 + m) U
                          (((f.comp k).app U).toFun (((t.comp k).app U).toFun x)))
                    map_add := fun x y => by
                      rw [((t.comp k).app U).map_add, ((f.comp k).app U).map_add, q33, q21]
                    map_smul := fun c x => by
                      rw [((t.comp k).app U).map_smul, ((f.comp k).app U).map_smul,
                          show ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : ((H.obj m1).sec U).Carrier),
                            pshCast H hm U (((H.obj m1).sec U).smul c z) = ((H.obj m2).sec U).smul c (pshCast H hm U z) by
                            intro m1 m2 hm; subst hm; intro z; rfl,
                          q24] }
                naturality := fun {U V} v x => by
                  have hcn : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : ((H.obj m1).sec U).Carrier),
                      ((H.obj m2).res v).toFun (pshCast H hm U z) = pshCast H hm V (((H.obj m1).res v).toFun z) := by
                    intro m1 m2 hm; subst hm; intro z; rfl
                  rw [q25, hcn, (f.comp k).naturality v, (t.comp k).naturality v] } }
      refine ⟨u, fun n U x => ?_⟩
      change ((f.comp n).app U).toFun (((g.comp n).app U).toFun x) = _
      rw [ht n U x]
      cases n with
      | zero =>
        let M := (H.obj (0 + m + 1)).sec U
        change ((f.comp 0).app U).toFun (((t.comp 0).app U).toFun (((F.d 0).app U).toFun x)) =
          M.sub (((H.d (0 + m)).app U).toFun ((H.obj (0 + m)).sec U).zero)
            (signSmul M m
              (pshCast H (by omega : 0 + 1 + m = 0 + m + 1) U
                (signSmul ((H.obj (0 + 1 + m)).sec U) (m + 1)
                  (pshCast H (by omega : 0 + m + 1 = 0 + 1 + m) U
                    (((f.comp 0).app U).toFun (((t.comp 0).app U).toFun (((F.d 0).app U).toFun x)))))))
        rw [q15, q36, q30, q29,
            q26, q22, q27]
        dsimp only [KMod.sub]
        rw [q8, M.zero_add]
      | succ k =>
        let M := (H.obj (k + 1 + m + 1)).sec U
        change ((f.comp (k + 1)).app U).toFun (((G.obj (k + 1)).sec U).add
            (((G.d k).app U).toFun (((t.comp k).app U).toFun x))
            (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x))) =
          M.sub
            (((H.d (k + 1 + m)).app U).toFun
              (signSmul ((H.obj (k + 1 + m)).sec U) (m + 1)
                (pshCast H (by omega : k + (m + 1) = k + 1 + m) U
                  (((f.comp k).app U).toFun (((t.comp k).app U).toFun x)))))
            (signSmul M m
              (pshCast H (by omega : k + 2 + m = k + 1 + m + 1) U
                (signSmul ((H.obj (k + 2 + m)).sec U) (m + 1)
                  (pshCast H (by omega : k + 1 + m + 1 = k + 2 + m) U
                    (((f.comp (k + 1)).app U).toFun (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x)))))))
        rw [((f.comp (k + 1)).app U).map_add, q25,
            q37 H (by omega : k + (m + 1) = k + 1 + m),
            q36, q30, q29]
        change M.add _ _ = M.sub
          (signSmul M (m + 1) (pshCast H (by omega : k + (m + 1) + 1 = k + 1 + m + 1) U
            (((H.d (k + (m + 1))).app U).toFun (((f.comp k).app U).toFun (((t.comp k).app U).toFun x)))))
          (signSmul M m (signSmul M (m + 1)
            (((f.comp (k + 1)).app U).toFun (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x)))))
        rw [q26 M m (((f.comp (k + 1)).app U).toFun (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x))),
            q22 M m, q27 M m]
        dsimp only [KMod.sub]
        rw [q8]
        have hfc := q12 ((H.obj (k + (m + 2))).sec U) _ _ (hf k U (((t.comp k).app U).toFun x))
        have hfc' := congrArg (fun z => signSmul M (m + 1) (pshCast H (by omega : k + (m + 2) = k + 1 + m + 1) U z)) hfc
        rw [q36, q30, q29, q27] at hfc'
        rw [hfc']
  | succ q' =>
    rcases hg with ⟨t, ht⟩
    refine ⟨q47 p (homComp f t), fun n U x => ?_⟩
    rw [q53 p (homComp f t) n U x]
    change (((q41 (by omega : p + (q' + 1) = p + q' + 1) (homComp f g)).comp n).app U).toFun x =
      signSmul ((H.obj (n + (p + q' + 1))).sec U) p (((homDiff (homComp f t)).comp n).app U |>.toFun x)
    rw [q77 f t n U x]
    let M := (H.obj (n + (p + (q' + 1)))).sec U
    have h1 : (((q41 (by omega : p + 1 + q' = p + q' + 1) (homComp (homDiff f) t)).comp n).app U).toFun x = M.zero := by
      rw [q42]
      change pshCast H (by omega) U (((pshCastHom H (by omega)).app U).toFun
        (((homDiff f).comp (n + q')).app U |>.toFun (((t.comp n).app U).toFun x))) = M.zero
      rw [hf (n + q') U _, q31, q32, q32]
    change (((pshCastHom H (by omega)).app U).toFun
        (((f.comp (n + (q' + 1))).app U).toFun (((g.comp n).app U).toFun x))) =
      signSmul M p (M.add _ (signSmul M p (((homComp f (homDiff t)).comp n).app U |>.toFun x)))
    rw [h1, M.zero_add, q27, ht n U x]
    rfl

private theorem q80 {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} {f : HomCochain G H p} {g : HomCochain F G q}
    (hf : IsHomCoboundary f) (hg : IsHomCocycle g) :
    IsHomCoboundary (homComp f g) := by
  cases p with
  | zero =>
    rcases hf with ⟨s, hs⟩
    cases q with
    | zero =>
      refine ⟨{ comp := fun n => compPShHom (s.comp n) (g.comp (n + 1)) }, fun n U x => ?_⟩
      change ((f.comp n).app U).toFun (((g.comp n).app U).toFun x) = _
      rw [hs n U (((g.comp n).app U).toFun x)]
      cases n with
      | zero =>
        change ((s.comp 0).app U).toFun (((G.d 0).app U).toFun (((g.comp 0).app U).toFun x)) =
          ((s.comp 0).app U).toFun (((g.comp 1).app U).toFun (((F.d 0).app U).toFun x))
        have hgc := q12 ((G.obj 1).sec U) _ _ (hg 0 U x)
        change ((G.d 0).app U).toFun (((g.comp 0).app U).toFun x) =
          ((g.comp 1).app U).toFun (((F.d 0).app U).toFun x) at hgc
        rw [hgc]
      | succ m =>
        change ((H.obj (m + 1)).sec U).add
            (((H.d m).app U).toFun (((s.comp m).app U).toFun (((g.comp (m + 1)).app U).toFun x)))
            (((s.comp (m + 1)).app U).toFun (((G.d (m + 1)).app U).toFun (((g.comp (m + 1)).app U).toFun x))) =
          ((H.obj (m + 1)).sec U).add
            (((H.d m).app U).toFun (((s.comp m).app U).toFun (((g.comp (m + 1)).app U).toFun x)))
            (((s.comp (m + 1)).app U).toFun (((g.comp (m + 2)).app U).toFun (((F.d (m + 1)).app U).toFun x)))
        have hgc := q12 ((G.obj (m + 2)).sec U) _ _ (hg (m + 1) U x)
        change ((G.d (m + 1)).app U).toFun (((g.comp (m + 1)).app U).toFun x) =
          ((g.comp (m + 2)).app U).toFun (((F.d (m + 1)).app U).toFun x) at hgc
        rw [hgc]
    | succ k =>
      have hzero_add : ∀ (m : Nat) (w : HomCochain F H (0 + m)),
          IsHomCoboundary (q41 (Nat.zero_add m) w) → IsHomCoboundary w := by
        intro m w hw
        have haux : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : HomCochain F H m1),
            IsHomCoboundary (q41 hm z) → IsHomCoboundary z := by
          intro m1 m2 hm; subst hm; intro z hz; exact hz
        exact haux (0 + m) m (Nat.zero_add m) w hw
      apply hzero_add (k + 1) (homComp f g)
      let v : HomCochain F H k :=
        { comp := fun n => compPShHom (s.comp (n + k)) (g.comp n) }
      refine ⟨v, fun n U x => ?_⟩
      rw [q42]
      change pshCast H (by omega : n + (0 + (k + 1)) = n + (k + 1)) U
          (((pshCastHom H (by omega : n + (k + 1) + 0 = n + (0 + (k + 1)))).app U).toFun
            (((f.comp (n + (k + 1))).app U).toFun (((g.comp n).app U).toFun x))) =
        ((H.obj (n + (k + 1))).sec U).sub
          (((H.d (n + k)).app U).toFun (((s.comp (n + k)).app U).toFun (((g.comp n).app U).toFun x)))
          (signSmul ((H.obj (n + (k + 1))).sec U) k
            (pshCast H (by omega : n + 1 + k = n + (k + 1)) U
              (((s.comp (n + 1 + k)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))
      rw [q31, q30, q29, hs (n + (k + 1)) U (((g.comp n).app U).toFun x)]
      have hcast_s : pshCast H (by omega : n + 1 + k = n + (k + 1)) U
          (((s.comp (n + 1 + k)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))) =
        ((s.comp (n + k + 1)).app U).toFun
          (pshCast G (by omega : n + 1 + (k + 1) = n + (k + 1) + 1) U
            (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))) := by
        have haux : ∀ (a b : Nat) (hab : a = b) (z : ((G.obj (a + 1)).sec U).Carrier),
            pshCast H hab U (((s.comp a).app U).toFun z) =
              ((s.comp b).app U).toFun (pshCast G (congrArg (· + 1) hab) U z) := by
          intro a b hab; subst hab; intro z; rfl
        exact haux (n + 1 + k) (n + (k + 1)) (by omega) _
      rw [hcast_s]
      have hgc := q12 ((G.obj (n + (k + 2))).sec U) _ _ (hg n U x)
      have hgc' : ((G.d (n + (k + 1))).app U).toFun (((g.comp n).app U).toFun x) =
          signSmul ((G.obj (n + (k + 2))).sec U) (k + 1)
            (pshCast G (by omega : n + 1 + (k + 1) = n + (k + 2)) U
              (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))) := hgc
      change ((H.obj (n + (k + 1))).sec U).add
          (((H.d (n + k)).app U).toFun (((s.comp (n + k)).app U).toFun (((g.comp n).app U).toFun x)))
          (((s.comp (n + k + 1)).app U).toFun (((G.d (n + (k + 1))).app U).toFun (((g.comp n).app U).toFun x))) = _
      rw [hgc']
      change ((H.obj (n + (k + 1))).sec U).add
          (((H.d (n + k)).app U).toFun (((s.comp (n + k)).app U).toFun (((g.comp n).app U).toFun x)))
          (((s.comp (n + k + 1)).app U).toFun
            (signSmul ((G.obj (n + k + 1 + 1)).sec U) (k + 1)
              (pshCast G (by omega : n + 1 + (k + 1) = n + k + 1 + 1) U
                (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
      rw [q25 ((s.comp (n + k + 1)).app U), q26]
      rfl
  | succ p' =>
    rcases hf with ⟨s, hs⟩
    have hdeg : p' + 1 + q = p' + q + 1 := by omega
    have hcb : IsHomCoboundary (q41 hdeg (homComp f g)) := by
      refine ⟨homComp s g, fun n U x => ?_⟩
      rw [q42, q77 s g n U x]
      let M := (H.obj (n + (p' + q + 1))).sec U
      have h2 : (((q47 p' (homComp s (homDiff g))).comp n).app U).toFun x = M.zero := by
        change signSmul M p' (((pshCastHom H (by omega)).app U).toFun
          (((s.comp (n + (q + 1))).app U).toFun (((homDiff g).comp n).app U |>.toFun x))) = M.zero
        rw [hg n U x, q15, q31, q32, q20]
      change pshCast H (by omega) U (((pshCastHom H (by omega)).app U).toFun
          (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x))) =
        M.add (((q41 (by omega : p' + 1 + q = p' + q + 1) (homComp (homDiff s) g)).comp n).app U |>.toFun x) _
      rw [h2, q0, q42, hs (n + q) U (((g.comp n).app U).toFun x)]
      rfl
    have hback : ∀ (m1 m2 : Nat) (hm : m1 = m2) (w : HomCochain F H m1),
        IsHomCoboundary (q41 hm w) → IsHomCoboundary w := by
      intro m1 m2 hm; subst hm; intro w hw; exact hw
    exact hback (p' + 1 + q) (p' + q + 1) hdeg (homComp f g) hcb

/-! ## Section 2: Part 1 — Strict DGA morphism `Φ : Γ(A) → End*(A)` and retraction `ev_1` -/

private theorem q81 {K : CRing} {C : SmallCat} (A : PShDGA K C) :
    HomEq (leftMulMap A A.unit) (idHomCochain A.cpx) := fun n U x =>
  A.one_mul n U x

private theorem q82 {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p q : Nat) (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj q)) :
    HomEq (leftMulMap A (dgaCup A a b)) (homComp (leftMulMap A a) (leftMulMap A b)) := fun n U x => by
  change pshCast A.cpx (by omega : p + q + n = n + (p + q)) U (A.mul (p + q) n U (A.mul p q U (a.val U) (b.val U)) x) =
    ((pshCastHom A.cpx (by omega : n + q + p = n + (p + q))).app U).toFun
      (pshCast A.cpx (by omega : p + (n + q) = n + q + p) U
        (A.mul p (n + q) U (a.val U) (pshCast A.cpx (by omega : q + n = n + q) U (A.mul q n U (b.val U) x))))
  rw [q31, q30, q40 A p (by omega : q + n = n + q),
      q30, ← A.mul_assoc p q n U (a.val U) (b.val U) x, q30]

private theorem q83 {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) :
    HomEq (homDiff (leftMulMap A a)) (leftMulMap A (globalDiff A.cpx p a)) := fun n U x => by
  let M := (A.cpx.obj (n + p + 1)).sec U
  change M.sub
      (((A.cpx.d (n + p)).app U).toFun (pshCast A.cpx (by omega : p + n = n + p) U (A.mul p n U (a.val U) x)))
      (signSmul M p (pshCast A.cpx (by omega : n + 1 + p = n + (p + 1)) U
        (pshCast A.cpx (by omega : p + (n + 1) = n + 1 + p) U (A.mul p (n + 1) U (a.val U) (((A.cpx.d n).app U).toFun x))))) =
    pshCast A.cpx (by omega : p + 1 + n = n + (p + 1)) U (A.mul (p + 1) n U (((A.cpx.d p).app U).toFun (a.val U)) x)
  rw [q37 A.cpx (by omega : p + n = n + p), A.leibniz p n U (a.val U) x,
      q33, q30, q36, q30]
  dsimp only [KMod.sub]
  rw [M.add_assoc, q3, q0]

private theorem q84 {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj) :
    (evalAtOne A A.cpx (leftMulMap A a)).val U = a.val U := by
  change pshCast A.cpx (by omega : 0 + p = p) U
      (pshCast A.cpx (by omega : p + 0 = 0 + p) U (A.mul p 0 U (a.val U) (A.unit.val U))) = a.val U
  rw [q30, q29, A.mul_one p U (a.val U)]

/-! ## Section 3: Part 2 — Strict DGA quasi-isomorphism `Φ_I : Γ(A) → End*(I)` -/

private theorem q85 {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A) :
    HomEq (leftMulModMap I A.unit) (idHomCochain I.cpx) := fun n U x =>
  I.one_act n U x

private theorem q86 {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    (p q : Nat) (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj q)) :
    HomEq (leftMulModMap I (dgaCup A a b)) (homComp (leftMulModMap I a) (leftMulModMap I b)) := fun n U x => by
  change I.act (p + q) n U (A.mul p q U (a.val U) (b.val U)) x =
    ((pshCastHom I.cpx (by omega : n + q + p = n + (p + q))).app U).toFun
      (I.act p (n + q) U (a.val U) (I.act q n U (b.val U) x))
  rw [q31, I.act_assoc p q n U (a.val U) (b.val U) x]

private theorem q87 {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) :
    HomEq (homDiff (leftMulModMap I a)) (leftMulModMap I (globalDiff A.cpx p a)) := fun n U x => by
  let M := (I.cpx.obj (n + p + 1)).sec U
  change M.sub
      (((I.cpx.d (n + p)).app U).toFun (I.act p n U (a.val U) x))
      (signSmul M p (pshCast I.cpx (by omega : n + 1 + p = n + (p + 1)) U
        (I.act p (n + 1) U (a.val U) (((I.cpx.d n).app U).toFun x)))) =
    I.act (p + 1) n U (((A.cpx.d p).app U).toFun (a.val U)) x
  rw [I.act_leibniz p n U (a.val U) x]
  dsimp only [KMod.sub]
  rw [M.add_assoc, q3, q0]

private theorem q88 {K : CRing} {C : SmallCat} {A : PShDGA K C}
    (I : PShDGMod A) (q : PShDGModMap A I)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj) :
    (evalAtQOne q.chain (leftMulModMap I a)).val U = (globalMap q.chain p a).val U := by
  change pshCast I.cpx (by omega : 0 + p = p) U
      (I.act p 0 U (a.val U) (((q.chain.map 0).app U).toFun (A.unit.val U))) =
    ((q.chain.map p).app U).toFun (a.val U)
  rw [← q.map_act p 0 U (a.val U) (A.unit.val U), ← q38 q.chain (by omega : 0 + p = p),
      q30, q29, A.mul_one p U (a.val U)]

private theorem q89 {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    {p : Nat} {a : GlobalSec (A.cpx.obj p)} (ha : IsGlobalCocycle A.cpx a) :
    IsHomCocycle (leftMulModMap I a) := fun n U x => by
  rw [q87 I p a n U x]
  change I.act (p + 1) n U ((globalDiff A.cpx p a).val U) x = ((I.cpx.obj (n + (p + 1))).sec U).zero
  rw [ha U]
  have h0 : I.act (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x = ((I.cpx.obj (n + (p + 1))).sec U).zero := by
    let M := (I.cpx.obj (n + (p + 1))).sec U
    have h1 := I.act_add_left (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero ((A.cpx.obj (p + 1)).sec U).zero x
    rw [((A.cpx.obj (p + 1)).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (I.act (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  exact h0

private theorem q90 {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    {p : Nat} (a a' : GlobalSec (A.cpx.obj p)) :
    HomEq (subHomCochain (leftMulModMap I a) (leftMulModMap I a'))
      (leftMulModMap I (subGlobalSec a a')) := fun n U x => by
  let M := (I.cpx.obj (n + p)).sec U
  have hneg : I.act p n U (((A.cpx.obj p).sec U).neg (a'.val U)) x = M.neg (I.act p n U (a'.val U) x) := by
    apply q5
    rw [← I.act_add_left, ((A.cpx.obj p).sec U).add_left_neg]
    have h1 := I.act_add_left p n U ((A.cpx.obj p).sec U).zero ((A.cpx.obj p).sec U).zero x
    rw [((A.cpx.obj p).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (I.act p n U ((A.cpx.obj p).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  change M.sub (I.act p n U (a.val U) x) (I.act p n U (a'.val U) x) =
    I.act p n U (((A.cpx.obj p).sec U).sub (a.val U) (a'.val U)) x
  dsimp only [KMod.sub]
  rw [I.act_add_left, hneg]

private theorem q91 {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    {p : Nat} {a a' : GlobalSec (A.cpx.obj p)} (h : GlobalCohom A.cpx a a') :
    HomCohom (leftMulModMap I a) (leftMulModMap I a') := by
  apply q57 (fun n U x => (q90 I a a' n U x).symm)
  cases p with
  | zero =>
    apply q58
    intro n U x
    change I.act 0 n U ((subGlobalSec a a').val U) x = ((I.cpx.obj (n + 0)).sec U).zero
    rw [h U]
    let M := (I.cpx.obj (n + 0)).sec U
    have h1 := I.act_add_left 0 n U ((A.cpx.obj 0).sec U).zero ((A.cpx.obj 0).sec U).zero x
    rw [((A.cpx.obj 0).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (I.act 0 n U ((A.cpx.obj 0).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  | succ m =>
    rcases h with ⟨u, hu⟩
    refine ⟨leftMulModMap I u, fun n U x => ?_⟩
    rw [q87 I m u n U x]
    change I.act (m + 1) n U ((subGlobalSec a a').val U) x = I.act (m + 1) n U ((globalDiff A.cpx m u).val U) x
    rw [hu U]

/-! ## Section 4: Part 3 — General injective-resolution zig-zag (Yoneda = Cup) -/

private theorem q92 {K : CRing} {C : SmallCat} (A : PShDGA K C)
    {p : Nat} {a : GlobalSec (A.cpx.obj p)} (ha : IsGlobalCocycle A.cpx a) :
    IsHomCocycle (leftMulMap A a) := fun n U x => by
  rw [q83 A p a n U x]
  change pshCast A.cpx (by omega) U (A.mul (p + 1) n U ((globalDiff A.cpx p a).val U) x) = _
  rw [ha U]
  have h0 : A.mul (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x = ((A.cpx.obj (p + 1 + n)).sec U).zero := by
    let M := (A.cpx.obj (p + 1 + n)).sec U
    have h1 := A.mul_add_left (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero ((A.cpx.obj (p + 1)).sec U).zero x
    rw [((A.cpx.obj (p + 1)).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (A.mul (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  rw [h0, q32]

private theorem q93 {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (I : PShComplex K C) (q : PShChainMap A.cpx I)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj) :
    (evalAtOne A I (postComp q (leftMulMap A a))).val U = (globalMap q p a).val U := by
  change pshCast I (by omega : 0 + p = p) U
      (((q.map (0 + p)).app U).toFun (pshCast A.cpx (by omega : p + 0 = 0 + p) U (A.mul p 0 U (a.val U) (A.unit.val U)))) =
    ((q.map p).app U).toFun (a.val U)
  rw [← q38 q (by omega : 0 + p = p), q30, q29, A.mul_one p U (a.val U)]

private theorem q94 {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (I : PShComplex K C) (q : PShChainMap A.cpx I)
    {p r : Nat} {a : GlobalSec (A.cpx.obj p)} {b : GlobalSec (A.cpx.obj r)}
    {g : HomCochain I I p} {h : HomCochain I I r}
    (_ha : IsGlobalCocycle A.cpx a) (hb : IsGlobalCocycle A.cpx b)
    (hg : IsHomCocycle g) (hh : IsHomCocycle h)
    (hga : HomCohom (preComp q g) (postComp q (leftMulMap A a)))
    (hhb : HomCohom (preComp q h) (postComp q (leftMulMap A b))) :
    IsHomCocycle (homComp g h) ∧
    HomCohom (preComp q (homComp g h)) (postComp q (leftMulMap A (dgaCup A a b))) := by
  refine ⟨q78 hg hh, ?_⟩
  let f1 := homComp g (subHomCochain (preComp q h) (postComp q (leftMulMap A b)))
  let f2 := homComp (subHomCochain (preComp q g) (postComp q (leftMulMap A a))) (leftMulMap A b)
  have hf1 : IsHomCoboundary f1 := q79 hg hhb
  have hf2 : IsHomCoboundary f2 := q80 hga (q92 A hb)
  apply q57 _ (q59 hf1 hf2)
  intro n U x
  let M := (I.obj (n + (p + r))).sec U
  have h1 : (((f1.comp n).app U).toFun x) =
      M.sub
        (((preComp q (homComp g h)).comp n).app U |>.toFun x)
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
          (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) := by
    change ((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
        (((g.comp (n + r)).app U).toFun
          (((I.obj (n + r)).sec U).sub
            (((h.comp n).app U).toFun (((q.map n).app U).toFun x))
            (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) = _
    rw [q17, q31, q35]
    change M.sub
      (pshCast I (by omega : n + r + p = n + (p + r)) U (((g.comp (n + r)).app U).toFun (((h.comp n).app U).toFun (((q.map n).app U).toFun x))))
      (pshCast I (by omega : n + r + p = n + (p + r)) U (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) =
      M.sub
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun (((g.comp (n + r)).app U).toFun (((h.comp n).app U).toFun (((q.map n).app U).toFun x))))
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
    rw [q31, q31]
  have h2 : (((f2.comp n).app U).toFun x) =
      M.sub
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
          (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
        (((postComp q (leftMulMap A (dgaCup A a b))).comp n).app U |>.toFun x) := by
    change ((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
        (((I.obj (n + r + p)).sec U).sub
          (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))
          (((q.map (n + r + p)).app U).toFun (((leftMulMap A a).comp (n + r)).app U |>.toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) = _
    rw [q31, q35, ← q38 q (by omega : n + r + p = n + (p + r)),
        ← q31 A.cpx (by omega : n + r + p = n + (p + r))]
    have hcup := q82 A p r a b n U x
    change M.sub
      (pshCast I (by omega : n + r + p = n + (p + r)) U (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
      (((q.map (n + (p + r))).app U).toFun (((homComp (leftMulMap A a) (leftMulMap A b)).comp n).app U |>.toFun x)) =
      M.sub
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
        (((q.map (n + (p + r))).app U).toFun (((leftMulMap A (dgaCup A a b)).comp n).app U |>.toFun x))
    rw [q31, ← hcup]
  change M.add (((f1.comp n).app U).toFun x) (((f2.comp n).app U).toFun x) =
    M.sub (((preComp q (homComp g h)).comp n).app U |>.toFun x)
      (((postComp q (leftMulMap A (dgaCup A a b))).comp n).app U |>.toFun x)
  rw [h1, h2, q13]

/-! ## Section 5: Part 4 — Coupled positive (`(q95^{C_2})*` on `BC_2`) and negative (`Λ*(x)` on `1`) witnesses -/

private abbrev q95 : CRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- The 1-object groupoid `BC_2` (`Hom = Bool`, `id = false`, `comp = xor`). -/
private abbrev q96 : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp g f := xor g f
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  comp_assoc := by intro _ _ _ _ h g f; cases h <;> cases g <;> cases f <;> rfl

private abbrev q97 : KMod q95 where
  Carrier := Bool × Bool
  zero := (false, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg x := x
  smul c x := (and c x.1, and c x.2)
  add_assoc := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_add := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  add_comm := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_left_neg := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  one_smul := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_smul := by intro c1 c2 ⟨a1,a2⟩; cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> rfl
  smul_add := by intro c ⟨a1,a2⟩ ⟨b1,b2⟩; cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_smul := by intro c1 c2 ⟨a1,a2⟩; cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> rfl

private abbrev q98 : PSh q95 q96 where
  sec _ := q97
  res g :=
    { toFun := fun x => if g then (x.2, x.1) else x
      map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases g <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      map_smul := by intro c ⟨a1,a2⟩; cases g <;> cases c <;> cases a1 <;> cases a2 <;> rfl }
  res_id := fun _ _ => rfl
  res_comp := by intro _ _ _ g f ⟨a1,a2⟩; cases g <;> cases f <;> cases a1 <;> cases a2 <;> rfl

private abbrev q99 : PShComplex q95 q96 where
  obj _ := q98
  d _ :=
    { app := fun _ =>
        { toFun := fun x => (xor x.1 x.2, xor x.1 x.2)
          map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
          map_smul := by intro c ⟨a1,a2⟩; cases c <;> cases a1 <;> cases a2 <;> rfl }
      naturality := by intro _ _ g ⟨a1,a2⟩; cases g <;> cases a1 <;> cases a2 <;> rfl }
  d_sq := by intro _ _ ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl

private abbrev q100 : GlobalSec (q99.obj 0) where
  val _ := (true, true)
  compat := by intro _ _ g; cases g <;> rfl

/-- Explicit injective DGA resolution `(q95^{C_2})*` of the constant sheaf `q95` on `BC_2`. -/
private abbrev q101 : PShDGA q95 q96 where
  cpx := q99
  unit := q100
  d_unit := fun _ => rfl
  mul p _ _ u v :=
    if p % 2 = 0 then (and u.1 v.1, and u.2 v.2) else (and u.1 v.2, and u.2 v.1)
  mul_add_left := by
    intro p _ _ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_add_right := by
    intro p _ _ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_smul_left := by
    intro p _ _ c ⟨a1,a2⟩ ⟨b1,b2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_smul_right := by
    intro p _ _ c ⟨a1,a2⟩ ⟨b1,b2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_res := by
    intro p _ _ _ g ⟨a1,a2⟩ ⟨b1,b2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases g <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_assoc := by
    intro p q r _ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
        pshCast q99 hm () z = z := by
      intro m1 m2 hm; subst hm; intro z; rfl
    rw [hcast_id]
    by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
    · have hpq : (p + q) % 2 = 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · have hpq : (p + q) % 2 ≠ 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · have hpq : (p + q) % 2 ≠ 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · have hpq : (p + q) % 2 = 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by
    intro q _ ⟨b1,b2⟩
    have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
        pshCast q99 hm () z = z := by
      intro m1 m2 hm; subst hm; intro z; rfl
    rw [hcast_id]
    cases b1 <;> cases b2 <;> rfl
  mul_one := by
    intro p _ ⟨a1,a2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> cases a1 <;> cases a2 <;> rfl
  leibniz := by
    intro p q _ ⟨a1,a2⟩ ⟨b1,b2⟩
    have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
        pshCast q99 hm () z = z := by
      intro m1 m2 hm; subst hm; intro z; rfl
    rw [hcast_id]
    by_cases hp : p % 2 = 0
    · have hp1 : (p + 1) % 2 ≠ 0 := by omega
      dsimp only [signSmul]
      simp only [hp, hp1, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
    · have hp1 : (p + 1) % 2 = 0 := by omega
      dsimp only [signSmul]
      simp only [hp, hp1, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

/-- Helper: every `PShHom q98 q98` is determined by its value on `(true, false)`. -/
private theorem q102 (φ : PShHom q98 q98) (x : Bool × Bool) :
    (φ.app ()).toFun x =
      (xor (and x.1 ((φ.app ()).toFun (true, false)).1) (and x.2 ((φ.app ()).toFun (true, false)).2),
       xor (and x.1 ((φ.app ()).toFun (true, false)).2) (and x.2 ((φ.app ()).toFun (true, false)).1)) := by
  have h0 : (φ.app ()).toFun (false, false) = (false, false) := q15 (φ.app ())
  have hg : (φ.app ()).toFun (false, true) = (((φ.app ()).toFun (true, false)).2, ((φ.app ()).toFun (true, false)).1) := by
    have hn := φ.naturality (U := ()) (V := ()) true (true, false)
    exact hn.symm
  have h11 : (φ.app ()).toFun (true, true) =
      (xor ((φ.app ()).toFun (true, false)).1 ((φ.app ()).toFun (true, false)).2,
       xor ((φ.app ()).toFun (true, false)).2 ((φ.app ()).toFun (true, false)).1) := by
    have ha := (φ.app ()).map_add (true, false) (false, true)
    change (φ.app ()).toFun (true, true) =
      q97.add ((φ.app ()).toFun (true, false)) ((φ.app ()).toFun (false, true)) at ha
    rw [ha, hg]
  rcases x with ⟨x1, x2⟩
  cases x1 <;> cases x2
  · rw [h0]; rfl
  · rw [hg]; cases ((φ.app ()).toFun (true, false)) with | mk v1 v2 => cases v1 <;> cases v2 <;> rfl
  · cases ((φ.app ()).toFun (true, false)) with | mk v1 v2 => cases v1 <;> cases v2 <;> rfl
  · rw [h11]; cases ((φ.app ()).toFun (true, false)) with | mk v1 v2 => cases v1 <;> cases v2 <;> rfl

/-- Convolution endomorphism `E_b : q98 → q98` sending `(true, false)` to `(b, false)`. -/
private def q103 (b : Bool) : PShHom q98 q98 where
  app _ :=
    { toFun := fun x => (and b x.1, and b x.2)
      map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases b <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      map_smul := by intro c ⟨a1,a2⟩; cases b <;> cases c <;> cases a1 <;> cases a2 <;> rfl }
  naturality := by intro _ _ g ⟨a1,a2⟩; cases b <;> cases g <;> cases a1 <;> cases a2 <;> rfl

/-- Inductive scalar sequence `c_n : Bool` defining the null-homotopy of a cocycle `f`
in `End*(q99)` with `f_0(1, 1) = (false, false)`. -/
private def q104 {p : Nat} (f : HomCochain q99 q99 p) : Nat → Bool
  | 0 => false
  | n + 1 => xor (((f.comp n).app ()).toFun (true, false)).1 (q104 f n)

private theorem q105 (p : Nat) (f : HomCochain q99 q99 p)
    (hf : IsHomCocycle f) (hcb : IsGlobalCoboundary q99 (evalAtOne q101 q99 f)) :
    IsHomCoboundary f := by
  have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
      pshCast q99 hm () z = z := by
    intro m1 m2 hm; subst hm; intro z; rfl
  have hf0 : ((f.comp 0).app ()).toFun (true, true) = (false, false) := by
    cases p with
    | zero => exact hcb ()
    | succ m =>
      rcases hcb with ⟨u, hu⟩
      have h1 := hu ()
      have hcomp := u.compat (U := ()) (V := ()) true
      change (((f.comp 0).app ()).toFun (true, true)) =
        (xor (u.val ()).1 (u.val ()).2, xor (u.val ()).1 (u.val ()).2) at h1
      have hinv : (u.val ()).1 = (u.val ()).2 := by
        change ((u.val ()).2, (u.val ()).1) = u.val () at hcomp
        exact (congrArg Prod.fst hcomp).symm
      rw [h1, hinv]; cases (u.val ()).2 <;> rfl
  -- For any `n`, `((f.comp n).app ()).toFun (true, false)` has both coordinates equal to `c_{n+1} ^^ c_n`
  have hinv : ∀ n : Nat,
      ((f.comp n).app ()).toFun (true, false) =
        (xor (q104 f n) (q104 f (n + 1)),
         xor (q104 f n) (q104 f (n + 1))) := by
    intro n
    induction n with
    | zero =>
      have h11 := q102 (f.comp 0) (true, true)
      rw [hf0] at h11
      dsimp only [q104]
      cases hval : ((f.comp 0).app ()).toFun (true, false) with
      | mk v1 v2 =>
        rw [hval] at h11
        cases v1 <;> cases v2 <;> simp_all
    | succ k ih =>
      have hcoc := hf k () (true, false)
      change q97.sub
          (xor (((f.comp k).app ()).toFun (true, false)).1 (((f.comp k).app ()).toFun (true, false)).2,
           xor (((f.comp k).app ()).toFun (true, false)).1 (((f.comp k).app ()).toFun (true, false)).2)
          (signSmul q97 p (pshCast q99 (by omega) () (((f.comp (k + 1)).app ()).toFun (true, true)))) =
        (false, false) at hcoc
      rw [hcast_id] at hcoc
      have hsign_id : ∀ z : Bool × Bool, signSmul q97 p z = z := fun z => by
        dsimp only [signSmul]; split <;> rfl
      rw [hsign_id, ih] at hcoc
      have hfk1 : ((f.comp (k + 1)).app ()).toFun (true, true) = (false, false) := by
        cases hval : ((f.comp (k + 1)).app ()).toFun (true, true) with
        | mk w1 w2 =>
          rw [hval] at hcoc
          cases (q104 f k) <;> cases (q104 f (k + 1)) <;> cases w1 <;> cases w2 <;> simp_all [KMod.sub, q97]
      have h11 := q102 (f.comp (k + 1)) (true, true)
      rw [hfk1] at h11
      dsimp only [q104]
      cases hval : ((f.comp (k + 1)).app ()).toFun (true, false) with
      | mk v1 v2 =>
        rw [hval] at h11
        cases v1 <;> cases v2 <;> cases (q104 f (k + 1)) <;> simp_all
  cases p with
  | zero =>
    refine ⟨{ comp := fun n => q103 (q104 f (n + 1)) }, fun n U x => ?_⟩
    cases U
    rw [q102 (f.comp n) x, hinv n]
    cases n with
    | zero =>
      dsimp only [homDiffNeg1, compPShHom, compKHom, q103, q104, q99, q97]
      rcases x with ⟨x1, x2⟩
      cases x1 <;> cases x2 <;> cases (((f.comp 0).app ()).toFun (true, false)).1 <;> rfl
    | succ k =>
      dsimp only [homDiffNeg1, compPShHom, compKHom, q103, q99, q97]
      rcases x with ⟨x1, x2⟩
      cases x1 <;> cases x2 <;> cases (q104 f (k + 1)) <;> cases (q104 f (k + 2)) <;> rfl
  | succ m =>
    refine ⟨{ comp := fun n => q103 (q104 f n) }, fun n U x => ?_⟩
    cases U
    rw [q102 (f.comp n) x, hinv n]
    change _ = q97.sub _ (signSmul q97 m (pshCast q99 (by omega) () _))
    rw [hcast_id]
    have hsign_id : ∀ z : Bool × Bool, signSmul q97 m z = z := fun z => by
      dsimp only [signSmul]; split <;> rfl
    rw [hsign_id]
    dsimp only [homDiff, q103, q99, q97, KMod.sub]
    rcases x with ⟨x1, x2⟩
    cases x1 <;> cases x2 <;> cases (q104 f n) <;> cases (q104 f (n + 1)) <;> rfl

private theorem q106 : IsEvalQis q101 q99 := by
  refine ⟨q105, fun p t ht => ?_⟩
  refine ⟨leftMulMap q101 t, q92 q101 ht, ?_⟩
  cases p with
  | zero =>
    intro U
    change q97.sub ((evalAtOne q101 q99 (leftMulMap q101 t)).val U) (t.val U) = (false, false)
    rw [q84 q101 0 t U]
    exact q4 q97 (t.val U)
  | succ m =>
    refine ⟨zeroGlobalSec (q99.obj m), fun U => ?_⟩
    change q97.sub ((evalAtOne q101 q99 (leftMulMap q101 t)).val U) (t.val U) =
      ((q99.d m).app U).toFun (false, false)
    rw [q84 q101 (m + 1) t U, q4 q97]
    rfl

private def q107 : GlobalSec (q99.obj 1) where
  val _ := (true, true)
  compat := by intro _ _ g; cases g <;> rfl

private theorem q108 : IsGlobalCocycle q99 q107 := fun _ => rfl

private theorem q109 :
    ¬ IsGlobalCoboundary q99 (dgaCup q101 q107 q107) := by
  rintro ⟨u, hu⟩
  have h1 := hu ()
  have hcomp := u.compat (U := ()) (V := ()) true
  have hinv : (u.val ()).1 = (u.val ()).2 := by
    change ((u.val ()).2, (u.val ()).1) = u.val () at hcomp
    exact (congrArg Prod.fst hcomp).symm
  change (true, true) = (xor (u.val ()).1 (u.val ()).2, xor (u.val ()).1 (u.val ()).2) at h1
  rw [hinv] at h1
  cases h : (u.val ()).2 <;> rw [h] at h1 <;> exact Bool.noConfusion (congrArg Prod.fst h1)

private theorem q110 :
    ¬ IsHomCoboundary (homComp (leftMulMap q101 q107) (leftMulMap q101 q107)) := by
  intro hcb
  apply q109
  have hcup_cb : IsHomCoboundary (leftMulMap q101 (dgaCup q101 q107 q107)) :=
    q57 (fun n U x => (q82 q101 1 1 q107 q107 n U x).symm) hcb
  have hev := q75 q101 q99 hcup_cb
  exact q65 q99
    (fun U => q84 q101 2 (dgaCup q101 q107 q107) U) hev

/-! ### Negative witness: exterior algebra `Λ*(x) = q95[x]/(x^2)` on the point category `1` -/

private abbrev q111 : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def q112 : KMod q95 where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  smul := and
  add_assoc := q95.add_assoc
  zero_add := q95.zero_add
  add_comm := q95.add_comm
  add_left_neg := q95.add_left_neg
  one_smul := q95.one_mul
  mul_smul := q95.mul_assoc
  smul_add := q95.left_distrib
  add_smul := by intro c1 c2 a; cases c1 <;> cases c2 <;> cases a <;> rfl

private def q113 : KMod q95 where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

private def q114 : Nat → KMod q95
  | 0 => q112
  | 1 => q112
  | _ + 2 => q113

private abbrev q115 (n : Nat) : PSh q95 q111 where
  sec _ := q114 n
  res _ := idKHom (q114 n)
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

private abbrev q116 : PShComplex q95 q111 where
  obj := q115
  d n :=
    { app := fun _ =>
        { toFun := fun _ => (q114 (n + 1)).zero
          map_add := fun _ _ => ((q114 (n + 1)).zero_add _).symm
          map_smul := fun c _ => (q18 (q114 (n + 1)) c).symm }
      naturality := fun _ _ => rfl }
  d_sq _ _ _ := rfl

private theorem q117 {m : Nat} (hm : 2 ≤ m) (x y : (q114 m).Carrier) : x = y := by
  match m, hm with
  | _ + 2, _ => rfl

private def q118 : (p q : Nat) → (q114 p).Carrier → (q114 q).Carrier → (q114 (p + q)).Carrier
  | 0, 0, a, b => and a b
  | 0, 1, a, b => and a b
  | 1, 0, a, b => and a b
  | p, q, _, _ => (q114 (p + q)).zero

private abbrev q119 : PShDGA q95 q111 where
  cpx := q116
  unit := { val := fun _ => true, compat := fun _ => rfl }
  d_unit _ := rfl
  mul p q _ := q118 p q
  mul_add_left := by
    intro p q _ a1 a2 b
    match p, q with
    | 0, 0 => cases a1 <;> cases a2 <;> cases b <;> rfl
    | 0, 1 => cases a1 <;> cases a2 <;> cases b <;> rfl
    | 1, 0 => cases a1 <;> cases a2 <;> cases b <;> rfl
    | 0, _ + 2 => exact q117 (by omega) _ _
    | 1, _ + 1 => exact q117 (by omega) _ _
    | _ + 2, _ => exact q117 (by omega) _ _
  mul_add_right := by
    intro p q _ a b1 b2
    match p, q with
    | 0, 0 => cases a <;> cases b1 <;> cases b2 <;> rfl
    | 0, 1 => cases a <;> cases b1 <;> cases b2 <;> rfl
    | 1, 0 => cases a <;> cases b1 <;> cases b2 <;> rfl
    | 0, _ + 2 => exact q117 (by omega) _ _
    | 1, _ + 1 => exact q117 (by omega) _ _
    | _ + 2, _ => exact q117 (by omega) _ _
  mul_smul_left := by
    intro p q _ c a b
    match p, q with
    | 0, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, 1 => cases c <;> cases a <;> cases b <;> rfl
    | 1, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, _ + 2 => exact q117 (by omega) _ _
    | 1, _ + 1 => exact q117 (by omega) _ _
    | _ + 2, _ => exact q117 (by omega) _ _
  mul_smul_right := by
    intro p q _ c a b
    match p, q with
    | 0, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, 1 => cases c <;> cases a <;> cases b <;> rfl
    | 1, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, _ + 2 => exact q117 (by omega) _ _
    | 1, _ + 1 => exact q117 (by omega) _ _
    | _ + 2, _ => exact q117 (by omega) _ _
  mul_res _ _ _ _ _ _ _ := rfl
  mul_assoc := by
    intro p q r _ a b c
    match p, q, r with
    | 0, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
    | 0, 0, 1 => cases a <;> cases b <;> cases c <;> rfl
    | 0, 1, 0 => cases a <;> cases b <;> cases c <;> rfl
    | 1, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
    | 0, 0, _ + 2 => exact q117 (by omega) _ _
    | 0, 1, _ + 1 => exact q117 (by omega) _ _
    | 1, 0, _ + 1 => exact q117 (by omega) _ _
    | 1, 1, _ => exact q117 (by omega) _ _
    | 0, _ + 2, _ => exact q117 (by omega) _ _
    | 1, _ + 2, _ => exact q117 (by omega) _ _
    | _ + 2, _, _ => exact q117 (by omega) _ _
  one_mul := by
    intro q _ b
    match q with
    | 0 => cases b <;> rfl
    | 1 => cases b <;> rfl
    | _ + 2 => exact q117 (by omega) _ _
  mul_one := by
    intro p _ a
    match p with
    | 0 => cases a <;> rfl
    | 1 => cases a <;> rfl
    | _ + 2 => exact q117 (by omega) _ _
  leibniz := by
    intro p q _ a b
    have hl : q118 (p + 1) q (q114 (p + 1)).zero b = (q114 (p + 1 + q)).zero := by
      match p, q with
      | 0, 0 => rfl
      | 0, _ + 1 => exact q117 (by omega) _ _
      | _ + 1, _ => exact q117 (by omega) _ _
    have hr : q118 p (q + 1) a (q114 (q + 1)).zero = (q114 (p + (q + 1))).zero := by
      match p, q with
      | 0, 0 => cases a <;> rfl
      | 0, _ + 1 => exact q117 (by omega) _ _
      | _ + 1, _ => exact q117 (by omega) _ _
    change (q114 (p + q + 1)).zero =
      (q114 (p + q + 1)).add
        (pshCast q116 (by omega) () (q118 (p + 1) q (q114 (p + 1)).zero b))
        (signSmul (q114 (p + q + 1)) p (q118 p (q + 1) a (q114 (q + 1)).zero))
    rw [hl, hr, q32]
    change (q114 (p + q + 1)).zero =
      (q114 (p + q + 1)).add (q114 (p + q + 1)).zero (signSmul (q114 (p + q + 1)) p (q114 (p + q + 1)).zero)
    rw [q20, (q114 (p + q + 1)).zero_add]

/-- Degree-0 endomorphism `e_1 : Λ*(x) → Λ*(x)` projecting onto degree 1 (`1 ↦ 0`, `x ↦ x`). -/
private def q120 : HomCochain q116 q116 0 where
  comp
    | 0 => (q43 q116 q116 0).comp 0
    | 1 => idPShHom (q116.obj 1)
    | n + 2 => (q43 q116 q116 0).comp (n + 2)

private theorem q121 : IsHomCocycle q120 := by
  intro n U x
  cases U
  change (q114 (n + 1)).sub (q114 (n + 1)).zero
      (signSmul (q114 (n + 1)) 0 (pshCast q116 (by omega) () (((q120.comp (n + 1)).app ()).toFun (q114 (n + 1)).zero))) =
    (q114 (n + 1)).zero
  rw [q15, q32, q20, q4]

private theorem q122 :
    IsGlobalCoboundary q116 (evalAtOne q119 q116 q120) := fun _ => rfl

private theorem q123 : ¬ IsHomCoboundary q120 := by
  rintro ⟨h, hh⟩
  have h1 := hh 1 () true
  change true = xor (((q116.d 0).app ()).toFun (((h.comp 0).app ()).toFun true))
      (((h.comp 1).app ()).toFun (((q116.d 1).app ()).toFun true)) at h1
  have h0 : ((h.comp 1).app ()).toFun (q114 2).zero = false := q15 ((h.comp 1).app ())
  change true = xor false (((h.comp 1).app ()).toFun (q114 2).zero) at h1
  rw [h0] at h1
  exact Bool.noConfusion h1

private theorem q124 : ¬ IsEvalQis q119 q116 := fun hq =>
  q123 (hq.1 0 q120 q121 q122)

end OMA.S_mo_379610.Proof

theorem OMA.solution : type_of% @OMA.S_mo_379610.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro K C A
    exact ⟨OMA.S_mo_379610.Proof.q81 A,
           OMA.S_mo_379610.Proof.q82 A,
           OMA.S_mo_379610.Proof.q83 A,
           fun p f U => OMA.S_mo_379610.Proof.q71 A A.cpx f U,
           OMA.S_mo_379610.Proof.q84 A⟩
  · -- Part 2
    intro K C A I q
    refine ⟨OMA.S_mo_379610.Proof.q85 I,
            OMA.S_mo_379610.Proof.q86 I,
            OMA.S_mo_379610.Proof.q87 I,
            OMA.S_mo_379610.Proof.q88 I q, ?_⟩
    intro hq hev
    refine ⟨fun p a ha => OMA.S_mo_379610.Proof.q89 I ha,
            fun p a a' h => OMA.S_mo_379610.Proof.q91 I h, ?_, ?_⟩
    · intro p a ha hcb
      have hev_cb := OMA.S_mo_379610.Proof.q76 q.chain hcb
      have hq_cb := OMA.S_mo_379610.Proof.q65 I.cpx
        (OMA.S_mo_379610.Proof.q88 I q p a) hev_cb
      exact hq.1 p a ha hq_cb
    · intro p g hg
      have hg_ev : OMA.S_mo_379610.IsGlobalCocycle I.cpx (OMA.S_mo_379610.evalAtQOne q.chain g) :=
        OMA.S_mo_379610.Proof.q74 A I.cpx (OMA.S_mo_379610.Proof.q69 q.chain hg)
      rcases hq.2 p (OMA.S_mo_379610.evalAtQOne q.chain g) hg_ev with ⟨a, ha, hcoh⟩
      refine ⟨a, ha, ?_⟩
      have hcoc : OMA.S_mo_379610.IsHomCocycle (OMA.S_mo_379610.subHomCochain (OMA.S_mo_379610.leftMulModMap I a) g) :=
        OMA.S_mo_379610.Proof.q64 (OMA.S_mo_379610.Proof.q89 I ha) hg
      apply hev.1 p _ hcoc
      apply OMA.S_mo_379610.Proof.q65 I.cpx _ hcoh
      intro U
      change ((I.cpx.obj p).sec U).sub ((OMA.S_mo_379610.globalMap q.chain p a).val U)
          ((OMA.S_mo_379610.evalAtQOne q.chain g).val U) =
        OMA.S_mo_379610.pshCast I.cpx (Nat.zero_add p) U
          (((I.cpx.obj (0 + p)).sec U).sub
            ((((OMA.S_mo_379610.leftMulModMap I a).comp 0).app U).toFun (((q.chain.map 0).app U).toFun (A.unit.val U)))
            (((g.comp 0).app U).toFun (((q.chain.map 0).app U).toFun (A.unit.val U))))
      rw [OMA.S_mo_379610.Proof.q35]
      change ((I.cpx.obj p).sec U).sub ((OMA.S_mo_379610.globalMap q.chain p a).val U)
          ((OMA.S_mo_379610.evalAtQOne q.chain g).val U) =
        ((I.cpx.obj p).sec U).sub ((OMA.S_mo_379610.evalAtQOne q.chain (OMA.S_mo_379610.leftMulModMap I a)).val U)
          ((OMA.S_mo_379610.evalAtQOne q.chain g).val U)
      rw [OMA.S_mo_379610.Proof.q88 I q p a U]
  · -- Part 3
    intro K C A I q hq hpre hev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p a ha
      exact hpre.2 p (OMA.S_mo_379610.postComp q (OMA.S_mo_379610.leftMulMap A a))
        (OMA.S_mo_379610.Proof.q68 q (OMA.S_mo_379610.Proof.q92 A ha))
    · intro p a g g' hg hg' h1 h2
      have hdiff : OMA.S_mo_379610.HomCohom (OMA.S_mo_379610.preComp q g) (OMA.S_mo_379610.preComp q g') :=
        OMA.S_mo_379610.Proof.q63 h1 (OMA.S_mo_379610.Proof.q62 h2)
      apply hpre.1 p (OMA.S_mo_379610.subHomCochain g g') (OMA.S_mo_379610.Proof.q64 hg hg')
      exact OMA.S_mo_379610.Proof.q57
        (fun n U x => (OMA.S_mo_379610.Proof.q70 q g g' n U x).symm) hdiff
    · intro p g hg
      have hg_ev : OMA.S_mo_379610.IsGlobalCocycle I (OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)) :=
        OMA.S_mo_379610.Proof.q74 A I (OMA.S_mo_379610.Proof.q69 q hg)
      rcases hq.2 p (OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)) hg_ev with ⟨a, ha, hcoh⟩
      refine ⟨a, ha, ?_⟩
      have hcoc : OMA.S_mo_379610.IsHomCocycle
          (OMA.S_mo_379610.subHomCochain (OMA.S_mo_379610.preComp q g)
            (OMA.S_mo_379610.postComp q (OMA.S_mo_379610.leftMulMap A a))) :=
        OMA.S_mo_379610.Proof.q64
          (OMA.S_mo_379610.Proof.q69 q hg)
          (OMA.S_mo_379610.Proof.q68 q (OMA.S_mo_379610.Proof.q92 A ha))
      apply hev.1 p _ hcoc
      have hsym : OMA.S_mo_379610.GlobalCohom I
          (OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g))
          (OMA.S_mo_379610.globalMap q p a) := by
        cases p with
        | zero =>
          intro U
          have h0 := OMA.S_mo_379610.Proof.q12 ((I.obj 0).sec U) _ _ (hcoh U)
          change ((I.obj 0).sec U).sub _ _ = _
          rw [h0]; exact OMA.S_mo_379610.Proof.q4 _ _
        | succ m =>
          rcases hcoh with ⟨u, hu⟩
          let negU : OMA.S_mo_379610.GlobalSec (I.obj m) :=
            { val := fun U => ((I.obj m).sec U).neg (u.val U)
              compat := fun f => by
                rw [OMA.S_mo_379610.Proof.q16, u.compat f] }
          refine ⟨negU, fun U => ?_⟩
          have h1 := hu U
          change ((I.obj (m + 1)).sec U).sub ((OMA.S_mo_379610.globalMap q (m + 1) a).val U)
              ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U) =
            ((I.d m).app U).toFun (u.val U) at h1
          change ((I.obj (m + 1)).sec U).sub ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U)
              ((OMA.S_mo_379610.globalMap q (m + 1) a).val U) =
            ((I.d m).app U).toFun (((I.obj m).sec U).neg (u.val U))
          rw [OMA.S_mo_379610.Proof.q16, ← h1, OMA.S_mo_379610.Proof.q14]
      apply OMA.S_mo_379610.Proof.q65 I _ hsym
      intro U
      rw [OMA.S_mo_379610.Proof.q73 A I]
      change ((I.obj p).sec U).sub ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U)
          ((OMA.S_mo_379610.globalMap q p a).val U) =
        ((I.obj p).sec U).sub ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U)
          ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.postComp q (OMA.S_mo_379610.leftMulMap A a))).val U)
      rw [OMA.S_mo_379610.Proof.q93 A I q p a U]
    · intro p r a b g h ha hb hg hh hga hhb
      exact OMA.S_mo_379610.Proof.q94 A I q ha hb hg hh hga hhb
  · -- Part 4
    exact ⟨⟨OMA.S_mo_379610.Proof.q95, OMA.S_mo_379610.Proof.q96,
            OMA.S_mo_379610.Proof.q101, OMA.S_mo_379610.Proof.q107,
            OMA.S_mo_379610.Proof.q106,
            OMA.S_mo_379610.Proof.q108,
            OMA.S_mo_379610.Proof.q109,
            OMA.S_mo_379610.Proof.q110⟩,
           ⟨OMA.S_mo_379610.Proof.q95, OMA.S_mo_379610.Proof.q111,
            OMA.S_mo_379610.Proof.q119, OMA.S_mo_379610.Proof.q120,
            OMA.S_mo_379610.Proof.q121,
            OMA.S_mo_379610.Proof.q122,
            OMA.S_mo_379610.Proof.q123,
            OMA.S_mo_379610.Proof.q124⟩⟩
