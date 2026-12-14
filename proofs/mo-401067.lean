import OMAStatements.S_mo_401067
import Mathlib

open OMA.S_mo_401067

namespace OMA.P_mo_401067

def group {G : RawAbGrp} (h : IsAbGrp G) : AddCommGroup G.car where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := h.add_assoc
  add_comm := h.add_comm
  zero_add := h.zero_add
  add_zero x := (h.add_comm _ _).trans (h.zero_add _)
  neg_add_cancel x := (h.add_comm _ _).trans (h.add_neg _)
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)

lemma az {G : RawAbGrp} (h : IsAbGrp G) (x : G.car) : G.add x G.zero = x :=
  (h.add_comm _ _).trans (h.zero_add _)
lemma nz {G : RawAbGrp} (h : IsAbGrp G) : G.neg G.zero = G.zero := by
  letI := group h
  exact neg_zero
lemma nn {G : RawAbGrp} (h : IsAbGrp G) (x : G.car) : G.neg (G.neg x) = x := by
  letI := group h
  exact neg_neg x
lemma na {G : RawAbGrp} (h : IsAbGrp G) (x y : G.car) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  letI := group h
  exact neg_add x y
lemma shuffle {G : RawAbGrp} (h : IsAbGrp G) (a b c d : G.car) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  letI := group h
  change (a+b)+(c+d) = (a+c)+(b+d)
  abel
lemma negEq {G : RawAbGrp} (h : IsAbGrp G) (a b : G.car)
    (e : G.add a (G.neg b) = G.zero) : a = b := by
  letI := group h
  exact sub_eq_zero.mp e
lemma mz {G H : RawAbGrp} (g : IsAbGrp G) (h : IsAbGrp H) (f : AbHom G H)
    (hf : IsAbHom f) : f.fn G.zero = H.zero := by
  letI := group g
  letI := group h
  have e := hf G.zero G.zero
  rw [g.zero_add] at e
  change f.fn G.zero = f.fn G.zero + f.fn G.zero at e
  change f.fn G.zero = 0
  exact (add_left_cancel (show f.fn G.zero + 0 = f.fn G.zero + f.fn G.zero by simpa using e)).symm
lemma mn {G H : RawAbGrp} (g : IsAbGrp G) (h : IsAbGrp H) (f : AbHom G H)
    (hf : IsAbHom f) (x : G.car) : f.fn (G.neg x) = H.neg (f.fn x) := by
  letI := group g
  letI := group h
  let m : G.car →+ H.car := ⟨⟨f.fn, mz g h f hf⟩, hf⟩
  exact m.map_neg x

def ta (K : DoubleCpx) (n : Nat) : IsAbGrp (totGrp K n) where
  add_assoc _ _ _ := by funext p q e; exact (K.isAb p q).add_assoc _ _ _
  zero_add _ := by funext p q e; exact (K.isAb p q).zero_add _
  add_neg _ := by funext p q e; exact (K.isAb p q).add_neg _
  add_comm _ _ := by funext p q e; exact (K.isAb p q).add_comm _ _

lemma dhadd (K : DoubleCpx) (p q : Nat) (x y : (K.obj p q).car) :
    (K.dh p q).fn ((K.obj p q).add x y) = (K.obj (p+1) q).add ((K.dh p q).fn x) ((K.dh p q).fn y) := K.dh_hom p q x y
lemma dvadd (K : DoubleCpx) (p q : Nat) (x y : (K.obj p q).car) :
    (K.dv p q).fn ((K.obj p q).add x y) = (K.obj p (q+1)).add ((K.dv p q).fn x) ((K.dv p q).fn y) := K.dv_hom p q x y
lemma fadd {K L : DoubleCpx} (f : DoubleCpxMap K L) (p q : Nat) (x y : (K.obj p q).car) :
    (f.f p q).fn ((K.obj p q).add x y) = (L.obj p q).add ((f.f p q).fn x) ((f.f p q).fn y) := f.f_hom p q x y

lemma th (K : DoubleCpx) (n : Nat) : IsAbHom (totDiff K n) := by
  intro x y
  funext p q e
  cases p <;> cases q <;>
    simp [totDiff, totDiffFn, totGrp, signedApply, K.isAb, IsAbGrp.zero_add, az,
      dhadd, dvadd, na, shuffle] <;>
    try (split <;> simp [K.isAb, na, shuffle])

lemma an {G : RawAbGrp} (h : IsAbGrp G) (x : G.car) : G.add (G.neg x) x = G.zero :=
  (h.add_comm _ _).trans (h.add_neg _)
lemma dhz (K : DoubleCpx) (p q : Nat) : (K.dh p q).fn (K.obj p q).zero = (K.obj (p+1) q).zero :=
  mz (K.isAb p q) (K.isAb ..) _ (K.dh_hom p q)
lemma dvz (K : DoubleCpx) (p q : Nat) : (K.dv p q).fn (K.obj p q).zero = (K.obj p (q+1)).zero :=
  mz (K.isAb p q) (K.isAb ..) _ (K.dv_hom p q)
lemma dhn (K : DoubleCpx) (p q : Nat) (x : (K.obj p q).car) :
    (K.dh p q).fn ((K.obj p q).neg x) = (K.obj (p+1) q).neg ((K.dh p q).fn x) :=
  mn (K.isAb p q) (K.isAb ..) _ (K.dh_hom p q) x
lemma dvn (K : DoubleCpx) (p q : Nat) (x : (K.obj p q).car) :
    (K.dv p q).fn ((K.obj p q).neg x) = (K.obj p (q+1)).neg ((K.dv p q).fn x) :=
  mn (K.isAb p q) (K.isAb ..) _ (K.dv_hom p q) x

set_option maxHeartbeats 1000000 in
lemma ts (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) :
    (totDiff K (n+1)).fn ((totDiff K n).fn x) = (totGrp K (n+2)).zero := by
  funext p q e
  rcases p with _ | (_ | p) <;> rcases q with _ | (_ | q) <;>
    simp [totDiff, totDiffFn, totGrp, signedApply, K.isAb, dhadd, dvadd,
      IsAbGrp.zero_add, az, dhz, dvz, dhn, dvn, nz, K.dh_sq, K.dv_sq, K.comm,
      IsAbGrp.add_neg, an, nn, na] <;>
    split_ifs <;> simp [K.isAb, K.dh_sq, K.dv_sq, K.comm, IsAbGrp.zero_add,
      az, dhz, dvz, dhn, dvn, nz, nn, na, IsAbGrp.add_neg, an] <;> omega

def tot (K : DoubleCpx) := mkTotCpx K (ta K) (th K) (ts K)

def proj (K : DoubleCpx) (a b c) :
    CochainMap (mkTotCpx K a b c) (colCpx K 0) where
  f n := ⟨projCol0Fn K n⟩
  f_hom n _ _ := rfl
  comm n x := by
    simp [mkTotCpx, colCpx, projCol0Fn, totDiff, totDiffFn, signedApply, K.isAb, IsAbGrp.zero_add]

def horizontal (K : DoubleCpx) : CochainMap (colCpx K 0) (colCpx K 1) where
  f n := K.dh 0 n
  f_hom n := K.dh_hom 0 n
  comm n x := (K.comm 0 n x).symm

def mapC {A B : CochainCpx} (f : CochainMap A B) (n : Nat) (x : Cocycle A n) : Cocycle B n :=
  ⟨(f.f n).fn x.1, by
    change (B.d n).fn _ = _
    rw [f.comm, x.2]
    exact mz (A.isAb _) (B.isAb _) _ (f.f_hom _)⟩

def mapH {A B : CochainCpx} (f : CochainMap A B) (n : Nat) : Cohom A n → Cohom B n :=
  Quot.map (mapC f n) (by
    intro x y h
    cases h with
    | coboundary x y b e =>
      apply CohomRel.coboundary _ _ ((f.f _).fn b)
      change (B.obj _).add ((f.f _).fn x.1) ((B.obj _).neg ((f.f _).fn y.1)) = _
      rw [← mn (A.isAb _) (B.isAb _) _ (f.f_hom _), ← f.f_hom, e, ← f.comm])

lemma edge (K : DoubleCpx) (n : Nat) (x : Cocycle (tot K) n) :
    mapH (horizontal K) n (mapH (proj K (ta K) (th K) (ts K)) n (cohomClass _ _ x)) =
      cohomZero (colCpx K 1) n (mz (K.isAb 1 n) (K.isAb 1 (n+1)) _ (K.dv_hom 1 n)) := by
  have e := congrFun (congrFun (congrFun x.2 1) n) (by omega)
  cases n with
  | zero =>
    simp [tot, mkTotCpx, totDiff, totDiffFn, totGrp, az, K.isAb] at e
    apply congrArg (cohomClass _ _)
    apply Subtype.ext
    exact e
  | succ n =>
    simp [tot, mkTotCpx, totDiff, totDiffFn, totGrp, signedApply] at e
    apply Quot.sound
    apply CohomRel.coboundary _ _ (x.1 1 n (by omega))
    change (K.obj 1 (n+1)).add ((K.dh 0 (n+1)).fn (x.1 0 (n+1) (by omega))) ((K.obj 1 (n+1)).neg (K.obj 1 (n+1)).zero) = (K.dv 1 n).fn (x.1 1 n (by omega))
    rw [nz (K.isAb ..), az (K.isAb ..)]
    exact negEq (K.isAb ..) _ _ e

def lift (K : DoubleCpx) (p : Nat) (z : (K.obj p 0).car) :
    (totGrp K p).car := fun i j e =>
  if h : j = 0 then
    (by
      subst j
      have hi : p = i := by omega
      exact hi ▸ z)
  else (K.obj i j).zero

lemma liftC (K : DoubleCpx) (p : Nat) (z : (K.obj p 0).car)
    (v : (K.dv p 0).fn z = (K.obj p 1).zero)
    (h : (K.dh p 0).fn z = (K.obj (p+1) 0).zero) : IsCocycle (tot K) p (lift K p z) := by
  funext i j e
  rcases i with _ | i <;> rcases j with _ | (_ | j)
  all_goals try omega
  all_goals try
    have hp : p = 0 := by omega
    subst p
  all_goals try
    have hp : p = i := by omega
    subst p
  all_goals try
    have hp : p = i+1 := by omega
    subst p
  all_goals simp [tot, mkTotCpx, totDiff, totDiffFn, totGrp, lift, signedApply, K.isAb,
    dhz, dvz, nz, az, IsAbGrp.zero_add, h, v]
  all_goals try (split <;> simp [K.isAb, nz, az, IsAbGrp.zero_add, h, v])


lemma p1 : part1_total_complex_and_edge_morphisms := by
  intro K
  refine ⟨ta K, th K, ts K, ⟨proj K _ _ _, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro n
    refine ⟨mapH (proj K _ _ _) n, mapH (horizontal K) n, mz (K.isAb ..) (K.isAb ..) _ (K.dv_hom 1 n),
      fun x => ⟨(mapC (proj K _ _ _) n x).2, rfl⟩, fun x => ⟨(mapC (horizontal K) n x).2, rfl⟩, ?_⟩
    intro c
    induction c using Quot.ind with
    | mk x => exact edge K n x
  · intro p z v h
    exact ⟨⟨lift K p z, liftC K p z v h⟩, by simp [lift], fun i j e ne => by simp [lift, ne]⟩

lemma p2 : part2_derived_truncation_identification := by
  constructor
  · intro A I F a b c
    refine ⟨?_, ⟨proj _ a b c, fun _ _ => rfl⟩⟩
    intro x
    let y : (totGrp I.res 0).car := fun i j e => by
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst i; subst j; exact (I.aug 0).fn x
    exact ⟨y, rfl, rfl⟩
  · intro K L f a b c d e g
    let m : CochainMap (mkTotCpx K a b c) (mkTotCpx L d e g) :=
      { f n := ⟨fun x i j h => (f.f i j).fn (x i j h)⟩
        f_hom n _ _ := by funext i j h; exact f.f_hom i j _ _
        comm n x := by
          funext i j h
          cases i <;> cases j <;>
            simp [mkTotCpx, totDiff, totDiffFn, totGrp, signedApply, fadd, f.f_hom, f.comm_h, f.comm_v,
              K.isAb, L.isAb, mz, mn] <;> try (split <;> simp [fadd, f.f_hom, f.comm_h, f.comm_v, K.isAb, L.isAb, mz, mn]) }
    exact ⟨m, ⟨fun n => f.f 0 n, f.f_hom 0, f.comm_v 0⟩, fun _ _ => rfl, fun _ _ => rfl⟩

abbrev intG : RawAbGrp := ⟨Int, 0, Int.add, Int.neg⟩

abbrev exampleK (b : Bool) : DoubleCpx where
  obj _ _ := intG
  isAb _ _ := ⟨Int.add_assoc, Int.zero_add, Int.add_right_neg, Int.add_comm⟩
  dh p _ := ⟨fun x => if b && p == 0 then x else 0⟩
  dv _ _ := ⟨fun _ => 0⟩
  dh_hom p q := by intro x y; change (if b && p == 0 then x+y else 0) = _; cases b <;> cases p <;> simp [intG]
  dv_hom _ _ _ _ := rfl
  dh_sq p q x := by cases b <;> cases p <;> rfl
  dv_sq _ _ _ := rfl
  comm p q x := by cases b <;> cases p <;> rfl

def val (b : Bool) : Cohom (colCpx (exampleK b) 0) 1 → Int :=
  Quot.lift (fun x => x.1) (by
    intro x y h
    cases h with
    | coboundary x y z e =>
      let a : Int := x.1
      let b : Int := y.1
      change a + -b = 0 at e
      change a = b
      omega)

lemma p3 : part3_concrete_witnesses := by
  constructor
  · let K := exampleK false
    let e := mapH (proj K (ta K) (th K) (ts K)) 1
    let z : Cocycle (tot K) 1 := ⟨fun _ _ _ => (1 : Int), by
      funext p q h
      cases p <;> cases q <;> simp [tot, mkTotCpx, totDiff, totDiffFn, signedApply, K, totGrp, intG, Int.neg_zero] <;> intro <;> rfl⟩
    refine ⟨K, ta K, th K, ts K, e, rfl, fun x => ⟨(mapC (proj K _ _ _) 1 x).2, rfl⟩,
      cohomClass _ _ z, ?_⟩
    intro h
    have hh := congrArg (val false) h
    change (1 : Int) = 0 at hh
    omega
  · let K := exampleK true
    let e := mapH (proj K (ta K) (th K) (ts K)) 1
    let z : Cocycle (colCpx K 0) 1 := ⟨(1 : Int), rfl⟩
    refine ⟨K, ta K, th K, ts K, e, rfl, fun x => ⟨(mapC (proj K _ _ _) 1 x).2, rfl⟩,
      cohomClass _ _ z, ?_, ?_⟩
    · intro h
      have hh := congrArg (val true) h
      change (1 : Int) = 0 at hh
      omega
    · intro c h
      induction c using Quot.ind with
      | mk x =>
        have hx := congrFun (congrFun (congrFun x.2 1) 1) rfl
        have hh := congrArg (val true) h
        let a : Int := x.1 0 1 rfl
        change a = 1 at hh
        change a + 0 = 0 at hx
        have ha : a = 0 := by simpa using hx
        rw [ha] at hh
        omega

end OMA.P_mo_401067

theorem OMA.solution : type_of% @OMA.S_mo_401067.main :=
  ⟨OMA.P_mo_401067.p1, OMA.P_mo_401067.p2, OMA.P_mo_401067.p3⟩
