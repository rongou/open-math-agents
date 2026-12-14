import OMAStatements.S_mo_379061

open OMA.S_mo_379061

namespace OMA.P_mo_379061

private theorem ab_add_zero (A : AbGroup) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.neg a) = A.zero := A.add_left_neg (A.neg a)
  have h2 : A.add (A.add (A.neg (A.neg a)) (A.neg a)) a = A.add A.zero a :=
    congrArg (fun z => A.add z a) h1
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_neg_add (A : AbGroup) (u v : A.Carrier) :
    A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
  have h1 : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg v) u v, A.add_comm (A.neg v) u,
        A.add_assoc u (A.neg v) v, A.add_left_neg v, ab_add_zero, A.add_left_neg u]
  have h2 : A.add (A.add (A.add (A.neg u) (A.neg v)) (A.add u v)) (A.neg (A.add u v)) =
      A.add A.zero (A.neg (A.add u v)) :=
    congrArg (fun z => A.add z (A.neg (A.add u v))) h1
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_add_four (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h1 := f.map_add A.zero A.zero
  rw [A.zero_add] at h1
  have h2 : B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero) =
      B.add (B.neg (f.toFun A.zero)) (B.add (f.toFun A.zero) (f.toFun A.zero)) :=
    congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2.symm

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (u : A.Carrier) :
    f.toFun (A.neg u) = B.neg (f.toFun u) := by
  have h1 := f.map_add (A.neg u) u
  rw [A.add_left_neg, abHom_map_zero] at h1
  have h2 : B.add B.zero (B.neg (f.toFun u)) =
      B.add (B.add (f.toFun (A.neg u)) (f.toFun u)) (B.neg (f.toFun u)) :=
    congrArg (fun z => B.add z (B.neg (f.toFun u))) h1
  rw [B.add_assoc, ab_add_right_neg, ab_add_zero, B.zero_add] at h2
  exact h2.symm

private theorem degCast_zero (X : Cochain) {k1 k2 : Int} (h : k1 = k2) :
    degCast X h (X.obj k1).zero = (X.obj k2).zero := by
  subst h; rfl

private theorem degCast_add (X : Cochain) {k1 k2 : Int} (h : k1 = k2)
    (x y : (X.obj k1).Carrier) :
    degCast X h ((X.obj k1).add x y) =
      (X.obj k2).add (degCast X h x) (degCast X h y) := by
  subst h; rfl

private theorem degCast_neg (X : Cochain) {k1 k2 : Int} (h : k1 = k2)
    (x : (X.obj k1).Carrier) :
    degCast X h ((X.obj k1).neg x) = (X.obj k2).neg (degCast X h x) := by
  subst h; rfl

private theorem degCast_d (X : Cochain) {k1 k2 : Int} (h : k1 = k2)
    (x : (X.obj k1).Carrier) :
    (X.d k2).toFun (degCast X h x) =
      degCast X (congrArg (· + 1) h) ((X.d k1).toFun x) := by
  subst h; rfl

private theorem degCast_trans (X : Cochain) {k1 k2 k3 : Int}
    (h1 : k1 = k2) (h2 : k2 = k3) (x : (X.obj k1).Carrier) :
    degCast X h2 (degCast X h1 x) = degCast X (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem degCast_chainMap {X Y : Cochain} (f : ChainMap X Y) {k1 k2 : Int}
    (h : k1 = k2) (x : (X.obj k1).Carrier) :
    (f.f k2).toFun (degCast X h x) = degCast Y h ((f.f k1).toFun x) := by
  subst h; rfl

private theorem degCast_cone {X Y : Cochain} (f : ChainMap X Y) {k1 k2 : Int}
    (h : k1 = k2) (p : ((mappingCone f).obj k1).Carrier) :
    degCast (mappingCone f) h p = (degCast Y h p.1, degCast X (congrArg (· + 1) h) p.2) := by
  subst h; rfl

/-! ### Part 1: Classical 3x3 lemma -/

private def doubleConeToMap (sq : HomotopySquare) :
    ChainMap (mappingCone (coneMapHoriz sq)) (mappingCone (coneMapHoriz sq.transpose)) where
  f n :=
    { toFun := doubleConeMap sq n
      map_add := fun p q => by
        dsimp only [doubleConeMap, mappingCone, AbGroup.prod]
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact ab_neg_add (sq.A.obj (n + 1 + 1)) p.2.2 q.2.2 }
  comm n p := by
    rcases p with ⟨⟨d, c⟩, ⟨b, a⟩⟩
    dsimp only [doubleConeMap, mappingCone, coneMapHoriz, HomotopySquare.transpose, AbGroup.prod] at d c b a ⊢
    apply Prod.ext
    · apply Prod.ext
      · dsimp only
        rw [abHom_map_neg, ab_neg_neg]
        exact ab_add_four (sq.D.obj (n + 1))
          ((sq.D.d n).toFun d)
          ((sq.v.f (n + 1)).toFun b)
          ((sq.g.f (n + 1)).toFun c)
          (degCast sq.D (by omega : n + 1 + 1 - 1 = n + 1) ((sq.s.h (n + 1 + 1)).toFun a))
      · dsimp only
        rw [abHom_map_neg, ab_neg_add]
    · apply Prod.ext
      · dsimp only
        rw [abHom_map_neg, ab_neg_add, ab_neg_neg]
      · dsimp only
        rw [abHom_map_neg, ab_neg_neg]

private def doubleConeInvMap (sq : HomotopySquare) :
    ChainMap (mappingCone (coneMapHoriz sq.transpose)) (mappingCone (coneMapHoriz sq)) where
  f n :=
    { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, (sq.A.obj (n + 1 + 1)).neg p.2.2))
      map_add := fun p q => by
        dsimp only [mappingCone, AbGroup.prod]
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact ab_neg_add (sq.A.obj (n + 1 + 1)) p.2.2 q.2.2 }
  comm n p := by
    rcases p with ⟨⟨d, b⟩, ⟨c, a⟩⟩
    dsimp only [mappingCone, coneMapHoriz, HomotopySquare.transpose, AbGroup.prod] at d b c a ⊢
    apply Prod.ext
    · apply Prod.ext
      · dsimp only
        rw [abHom_map_neg, degCast_neg]
        exact ab_add_four (sq.D.obj (n + 1))
          ((sq.D.d n).toFun d)
          ((sq.g.f (n + 1)).toFun c)
          ((sq.v.f (n + 1)).toFun b)
          ((sq.D.obj (n + 1)).neg
            (degCast sq.D (by omega : n + 1 + 1 - 1 = n + 1) ((sq.s.h (n + 1 + 1)).toFun a)))
      · dsimp only
        rw [abHom_map_neg, ab_neg_add]
    · apply Prod.ext
      · dsimp only
        rw [abHom_map_neg, ab_neg_add, ab_neg_neg]
      · dsimp only
        rw [abHom_map_neg, ab_neg_neg]

private def doubleConeIso (sq : HomotopySquare) :
    ChainIso (mappingCone (coneMapHoriz sq)) (mappingCone (coneMapHoriz sq.transpose)) where
  toMap := doubleConeToMap sq
  invMap := doubleConeInvMap sq
  left_inv n p := by
    rcases p with ⟨⟨d, c⟩, ⟨b, a⟩⟩
    dsimp only [doubleConeToMap, doubleConeInvMap, doubleConeMap, mappingCone, AbGroup.prod] at d c b a ⊢
    rw [ab_neg_neg]
  right_inv n p := by
    rcases p with ⟨⟨d, b⟩, ⟨c, a⟩⟩
    dsimp only [doubleConeToMap, doubleConeInvMap, doubleConeMap, mappingCone,
      HomotopySquare.transpose, AbGroup.prod] at d b c a ⊢
    rw [ab_neg_neg]

private theorem part1 (sq : HomotopySquare) :
    (∀ n y, ((ChainMap.comp (coneMapHoriz sq) (coneIn sq.f)).f n).toFun y =
      ((ChainMap.comp (coneIn sq.g) sq.v).f n).toFun y) ∧
    (∀ n p, ((ChainMap.comp (coneOut sq.g) (coneMapHoriz sq)).f n).toFun p =
      ((ChainMap.comp (ChainMap.shift sq.u) (coneOut sq.f)).f n).toFun p) ∧
    (∃ iso : ChainIso (mappingCone (coneMapHoriz sq))
        (mappingCone (coneMapHoriz sq.transpose)),
      ∀ n p, (iso.toMap.f n).toFun p = doubleConeMap sq n p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n y
    dsimp only [ChainMap.comp, coneMapHoriz, coneIn]
    apply Prod.ext
    · rw [abHom_map_zero, degCast_zero, ab_add_zero]
    · exact abHom_map_zero (sq.u.f (n + 1))
  · intro _ _
    rfl
  · exact ⟨doubleConeIso sq, fun _ _ => rfl⟩

/-! ### Part 2: Higher 3x3x3 lemma -/

private theorem ab_cube_cancel (M : AbGroup)
    (b1 b2 a1 a2 a3 a4 a5 a6 dH Hd : M.Carrier)
    (hH : M.sub dH Hd = M.add (M.add (M.sub a1 a3) (M.sub a2 a4)) (M.sub a5 a6)) :
    M.sub (M.add (M.add b1 a1) a2) (M.add (M.add b2 a3) a4) =
      M.add (M.add (M.add (M.sub b1 b2) dH) (M.neg a5)) (M.add a6 (M.neg Hd)) := by
  have hcancel : ∀ x y : M.Carrier, M.add (M.add x y) (M.neg y) = x := by
    intro x y; rw [M.add_assoc, ab_add_right_neg, ab_add_zero]
  have hlhs :
      M.sub (M.add (M.add b1 a1) a2) (M.add (M.add b2 a3) a4) =
      M.add (M.sub b1 b2) (M.add (M.sub a1 a3) (M.sub a2 a4)) := by
    dsimp only [AbGroup.sub]
    rw [ab_neg_add, ab_neg_add]
    rw [ab_add_four M (M.add b1 a1) a2 (M.add (M.neg b2) (M.neg a3)) (M.neg a4)]
    rw [ab_add_four M b1 a1 (M.neg b2) (M.neg a3)]
    rw [M.add_assoc]
  have hrhs :
      M.add (M.add (M.add (M.sub b1 b2) dH) (M.neg a5)) (M.add a6 (M.neg Hd)) =
      M.add (M.sub b1 b2) (M.add (M.sub dH Hd) (M.neg (M.sub a5 a6))) := by
    let B := M.sub b1 b2
    change M.add (M.add (M.add B dH) (M.neg a5)) (M.add a6 (M.neg Hd)) =
      M.add B (M.add (M.sub dH Hd) (M.neg (M.sub a5 a6)))
    dsimp only [AbGroup.sub]
    rw [ab_neg_add, ab_neg_neg]
    rw [M.add_assoc B dH (M.neg a5)]
    rw [M.add_assoc B (M.add dH (M.neg a5)) (M.add a6 (M.neg Hd))]
    apply congrArg (M.add B)
    rw [M.add_comm a6 (M.neg Hd)]
    rw [ab_add_four M dH (M.neg a5) (M.neg Hd) a6]
  rw [hlhs, hrhs, hH]
  apply congrArg (M.add (M.sub b1 b2))
  exact (hcancel (M.add (M.sub a1 a3) (M.sub a2 a4)) (M.sub a5 a6)).symm

private def inducedConeHomotopy (C : HomotopyCube) (fill : CubeFilling C) :
    ChainHomotopy
      (ChainMap.comp (coneMapHoriz C.xzFace1) (coneMapHoriz C.xyFace0))
      (ChainMap.comp (coneMapHoriz C.xyFace1) (coneMapHoriz C.xzFace0)) where
  h n :=
    { toFun := fun p =>
        ((C.X111.obj (n - 1)).add
            ((C.r1.h n).toFun p.1)
            (degCast C.X111 (by omega : n + 1 - 2 = n - 1) ((fill.H (n + 1)).toFun p.2)),
         (C.X011.obj (n - 1 + 1)).neg
            (degCast C.X011 (by omega : n + 1 - 1 = n - 1 + 1) ((C.r0.h (n + 1)).toFun p.2)))
      map_add := fun p q => by
        rcases p with ⟨b1, a1⟩
        rcases q with ⟨b2, a2⟩
        dsimp only [mappingCone, AbGroup.prod, HomotopyCube.xyFace0, HomotopyCube.xzFace1] at b1 a1 b2 a2 ⊢
        apply Prod.ext
        · dsimp only
          rw [(C.r1.h n).map_add, (fill.H (n + 1)).map_add, degCast_add]
          exact ab_add_four (C.X111.obj (n - 1)) _ _ _ _
        · dsimp only
          rw [(C.r0.h (n + 1)).map_add, degCast_add, ab_neg_add] }
  homotopy n p := by
    rw [degCast_cone, degCast_cone]
    rcases p with ⟨b, a⟩
    dsimp only [HomotopyCube.xyFace0] at b a
    apply Prod.ext
    · -- First component in X111^n
      dsimp only [mappingCone, coneMapHoriz, HomotopyCube.xyFace0, HomotopyCube.xyFace1,
        HomotopyCube.xzFace0, HomotopyCube.xzFace1, ChainMap.comp, AbGroup.prod, AbGroup.sub]
      rw [(C.h11.f n).map_add, (C.g11.f n).map_add]
      rw [(C.X111.d (n - 1)).map_add, (C.r1.h (n + 1)).map_add]
      rw [abHom_map_neg (C.f11.f (n - 1 + 1)), abHom_map_neg (fill.H (n + 1 + 1))]
      rw [degCast_add, degCast_add, degCast_add, degCast_add, degCast_neg, degCast_neg, degCast_neg]
      rw [degCast_d C.X111 (by omega : n + 1 - 2 = n - 1)]
      rw [degCast_trans C.X111 (by omega : n + 1 - 2 + 1 = n - 1 + 1) (by omega : n - 1 + 1 = n)]
      rw [degCast_trans C.X111 (by omega : n + 1 + 1 - 2 = n + 1 - 1) (by omega : n + 1 - 1 = n)]
      rw [degCast_chainMap C.f11 (by omega : n + 1 - 1 = n - 1 + 1)]
      rw [degCast_trans C.X111 (by omega : n + 1 - 1 = n - 1 + 1) (by omega : n - 1 + 1 = n)]
      rw [degCast_chainMap C.h11 (by omega : n + 1 - 1 = n)]
      rw [degCast_chainMap C.g11 (by omega : n + 1 - 1 = n)]
      have hr1 := C.r1.homotopy n b
      dsimp only [ChainMap.comp] at hr1
      have hfill := congrArg (degCast C.X111 (by omega : n + 1 - 1 = n)) (fill.filling (n + 1) a)
      dsimp only [cubeObstruction, AbGroup.sub] at hfill
      rw [degCast_add, degCast_neg,
          degCast_trans C.X111 (by omega : n + 1 - 2 + 1 = n + 1 - 1) (by omega : n + 1 - 1 = n),
          degCast_trans C.X111 (by omega : n + 1 + 1 - 2 = n + 1 - 1) (by omega : n + 1 - 1 = n)] at hfill
      rw [degCast_add, degCast_add, degCast_add, degCast_add, degCast_add,
          degCast_neg, degCast_neg, degCast_neg] at hfill
      let M := C.X111.obj n
      have hrhs_reorg :
          M.add
            (M.add
              (M.add
                (degCast C.X111 (by omega : n - 1 + 1 = n) ((C.X111.d (n - 1)).toFun ((C.r1.h n).toFun b)))
                (degCast C.X111 (by omega : n + 1 - 2 + 1 = n)
                  ((C.X111.d (n + 1 - 2)).toFun ((fill.H (n + 1)).toFun a))))
              (M.neg (degCast C.X111 (by omega : n + 1 - 1 = n)
                ((C.f11.f (n + 1 - 1)).toFun ((C.r0.h (n + 1)).toFun a)))))
            (M.add
              (M.add
                (degCast C.X111 (by omega : n + 1 - 1 = n)
                  ((C.r1.h (n + 1)).toFun ((C.X100.d n).toFun b)))
                (degCast C.X111 (by omega : n + 1 - 1 = n)
                  ((C.r1.h (n + 1)).toFun ((C.f00.f (n + 1)).toFun a))))
              (M.neg (degCast C.X111 (by omega : n + 1 + 1 - 2 = n)
                ((fill.H (n + 1 + 1)).toFun ((C.X000.d (n + 1)).toFun a))))) =
          M.add
            (M.add
              (M.add
                (M.add
                  (degCast C.X111 (by omega : n - 1 + 1 = n) ((C.X111.d (n - 1)).toFun ((C.r1.h n).toFun b)))
                  (degCast C.X111 (by omega : n + 1 - 1 = n) ((C.r1.h (n + 1)).toFun ((C.X100.d n).toFun b))))
                (degCast C.X111 (by omega : n + 1 - 2 + 1 = n)
                  ((C.X111.d (n + 1 - 2)).toFun ((fill.H (n + 1)).toFun a))))
              (M.neg (degCast C.X111 (by omega : n + 1 - 1 = n)
                ((C.f11.f (n + 1 - 1)).toFun ((C.r0.h (n + 1)).toFun a)))))
            (M.add
              (degCast C.X111 (by omega : n + 1 - 1 = n)
                ((C.r1.h (n + 1)).toFun ((C.f00.f (n + 1)).toFun a)))
              (M.neg (degCast C.X111 (by omega : n + 1 + 1 - 2 = n)
                ((fill.H (n + 1 + 1)).toFun ((C.X000.d (n + 1)).toFun a))))) := by
        let u1 := degCast C.X111 (by omega : n - 1 + 1 = n) ((C.X111.d (n - 1)).toFun ((C.r1.h n).toFun b))
        let u2 := degCast C.X111 (by omega : n + 1 - 2 + 1 = n)
          ((C.X111.d (n + 1 - 2)).toFun ((fill.H (n + 1)).toFun a))
        let u3 := M.neg (degCast C.X111 (by omega : n + 1 - 1 = n)
          ((C.f11.f (n + 1 - 1)).toFun ((C.r0.h (n + 1)).toFun a)))
        let v1 := degCast C.X111 (by omega : n + 1 - 1 = n) ((C.r1.h (n + 1)).toFun ((C.X100.d n).toFun b))
        let v2 := degCast C.X111 (by omega : n + 1 - 1 = n) ((C.r1.h (n + 1)).toFun ((C.f00.f (n + 1)).toFun a))
        let v3 := M.neg (degCast C.X111 (by omega : n + 1 + 1 - 2 = n)
          ((fill.H (n + 1 + 1)).toFun ((C.X000.d (n + 1)).toFun a)))
        change M.add (M.add (M.add u1 u2) u3) (M.add (M.add v1 v2) v3) =
          M.add (M.add (M.add (M.add u1 v1) u2) u3) (M.add v2 v3)
        rw [ab_add_four M (M.add u1 u2) u3 (M.add v1 v2) v3]
        rw [M.add_assoc (M.add (M.add u1 v1) u2) u3 (M.add v2 v3)]
        rw [← M.add_assoc u3 v2 v3, M.add_comm u3 v2, M.add_assoc v2 u3 v3]
        rw [← M.add_assoc (M.add (M.add u1 v1) u2) v2 (M.add u3 v3)]
        apply congrArg (fun z => M.add z (M.add u3 v3))
        rw [ab_add_four M u1 u2 v1 v2, ← M.add_assoc]
      rw [hrhs_reorg, ← hr1]
      exact ab_cube_cancel M
        ((C.h11.f n).toFun ((C.g10.f n).toFun b))
        ((C.g11.f n).toFun ((C.h10.f n).toFun b))
        (degCast C.X111 (by omega : n + 1 - 1 = n) ((C.h11.f (n + 1 - 1)).toFun ((C.s0.h (n + 1)).toFun a)))
        (degCast C.X111 (by omega : n + 1 - 1 = n) ((C.t1.h (n + 1)).toFun ((C.g00.f (n + 1)).toFun a)))
        (degCast C.X111 (by omega : n + 1 - 1 = n) ((C.g11.f (n + 1 - 1)).toFun ((C.t0.h (n + 1)).toFun a)))
        (degCast C.X111 (by omega : n + 1 - 1 = n) ((C.s1.h (n + 1)).toFun ((C.h00.f (n + 1)).toFun a)))
        (degCast C.X111 (by omega : n + 1 - 1 = n) ((C.f11.f (n + 1 - 1)).toFun ((C.r0.h (n + 1)).toFun a)))
        (degCast C.X111 (by omega : n + 1 - 1 = n) ((C.r1.h (n + 1)).toFun ((C.f00.f (n + 1)).toFun a)))
        (degCast C.X111 (by omega : n + 1 - 2 + 1 = n) ((C.X111.d (n + 1 - 2)).toFun ((fill.H (n + 1)).toFun a)))
        (degCast C.X111 (by omega : n + 1 + 1 - 2 = n) ((fill.H (n + 1 + 1)).toFun ((C.X000.d (n + 1)).toFun a)))
        hfill
    · -- Second component in X011^{n+1}
      dsimp only [mappingCone, coneMapHoriz, HomotopyCube.xyFace0, HomotopyCube.xyFace1,
        HomotopyCube.xzFace0, HomotopyCube.xzFace1, ChainMap.comp, AbGroup.prod, AbGroup.sub]
      have hr0 := C.r0.homotopy (n + 1) a
      dsimp only [ChainMap.comp, AbGroup.sub] at hr0
      rw [hr0]
      rw [abHom_map_neg (C.X011.d (n - 1 + 1)), ab_neg_neg]
      rw [abHom_map_neg (C.r0.h (n + 1 + 1)), degCast_neg, degCast_neg, degCast_neg, ab_neg_neg]
      rw [degCast_d C.X011 (by omega : n + 1 - 1 = n - 1 + 1)]
      rw [degCast_trans C.X011 (by omega : n + 1 - 1 + 1 = n - 1 + 1 + 1) (by omega : n - 1 + 1 + 1 = n + 1)]
      rw [degCast_trans C.X011 (by omega : n + 1 + 1 - 1 = n + 1 - 1 + 1) (by omega : n + 1 - 1 + 1 = n + 1)]

private theorem part2 (C : HomotopyCube) (fill : CubeFilling C) :
    ∃ R : ChainHomotopy
        (ChainMap.comp (coneMapHoriz C.xzFace1) (coneMapHoriz C.xyFace0))
        (ChainMap.comp (coneMapHoriz C.xyFace1) (coneMapHoriz C.xzFace0)),
      (∀ n y,
        (R.h n).toFun (((coneIn C.f00).f n).toFun y) =
          ((coneIn C.f11).f (n - 1)).toFun ((C.r1.h n).toFun y)) ∧
      (∀ n p,
        ((coneOut C.f11).f (n - 1)).toFun ((R.h n).toFun p) =
          (C.X011.obj (n - 1 + 1)).neg
            (degCast C.X011 (by omega : n + 1 - 1 = n - 1 + 1)
              ((C.r0.h (n + 1)).toFun (((coneOut C.f00).f n).toFun p)))) ∧
      (let coneSq : HomotopySquare :=
        ⟨mappingCone C.f00, mappingCone C.f10, mappingCone C.f01, mappingCone C.f11,
         coneMapHoriz C.xyFace0, coneMapHoriz C.xyFace1,
         coneMapHoriz C.xzFace0, coneMapHoriz C.xzFace1, R⟩
       ∃ iso3 : ChainIso (mappingCone (coneMapHoriz coneSq))
           (mappingCone (coneMapHoriz coneSq.transpose)),
         ∀ n p, (iso3.toMap.f n).toFun p = doubleConeMap coneSq n p) := by
  let R := inducedConeHomotopy C fill
  refine ⟨R, ?_, ?_, ?_⟩
  · intro n y
    dsimp only [R, inducedConeHomotopy, coneIn, HomotopyCube.xzFace1, HomotopyCube.xyFace0]
    apply Prod.ext
    · dsimp only; rw [abHom_map_zero, degCast_zero, ab_add_zero]
    · dsimp only; rw [abHom_map_zero, degCast_zero, ab_neg_zero]
  · intro _ _
    rfl
  · let coneSq : HomotopySquare :=
      ⟨mappingCone C.f00, mappingCone C.f10, mappingCone C.f01, mappingCone C.f11,
       coneMapHoriz C.xyFace0, coneMapHoriz C.xyFace1,
       coneMapHoriz C.xzFace0, coneMapHoriz C.xzFace1, R⟩
    exact ⟨doubleConeIso coneSq, fun _ _ => rfl⟩

/-! ### Part 3: Positive and negative witnesses -/

private def zeroAb : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl

private def intAb : AbGroup where
  Carrier := Int
  zero := 0
  add a b := a + b
  neg a := -a
  add_assoc a b c := Int.add_assoc a b c
  add_comm a b := Int.add_comm a b
  zero_add a := Int.zero_add a
  add_left_neg a := Int.add_left_neg a

private def zeroHom (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

private def zeroCochain : Cochain where
  obj _ := zeroAb
  d _ := zeroHom zeroAb zeroAb
  d_sq _ _ := rfl

private def spikeCochain (k : Int) : Cochain where
  obj n := if n = k then intAb else zeroAb
  d n := zeroHom (if n = k then intAb else zeroAb) (if n + 1 = k then intAb else zeroAb)
  d_sq _ _ := rfl

private def zeroChainMap (X Y : Cochain) : ChainMap X Y where
  f n := zeroHom (X.obj n) (Y.obj n)
  comm n _ := abHom_map_zero (Y.d n)

private def idChainMap (X : Cochain) : ChainMap X X where
  f _ :=
    { toFun := fun x => x
      map_add := fun _ _ => rfl }
  comm _ _ := rfl

private def zeroHomotopy {X Y : Cochain} (f g : ChainMap X Y)
    (hfg : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : ChainHomotopy f g where
  h n := zeroHom (X.obj n) (Y.obj (n - 1))
  homotopy n x := by
    dsimp only [AbGroup.sub, zeroHom]
    rw [hfg n x, ab_add_right_neg, abHom_map_zero, degCast_zero, degCast_zero, (Y.obj n).zero_add]

private def abEqHom {A B : AbGroup} (h : A = B) : AbHom A B := by
  subst h
  exact { toFun := fun x => x, map_add := fun _ _ => rfl }

private def spikeShiftHom (k1 k2 d : Int) (hd : k1 - d = k2) (n : Int) :
    AbHom ((spikeCochain k1).obj n) ((spikeCochain k2).obj (n - d)) :=
  if h : n = k1 then
    abEqHom (by
      dsimp only [spikeCochain]
      have h2 : n - d = k2 := by omega
      rw [if_pos h, if_pos h2])
  else
    zeroHom ((spikeCochain k1).obj n) ((spikeCochain k2).obj (n - d))

private def posCube : HomotopyCube where
  X000 := spikeCochain 0
  X100 := zeroCochain
  X010 := zeroCochain
  X001 := zeroCochain
  X110 := zeroCochain
  X101 := zeroCochain
  X011 := zeroCochain
  X111 := spikeCochain (-2)
  f00 := zeroChainMap _ _
  f10 := zeroChainMap _ _
  f01 := zeroChainMap _ _
  f11 := zeroChainMap _ _
  g00 := zeroChainMap _ _
  g10 := zeroChainMap _ _
  g01 := zeroChainMap _ _
  g11 := zeroChainMap _ _
  h00 := zeroChainMap _ _
  h10 := zeroChainMap _ _
  h01 := zeroChainMap _ _
  h11 := zeroChainMap _ _
  s0 := zeroHomotopy _ _ (fun _ _ => rfl)
  s1 := zeroHomotopy _ _ (fun _ _ => rfl)
  t0 := zeroHomotopy _ _ (fun _ _ => rfl)
  t1 := zeroHomotopy _ _ (fun _ _ => rfl)
  r0 := zeroHomotopy _ _ (fun _ _ => rfl)
  r1 := zeroHomotopy _ _ (fun _ _ => rfl)

private def posFill : CubeFilling posCube where
  H n := spikeShiftHom 0 (-2) 2 (by omega) n
  filling n x := by
    dsimp only [posCube]
    have hd1 : ((spikeCochain (-2)).d (n - 2)).toFun
        ((spikeShiftHom 0 (-2) 2 (by omega) n).toFun x) =
        ((spikeCochain (-2)).obj (n - 2 + 1)).zero := rfl
    have hd0 : ((spikeCochain 0).d n).toFun x = ((spikeCochain 0).obj (n + 1)).zero := rfl
    rw [hd1, degCast_zero, hd0, abHom_map_zero, degCast_zero]
    have h0 : ∀ (M : AbGroup), M.sub M.zero M.zero = M.zero := fun M => by
      dsimp only [AbGroup.sub]; rw [ab_neg_zero, M.zero_add]
    rw [h0]
    dsimp only [cubeObstruction, posCube, zeroChainMap, zeroHomotopy, zeroHom]
    rw [h0, ((spikeCochain (-2)).obj (n - 1)).zero_add,
        ((spikeCochain (-2)).obj (n - 1)).zero_add]

private def negS1 :
    ChainHomotopy
      (ChainMap.comp (zeroChainMap zeroCochain (spikeCochain (-1)))
        (zeroChainMap (spikeCochain 0) zeroCochain))
      (ChainMap.comp (zeroChainMap zeroCochain (spikeCochain (-1)))
        (zeroChainMap (spikeCochain 0) zeroCochain)) where
  h n := spikeShiftHom 0 (-1) 1 (by omega) n
  homotopy n x := by
    have hL : ∀ (M : AbGroup), M.sub M.zero M.zero = M.zero := fun M => by
      dsimp only [AbGroup.sub]; rw [ab_neg_zero, M.zero_add]
    have hd1 : ((spikeCochain (-1)).d (n - 1)).toFun
        ((spikeShiftHom 0 (-1) 1 (by omega) n).toFun x) =
        ((spikeCochain (-1)).obj (n - 1 + 1)).zero := rfl
    have hd0 : ((spikeCochain 0).d n).toFun x = ((spikeCochain 0).obj (n + 1)).zero := rfl
    rw [hd1, degCast_zero, hd0, abHom_map_zero, degCast_zero,
        ((spikeCochain (-1)).obj n).zero_add]
    exact hL ((spikeCochain (-1)).obj n)

private def negCube : HomotopyCube where
  X000 := spikeCochain 0
  X100 := zeroCochain
  X010 := zeroCochain
  X001 := spikeCochain 0
  X110 := zeroCochain
  X101 := zeroCochain
  X011 := zeroCochain
  X111 := spikeCochain (-1)
  f00 := zeroChainMap _ _
  f10 := zeroChainMap _ _
  f01 := zeroChainMap _ _
  f11 := zeroChainMap _ _
  g00 := zeroChainMap _ _
  g10 := zeroChainMap _ _
  g01 := zeroChainMap _ _
  g11 := zeroChainMap _ _
  h00 := idChainMap (spikeCochain 0)
  h10 := zeroChainMap _ _
  h01 := zeroChainMap _ _
  h11 := zeroChainMap _ _
  s0 := zeroHomotopy _ _ (fun _ _ => rfl)
  s1 := negS1
  t0 := zeroHomotopy _ _ (fun _ _ => rfl)
  t1 := zeroHomotopy _ _ (fun _ _ => rfl)
  r0 := zeroHomotopy _ _ (fun _ _ => rfl)
  r1 := zeroHomotopy _ _ (fun _ _ => rfl)

private theorem negCube_no_filling : IsEmpty (CubeFilling negCube) := by
  refine ⟨fun fill => ?_⟩
  let x1 : (negCube.X000.obj 0).Carrier := (1 : Int)
  have h := fill.filling (0 : Int) x1
  have hd1 : (negCube.X111.d ((0 : Int) - 2)).toFun ((fill.H (0 : Int)).toFun x1) =
      (negCube.X111.obj ((0 : Int) - 2 + 1)).zero := rfl
  have hd0 : (negCube.X000.d (0 : Int)).toFun x1 = (negCube.X000.obj ((0 : Int) + 1)).zero := rfl
  rw [hd1, degCast_zero, hd0, abHom_map_zero, degCast_zero] at h
  have hL : (negCube.X111.obj ((0 : Int) - 1)).sub
      (negCube.X111.obj ((0 : Int) - 1)).zero
      (negCube.X111.obj ((0 : Int) - 1)).zero = (0 : Int) := rfl
  have hR : cubeObstruction negCube (0 : Int) x1 = (-1 : Int) := rfl
  rw [hL, hR] at h
  change (0 : Int) = (-1 : Int) at h
  omega

private theorem negCube_no_cone_homotopy :
    IsEmpty (ChainHomotopy
      (ChainMap.comp (coneMapHoriz negCube.xzFace1) (coneMapHoriz negCube.xyFace0))
      (ChainMap.comp (coneMapHoriz negCube.xyFace1) (coneMapHoriz negCube.xzFace0))) := by
  refine ⟨fun R => ?_⟩
  let p0 : ((mappingCone negCube.f00).obj (-1 : Int)).Carrier := ((), (1 : Int))
  have h := R.homotopy (-1 : Int) p0
  dsimp only [HomotopyCube.xzFace1, HomotopyCube.xyFace0] at h
  have hd1 : ((mappingCone negCube.f11).d ((-1 : Int) - 1)).toFun ((R.h (-1 : Int)).toFun p0) =
      ((mappingCone negCube.f11).obj ((-1 : Int) - 1 + 1)).zero := by
    apply Prod.ext
    · exact (intAb).zero_add (0 : Int)
    · rfl
  have hd0 : ((mappingCone negCube.f00).d (-1 : Int)).toFun p0 =
      ((mappingCone negCube.f00).obj ((-1 : Int) + 1)).zero := by
    apply Prod.ext
    · rfl
    · rfl
  rw [hd1, degCast_zero, hd0, abHom_map_zero, degCast_zero,
      ((mappingCone negCube.f11).obj (-1 : Int)).zero_add] at h
  have h1 := congrArg Prod.fst h
  change (-1 : Int) = (0 : Int) at h1
  omega

private theorem part3 :
    ((∃ (C : HomotopyCube) (fill : CubeFilling C) (x : (C.X000.obj 0).Carrier),
        x ≠ (C.X000.obj 0).zero ∧
        (fill.H 0).toFun x ≠ (C.X111.obj (0 - 2)).zero) ∧
     (∃ (C : HomotopyCube),
        (IsEmpty (CubeFilling C)) ∧
        (IsEmpty (ChainHomotopy
          (ChainMap.comp (coneMapHoriz C.xzFace1) (coneMapHoriz C.xyFace0))
          (ChainMap.comp (coneMapHoriz C.xyFace1) (coneMapHoriz C.xzFace0)))))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨posCube, posFill, (1 : Int), ?_, ?_⟩
    · change (1 : Int) ≠ (0 : Int); decide
    · change (1 : Int) ≠ (0 : Int); decide
  · exact ⟨negCube, negCube_no_filling, negCube_no_cone_homotopy⟩

end OMA.P_mo_379061

theorem OMA.solution : type_of% @OMA.S_mo_379061.main :=
  ⟨OMA.P_mo_379061.part1, OMA.P_mo_379061.part2, OMA.P_mo_379061.part3⟩
