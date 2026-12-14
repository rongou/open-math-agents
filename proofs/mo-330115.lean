import OMAStatements.S_mo_330115

open OMA.S_mo_330115

namespace OMA.P_mo_330115

section RingModLemmas

variable {R : Type} [CommRing R]

lemma rm_neg_zero (M : RingMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [M.add_zero] at h
  exact h

lemma rm_neg_neg (M : RingMod R) (x : M.Carrier) : M.neg (M.neg x) = x := by
  have h1 := M.add_left_neg (M.neg x)
  have h2 := congrArg (fun t => M.add t x) h1
  rw [M.zero_add, M.add_assoc, M.add_left_neg, M.add_zero] at h2
  exact h2

lemma rm_neg_add (M : RingMod R) (u v : M.Carrier) :
    M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
  have h1 : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
    calc M.add (M.add (M.neg u) (M.neg v)) (M.add u v)
        = M.add (M.add (M.neg u) u) (M.add (M.neg v) v) := by
          rw [M.add_assoc, ← M.add_assoc (M.neg v), M.add_comm (M.neg v) u,
            M.add_assoc u, ← M.add_assoc]
      _ = M.zero := by rw [M.add_left_neg, M.add_left_neg, M.zero_add]
  have h2 := congrArg (fun t => M.add t (M.neg (M.add u v))) h1
  rw [M.zero_add, M.add_assoc, M.add_comm (M.add u v), M.add_left_neg, M.add_zero] at h2
  exact h2.symm

lemma rm_sub_self (M : RingMod R) (x : M.Carrier) : M.sub x x = M.zero := by
  change M.add x (M.neg x) = M.zero
  rw [M.add_comm, M.add_left_neg]

lemma rm_sub_zero (M : RingMod R) (x : M.Carrier) : M.sub x M.zero = x := by
  change M.add x (M.neg M.zero) = x
  rw [rm_neg_zero, M.add_zero]

lemma rm_zero_sub (M : RingMod R) (x : M.Carrier) : M.sub M.zero x = M.neg x := by
  change M.add M.zero (M.neg x) = M.neg x
  rw [M.zero_add]

lemma rm_neg_sub (M : RingMod R) (x y : M.Carrier) : M.neg (M.sub x y) = M.sub y x := by
  change M.neg (M.add x (M.neg y)) = M.add y (M.neg x)
  rw [rm_neg_add, rm_neg_neg, M.add_comm]

lemma rm_add4 (M : RingMod R) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc c, ← M.add_assoc]

lemma rm_sub_add_sub (M : RingMod R) (x y z : M.Carrier) :
    M.add (M.sub x y) (M.sub y z) = M.sub x z := by
  change M.add (M.add x (M.neg y)) (M.add y (M.neg z)) = M.add x (M.neg z)
  rw [M.add_assoc x (M.neg y) (M.add y (M.neg z)), ← M.add_assoc (M.neg y) y (M.neg z),
    M.add_left_neg, M.zero_add]

lemma rm_sub_sub_sub_right (M : RingMod R) (x y z : M.Carrier) :
    M.sub (M.sub x z) (M.sub y z) = M.sub x y := by
  change M.add (M.add x (M.neg z)) (M.neg (M.add y (M.neg z))) = M.add x (M.neg y)
  rw [rm_neg_add, rm_neg_neg, rm_add4, M.add_left_neg, M.add_zero]

lemma rm_sub_sub_sub_left (M : RingMod R) (x y z : M.Carrier) :
    M.sub (M.sub x y) (M.sub x z) = M.sub z y := by
  change M.add (M.add x (M.neg y)) (M.neg (M.add x (M.neg z))) = M.add z (M.neg y)
  rw [rm_neg_add, rm_neg_neg, rm_add4, M.add_comm x (M.neg x), M.add_left_neg, M.zero_add,
    M.add_comm]

lemma rm_sub_add_cancel (M : RingMod R) (x y : M.Carrier) :
    M.add (M.sub x y) y = x := by
  change M.add (M.add x (M.neg y)) y = x
  rw [M.add_assoc, M.add_left_neg, M.add_zero]

lemma rm_add_sub_cancel (M : RingMod R) (x y : M.Carrier) :
    M.sub (M.add x y) y = x := by
  change M.add (M.add x y) (M.neg y) = x
  rw [M.add_assoc, M.add_comm y (M.neg y), M.add_left_neg, M.add_zero]

lemma rm_sub_add_distrib (M : RingMod R) (x1 x2 y1 y2 : M.Carrier) :
    M.sub (M.add x1 x2) (M.add y1 y2) = M.add (M.sub x1 y1) (M.sub x2 y2) := by
  change M.add (M.add x1 x2) (M.neg (M.add y1 y2)) = M.add (M.add x1 (M.neg y1)) (M.add x2 (M.neg y2))
  rw [rm_neg_add, rm_add4]

lemma rm_sub_of_add_eq (M : RingMod R) {a b c d : M.Carrier}
    (h : M.add a b = M.sub c d) : M.sub c a = M.add d b := by
  have h1 := congrArg (fun t => M.sub c t) h
  change M.add c (M.neg (M.add a b)) = M.add c (M.neg (M.add c (M.neg d))) at h1
  rw [rm_neg_add, rm_neg_add, rm_neg_neg, ← M.add_assoc c (M.neg a) (M.neg b),
    ← M.add_assoc c (M.neg c) d, M.add_comm c (M.neg c), M.add_left_neg, M.zero_add] at h1
  have h2 := congrArg (fun t => M.add t b) h1
  rw [M.add_assoc, M.add_left_neg, M.add_zero] at h2
  exact h2

lemma rm_part1b_alg (M : RingMod R) (x1 x2 x3 x4 y1 y2 z1 z2 w1 w2 : M.Carrier)
    (hy : M.sub y1 y2 = M.sub x1 x2)
    (hz : M.sub z1 z2 = M.sub x3 x4) :
    M.add w1 w2 =
      M.add
        (M.sub (M.sub x1 x3) (M.sub (M.sub y1 w1) z1))
        (M.sub (M.sub y2 (M.sub (M.sub x2 x4) w2)) z2) := by
  have hL : M.sub (M.sub x1 x3) (M.sub (M.sub y1 w1) z1) =
      M.add (M.add (M.sub x1 y1) (M.sub z1 x3)) w1 := by
    change M.add (M.add x1 (M.neg x3)) (M.neg (M.add (M.add y1 (M.neg w1)) (M.neg z1))) =
      M.add (M.add (M.add x1 (M.neg y1)) (M.add z1 (M.neg x3))) w1
    rw [rm_neg_add, rm_neg_add, rm_neg_neg, rm_neg_neg]
    rw [M.add_assoc (M.neg y1) w1 z1, M.add_comm w1 z1, ← M.add_assoc (M.neg y1) z1 w1]
    rw [← M.add_assoc (M.add x1 (M.neg x3)) (M.add (M.neg y1) z1) w1]
    rw [rm_add4 (M := M) x1 (M.neg x3) (M.neg y1) z1, M.add_comm (M.neg x3) z1]
  have hR : M.sub (M.sub y2 (M.sub (M.sub x2 x4) w2)) z2 =
      M.add (M.add (M.sub y2 x2) (M.sub x4 z2)) w2 := by
    change M.add (M.add y2 (M.neg (M.add (M.add x2 (M.neg x4)) (M.neg w2)))) (M.neg z2) =
      M.add (M.add (M.add y2 (M.neg x2)) (M.add x4 (M.neg z2))) w2
    rw [rm_neg_add, rm_neg_add, rm_neg_neg, rm_neg_neg]
    rw [← M.add_assoc y2 (M.add (M.neg x2) x4) w2]
    rw [M.add_assoc (M.add y2 (M.add (M.neg x2) x4)) w2 (M.neg z2), M.add_comm w2 (M.neg z2),
      ← M.add_assoc (M.add y2 (M.add (M.neg x2) x4)) (M.neg z2) w2]
    rw [← M.add_assoc y2 (M.neg x2) x4, M.add_assoc (M.add y2 (M.neg x2)) x4 (M.neg z2)]
  have hZero1 : M.add (M.sub x1 y1) (M.sub y2 x2) = M.zero := by
    change M.add (M.add x1 (M.neg y1)) (M.add y2 (M.neg x2)) = M.zero
    have hc : M.sub (M.sub x1 x2) (M.sub y1 y2) = M.zero := by rw [hy, rm_sub_self]
    change M.add (M.add x1 (M.neg x2)) (M.neg (M.add y1 (M.neg y2))) = M.zero at hc
    rw [rm_neg_add, rm_neg_neg, rm_add4 (M := M) x1 (M.neg x2) (M.neg y1) y2,
      M.add_comm (M.neg x2) y2] at hc
    exact hc
  have hZero2 : M.add (M.sub z1 x3) (M.sub x4 z2) = M.zero := by
    change M.add (M.add z1 (M.neg x3)) (M.add x4 (M.neg z2)) = M.zero
    have hc : M.sub (M.sub z1 z2) (M.sub x3 x4) = M.zero := by rw [hz, rm_sub_self]
    change M.add (M.add z1 (M.neg z2)) (M.neg (M.add x3 (M.neg x4))) = M.zero at hc
    rw [rm_neg_add, rm_neg_neg, rm_add4 (M := M) z1 (M.neg z2) (M.neg x3) x4,
      M.add_comm (M.neg z2) x4] at hc
    exact hc
  rw [hL, hR, rm_add4, rm_add4 (M := M) (M.sub x1 y1) (M.sub z1 x3) (M.sub y2 x2) (M.sub x4 z2),
    hZero1, hZero2, M.zero_add, M.zero_add]

lemma rm_part3a_alg (M : RingMod R) (r1φ1 r0φ0 φ01r1 φ01r0 dφ01 dk1 k1d dk0 k0d : M.Carrier)
    (hk1 : M.add dk1 k1d = M.sub r1φ1 φ01r1)
    (hk0 : M.add dk0 k0d = M.sub r0φ0 φ01r0) :
    M.sub (M.sub r1φ1 r0φ0) (M.sub (M.add dφ01 dk1) dk0) =
      M.sub (M.add (M.sub (M.sub φ01r1 φ01r0) dφ01) k1d) k0d := by
  have h1 := rm_sub_of_add_eq M hk1
  have h0 := rm_sub_of_add_eq M hk0
  have hL : M.sub (M.sub r1φ1 r0φ0) (M.sub (M.add dφ01 dk1) dk0) =
      M.sub (M.sub (M.sub r1φ1 dk1) (M.sub r0φ0 dk0)) dφ01 := by
    change M.add (M.add r1φ1 (M.neg r0φ0)) (M.neg (M.add (M.add dφ01 dk1) (M.neg dk0))) =
      M.add (M.add (M.add r1φ1 (M.neg dk1)) (M.neg (M.add r0φ0 (M.neg dk0)))) (M.neg dφ01)
    rw [rm_neg_add, rm_neg_add, rm_neg_neg]
    rw [rm_neg_add, rm_neg_neg]
    rw [M.add_comm (M.neg dφ01) (M.neg dk1), M.add_assoc (M.neg dk1) (M.neg dφ01) dk0,
      M.add_comm (M.neg dφ01) dk0, ← M.add_assoc (M.neg dk1) dk0 (M.neg dφ01)]
    rw [← M.add_assoc (M.add r1φ1 (M.neg r0φ0)) (M.add (M.neg dk1) dk0) (M.neg dφ01)]
    rw [rm_add4 (M := M) r1φ1 (M.neg r0φ0) (M.neg dk1) dk0]
  rw [hL, h1, h0]
  change M.add (M.add (M.add φ01r1 k1d) (M.neg (M.add φ01r0 k0d))) (M.neg dφ01) =
    M.add (M.add (M.add (M.add φ01r1 (M.neg φ01r0)) (M.neg dφ01)) k1d) (M.neg k0d)
  rw [rm_neg_add, rm_add4 (M := M) φ01r1 k1d (M.neg φ01r0) (M.neg k0d)]
  rw [M.add_assoc (M.add φ01r1 (M.neg φ01r0)) (M.neg dφ01) k1d,
    M.add_assoc (M.add φ01r1 (M.neg φ01r0)) (M.add (M.neg dφ01) k1d) (M.neg k0d),
    M.add_assoc (M.neg dφ01) k1d (M.neg k0d)]
  rw [M.add_assoc (M.add φ01r1 (M.neg φ01r0)) (M.add k1d (M.neg k0d)) (M.neg dφ01),
    M.add_comm (M.add k1d (M.neg k0d)) (M.neg dφ01)]

lemma rm_smul_zero (M : RingMod R) (r : R) : M.smul r M.zero = M.zero := by
  have h1 := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

lemma rm_smul_neg (M : RingMod R) (r : R) (x : M.Carrier) :
    M.neg (M.smul r x) = M.smul r (M.neg x) := by
  have h1 : M.add (M.smul r (M.neg x)) (M.smul r x) = M.zero := by
    rw [← M.smul_add, M.add_left_neg, rm_smul_zero]
  have h2 := congrArg (fun t => M.add t (M.neg (M.smul r x))) h1
  rw [M.zero_add, M.add_assoc, M.add_comm (M.smul r x), M.add_left_neg, M.add_zero] at h2
  exact h2.symm

lemma rm_smul_sub (M : RingMod R) (r : R) (x y : M.Carrier) :
    M.sub (M.smul r x) (M.smul r y) = M.smul r (M.sub x y) := by
  change M.add (M.smul r x) (M.neg (M.smul r y)) = M.smul r (M.add x (M.neg y))
  rw [rm_smul_neg, M.smul_add]

lemma rlin_map_zero {M N : RingMod R} (f : RLin M N) : f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

lemma rlin_map_neg {M N : RingMod R} (f : RLin M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h1 : N.add (f.toFun (M.neg x)) (f.toFun x) = N.zero := by
    rw [← f.map_add, M.add_left_neg, rlin_map_zero]
  have h2 := congrArg (fun t => N.add t (N.neg (f.toFun x))) h1
  rw [N.zero_add, N.add_assoc, N.add_comm (f.toFun x), N.add_left_neg, N.add_zero] at h2
  exact h2

lemma rlin_map_sub {M N : RingMod R} (f : RLin M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  change f.toFun (M.add x (M.neg y)) = N.add (f.toFun x) (N.neg (f.toFun y))
  rw [f.map_add, rlin_map_neg]

end RingModLemmas

section SemiLinLemmas

variable {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}

lemma semilin_map_zero {M : RingMod R} {N : RingMod S} (f : SemiLin ρ M N) :
    f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

lemma semilin_map_neg {M : RingMod R} {N : RingMod S} (f : SemiLin ρ M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h1 : N.add (f.toFun (M.neg x)) (f.toFun x) = N.zero := by
    rw [← f.map_add, M.add_left_neg, semilin_map_zero]
  have h2 := congrArg (fun t => N.add t (N.neg (f.toFun x))) h1
  rw [N.zero_add, N.add_assoc, N.add_comm (f.toFun x), N.add_left_neg, N.add_zero] at h2
  exact h2

lemma semilin_map_sub {M : RingMod R} {N : RingMod S} (f : SemiLin ρ M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  change f.toFun (M.add x (M.neg y)) = N.add (f.toFun x) (N.neg (f.toFun y))
  rw [f.map_add, semilin_map_neg]

end SemiLinLemmas

section CastLemmas

variable {R : Type} [CommRing R]

lemma cast_add (C : Complex R) {m1 m2 : Int} (hm : m1 = m2) (u v : (C.obj m1).Carrier) :
    (hm ▸ (C.obj m1).add u v : (C.obj m2).Carrier) =
      (C.obj m2).add (hm ▸ u) (hm ▸ v) := by
  subst hm; rfl

lemma cast_sub (C : Complex R) {m1 m2 : Int} (hm : m1 = m2) (u v : (C.obj m1).Carrier) :
    (hm ▸ (C.obj m1).sub u v : (C.obj m2).Carrier) =
      (C.obj m2).sub (hm ▸ u) (hm ▸ v) := by
  subst hm; rfl

lemma cast_smul (C : Complex R) {m1 m2 : Int} (hm : m1 = m2) (r : R) (u : (C.obj m1).Carrier) :
    (hm ▸ (C.obj m1).smul r u : (C.obj m2).Carrier) = (C.obj m2).smul r (hm ▸ u) := by
  subst hm; rfl

lemma cast_inj (C : Complex R) {m1 m2 : Int} (hm : m1 = m2) (u v : (C.obj m1).Carrier)
    (h : (hm ▸ u : (C.obj m2).Carrier) = (hm ▸ v : (C.obj m2).Carrier)) : u = v := by
  subst hm; exact h

lemma cast_rlin (C D : Complex R) (f : ∀ n : Int, RLin (C.obj n) (D.obj n))
    {m1 m2 : Int} (hm : m1 = m2) (u : (C.obj m1).Carrier) :
    (f m2).toFun (hm ▸ u) = hm ▸ (f m1).toFun u := by
  subst hm; rfl

lemma cast_symm (C : Complex R) {m1 m2 : Int} (h1 : m1 = m2) (h2 : m2 = m1)
    (u : (C.obj m1).Carrier) :
    (h2 ▸ (h1 ▸ u) : (C.obj m1).Carrier) = u := by
  subst h1; rfl

lemma h01_at_pred {E F : Complex R} {f g : ChainMap E F}
    (h01 : ChainHomotopy f g) (m n : Int) (hm : m + 1 = n) (b : (E.obj n).Carrier) :
    (F.obj n).sub ((f.f n).toFun b) ((g.f n).toFun b) =
      (F.obj n).add
        (hm ▸ (F.d m).toFun ((h01.h m).toFun (hm.symm ▸ b)))
        ((h01.h n).toFun ((E.d n).toFun b)) := by
  subst hm; exact h01.homotopy m b

lemma nullhom_at_pred {R0 : Type} [CommRing R0] {ρ : RingMap R0 R}
    {E : Complex R0} {F : Complex R} {γ : SemiShiftMap ρ E F}
    (s : ∀ m : Int, SemiLin ρ (E.obj (m + 1 + 1)) (F.obj m))
    (hs : ∀ (m : Int) (x : (E.obj (m + 1 + 1)).Carrier),
      (γ.h (m + 1)).toFun x =
        (F.obj (m + 1)).sub ((F.d m).toFun ((s m).toFun x))
          ((s (m + 1)).toFun ((E.d (m + 1 + 1)).toFun x)))
    (m n : Int) (hm : m + 1 = n) (hm2 : n + 1 = m + 1 + 1) (x : (E.obj (n + 1)).Carrier) :
    (γ.h n).toFun x =
      (F.obj n).sub
        (hm ▸ (F.d m).toFun ((s m).toFun (hm2 ▸ x)))
        ((s n).toFun ((E.d (n + 1)).toFun x)) := by
  subst hm; exact hs m x

lemma semihom_at_pred {R0 : Type} [CommRing R0] {ρ : RingMap R0 R}
    {E : Complex R0} {F : Complex R} {f g : SemiChainMap ρ E F}
    (k : SemiChainHomotopy f g) (m n : Int) (hm : m + 1 = n) (x : (E.obj n).Carrier) :
    (F.obj n).sub ((f.f n).toFun x) ((g.f n).toFun x) =
      (F.obj n).add
        (hm ▸ (F.d m).toFun ((k.h m).toFun (hm.symm ▸ x)))
        ((k.h n).toFun ((E.d n).toFun x)) := by
  subst hm; exact k.homotopy m x

end CastLemmas

/-! Parts (1a) and (2b) -/

section Part1aAnd2b

def CohomEq01 {k : Type} [Field k] {X : RingedCover2 k} {E F : Cover2Complex X}
    (φ ψ : Cover2Mor E F) : Prop :=
  ∀ (n : Int) (x : (E.U01.obj (n + 1)).Carrier),
    IsCocycle E.U01 (n + 1) x →
    IsCoboundary F.U01 n
      ((F.U01.obj (n + 1)).sub ((φ.m01.f (n + 1)).toFun x) ((ψ.m01.f (n + 1)).toFun x))

lemma derivedEq2_cohomEq01 {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} {φ ψ : Cover2Mor E F}
    (h : DerivedEq2 φ ψ) : CohomEq01 φ ψ := by
  induction h with
  | @of_homotopy E' F' _ _ hh =>
    rcases hh with ⟨h⟩
    intro n x hx
    refine ⟨(h.h01.h n).toFun x, ?_⟩
    have hht := h.h01.homotopy n x
    have hdx : (E'.U01.d (n + 1)).toFun x = (E'.U01.obj (n + 1 + 1)).zero := hx
    rw [hdx, rlin_map_zero, (F'.U01.obj (n + 1)).add_zero] at hht
    exact hht.symm
  | @refl _ F' _ =>
    intro n x _
    refine ⟨(F'.U01.obj n).zero, ?_⟩
    rw [rlin_map_zero, rm_sub_self]
  | @symm _ F' _ _ _ ih =>
    intro n x hx
    rcases ih n x hx with ⟨w, hw⟩
    refine ⟨(F'.U01.obj n).neg w, ?_⟩
    rw [rlin_map_neg, hw, rm_neg_sub]
  | @trans _ F' _ _ _ _ _ ih1 ih2 =>
    intro n x hx
    rcases ih1 n x hx with ⟨w1, hw1⟩
    rcases ih2 n x hx with ⟨w2, hw2⟩
    refine ⟨(F'.U01.obj n).add w1 w2, ?_⟩
    rw [(F'.U01.d n).map_add, hw1, hw2, rm_sub_add_sub]
  | @cancel_left _ F' G' s' φ' ψ' hs _ ih =>
    intro n x hx
    have hφc : IsCocycle F'.U01 (n + 1) ((φ'.m01.f (n + 1)).toFun x) := by
      change (F'.U01.d (n + 1)).toFun ((φ'.m01.f (n + 1)).toFun x) = _
      rw [φ'.m01.comm, hx, rlin_map_zero]
    have hψc : IsCocycle F'.U01 (n + 1) ((ψ'.m01.f (n + 1)).toFun x) := by
      change (F'.U01.d (n + 1)).toFun ((ψ'.m01.f (n + 1)).toFun x) = _
      rw [ψ'.m01.comm, hx, rlin_map_zero]
    have hzc : IsCocycle F'.U01 (n + 1)
        ((F'.U01.obj (n + 1)).sub ((φ'.m01.f (n + 1)).toFun x) ((ψ'.m01.f (n + 1)).toFun x)) := by
      change (F'.U01.d (n + 1)).toFun _ = _
      rw [rlin_map_sub, hφc, hψc, rm_sub_self]
    have hsz : IsCoboundary G'.U01 n
        ((s'.m01.f (n + 1)).toFun
          ((F'.U01.obj (n + 1)).sub ((φ'.m01.f (n + 1)).toFun x) ((ψ'.m01.f (n + 1)).toFun x))) := by
      rcases ih n x hx with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [rlin_map_sub]
      exact hw
    exact hs.2.2.1 n _ hzc hsz
  | @cancel_right _ _ F' t' φ' ψ' ht _ ih =>
    intro n y hy
    rcases ht.2.2.2 n y hy with ⟨x, hx, w, hw⟩
    rcases ih n x hx with ⟨u, hu⟩
    refine ⟨(F'.U01.obj n).sub u
      ((F'.U01.obj n).sub ((φ'.m01.f n).toFun w) ((ψ'.m01.f n).toFun w)), ?_⟩
    rw [rlin_map_sub, rlin_map_sub, φ'.m01.comm, ψ'.m01.comm, hw, rlin_map_sub, rlin_map_sub]
    have hu' : (F'.U01.d n).toFun u =
        (F'.U01.obj (n + 1)).sub ((φ'.m01.f (n + 1)).toFun ((t'.m01.f (n + 1)).toFun x))
          ((ψ'.m01.f (n + 1)).toFun ((t'.m01.f (n + 1)).toFun x)) := hu
    rw [hu']
    have hAlg : ∀ (M : RingMod X.R01) (a b c d : M.Carrier),
        M.sub (M.sub a b) (M.sub (M.sub a c) (M.sub b d)) = M.sub c d := by
      intro M a b c d
      change M.add (M.add a (M.neg b))
        (M.neg (M.add (M.add a (M.neg c)) (M.neg (M.add b (M.neg d))))) = M.add c (M.neg d)
      rw [rm_neg_add, rm_neg_add, rm_neg_neg, rm_neg_neg]
      calc M.add (M.add a (M.neg b)) (M.add (M.add (M.neg a) c) (M.add b (M.neg d)))
          = M.add (M.add a (M.neg a)) (M.add (M.add (M.neg b) b) (M.add c (M.neg d))) := by
            rw [rm_add4 (M := M) (M.neg a) c b (M.neg d)]
            rw [← M.add_assoc (M.add a (M.neg b)), rm_add4 (M := M) a (M.neg b) (M.neg a) b]
            rw [M.add_assoc]
        _ = M.add c (M.neg d) := by
            rw [M.add_comm a (M.neg a), M.add_left_neg, M.add_left_neg, M.zero_add, M.zero_add]
    exact hAlg _ _ _ _ _

lemma rlin_ext {R : Type} [CommRing R] {M N : RingMod R} {f g : RLin M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

lemma chainMap_ext {R : Type} [CommRing R] {E F : Complex R} {f g : ChainMap E F}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f; cases g; congr; funext n; exact rlin_ext (h n)

lemma cover2Mor_ext {k : Type} [Field k] {X : RingedCover2 k} {E F : Cover2Complex X}
    {φ ψ : Cover2Mor E F}
    (h0 : ∀ n x, (φ.m0.f n).toFun x = (ψ.m0.f n).toFun x)
    (h1 : ∀ n x, (φ.m1.f n).toFun x = (ψ.m1.f n).toFun x)
    (h01 : ∀ n x, (φ.m01.f n).toFun x = (ψ.m01.f n).toFun x) : φ = ψ := by
  cases φ; cases ψ
  congr 1
  · exact chainMap_ext h0
  · exact chainMap_ext h1
  · exact chainMap_ext h01

def idRingMap (k : Type) [Field k] : RingMap k k where
  toFun := id
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def trivCover2 (k : Type) [Field k] : RingedCover2 k where
  R0 := k
  R1 := k
  R01 := k
  inst0 := inferInstance
  inst1 := inferInstance
  inst01 := inferInstance
  alg0 := idRingMap k
  alg1 := idRingMap k
  alg01 := idRingMap k
  res0 := idRingMap k
  res1 := idRingMap k
  alg_res0 := fun _ => rfl
  alg_res1 := fun _ => rfl

def ptComplex (k : Type) [Field k] (r : Nat) : Complex k where
  obj := fun n => freeMod k (if n = 0 then r else 0)
  d := fun _ => {
    toFun := fun _ _ => 0
    map_add := fun _ _ => by funext _; simp [freeMod]
    map_smul := fun _ _ => by funext _; simp [freeMod]
  }
  d_sq := fun _ _ => rfl

lemma ptComplex_isBoundedFree (k : Type) [Field k] (r : Nat) : (ptComplex k r).IsBoundedFree := by
  constructor
  · refine ⟨0, 0, fun n hn x => ?_⟩
    have hne : n ≠ 0 := by omega
    dsimp only [ptComplex]
    funext i
    have hi_lt : i.1 < (if n = 0 then r else 0) := i.2
    have h0 : (if n = 0 then r else 0) = 0 := if_neg hne
    omega
  · intro n
    exact ⟨if n = 0 then r else 0, RLin.id _, RLin.id _, fun _ => rfl, fun _ => rfl⟩

def zeroSemi {k : Type} [Field k] (E F : Complex k) :
    SemiChainMap (idRingMap k) E F where
  f := fun n => {
    toFun := fun _ => (F.obj n).zero
    map_add := fun _ _ => ((F.obj n).zero_add _).symm
    map_smul := fun r _ => (rm_smul_zero (F.obj n) r).symm
  }
  comm := fun n _ => rlin_map_zero (F.d n)

def zeroChainMap {R : Type} [CommRing R] (E F : Complex R) : ChainMap E F where
  f := fun n => {
    toFun := fun _ => (F.obj n).zero
    map_add := fun _ _ => ((F.obj n).zero_add _).symm
    map_smul := fun r _ => (rm_smul_zero (F.obj n) r).symm
  }
  comm := fun n _ => rlin_map_zero (F.d n)

def shearEndo (k : Type) [Field k] (s : k) (n : Int) :
    RLin ((ptComplex k 2).obj n) ((ptComplex k 2).obj n) where
  toFun := fun v i =>
    if h : n = 0 then
      if i.1 = 0 then v ⟨0, by rw [if_pos h]; omega⟩ + s * v ⟨1, by rw [if_pos h]; omega⟩ else v i
    else v i
  map_add := fun x y => by
    funext i
    dsimp only [ptComplex, freeMod]
    by_cases h : n = 0
    · simp only [dif_pos h]
      by_cases hi : i.1 = 0
      · simp only [if_pos hi, mul_add]
        rw [add_assoc, add_assoc, ← add_assoc (y ⟨0, _⟩),
          add_comm (y ⟨0, _⟩) (s * x ⟨1, _⟩), add_assoc (s * x ⟨1, _⟩)]
      · simp only [if_neg hi]
    · simp only [dif_neg h]
  map_smul := fun r x => by
    funext i
    dsimp only [ptComplex, freeMod]
    by_cases h : n = 0
    · simp only [dif_pos h]
      by_cases hi : i.1 = 0
      · simp only [if_pos hi, mul_add]
        rw [← mul_assoc r s, mul_comm r s, mul_assoc s r]
      · simp only [if_neg hi]
    · simp only [dif_neg h]

lemma k_zero_ne_one (k : Type) [Field k] : (0 : k) ≠ 1 := by
  intro h
  rcases exists_pair_ne k with ⟨x, y, hxy⟩
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

def shearChainMap (k : Type) [Field k] (s : k) :
    ChainMap (ptComplex k 2) (ptComplex k 2) where
  f := shearEndo k s
  comm := fun n _ => by
    funext i
    dsimp only [ptComplex, shearEndo, freeMod]
    by_cases h : n + 1 = 0
    · simp only [dif_pos h]
      by_cases hi : i.1 = 0
      · simp only [if_pos hi, mul_zero, add_zero]
      · simp only [if_neg hi]
    · simp only [dif_neg h]

lemma part1a_and_2b (k : Type) [Field k] :
    ∃ (X : RingedCover2 k) (E : Cover2Complex X) (α αInv : Cover2Mor E E),
      E.IsBoundedLocallyFree ∧
      α.comp αInv = Cover2Mor.id E ∧ αInv.comp α = Cover2Mor.id E ∧
      Nonempty (ChainHomotopy α.m0 (ChainMap.id E.U0)) ∧
      Nonempty (ChainHomotopy α.m1 (ChainMap.id E.U1)) ∧
      ¬ DerivedEq2 α (Cover2Mor.id E) := by
  let X := trivCover2 k
  let E : Cover2Complex X := {
    U0 := ptComplex k 0
    U1 := ptComplex k 0
    U01 := ptComplex k 2
    r0 := zeroSemi (ptComplex k 0) (ptComplex k 2)
    r1 := zeroSemi (ptComplex k 0) (ptComplex k 2)
  }
  let α : Cover2Mor E E := {
    m0 := ChainMap.id E.U0
    m1 := ChainMap.id E.U1
    m01 := shearChainMap k 1
    comm0 := fun n _ => by
      funext i
      dsimp only [E, zeroSemi, ptComplex, shearChainMap, shearEndo, freeMod]
      split_ifs <;> simp
    comm1 := fun n _ => by
      funext i
      dsimp only [E, zeroSemi, ptComplex, shearChainMap, shearEndo, freeMod]
      split_ifs <;> simp
  }
  let αInv : Cover2Mor E E := {
    m0 := ChainMap.id E.U0
    m1 := ChainMap.id E.U1
    m01 := shearChainMap k (-1)
    comm0 := fun n _ => by
      funext i
      dsimp only [E, zeroSemi, ptComplex, shearChainMap, shearEndo, freeMod]
      split_ifs <;> simp
    comm1 := fun n _ => by
      funext i
      dsimp only [E, zeroSemi, ptComplex, shearChainMap, shearEndo, freeMod]
      split_ifs <;> simp
  }
  refine ⟨X, E, α, αInv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ptComplex_isBoundedFree k 0, ptComplex_isBoundedFree k 0, ptComplex_isBoundedFree k 2⟩
  · apply cover2Mor_ext
    · intro n x; rfl
    · intro n x; rfl
    · intro n x
      funext i
      change ((shearEndo k 1 n).toFun ((shearEndo k (-1) n).toFun x)) i = x i
      dsimp only [shearEndo]
      by_cases h : n = 0
      · simp only [dif_pos h]
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by rw [if_pos h]; omega⟩ := Fin.ext hi
          rw [hi0]
          simp only [↓reduceIte, one_mul, neg_one_mul, Nat.one_ne_zero]
          rw [add_assoc, neg_add_cancel, add_zero]
        · simp only [if_neg hi]
      · simp only [dif_neg h]
  · apply cover2Mor_ext
    · intro n x; rfl
    · intro n x; rfl
    · intro n x
      funext i
      change ((shearEndo k (-1) n).toFun ((shearEndo k 1 n).toFun x)) i = x i
      dsimp only [shearEndo]
      by_cases h : n = 0
      · simp only [dif_pos h]
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by rw [if_pos h]; omega⟩ := Fin.ext hi
          rw [hi0]
          simp only [↓reduceIte, one_mul, neg_one_mul, Nat.one_ne_zero]
          rw [add_assoc, add_neg_cancel, add_zero]
        · simp only [if_neg hi]
      · simp only [dif_neg h]
  · refine ⟨⟨fun n => {
      toFun := fun _ => (E.U0.obj n).zero
      map_add := fun _ _ => ((E.U0.obj n).zero_add _).symm
      map_smul := fun r _ => (rm_smul_zero (E.U0.obj n) r).symm
    }, fun n x => ?_⟩⟩
    have hx0 : x = (E.U0.obj (n + 1)).zero := by
      funext i
      have hi_lt : i.1 < (if n + 1 = 0 then 0 else 0) := i.2
      have h0 : (if n + 1 = 0 then 0 else 0) = 0 := by split_ifs <;> rfl
      omega
    rw [hx0, rlin_map_zero, rm_sub_self, rlin_map_zero, rlin_map_zero,
      (E.U0.obj (n + 1)).zero_add]
  · refine ⟨⟨fun n => {
      toFun := fun _ => (E.U1.obj n).zero
      map_add := fun _ _ => ((E.U1.obj n).zero_add _).symm
      map_smul := fun r _ => (rm_smul_zero (E.U1.obj n) r).symm
    }, fun n x => ?_⟩⟩
    have hx0 : x = (E.U1.obj (n + 1)).zero := by
      funext i
      have hi_lt : i.1 < (if n + 1 = 0 then 0 else 0) := i.2
      have h0 : (if n + 1 = 0 then 0 else 0) = 0 := by split_ifs <;> rfl
      omega
    rw [hx0, rlin_map_zero, rm_sub_self, rlin_map_zero, rlin_map_zero,
      (E.U1.obj (n + 1)).zero_add]
  · intro hDeq
    have hCoh := derivedEq2_cohomEq01 hDeq
    let x : (E.U01.obj ((-1 : Int) + 1)).Carrier := fun i => if i.1 = 0 then 0 else 1
    have hx : IsCocycle E.U01 ((-1 : Int) + 1) x := rfl
    rcases hCoh (-1) x hx with ⟨w, hw⟩
    have h0 : ((E.U01.d (-1)).toFun w) ⟨0, by simp⟩ =
        ((E.U01.obj ((-1 : Int) + 1)).sub ((α.m01.f ((-1 : Int) + 1)).toFun x)
          (((Cover2Mor.id E).m01.f ((-1 : Int) + 1)).toFun x)) ⟨0, by simp⟩ :=
      congrFun hw ⟨0, by simp⟩
    dsimp only [E, ptComplex, α, shearChainMap, shearEndo, Cover2Mor.id, ChainMap.id, RLin.id,
      RingMod.sub, freeMod, x] at h0
    simp only [Int.add_left_neg, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero, one_mul, zero_add,
      neg_zero, add_zero] at h0
    exact k_zero_ne_one k h0

end Part1aAnd2b

/-! Part (1b) -/

section Part1b

lemma part1b (k : Type) [Field k] (X : RingedCover2 k) (E F : Cover2Complex X)
    (φ ψ : Cover2Mor E F)
    (h0 : ChainHomotopy φ.m0 ψ.m0) (h1 : ChainHomotopy φ.m1 ψ.m1)
    (h01 : ChainHomotopy φ.m01 ψ.m01)
    (hγ0 : ∃ (γ0 : SemiShiftMap X.res0 E.U0 F.U01),
      (∀ n x, (γ0.h n).toFun x =
        (F.U01.obj n).sub ((F.r0.f n).toFun ((h0.h n).toFun x))
          ((h01.h n).toFun ((E.r0.f (n + 1)).toFun x))) ∧
      γ0.IsNullHomotopic)
    (hγ1 : ∃ (γ1 : SemiShiftMap X.res1 E.U1 F.U01),
      (∀ n x, (γ1.h n).toFun x =
        (F.U01.obj n).sub ((F.r1.f n).toFun ((h1.h n).toFun x))
          ((h01.h n).toFun ((E.r1.f (n + 1)).toFun x))) ∧
      γ1.IsNullHomotopic) :
    Nonempty (ChainHomotopy (cech2Mor φ) (cech2Mor ψ)) := by
  rcases hγ0 with ⟨γ0, hγ0_eq, s0, hs0⟩
  rcases hγ1 with ⟨γ1, hγ1_eq, s1, hs1⟩
  refine ⟨{
    h := fun n => {
      toFun := fun a =>
        ((h0.h n).toFun a.1,
         (h1.h n).toFun a.2.1,
         let hn1 : n + 1 - 1 = n - 1 + 1 := by omega
         let hn2 : n + 1 = n - 1 + 1 + 1 := by omega
         (F.U01.obj (n - 1)).sub
           ((F.U01.obj (n - 1)).sub
             ((s1 (n - 1)).toFun (hn2 ▸ a.2.1))
             ((h01.h (n - 1)).toFun (hn1 ▸ a.2.2)))
           ((s0 (n - 1)).toFun (hn2 ▸ a.1)))
      map_add := fun a b => by
        simp only [cech2, cech2Mod, Prod.mk.injEq]
        refine ⟨(h0.h n).map_add _ _, (h1.h n).map_add _ _, ?_⟩
        have hn1 : n + 1 - 1 = n - 1 + 1 := by omega
        have hn2 : n + 1 = n - 1 + 1 + 1 := by omega
        rw [cast_add E.U0 hn2, cast_add E.U1 hn2, cast_add E.U01 hn1]
        rw [(s1 (n - 1)).map_add, (h01.h (n - 1)).map_add, (s0 (n - 1)).map_add]
        rw [rm_sub_add_distrib, rm_sub_add_distrib]
      map_smul := fun c a => by
        simp only [cech2, cech2Mod, Prod.mk.injEq]
        refine ⟨(h0.h n).map_smul _ _, (h1.h n).map_smul _ _, ?_⟩
        have hn1 : n + 1 - 1 = n - 1 + 1 := by omega
        have hn2 : n + 1 = n - 1 + 1 + 1 := by omega
        rw [cast_smul E.U0 hn2, cast_smul E.U1 hn2, cast_smul E.U01 hn1]
        rw [(s1 (n - 1)).map_smul, (h01.h (n - 1)).map_smul, (s0 (n - 1)).map_smul]
        rw [X.alg_res1, X.alg_res0, rm_smul_sub, rm_smul_sub]
    }
    homotopy := fun n a => by
      refine Prod.ext (h0.homotopy n a.1) (Prod.ext (h1.homotopy n a.2.1) ?_)
      dsimp only [cech2, cech2Mor, cech2Diff, cech2Mod]
      apply cast_inj F.U01 (Int.add_sub_cancel n 1)
      change (Int.add_sub_cancel n 1) ▸
          ((F.U01.obj (n + 1 - 1)).sub ((φ.m01.f (n + 1 - 1)).toFun a.2.2)
            ((ψ.m01.f (n + 1 - 1)).toFun a.2.2)) = _
      rw [cast_sub F.U01 (Int.add_sub_cancel n 1)]
      rw [cast_add F.U01 (Int.add_sub_cancel n 1)]
      rw [cast_symm F.U01 (Int.add_sub_cancel n 1).symm (Int.add_sub_cancel n 1)]
      let b : (E.U01.obj n).Carrier := (Int.add_sub_cancel n 1) ▸ a.2.2
      have hb_eq : ∀ (m : Int) (hm1 : n + 1 - 1 = m) (hm2 : m = n),
          (hm1 ▸ a.2.2 : (E.U01.obj m).Carrier) = hm2.symm ▸ b := by
        intro m hm1 hm2; subst hm2; rfl
      have hLHS1 : (Int.add_sub_cancel n 1) ▸ (φ.m01.f (n + 1 - 1)).toFun a.2.2 =
          (φ.m01.f n).toFun b := by
        have := cast_rlin E.U01 F.U01 φ.m01.f (Int.add_sub_cancel n 1) a.2.2
        exact this.symm
      have hLHS2 : (Int.add_sub_cancel n 1) ▸ (ψ.m01.f (n + 1 - 1)).toFun a.2.2 =
          (ψ.m01.f n).toFun b := by
        have := cast_rlin E.U01 F.U01 ψ.m01.f (Int.add_sub_cancel n 1) a.2.2
        exact this.symm
      rw [hLHS1, hLHS2]
      have hS2 :
          (Int.add_sub_cancel n 1) ▸
            ((F.U01.obj (n + 1 - 1)).sub
              ((F.U01.obj (n + 1 - 1)).sub
                ((s1 (n + 1 - 1)).toFun ((by omega : n + 1 + 1 = n + 1 - 1 + 1 + 1) ▸ (E.U1.d (n + 1)).toFun a.2.1))
                ((h01.h (n + 1 - 1)).toFun ((by omega : n + 1 + 1 - 1 = n + 1 - 1 + 1) ▸
                  ((Int.add_sub_cancel (n + 1) 1).symm ▸
                    (E.U01.obj (n + 1)).sub
                      ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
                      ((Int.sub_add_cancel (n + 1) 1) ▸ (E.U01.d (n + 1 - 1)).toFun a.2.2)))))
              ((s0 (n + 1 - 1)).toFun ((by omega : n + 1 + 1 = n + 1 - 1 + 1 + 1) ▸ (E.U0.d (n + 1)).toFun a.1))) =
          (F.U01.obj n).sub
            ((F.U01.obj n).sub
              ((s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1))
              ((h01.h n).toFun
                ((E.U01.obj (n + 1)).sub
                  ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
                  ((E.U01.d n).toFun b))))
            ((s0 n).toFun ((E.U0.d (n + 1)).toFun a.1)) := by
        have hGen : ∀ (m : Int) (hm : m = n) (u : (E.U01.obj m).Carrier)
            (h1 : n + 1 + 1 = m + 1 + 1)
            (h2 : n + 1 + 1 - 1 = m + 1)
            (h3 : n + 1 = n + 1 + 1 - 1)
            (h4 : m + 1 = n + 1),
            (hm ▸
              ((F.U01.obj m).sub
                ((F.U01.obj m).sub
                  ((s1 m).toFun (h1 ▸ (E.U1.d (n + 1)).toFun a.2.1))
                  ((h01.h m).toFun (h2 ▸ (h3 ▸
                    (E.U01.obj (n + 1)).sub
                      ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
                      (h4 ▸ (E.U01.d m).toFun u)))))
                ((s0 m).toFun (h1 ▸ (E.U0.d (n + 1)).toFun a.1))) : (F.U01.obj n).Carrier) =
            (F.U01.obj n).sub
              ((F.U01.obj n).sub
                ((s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1))
                ((h01.h n).toFun
                  ((E.U01.obj (n + 1)).sub
                    ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
                    ((E.U01.d n).toFun (hm ▸ u)))))
              ((s0 n).toFun ((E.U0.d (n + 1)).toFun a.1)) := by
          intro m hm u h1 h2 h3 h4
          subst hm
          rw [cast_symm E.U01 h3 h2]
        exact hGen (n + 1 - 1) (Int.add_sub_cancel n 1) a.2.2 _ _ _ _
      rw [hS2]
      rw [rlin_map_sub, rlin_map_sub]
      rw [cast_sub F.U01 (Int.sub_add_cancel n 1), cast_sub F.U01 (Int.sub_add_cancel n 1)]
      rw [rlin_map_sub, rlin_map_sub]
      have hB := h01_at_pred h01 (n - 1) n (Int.sub_add_cancel n 1) b
      rw [hb_eq (n - 1 + 1) (by omega) (Int.sub_add_cancel n 1)]
      rw [hB]
      have hS1_n : (γ1.h n).toFun a.2.1 =
          (F.U01.obj n).sub
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
              ((s1 (n - 1)).toFun ((by omega : n + 1 = n - 1 + 1 + 1) ▸ a.2.1)))
            ((s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1)) :=
        nullhom_at_pred s1 hs1 (n - 1) n (Int.sub_add_cancel n 1) (by omega) a.2.1
      have hS0_n : (γ0.h n).toFun a.1 =
          (F.U01.obj n).sub
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
              ((s0 (n - 1)).toFun ((by omega : n + 1 = n - 1 + 1 + 1) ▸ a.1)))
            ((s0 n).toFun ((E.U0.d (n + 1)).toFun a.1)) :=
        nullhom_at_pred s0 hs0 (n - 1) n (Int.sub_add_cancel n 1) (by omega) a.1
      let M := F.U01.obj n
      let d_h01 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
        ((h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b))
      let h01_d := (h01.h n).toFun ((E.U01.d n).toFun b)
      let r1_h1 := (F.r1.f n).toFun ((h1.h n).toFun a.2.1)
      let r0_h0 := (F.r0.f n).toFun ((h0.h n).toFun a.1)
      let h01_r1 := (h01.h n).toFun ((E.r1.f (n + 1)).toFun a.2.1)
      let h01_r0 := (h01.h n).toFun ((E.r0.f (n + 1)).toFun a.1)
      let d_s1 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
        ((s1 (n - 1)).toFun ((by omega : n + 1 = n - 1 + 1 + 1) ▸ a.2.1))
      let s1_d := (s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1)
      let d_s0 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
        ((s0 (n - 1)).toFun ((by omega : n + 1 = n - 1 + 1 + 1) ▸ a.1))
      let s0_d := (s0 n).toFun ((E.U0.d (n + 1)).toFun a.1)
      have hE1 : M.sub d_s1 s1_d = M.sub r1_h1 h01_r1 := hS1_n.symm.trans (hγ1_eq n a.2.1)
      have hE0 : M.sub d_s0 s0_d = M.sub r0_h0 h01_r0 := hS0_n.symm.trans (hγ0_eq n a.1)
      exact rm_part1b_alg M r1_h1 h01_r1 r0_h0 h01_r0 d_s1 s1_d d_s0 s0_d d_h01 h01_d hE1 hE0
  }⟩

end Part1b

/-! Part (2a) -/

section Part2a

lemma part2a (k : Type) [Field k] (X : RingedCover2 k)
    (E0 : Complex X.R0) (E1 : Complex X.R1) (E01 E01' : Complex X.R01)
    (r0 : SemiChainMap X.res0 E0 E01) (r1' : SemiChainMap X.res1 E1 E01')
    (φ01 ψ01 : ChainMap E01 E01')
    (_ : φ01.IsQuasiIso) (_ : ψ01.IsQuasiIso) (_ : Nonempty (ChainHomotopy φ01 ψ01)) :
    ∃ (E E' : Cover2Complex X),
      E.U0 = E0 ∧ E.U1 = E1 ∧ E'.U0 = E0 ∧ E'.U1 = E1 ∧
      (cech2 E).ChainIso (cech2 E') := by
  let E : Cover2Complex X := {
    U0 := E0
    U1 := E1
    U01 := E01'
    r0 := compSemiLeft φ01 r0
    r1 := r1'
  }
  refine ⟨E, E, rfl, rfl, rfl, rfl, ChainMap.id (cech2 E), ChainMap.id (cech2 E), ?_, ?_⟩
  · intro _ _; rfl
  · intro _ _; rfl

end Part2a

/-! Part (3a) -/

section Part3a

lemma part3a (k : Type) [Field k] (X : RingedCover2 k) (E F : Cover2Complex X)
    (φ0 : ChainMap E.U0 F.U0) (φ1 : ChainMap E.U1 F.U1) (φ01 : ChainMap E.U01 F.U01)
    (hk0 : Nonempty (SemiChainHomotopy (compSemiRight F.r0 φ0) (compSemiLeft φ01 E.r0)))
    (hk1 : Nonempty (SemiChainHomotopy (compSemiRight F.r1 φ1) (compSemiLeft φ01 E.r1))) :
    ∃ Φ : ChainMap (cech2 E) (cech2 F),
      (∀ n a, ((Φ.f n).toFun a).1 = (φ0.f n).toFun a.1) ∧
      (∀ n a, ((Φ.f n).toFun a).2.1 = (φ1.f n).toFun a.2.1) := by
  rcases hk0 with ⟨k0⟩
  rcases hk1 with ⟨k1⟩
  refine ⟨{
    f := fun n => {
      toFun := fun a =>
        ((φ0.f n).toFun a.1,
         (φ1.f n).toFun a.2.1,
         let hn : n = n - 1 + 1 := by omega
         (F.U01.obj (n - 1)).sub
           ((F.U01.obj (n - 1)).add
             ((φ01.f (n - 1)).toFun a.2.2)
             ((k1.h (n - 1)).toFun (hn ▸ a.2.1)))
           ((k0.h (n - 1)).toFun (hn ▸ a.1)))
      map_add := fun a b => by
        simp only [cech2, cech2Mod, Prod.mk.injEq]
        refine ⟨(φ0.f n).map_add _ _, (φ1.f n).map_add _ _, ?_⟩
        have hn : n = n - 1 + 1 := by omega
        rw [cast_add E.U0 hn, cast_add E.U1 hn]
        rw [(φ01.f (n - 1)).map_add, (k1.h (n - 1)).map_add, (k0.h (n - 1)).map_add]
        rw [rm_add4, rm_sub_add_distrib]
      map_smul := fun c a => by
        simp only [cech2, cech2Mod, Prod.mk.injEq]
        refine ⟨(φ0.f n).map_smul _ _, (φ1.f n).map_smul _ _, ?_⟩
        have hn : n = n - 1 + 1 := by omega
        rw [cast_smul E.U0 hn, cast_smul E.U1 hn]
        rw [(φ01.f (n - 1)).map_smul, (k1.h (n - 1)).map_smul, (k0.h (n - 1)).map_smul]
        rw [X.alg_res1, X.alg_res0, ← (F.U01.obj (n - 1)).smul_add, rm_smul_sub]
    }
    comm := fun n a => by
      refine Prod.ext (φ0.comm n a.1) (Prod.ext (φ1.comm n a.2.1) ?_)
      dsimp only [cech2, cech2Diff]
      apply cast_inj F.U01 (Int.add_sub_cancel n 1)
      rw [cast_symm F.U01 (Int.add_sub_cancel n 1).symm (Int.add_sub_cancel n 1)]
      have hRHS :
          (Int.add_sub_cancel n 1) ▸
            ((F.U01.obj (n + 1 - 1)).sub
              ((F.U01.obj (n + 1 - 1)).add
                ((φ01.f (n + 1 - 1)).toFun
                  ((Int.add_sub_cancel n 1).symm ▸
                    (E.U01.obj n).sub
                      ((E.U01.obj n).sub ((E.r1.f n).toFun a.2.1) ((E.r0.f n).toFun a.1))
                      ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2)))
                ((k1.h (n + 1 - 1)).toFun ((by omega : n + 1 = n + 1 - 1 + 1) ▸ (E.U1.d n).toFun a.2.1)))
              ((k0.h (n + 1 - 1)).toFun ((by omega : n + 1 = n + 1 - 1 + 1) ▸ (E.U0.d n).toFun a.1))) =
          (F.U01.obj n).sub
            ((F.U01.obj n).add
              ((φ01.f n).toFun
                ((E.U01.obj n).sub
                  ((E.U01.obj n).sub ((E.r1.f n).toFun a.2.1) ((E.r0.f n).toFun a.1))
                  ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2)))
              ((k1.h n).toFun ((E.U1.d n).toFun a.2.1)))
            ((k0.h n).toFun ((E.U0.d n).toFun a.1)) := by
        have hGen : ∀ (m : Int) (hm : m = n) (hm1 : n + 1 = m + 1),
            (hm ▸
              ((F.U01.obj m).sub
                ((F.U01.obj m).add
                  ((φ01.f m).toFun
                    (hm.symm ▸
                      (E.U01.obj n).sub
                        ((E.U01.obj n).sub ((E.r1.f n).toFun a.2.1) ((E.r0.f n).toFun a.1))
                        ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2)))
                  ((k1.h m).toFun (hm1 ▸ (E.U1.d n).toFun a.2.1)))
                ((k0.h m).toFun (hm1 ▸ (E.U0.d n).toFun a.1))) : (F.U01.obj n).Carrier) =
            (F.U01.obj n).sub
              ((F.U01.obj n).add
                ((φ01.f n).toFun
                  ((E.U01.obj n).sub
                    ((E.U01.obj n).sub ((E.r1.f n).toFun a.2.1) ((E.r0.f n).toFun a.1))
                    ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2)))
                ((k1.h n).toFun ((E.U1.d n).toFun a.2.1)))
              ((k0.h n).toFun ((E.U0.d n).toFun a.1)) := by
          intro m hm hm1; subst hm; rfl
        exact hGen (n + 1 - 1) (Int.add_sub_cancel n 1) _
      rw [hRHS]
      rw [rlin_map_sub, rlin_map_sub]
      have hφ01_d : (φ01.f n).toFun ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2) =
          (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((φ01.f (n - 1)).toFun a.2.2) := by
        have hGen : ∀ (m : Int) (hm : m + 1 = n) (u : (E.U01.obj m).Carrier),
            (φ01.f n).toFun (hm ▸ (E.U01.d m).toFun u) =
              hm ▸ (F.U01.d m).toFun ((φ01.f m).toFun u) := by
          intro m hm u; subst hm; exact (φ01.comm m u).symm
        exact hGen (n - 1) (Int.sub_add_cancel n 1) a.2.2
      rw [hφ01_d]
      rw [rlin_map_sub, (F.U01.d (n - 1)).map_add]
      rw [cast_sub F.U01 (Int.sub_add_cancel n 1), cast_add F.U01 (Int.sub_add_cancel n 1)]
      have hk1' := semihom_at_pred k1 (n - 1) n (Int.sub_add_cancel n 1) a.2.1
      have hk0' := semihom_at_pred k0 (n - 1) n (Int.sub_add_cancel n 1) a.1
      change (F.U01.obj n).sub ((F.r1.f n).toFun ((φ1.f n).toFun a.2.1))
          ((φ01.f n).toFun ((E.r1.f n).toFun a.2.1)) =
        (F.U01.obj n).add
          ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
            ((k1.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.2.1)))
          ((k1.h n).toFun ((E.U1.d n).toFun a.2.1)) at hk1'
      change (F.U01.obj n).sub ((F.r0.f n).toFun ((φ0.f n).toFun a.1))
          ((φ01.f n).toFun ((E.r0.f n).toFun a.1)) =
        (F.U01.obj n).add
          ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
            ((k0.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.1)))
          ((k0.h n).toFun ((E.U0.d n).toFun a.1)) at hk0'
      let M := F.U01.obj n
      let r1φ1 := (F.r1.f n).toFun ((φ1.f n).toFun a.2.1)
      let r0φ0 := (F.r0.f n).toFun ((φ0.f n).toFun a.1)
      let φ01r1 := (φ01.f n).toFun ((E.r1.f n).toFun a.2.1)
      let φ01r0 := (φ01.f n).toFun ((E.r0.f n).toFun a.1)
      let dφ01 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((φ01.f (n - 1)).toFun a.2.2)
      let dk1 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
        ((k1.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.2.1))
      let k1d := (k1.h n).toFun ((E.U1.d n).toFun a.2.1)
      let dk0 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
        ((k0.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.1))
      let k0d := (k0.h n).toFun ((E.U0.d n).toFun a.1)
      exact rm_part3a_alg M r1φ1 r0φ0 φ01r1 φ01r0 dφ01 dk1 k1d dk0 k0d hk1'.symm hk0'.symm
  }, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

end Part3a

/-! Part (3b) -/

section Part3b

def MapsCohom012 {k : Type} [Field k] {X : RingedCover3 k} :
    {A B : Cover3Complex X} → DerivedMor3 A B →
    (n : Int) → (A.U012.obj (n + 1)).Carrier → (B.U012.obj (n + 1)).Carrier → Prop
  | _, B, .ofMor φ, n, x, y =>
      IsCoboundary B.U012 n ((B.U012.obj (n + 1)).sub ((φ.m012.f (n + 1)).toFun x) y)
  | A, _, .invQuasiIso s _, n, x, y =>
      IsCoboundary A.U012 n ((A.U012.obj (n + 1)).sub ((s.m012.f (n + 1)).toFun y) x)
  | _, _, .comp g f, n, x, z =>
      ∃ y, IsCocycle _ (n + 1) y ∧ MapsCohom012 f n x y ∧ MapsCohom012 g n y z

lemma mapsCohom0_to_012 {k : Type} [Field k] {X : RingedCover3 k}
    {A B : Cover3Complex X} (Φ : DerivedMor3 A B) (n : Int)
    (x0 : (A.U0.obj (n + 1)).Carrier) (y0 : (B.U0.obj (n + 1)).Carrier)
    (hΦ : Φ.MapsCohom0 n x0 y0) :
    MapsCohom012 Φ n
      ((A.r01_012.f (n + 1)).toFun ((A.r0_01.f (n + 1)).toFun x0))
      ((B.r01_012.f (n + 1)).toFun ((B.r0_01.f (n + 1)).toFun y0)) := by
  induction Φ generalizing n with
  | @ofMor _ B' φ =>
    rcases hΦ with ⟨w, hw⟩
    refine ⟨(B'.r01_012.f n).toFun ((B'.r0_01.f n).toFun w), ?_⟩
    rw [B'.r01_012.comm, B'.r0_01.comm, hw, semilin_map_sub, semilin_map_sub,
      φ.comm0_01, φ.comm01_012]
  | @invQuasiIso A' _ s hs =>
    rcases hΦ with ⟨w, hw⟩
    refine ⟨(A'.r01_012.f n).toFun ((A'.r0_01.f n).toFun w), ?_⟩
    rw [A'.r01_012.comm, A'.r0_01.comm, hw, semilin_map_sub, semilin_map_sub,
      s.comm0_01, s.comm01_012]
  | @comp _ M _ g f ihg ihf =>
    rcases hΦ with ⟨mid, hmid, hf, hg⟩
    refine ⟨(M.r01_012.f (n + 1)).toFun ((M.r0_01.f (n + 1)).toFun mid), ?_,
      ihf n _ _ hf, ihg n _ _ hg⟩
    change (M.U012.d (n + 1)).toFun _ = _
    rw [M.r01_012.comm, M.r0_01.comm, hmid, semilin_map_zero, semilin_map_zero]

lemma mapsCohom1_to_012 {k : Type} [Field k] {X : RingedCover3 k}
    {A B : Cover3Complex X} (Φ : DerivedMor3 A B) (n : Int)
    (x1 : (A.U1.obj (n + 1)).Carrier) (y1 : (B.U1.obj (n + 1)).Carrier)
    (hΦ : Φ.MapsCohom1 n x1 y1) :
    MapsCohom012 Φ n
      ((A.r01_012.f (n + 1)).toFun ((A.r1_01.f (n + 1)).toFun x1))
      ((B.r01_012.f (n + 1)).toFun ((B.r1_01.f (n + 1)).toFun y1)) := by
  induction Φ generalizing n with
  | @ofMor _ B' φ =>
    rcases hΦ with ⟨w, hw⟩
    refine ⟨(B'.r01_012.f n).toFun ((B'.r1_01.f n).toFun w), ?_⟩
    rw [B'.r01_012.comm, B'.r1_01.comm, hw, semilin_map_sub, semilin_map_sub,
      φ.comm1_01, φ.comm01_012]
  | @invQuasiIso A' _ s hs =>
    rcases hΦ with ⟨w, hw⟩
    refine ⟨(A'.r01_012.f n).toFun ((A'.r1_01.f n).toFun w), ?_⟩
    rw [A'.r01_012.comm, A'.r1_01.comm, hw, semilin_map_sub, semilin_map_sub,
      s.comm1_01, s.comm01_012]
  | @comp _ M _ g f ihg ihf =>
    rcases hΦ with ⟨mid, hmid, hf, hg⟩
    refine ⟨(M.r01_012.f (n + 1)).toFun ((M.r1_01.f (n + 1)).toFun mid), ?_,
      ihf n _ _ hf, ihg n _ _ hg⟩
    change (M.U012.d (n + 1)).toFun _ = _
    rw [M.r01_012.comm, M.r1_01.comm, hmid, semilin_map_zero, semilin_map_zero]

lemma mapsCohom012_shift {k : Type} [Field k] {X : RingedCover3 k}
    {A B : Cover3Complex X} (Φ : DerivedMor3 A B) (n : Int)
    (x1 x2 : (A.U012.obj (n + 1)).Carrier) (y : (B.U012.obj (n + 1)).Carrier)
    (hΦ : MapsCohom012 Φ n x1 y)
    (hdiff : IsCoboundary A.U012 n ((A.U012.obj (n + 1)).sub x1 x2)) :
    MapsCohom012 Φ n x2 y := by
  induction Φ generalizing n with
  | @ofMor _ B' φ =>
    rcases hΦ with ⟨w, hw⟩
    rcases hdiff with ⟨u, hu⟩
    refine ⟨(B'.U012.obj n).sub w ((φ.m012.f n).toFun u), ?_⟩
    rw [rlin_map_sub, hw, φ.m012.comm, hu, rlin_map_sub, rm_sub_sub_sub_left]
  | @invQuasiIso A' _ s hs =>
    rcases hΦ with ⟨w, hw⟩
    rcases hdiff with ⟨u, hu⟩
    refine ⟨(A'.U012.obj n).add w u, ?_⟩
    rw [(A'.U012.d n).map_add, hw, hu, rm_sub_add_sub]
  | @comp _ _ _ g f _ ihf =>
    rcases hΦ with ⟨mid, hmid, hf, hg⟩
    exact ⟨mid, hmid, ihf n _ _ mid hf hdiff, hg⟩

lemma mapsCohom012_unique {k : Type} [Field k] {X : RingedCover3 k}
    {A B : Cover3Complex X} (Φ : DerivedMor3 A B) (n : Int)
    (x : (A.U012.obj (n + 1)).Carrier)
    (y1 y2 : (B.U012.obj (n + 1)).Carrier)
    (hy1 : IsCocycle B.U012 (n + 1) y1) (hy2 : IsCocycle B.U012 (n + 1) y2)
    (h1 : MapsCohom012 Φ n x y1) (h2 : MapsCohom012 Φ n x y2) :
    IsCoboundary B.U012 n ((B.U012.obj (n + 1)).sub y1 y2) := by
  induction Φ generalizing n with
  | @ofMor _ B' φ =>
    rcases h1 with ⟨w1, hw1⟩
    rcases h2 with ⟨w2, hw2⟩
    refine ⟨(B'.U012.obj n).sub w2 w1, ?_⟩
    rw [rlin_map_sub, hw2, hw1, rm_sub_sub_sub_left]
  | @invQuasiIso A' B' s hs =>
    rcases h1 with ⟨w1, hw1⟩
    rcases h2 with ⟨w2, hw2⟩
    have hyc : IsCocycle B'.U012 (n + 1) ((B'.U012.obj (n + 1)).sub y1 y2) := by
      change (B'.U012.d (n + 1)).toFun _ = _
      rw [rlin_map_sub, hy1, hy2, rm_sub_self]
    have hsy : IsCoboundary A'.U012 n
        ((s.m012.f (n + 1)).toFun ((B'.U012.obj (n + 1)).sub y1 y2)) := by
      refine ⟨(A'.U012.obj n).sub w1 w2, ?_⟩
      rw [rlin_map_sub, hw1, hw2, rm_sub_sub_sub_right, rlin_map_sub]
    exact hs.2.2.2.2.2.2.1 n _ hyc hsy
  | @comp _ _ _ g f ihg ihf =>
    rcases h1 with ⟨m1, hm1, hf1, hg1⟩
    rcases h2 with ⟨m2, hm2, hf2, hg2⟩
    have hdiff := ihf n _ m1 m2 hm1 hm2 hf1 hf2
    have hg1' := mapsCohom012_shift g n m1 m2 y1 hg1 hdiff
    exact ihg n m2 _ _ hy1 hy2 hg1' hg2

def trivCover3 (k : Type) [Field k] : RingedCover3 k where
  R0 := k
  R1 := k
  R2 := k
  R01 := k
  R02 := k
  R12 := k
  R012 := k
  inst0 := inferInstance
  inst1 := inferInstance
  inst2 := inferInstance
  inst01 := inferInstance
  inst02 := inferInstance
  inst12 := inferInstance
  inst012 := inferInstance
  res0_01 := idRingMap k
  res1_01 := idRingMap k
  res0_02 := idRingMap k
  res2_02 := idRingMap k
  res1_12 := idRingMap k
  res2_12 := idRingMap k
  res01_012 := idRingMap k
  res02_012 := idRingMap k
  res12_012 := idRingMap k
  comm_0 := rfl
  comm_1 := rfl
  comm_2 := rfl

def idSemi {k : Type} [Field k] (E : Complex k) :
    SemiChainMap (idRingMap k) E E where
  f := fun n => {
    toFun := id
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  comm := fun _ _ => rfl

def inlSemi (k : Type) [Field k] :
    SemiChainMap (idRingMap k) (ptComplex k 1) (ptComplex k 2) where
  f := fun n => {
    toFun := fun x i =>
      if h : n = 0 then
        if i.1 = 0 then x ⟨0, by rw [if_pos h]; omega⟩ else 0
      else 0
    map_add := fun x y => by
      funext i
      dsimp only [ptComplex, freeMod]
      by_cases h : n = 0
      · simp only [dif_pos h]
        by_cases hi : i.1 = 0
        · simp only [if_pos hi]
        · simp only [if_neg hi, add_zero]
      · simp only [dif_neg h, add_zero]
    map_smul := fun r x => by
      funext i
      dsimp only [ptComplex, freeMod, idRingMap, id]
      by_cases h : n = 0
      · simp only [dif_pos h]
        by_cases hi : i.1 = 0
        · simp only [if_pos hi]
        · simp only [if_neg hi, mul_zero]
      · simp only [dif_neg h, mul_zero]
  }
  comm := fun n _ => by
    funext i
    dsimp only [ptComplex, freeMod]
    by_cases h : n + 1 = 0
    · simp only [dif_pos h]
      by_cases hi : i.1 = 0
      · simp only [if_pos hi]
      · simp only [if_neg hi]
    · simp only [dif_neg h]

def inrSemi (k : Type) [Field k] :
    SemiChainMap (idRingMap k) (ptComplex k 1) (ptComplex k 2) where
  f := fun n => {
    toFun := fun x i =>
      if h : n = 0 then
        if i.1 = 0 then 0 else x ⟨0, by rw [if_pos h]; omega⟩
      else 0
    map_add := fun x y => by
      funext i
      dsimp only [ptComplex, freeMod]
      by_cases h : n = 0
      · simp only [dif_pos h]
        by_cases hi : i.1 = 0
        · simp only [if_pos hi, add_zero]
        · simp only [if_neg hi]
      · simp only [dif_neg h, add_zero]
    map_smul := fun r x => by
      funext i
      dsimp only [ptComplex, freeMod, idRingMap, id]
      by_cases h : n = 0
      · simp only [dif_pos h]
        by_cases hi : i.1 = 0
        · simp only [if_pos hi, mul_zero]
        · simp only [if_neg hi]
      · simp only [dif_neg h, mul_zero]
  }
  comm := fun n _ => by
    funext i
    dsimp only [ptComplex, freeMod]
    by_cases h : n + 1 = 0
    · simp only [dif_pos h]
      by_cases hi : i.1 = 0
      · simp only [if_pos hi]
      · simp only [if_neg hi]
    · simp only [dif_neg h]

def sumSemi (k : Type) [Field k] :
    SemiChainMap (idRingMap k) (ptComplex k 2) (ptComplex k 1) where
  f := fun n => {
    toFun := fun x _ =>
      if h : n = 0 then
        x ⟨0, by rw [if_pos h]; omega⟩ + x ⟨1, by rw [if_pos h]; omega⟩
      else 0
    map_add := fun x y => by
      funext i
      dsimp only [ptComplex, freeMod]
      by_cases h : n = 0
      · simp only [dif_pos h]
        rw [add_assoc, add_assoc, ← add_assoc (y ⟨0, _⟩), add_comm (y ⟨0, _⟩) (x ⟨1, _⟩),
          add_assoc (x ⟨1, _⟩)]
      · simp only [dif_neg h, add_zero]
    map_smul := fun r x => by
      funext i
      dsimp only [ptComplex, freeMod, idRingMap, id]
      by_cases h : n = 0
      · simp only [dif_pos h, ← mul_add]
      · simp only [dif_neg h, mul_zero]
  }
  comm := fun n _ => by
    funext i
    dsimp only [ptComplex, freeMod]
    by_cases h : n + 1 = 0
    · simp only [dif_pos h, add_zero]
    · simp only [dif_neg h]

def proj0ChainMap (k : Type) [Field k] :
    ChainMap (ptComplex k 2) (ptComplex k 1) where
  f := fun n => {
    toFun := fun x _ =>
      if h : n = 0 then x ⟨0, by rw [if_pos h]; omega⟩ else 0
    map_add := fun _ _ => by
      funext _; dsimp only [ptComplex, freeMod]
      by_cases h : n = 0
      · simp only [dif_pos h]
      · simp only [dif_neg h, add_zero]
    map_smul := fun _ _ => by
      funext _; dsimp only [ptComplex, freeMod]
      by_cases h : n = 0
      · simp only [dif_pos h]
      · simp only [dif_neg h, mul_zero]
  }
  comm := fun n _ => by
    funext i
    dsimp only [ptComplex, freeMod]
    by_cases h : n + 1 = 0
    · simp only [dif_pos h]
    · simp only [dif_neg h]

def zeroSemiHomotopy {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {E : Complex R} {F : Complex S} {f g : SemiChainMap ρ E F}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) :
    SemiChainHomotopy f g where
  h := fun n => {
    toFun := fun _ => (F.obj n).zero
    map_add := fun _ _ => ((F.obj n).zero_add _).symm
    map_smul := fun r _ => (rm_smul_zero (F.obj n) _).symm
  }
  homotopy := fun n x => by
    rw [h (n + 1) x, rm_sub_self, rlin_map_zero, (F.obj (n + 1)).zero_add]

lemma part3b (k : Type) [Field k] :
    ∃ (X : RingedCover3 k) (E F : Cover3Complex X)
      (φ0 : ChainMap E.U0 F.U0) (φ1 : ChainMap E.U1 F.U1) (φ2 : ChainMap E.U2 F.U2)
      (φ01 : ChainMap E.U01 F.U01) (φ02 : ChainMap E.U02 F.U02) (φ12 : ChainMap E.U12 F.U12),
      E.IsBoundedLocallyFree ∧ F.IsBoundedLocallyFree ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r0_01 φ0) (compSemiLeft φ01 E.r0_01)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r1_01 φ1) (compSemiLeft φ01 E.r1_01)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r0_02 φ0) (compSemiLeft φ02 E.r0_02)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r2_02 φ2) (compSemiLeft φ02 E.r2_02)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r1_12 φ1) (compSemiLeft φ12 E.r1_12)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r2_12 φ2) (compSemiLeft φ12 E.r2_12)) ∧
      ¬ ∃ Φ : DerivedMor3 E F, Φ.RestrictsTo φ0 φ1 φ2 := by
  let X := trivCover3 k
  let P1 := ptComplex k 1
  let P2 := ptComplex k 2
  have hSumInl : ∀ n x, ((sumSemi k).f n).toFun (((inlSemi k).f n).toFun x) = x := by
    intro n x
    funext i
    dsimp only [sumSemi, inlSemi]
    by_cases h : n = 0
    · simp only [dif_pos h, ↓reduceIte, Nat.one_ne_zero]
      have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h1 : (if n = 0 then 1 else 0) = 1 := if_pos h
      have hi0 : i = ⟨0, by rw [h1]; omega⟩ := Fin.ext (by omega)
      rw [hi0, add_zero]
    · have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h0 : (if n = 0 then 1 else 0) = 0 := if_neg h
      omega
  have hSumInr : ∀ n x, ((sumSemi k).f n).toFun (((inrSemi k).f n).toFun x) = x := by
    intro n x
    funext i
    dsimp only [sumSemi, inrSemi]
    by_cases h : n = 0
    · simp only [dif_pos h, ↓reduceIte, Nat.one_ne_zero]
      have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h1 : (if n = 0 then 1 else 0) = 1 := if_pos h
      have hi0 : i = ⟨0, by rw [h1]; omega⟩ := Fin.ext (by omega)
      rw [hi0, zero_add]
    · have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h0 : (if n = 0 then 1 else 0) = 0 := if_neg h
      omega
  let E : Cover3Complex X := {
    U0 := P1
    U1 := P1
    U2 := P1
    U01 := P2
    U02 := P2
    U12 := P2
    U012 := P1
    r0_01 := inlSemi k
    r1_01 := inrSemi k
    r0_02 := inlSemi k
    r2_02 := inrSemi k
    r1_12 := inlSemi k
    r2_12 := inrSemi k
    r01_012 := sumSemi k
    r02_012 := sumSemi k
    r12_012 := sumSemi k
    comm_0 := fun n x => (hSumInl n x).trans (hSumInl n x).symm
    comm_1 := fun n x => (hSumInr n x).trans (hSumInl n x).symm
    comm_2 := fun n x => (hSumInr n x).trans (hSumInr n x).symm
  }
  let F : Cover3Complex X := {
    U0 := P1
    U1 := P1
    U2 := P1
    U01 := P1
    U02 := P1
    U12 := P1
    U012 := P1
    r0_01 := idSemi P1
    r1_01 := idSemi P1
    r0_02 := idSemi P1
    r2_02 := idSemi P1
    r1_12 := idSemi P1
    r2_12 := idSemi P1
    r01_012 := idSemi P1
    r02_012 := idSemi P1
    r12_012 := idSemi P1
    comm_0 := fun _ _ => rfl
    comm_1 := fun _ _ => rfl
    comm_2 := fun _ _ => rfl
  }
  let φ0 : ChainMap E.U0 F.U0 := ChainMap.id P1
  let φ1 : ChainMap E.U1 F.U1 := zeroChainMap P1 P1
  let φ2 : ChainMap E.U2 F.U2 := zeroChainMap P1 P1
  let φ01 : ChainMap E.U01 F.U01 := proj0ChainMap k
  let φ02 : ChainMap E.U02 F.U02 := proj0ChainMap k
  let φ12 : ChainMap E.U12 F.U12 := zeroChainMap P2 P1
  refine ⟨X, E, F, φ0, φ1, φ2, φ01, φ02, φ12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ptComplex_isBoundedFree k 1, ptComplex_isBoundedFree k 1, ptComplex_isBoundedFree k 1,
      ptComplex_isBoundedFree k 2, ptComplex_isBoundedFree k 2, ptComplex_isBoundedFree k 2,
      ptComplex_isBoundedFree k 1⟩
  · exact ⟨ptComplex_isBoundedFree k 1, ptComplex_isBoundedFree k 1, ptComplex_isBoundedFree k 1,
      ptComplex_isBoundedFree k 1, ptComplex_isBoundedFree k 1, ptComplex_isBoundedFree k 1,
      ptComplex_isBoundedFree k 1⟩
  · refine ⟨zeroSemiHomotopy fun n x => ?_⟩
    funext i
    dsimp only [compSemiRight, compSemiLeft, F, E, φ0, φ01, idSemi, ChainMap.id, RLin.id,
      proj0ChainMap, inlSemi]
    by_cases h : n = 0
    · simp only [dif_pos h, ↓reduceIte]
      have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h1 : (if n = 0 then 1 else 0) = 1 := if_pos h
      have hi0 : i = ⟨0, by rw [h1]; omega⟩ := Fin.ext (by omega)
      rw [hi0]; rfl
    · have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h0 : (if n = 0 then 1 else 0) = 0 := if_neg h
      omega
  · refine ⟨zeroSemiHomotopy fun n x => ?_⟩
    funext i
    dsimp only [compSemiRight, compSemiLeft, F, E, φ1, φ01, idSemi, zeroChainMap,
      proj0ChainMap, inrSemi, ptComplex, freeMod]
    by_cases h : n = 0
    · simp only [dif_pos h, ↓reduceIte]; rfl
    · simp only [dif_neg h]; rfl
  · refine ⟨zeroSemiHomotopy fun n x => ?_⟩
    funext i
    dsimp only [compSemiRight, compSemiLeft, F, E, φ0, φ02, idSemi, ChainMap.id, RLin.id,
      proj0ChainMap, inlSemi]
    by_cases h : n = 0
    · simp only [dif_pos h, ↓reduceIte]
      have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h1 : (if n = 0 then 1 else 0) = 1 := if_pos h
      have hi0 : i = ⟨0, by rw [h1]; omega⟩ := Fin.ext (by omega)
      rw [hi0]; rfl
    · have hi_lt : i.1 < (if n = 0 then 1 else 0) := i.2
      have h0 : (if n = 0 then 1 else 0) = 0 := if_neg h
      omega
  · refine ⟨zeroSemiHomotopy fun n x => ?_⟩
    funext i
    dsimp only [compSemiRight, compSemiLeft, F, E, φ2, φ02, idSemi, zeroChainMap,
      proj0ChainMap, inrSemi, ptComplex, freeMod]
    by_cases h : n = 0
    · simp only [dif_pos h, ↓reduceIte]; rfl
    · simp only [dif_neg h]; rfl
  · refine ⟨zeroSemiHomotopy fun _ _ => rfl⟩
  · refine ⟨zeroSemiHomotopy fun _ _ => rfl⟩
  · rintro ⟨Φ, hR⟩
    let one : (P1.obj ((-1 : Int) + 1)).Carrier := fun _ => 1
    have hone_c : IsCocycle P1 ((-1 : Int) + 1) one := rfl
    have hM0 := mapsCohom0_to_012 Φ (-1) one ((φ0.f ((-1 : Int) + 1)).toFun one) (hR.1 (-1) one hone_c)
    have hM1 := mapsCohom1_to_012 Φ (-1) one ((φ1.f ((-1 : Int) + 1)).toFun one) (hR.2.1 (-1) one hone_c)
    have hE0 : ((E.r01_012.f ((-1 : Int) + 1)).toFun ((E.r0_01.f ((-1 : Int) + 1)).toFun one)) = one :=
      hSumInl _ one
    have hE1 : ((E.r01_012.f ((-1 : Int) + 1)).toFun ((E.r1_01.f ((-1 : Int) + 1)).toFun one)) = one :=
      hSumInr _ one
    rw [hE0] at hM0
    rw [hE1] at hM1
    have hy0c : IsCocycle F.U012 ((-1 : Int) + 1)
        ((F.r01_012.f ((-1 : Int) + 1)).toFun ((F.r0_01.f ((-1 : Int) + 1)).toFun
          ((φ0.f ((-1 : Int) + 1)).toFun one))) := rfl
    have hy1c : IsCocycle F.U012 ((-1 : Int) + 1)
        ((F.r01_012.f ((-1 : Int) + 1)).toFun ((F.r1_01.f ((-1 : Int) + 1)).toFun
          ((φ1.f ((-1 : Int) + 1)).toFun one))) := rfl
    rcases mapsCohom012_unique Φ (-1) one _ _ hy0c hy1c hM0 hM1 with ⟨w, hw⟩
    have h0 := congrFun hw ⟨0, by simp⟩
    dsimp only [F, P1, ptComplex, idSemi, φ0, φ1, ChainMap.id, RLin.id, zeroChainMap,
      RingMod.sub, freeMod, one, id] at h0
    simp only [neg_zero, add_zero] at h0
    exact k_zero_ne_one k h0

end Part3b

end OMA.P_mo_330115

theorem OMA.solution : type_of% @OMA.S_mo_330115.main := by
  refine ⟨?_, OMA.P_mo_330115.part1b, OMA.P_mo_330115.part2a,
    OMA.P_mo_330115.part1a_and_2b, OMA.P_mo_330115.part3a, OMA.P_mo_330115.part3b⟩
  intro k _
  rcases OMA.P_mo_330115.part1a_and_2b k with ⟨X, E, α, _, hE, _, _, h0, h1, hne⟩
  exact ⟨X, E, E, α, Cover2Mor.id E, hE, hE, h0, h1, hne⟩
