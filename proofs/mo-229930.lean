import OMAStatements.S_mo_229930
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_229930.main := by
  intro V _ _ T hadd1 hadd3 hadd4 hskew23 hskew45 hpair hB1 hB2 hcond a b c d e
  have hpol : ∀ x y z u w : V,
      T x u y z w + T x u z y w + T y u x z w + T y u z x w + T z u x y w + T z u y x w = 0 := by
    intro x y z u w
    have hxyz := hcond (x + y + z) u w
    have hxy := hcond (x + y) u w
    have hxz := hcond (x + z) u w
    have hyz := hcond (y + z) u w
    have hx := hcond x u w
    have hy := hcond y u w
    have hz := hcond z u w
    simp only [hadd1, hadd3, hadd4] at hxyz hxy hxz hyz
    linarith
  -- Canonical reduction helpers for the 11 equations
  have eB1 : T a b c d e + T a c d b e + T a d b c e = 0 := hB1 a b c d e
  have eB2_1 : T a b c d e + T b c a d e + T c a b d e = 0 := hB2 a b c d e
  have eB2_2 : T a d e b c + T d e a b c + T e a d b c = 0 := hB2 a d e b c
  have eB2_3 : T a b d c e + T b d a c e + T d a b c e = 0 := hB2 a b d c e
  have eB2_4 : T a b e c d + T b e a c d + T e a b c d = 0 := hB2 a b e c d
  have eB2_5 : T a c d b e + T c d a b e + T d a c b e = 0 := hB2 a c d b e
  have eB2_6 : T a c e b d + T c e a b d + T e a c b d = 0 := hB2 a c e b d
  have eP_1 : T a b c d e + T a b d c e + T c b a d e + T c b d a e + T d b a c e + T d b c a e = 0 :=
    hpol a c d b e
  have eP_2 : T a b c e d + T a b e c d + T c b a e d + T c b e a d + T e b a c d + T e b c a d = 0 :=
    hpol a c e b d
  have eP_3 : T a c b d e + T a c d b e + T b c a d e + T b c d a e + T d c a b e + T d c b a e = 0 :=
    hpol a b d c e
  have eP_4 : T a c b e d + T a c e b d + T b c a e d + T b c e a d + T e c a b d + T e c b a d = 0 :=
    hpol a b e c d
  -- Reduce every non-canonical term to one of the 15 canonical orbit representatives
  -- using hskew23, hskew45, hpair:
  have r1 : T a d b c e = T a c e d b := (hpair a d b c e).symm
  have r2 : T a c e d b = -T a c e b d := hskew45 a c e b d
  have r3 : T c a b d e = -T c b a d e := hskew23 c b a d e
  have r4 : T a d e b c = T a b c d e := hpair a b c d e
  have r5 : T d e a b c = -T d a e b c := hskew23 d a e b c
  have r6 : T d a e b c = T d b c a e := (hpair d a e b c).symm
  have r7 : T e a d b c = T e b c a d := (hpair e a d b c).symm
  have r8 : T b d a c e = -T b a d c e := hskew23 b a d c e
  have r9 : T d a b c e = -T d b a c e := hskew23 d b a c e
  have r10 : T b e a c d = -T b a e c d := hskew23 b a e c d
  have r11 : T e a b c d = -T e b a c d := hskew23 e b a c d
  have r12 : T c d a b e = -T c a d b e := hskew23 c a d b e
  have r13 : T d a c b e = -T d c a b e := hskew23 d c a b e
  have r14 : T c e a b d = -T c a e b d := hskew23 c a e b d
  have r15 : T e a c b d = -T e c a b d := hskew23 e c a b d
  have r16 : T c b d a e = -T c d b a e := hskew23 c d b a e
  have r17 : T c d b a e = T c a e d b := (hpair c d b a e).symm
  have r18 : T c a e d b = -T c a e b d := hskew45 c a e b d
  have r19 : T d b c a e = T d a e b c := hpair d a e b c
  have r20 : T a b c e d = -T a b c d e := hskew45 a b c d e
  have r21 : T c b a e d = -T c b a d e := hskew45 c b a d e
  have r22 : T c b e a d = -T c e b a d := hskew23 c e b a d
  have r23 : T c e b a d = T c a d e b := (hpair c e b a d).symm
  have r24 : T c a d e b = -T c a d b e := hskew45 c a d b e
  have r25 : T a c b d e = -T a b c d e := hskew23 a b c d e
  have r26 : T b c d a e = -T b d c a e := hskew23 b d c a e
  have r27 : T b d c a e = T b a e d c := (hpair b d c a e).symm
  have r28 : T b a e d c = -T b a e c d := hskew45 b a e c d
  have r29 : T d c b a e = -T d b c a e := hskew23 d b c a e
  have r30 : T a c b e d = -T a c b d e := hskew45 a c b d e
  have r31 : T b c a e d = -T b c a d e := hskew45 b c a d e
  have r32 : T b c e a d = -T b e c a d := hskew23 b e c a d
  have r33 : T b e c a d = T b a d e c := (hpair b e c a d).symm
  have r34 : T b a d e c = -T b a d c e := hskew45 b a d c e
  have r35 : T e c b a d = -T e b c a d := hskew23 e b c a d
  have r36 : T a b d c e = T a c e b d := (hpair a b d c e).symm
  have r37 : T a b e c d = T a c d b e := (hpair a b e c d).symm
  have r38 : T c b a d e = -T c a b d e := hskew23 c a b d e
  linarith
