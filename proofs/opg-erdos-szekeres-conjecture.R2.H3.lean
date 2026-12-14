import OMAReductions.R_opg_erdos_szekeres_conjecture_R2

namespace OMA.P_opg_erdos_szekeres_conjecture_R2_H3

open OMA.S_opg_erdos_szekeres_conjecture
open scoped BigOperators

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def orient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def quad (a b c d : Plane) : ℝ :=
  orient a b c * orient a b d * orient a c d * orient b c d

private lemma hO_def :
    ∀ a b c : Plane, orient a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) :=
  fun _ _ _ => rfl

private lemma hQ_def :
    ∀ a b c d : Plane, quad a b c d = orient a b c * orient a b d * orient a c d * orient b c d :=
  fun _ _ _ _ => rfl

private lemma grassmann_plucker (p q r u v : Plane) :
    orient p q r * orient p u v - orient p q u * orient p r v + orient p q v * orient p r u = 0 := by
  dsimp only [orient]
  ring

private inductive Idx where
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8
  deriving DecidableEq

private def idxCode : Idx → Nat
  | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4
  | .i5 => 5 | .i6 => 6 | .i7 => 7 | .i8 => 8

private def idxToFin : Idx → Fin 9
  | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4
  | .i5 => 5 | .i6 => 6 | .i7 => 7 | .i8 => 8

private lemma idxCode_eq_val (a : Idx) : idxCode a = (idxToFin a).val := by
  cases a <;> rfl

private lemma idxToFin_injective : Function.Injective idxToFin := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide)

private def idxLt (a b : Idx) : Bool := decide (idxCode a < idxCode b)

private lemma idxLt_iff (a b : Idx) : idxLt a b = true ↔ idxToFin a < idxToFin b := by
  rw [idxLt, decide_eq_true_iff, idxCode_eq_val, idxCode_eq_val, Fin.lt_def]

private structure Row (α : Type) where
  f0 : α
  f1 : α
  f2 : α
  f3 : α
  f4 : α
  f5 : α
  f6 : α
  f7 : α
  f8 : α

private def Row.const {α : Type} (v : α) : Row α := ⟨v, v, v, v, v, v, v, v, v⟩

private def Row.get {α : Type} (r : Row α) : Idx → α
  | .i0 => r.f0 | .i1 => r.f1 | .i2 => r.f2 | .i3 => r.f3 | .i4 => r.f4
  | .i5 => r.f5 | .i6 => r.f6 | .i7 => r.f7 | .i8 => r.f8

private def Row.set {α : Type} (r : Row α) (i : Idx) (v : α) : Row α :=
  match i with
  | .i0 => { r with f0 := v } | .i1 => { r with f1 := v } | .i2 => { r with f2 := v }
  | .i3 => { r with f3 := v } | .i4 => { r with f4 := v } | .i5 => { r with f5 := v }
  | .i6 => { r with f6 := v } | .i7 => { r with f7 := v } | .i8 => { r with f8 := v }

private lemma row_get_const {α : Type} (v : α) (i : Idx) : (Row.const v).get i = v := by
  cases i <;> rfl

private lemma row_get_set_same {α : Type} (r : Row α) (i : Idx) (v : α) :
    (r.set i v).get i = v := by
  cases i <;> rfl

private lemma row_get_set_ne {α : Type} (r : Row α) (i j : Idx) (v : α) (h : j ≠ i) :
    (r.set i v).get j = r.get j := by
  cases i <;> cases j <;> first | exact False.elim (h rfl) | rfl

private abbrev Cube := Row (Row (Row (Option Bool)))

private def emptyCube : Cube := Row.const (Row.const (Row.const none))

private def cubeGet (c : Cube) (i j k : Idx) : Option Bool :=
  ((c.get i).get j).get k

private def cubeSet1 (c : Cube) (i j k : Idx) (v : Option Bool) : Cube :=
  let ri := c.get i
  let rij := ri.get j
  c.set i (ri.set j (rij.set k v))

private lemma cubeGet_empty (x y z : Idx) : cubeGet emptyCube x y z = none := by
  simp [cubeGet, emptyCube, row_get_const]

private lemma cubeGet_set1 (c : Cube) (i j k x y z : Idx) (v : Option Bool) :
    cubeGet (cubeSet1 c i j k v) x y z =
      if x = i ∧ y = j ∧ z = k then v else cubeGet c x y z := by
  by_cases hx : x = i
  · subst hx
    simp only [cubeGet, cubeSet1, row_get_set_same, true_and]
    by_cases hy : y = j
    · subst hy
      simp only [row_get_set_same, true_and]
      by_cases hz : z = k
      · subst hz
        simp [row_get_set_same]
      · simp [hz, row_get_set_ne _ _ _ _ hz]
    · simp [hy, row_get_set_ne _ _ _ _ hy]
  · simp [hx, cubeGet, cubeSet1, row_get_set_ne _ _ _ _ hx]

private def cubeSet6 (c : Cube) (i j k : Idx) (b : Bool) : Cube :=
  let nb := !b
  let c := cubeSet1 c i j k (some b)
  let c := cubeSet1 c j k i (some b)
  let c := cubeSet1 c k i j (some b)
  let c := cubeSet1 c j i k (some nb)
  let c := cubeSet1 c i k j (some nb)
  cubeSet1 c k j i (some nb)

private def initPairs : List (Idx × Idx) :=
  [(.i1, .i2), (.i1, .i3), (.i1, .i4), (.i1, .i5), (.i1, .i6), (.i1, .i7), (.i1, .i8),
   (.i2, .i3), (.i2, .i4), (.i2, .i5), (.i2, .i6), (.i2, .i7), (.i2, .i8),
   (.i3, .i4), (.i3, .i5), (.i3, .i6), (.i3, .i7), (.i3, .i8),
   (.i4, .i5), (.i4, .i6), (.i4, .i7), (.i4, .i8),
   (.i5, .i6), (.i5, .i7), (.i5, .i8),
   (.i6, .i7), (.i6, .i8),
   (.i7, .i8)]

private def initCube : Cube :=
  initPairs.foldl (fun c pr => cubeSet6 c .i0 pr.1 pr.2 true) emptyCube

private inductive Cert where
  | G (p q r u v : Idx)
  | C (a b c d e : Idx)
  | B (i j k : Idx) (tPos tNeg : Cert)

private def checkGP (env : Cube) (p q r u v : Idx) : Bool :=
  match cubeGet env p q r, cubeGet env p u v,
        cubeGet env p q u, cubeGet env p r v,
        cubeGet env p q v, cubeGet env p r u with
  | some s1a, some s1b, some s2a, some s2b, some s3a, some s3b =>
    let t1 := (s1a == s1b)
    let t2 := !(s2a == s2b)
    let t3 := (s3a == s3b)
    (t1 == t2) && (t2 == t3)
  | _, _, _, _, _, _ => false

private def checkQuad (env : Cube) (a b c d : Idx) : Bool :=
  match cubeGet env a b c, cubeGet env a b d, cubeGet env a c d, cubeGet env b c d with
  | some s1, some s2, some s3, some s4 =>
    ((s1 == s2) == (s3 == s4))
  | _, _, _, _ => false

private def checkC5 (env : Cube) (a b c d e : Idx) : Bool :=
  idxLt a b && idxLt b c && idxLt c d && idxLt d e &&
  checkQuad env a b c d && checkQuad env a b c e &&
  checkQuad env a b d e && checkQuad env a c d e && checkQuad env b c d e

private def checkCert : Cert → Cube → Bool
  | .G p q r u v, env => checkGP env p q r u v
  | .C a b c d e, env => checkC5 env a b c d e
  | .B i j k tPos tNeg, env =>
    idxLt i j && idxLt j k &&
    checkCert tPos (cubeSet6 env i j k true) &&
    checkCert tNeg (cubeSet6 env i j k false)

private def theCert : Cert :=
  (.B .i1 .i2 .i3 (.B .i2 .i3 .i4 (.B .i1 .i2 .i4 (.B .i1 .i3 .i4 (.C .i0 .i1 .i2 .i3 .i4) (.G
  .i4 .i0 .i1 .i2 .i3)) (.G .i2 .i0 .i1 .i3 .i4)) (.B .i2 .i3 .i5 (.B .i1 .i2 .i5 (.B .i1 .i3
  .i5 (.C .i0 .i1 .i2 .i3 .i5) (.G .i5 .i0 .i1 .i2 .i3)) (.G .i2 .i0 .i1 .i3 .i5)) (.B .i2 .i3
  .i6 (.B .i1 .i2 .i6 (.B .i1 .i3 .i6 (.C .i0 .i1 .i2 .i3 .i6) (.G .i6 .i0 .i1 .i2 .i3)) (.G .i2
  .i0 .i1 .i3 .i6)) (.B .i2 .i3 .i7 (.B .i1 .i2 .i7 (.B .i1 .i3 .i7 (.C .i0 .i1 .i2 .i3 .i7) (.G
  .i7 .i0 .i1 .i2 .i3)) (.G .i2 .i0 .i1 .i3 .i7)) (.B .i2 .i3 .i8 (.B .i1 .i2 .i8 (.B .i1 .i3
  .i8 (.C .i0 .i1 .i2 .i3 .i8) (.G .i8 .i0 .i1 .i2 .i3)) (.G .i2 .i0 .i1 .i3 .i8)) (.B .i1 .i2
  .i4 (.B .i2 .i4 .i5 (.B .i1 .i2 .i5 (.B .i1 .i4 .i5 (.C .i0 .i1 .i2 .i4 .i5) (.G .i5 .i0 .i1
  .i2 .i4)) (.G .i2 .i0 .i1 .i4 .i5)) (.B .i2 .i4 .i6 (.B .i1 .i2 .i6 (.B .i1 .i4 .i6 (.C .i0
  .i1 .i2 .i4 .i6) (.G .i6 .i0 .i1 .i2 .i4)) (.G .i2 .i0 .i1 .i4 .i6)) (.B .i2 .i4 .i7 (.B .i1
  .i2 .i7 (.B .i1 .i4 .i7 (.C .i0 .i1 .i2 .i4 .i7) (.G .i7 .i0 .i1 .i2 .i4)) (.G .i2 .i0 .i1 .i4
  .i7)) (.B .i2 .i4 .i8 (.B .i1 .i2 .i8 (.B .i1 .i4 .i8 (.C .i0 .i1 .i2 .i4 .i8) (.G .i8 .i0 .i1
  .i2 .i4)) (.G .i2 .i0 .i1 .i4 .i8)) (.B .i1 .i2 .i5 (.B .i2 .i5 .i6 (.B .i1 .i2 .i6 (.B .i1
  .i5 .i6 (.C .i0 .i1 .i2 .i5 .i6) (.G .i6 .i0 .i1 .i2 .i5)) (.G .i2 .i0 .i1 .i5 .i6)) (.B .i2
  .i5 .i7 (.B .i1 .i2 .i7 (.B .i1 .i5 .i7 (.C .i0 .i1 .i2 .i5 .i7) (.G .i7 .i0 .i1 .i2 .i5)) (.G
  .i2 .i0 .i1 .i5 .i7)) (.B .i2 .i5 .i8 (.B .i1 .i2 .i8 (.B .i1 .i5 .i8 (.C .i0 .i1 .i2 .i5 .i8)
  (.G .i8 .i0 .i1 .i2 .i5)) (.G .i2 .i0 .i1 .i5 .i8)) (.B .i1 .i2 .i6 (.B .i2 .i6 .i7 (.B .i1
  .i2 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i2 .i6 .i7) (.G .i7 .i0 .i1 .i2 .i6)) (.G .i2 .i0 .i1 .i6
  .i7)) (.B .i2 .i6 .i8 (.B .i1 .i2 .i8 (.B .i1 .i6 .i8 (.C .i0 .i1 .i2 .i6 .i8) (.G .i8 .i0 .i1
  .i2 .i6)) (.G .i2 .i0 .i1 .i6 .i8)) (.B .i6 .i7 .i8 (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3
  .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i4
  .i6 .i7 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G
  .i6 .i0 .i4 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8 (.C .i0 .i5 .i6 .i7 .i8)
  (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i4 .i5 .i6 (.B .i1 .i4 .i5 (.B .i1
  .i4 .i6 (.B .i1 .i5 .i6 (.C .i0 .i1 .i4 .i5 .i6) (.G .i6 .i0 .i1 .i4 .i5)) (.G .i4 .i0 .i1 .i5
  .i6)) (.B .i3 .i4 .i5 (.B .i3 .i4 .i6 (.B .i3 .i5 .i6 (.C .i0 .i3 .i4 .i5 .i6) (.G .i6 .i0 .i3
  .i4 .i5)) (.G .i4 .i0 .i3 .i5 .i6)) (.B .i3 .i4 .i6 (.B .i1 .i3 .i4 (.B .i1 .i3 .i6 (.B .i1
  .i4 .i6 (.C .i0 .i1 .i3 .i4 .i6) (.G .i6 .i0 .i1 .i3 .i4)) (.G .i3 .i0 .i1 .i4 .i6)) (.B .i1
  .i3 .i5 (.G .i1 .i0 .i3 .i4 .i5) (.C .i1 .i2 .i3 .i4 .i5))) (.B .i3 .i4 .i7 (.G .i3 .i0 .i4
  .i6 .i7) (.C .i2 .i3 .i4 .i6 .i7))))) (.B .i4 .i5 .i7 (.G .i4 .i0 .i5 .i6 .i7) (.C .i2 .i4 .i5
  .i6 .i7)))))) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i6 .i8) (.B .i5 .i6 .i7 (.B .i3 .i5 .i6 (.B .i3
  .i5 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6
  .i7)) (.B .i4 .i5 .i6 (.B .i4 .i5 .i7 (.B .i4 .i6 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i7 .i0 .i4
  .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i3 .i4 .i5 (.B .i1 .i3 .i4 (.B .i1 .i3 .i5 (.B .i1
  .i4 .i5 (.C .i0 .i1 .i3 .i4 .i5) (.G .i5 .i0 .i1 .i3 .i4)) (.G .i3 .i0 .i1 .i4 .i5)) (.B .i3
  .i4 .i6 (.B .i4 .i6 .i7 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0
  .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i4 .i6 .i8 (.B .i3 .i4 .i8 (.B .i3 .i6 .i8 (.C
  .i0 .i3 .i4 .i6 .i8) (.G .i8 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i8)) (.B .i4 .i7 .i8 (.G
  .i7 .i0 .i4 .i6 .i8) (.C .i2 .i4 .i6 .i7 .i8)))) (.B .i1 .i3 .i6 (.G .i3 .i0 .i1 .i4 .i6) (.B
  .i1 .i4 .i6 (.G .i4 .i0 .i1 .i3 .i6) (.C .i1 .i2 .i3 .i4 .i6))))) (.B .i3 .i4 .i6 (.G .i3 .i0
  .i4 .i5 .i6) (.C .i2 .i3 .i4 .i5 .i6))))) (.B .i5 .i6 .i8 (.G .i6 .i0 .i5 .i7 .i8) (.B .i5 .i7
  .i8 (.G .i7 .i0 .i5 .i6 .i8) (.C .i2 .i5 .i6 .i7 .i8)))))))) (.B .i1 .i4 .i6 (.G .i1 .i0 .i2
  .i4 .i6) (.B .i1 .i5 .i6 (.G .i1 .i0 .i2 .i5 .i6) (.B .i1 .i6 .i7 (.B .i2 .i6 .i7 (.B .i4 .i6
  .i7 (.B .i3 .i4 .i6 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3
  .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i5 .i6 .i7 (.B .i3 .i5 .i6 (.B .i3 .i5 .i7 (.B .i3
  .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.B .i4
  .i5 .i6 (.B .i4 .i5 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i3 .i4 .i5 (.B
  .i4 .i5 .i7 (.B .i3 .i4 .i7 (.B .i3 .i5 .i7 (.C .i0 .i3 .i4 .i5 .i7) (.G .i7 .i0 .i3 .i4 .i5))
  (.G .i4 .i0 .i3 .i5 .i7)) (.C .i2 .i4 .i5 .i6 .i7)) (.C .i2 .i3 .i4 .i5 .i6)))) (.G .i6 .i0
  .i1 .i5 .i7))) (.G .i6 .i0 .i1 .i4 .i7)) (.G .i6 .i0 .i1 .i2 .i7)) (.B .i1 .i2 .i7 (.G .i1 .i0
  .i2 .i6 .i7) (.B .i1 .i4 .i7 (.G .i1 .i0 .i2 .i4 .i7) (.B .i1 .i5 .i7 (.G .i1 .i0 .i2 .i5 .i7)
  (.B .i1 .i7 .i8 (.B .i4 .i7 .i8 (.B .i3 .i4 .i7 (.B .i3 .i4 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3
  .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.B .i5 .i7 .i8 (.B .i3 .i5
  .i7 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5
  .i0 .i3 .i7 .i8)) (.B .i4 .i5 .i7 (.B .i4 .i5 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i5 .i0 .i4 .i7
  .i8)) (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8)
  (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8)) (.B .i4 .i6 .i7 (.B .i4 .i6 .i8 (.C .i0
  .i4 .i6 .i7 .i8) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7
  .i8) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i3 .i4 .i5 (.B .i4 .i5 .i6 (.B .i3 .i4 .i6 (.B .i3 .i5 .i6
  (.C .i0 .i3 .i4 .i5 .i6) (.G .i6 .i0 .i3 .i4 .i5)) (.G .i4 .i0 .i3 .i5 .i6)) (.C .i2 .i4 .i5
  .i6 .i7)) (.C .i2 .i3 .i4 .i5 .i7))))) (.G .i7 .i0 .i1 .i6 .i8)))) (.G .i7 .i0 .i1 .i5 .i8)))
  (.G .i7 .i0 .i1 .i4 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i7 .i8) (.B .i1 .i6 .i8 (.G .i1 .i0
  .i6 .i7 .i8) (.B .i5 .i6 .i7 (.B .i3 .i5 .i6 (.B .i3 .i5 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i5
  .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.B .i4 .i5 .i6 (.B .i4 .i5 .i7
  (.B .i4 .i6 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i7 .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i7))
  (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6
  .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i4 .i6 .i8 (.B .i3 .i4 .i6 (.B .i3 .i4 .i8 (.B .i3 .i6
  .i8 (.C .i0 .i3 .i4 .i6 .i8) (.G .i8 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i8)) (.B .i4 .i6
  .i7 (.B .i3 .i4 .i5 (.B .i4 .i5 .i7 (.B .i3 .i4 .i7 (.B .i3 .i5 .i7 (.C .i0 .i3 .i4 .i5 .i7)
  (.G .i7 .i0 .i3 .i4 .i5)) (.G .i4 .i0 .i3 .i5 .i7)) (.B .i2 .i6 .i7 (.C .i2 .i4 .i5 .i6 .i7)
  (.B .i2 .i6 .i8 (.G .i6 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i6 .i8) (.C .i1 .i2
  .i6 .i7 .i8))))) (.C .i2 .i3 .i4 .i5 .i6)) (.G .i6 .i0 .i4 .i7 .i8))) (.B .i2 .i6 .i8 (.G .i6
  .i0 .i2 .i4 .i8) (.B .i2 .i7 .i8 (.G .i8 .i0 .i2 .i6 .i7) (.B .i2 .i6 .i7 (.B .i4 .i6 .i7 (.B
  .i3 .i4 .i6 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3 .i4 .i6))
  (.G .i4 .i0 .i3 .i6 .i7)) (.B .i3 .i4 .i8 (.G .i4 .i0 .i3 .i6 .i8) (.B .i3 .i6 .i8 (.G .i6 .i0
  .i3 .i4 .i8) (.C .i2 .i3 .i4 .i6 .i8)))) (.G .i6 .i0 .i2 .i4 .i7)) (.C .i1 .i2 .i6 .i7
  .i8)))))))) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i5 .i7) (.B .i2 .i7 .i8 (.B .i4 .i7 .i8 (.B .i3
  .i4 .i7 (.B .i3 .i4 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G
  .i4 .i0 .i3 .i7 .i8)) (.B .i5 .i7 .i8 (.B .i3 .i5 .i7 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0
  .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.B .i4 .i5 .i7 (.B .i4
  .i5 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i6 .i7 .i8 (.B .i4 .i6 .i7 (.B
  .i4 .i6 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i3 .i4 .i5 (.B .i4 .i5 .i6
  (.B .i3 .i4 .i6 (.B .i3 .i5 .i6 (.C .i0 .i3 .i4 .i5 .i6) (.G .i6 .i0 .i3 .i4 .i5)) (.G .i4 .i0
  .i3 .i5 .i6)) (.C .i2 .i4 .i5 .i6 .i7)) (.C .i2 .i3 .i4 .i5 .i7))) (.G .i7 .i0 .i2 .i6 .i8))))
  (.G .i7 .i0 .i2 .i5 .i8))) (.G .i7 .i0 .i2 .i4 .i8)) (.B .i2 .i6 .i8 (.G .i2 .i0 .i6 .i7 .i8)
  (.B .i6 .i7 .i8 (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G
  .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i4 .i6 .i7 (.B .i4 .i6 .i8 (.B .i4 .i7
  .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i4 .i5
  .i6 (.B .i1 .i4 .i5 (.G .i4 .i0 .i1 .i5 .i6) (.B .i3 .i4 .i5 (.B .i3 .i4 .i6 (.B .i3 .i5 .i6
  (.C .i0 .i3 .i4 .i5 .i6) (.G .i6 .i0 .i3 .i4 .i5)) (.G .i4 .i0 .i3 .i5 .i6)) (.B .i3 .i4 .i6
  (.B .i1 .i3 .i4 (.B .i1 .i3 .i6 (.G .i6 .i0 .i1 .i3 .i4) (.G .i3 .i0 .i1 .i4 .i6)) (.B .i1 .i3
  .i5 (.G .i1 .i0 .i3 .i4 .i5) (.C .i1 .i2 .i3 .i4 .i5))) (.B .i3 .i4 .i7 (.G .i3 .i0 .i4 .i6
  .i7) (.C .i2 .i3 .i4 .i6 .i7))))) (.B .i4 .i5 .i7 (.G .i4 .i0 .i5 .i6 .i7) (.C .i2 .i4 .i5 .i6
  .i7))))) (.C .i1 .i2 .i6 .i7 .i8))))))))))))))))))) (.B .i1 .i3 .i5 (.G .i1 .i0 .i2 .i3 .i5)
  (.B .i1 .i4 .i5 (.G .i1 .i0 .i2 .i4 .i5) (.B .i1 .i2 .i6 (.B .i2 .i6 .i7 (.B .i1 .i2 .i7 (.B
  .i1 .i6 .i7 (.C .i0 .i1 .i2 .i6 .i7) (.G .i7 .i0 .i1 .i2 .i6)) (.G .i2 .i0 .i1 .i6 .i7)) (.B
  .i2 .i6 .i8 (.B .i1 .i2 .i8 (.B .i1 .i6 .i8 (.C .i0 .i1 .i2 .i6 .i8) (.G .i8 .i0 .i1 .i2 .i6))
  (.G .i2 .i0 .i1 .i6 .i8)) (.B .i1 .i5 .i6 (.B .i5 .i6 .i7 (.B .i1 .i5 .i7 (.B .i1 .i6 .i7 (.C
  .i0 .i1 .i5 .i6 .i7) (.G .i7 .i0 .i1 .i5 .i6)) (.G .i5 .i0 .i1 .i6 .i7)) (.B .i5 .i6 .i8 (.B
  .i1 .i5 .i8 (.B .i1 .i6 .i8 (.C .i0 .i1 .i5 .i6 .i8) (.G .i8 .i0 .i1 .i5 .i6)) (.G .i5 .i0 .i1
  .i6 .i8)) (.B .i2 .i5 .i6 (.B .i3 .i5 .i6 (.B .i4 .i5 .i6 (.B .i3 .i4 .i5 (.B .i3 .i4 .i6 (.C
  .i0 .i3 .i4 .i5 .i6) (.G .i4 .i0 .i3 .i5 .i6)) (.B .i3 .i4 .i6 (.B .i1 .i3 .i4 (.B .i1 .i3 .i6
  (.B .i1 .i4 .i6 (.C .i0 .i1 .i3 .i4 .i6) (.G .i6 .i0 .i1 .i3 .i4)) (.G .i3 .i0 .i1 .i4 .i6))
  (.B .i4 .i6 .i7 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3 .i4
  .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i4 .i6 .i8 (.B .i3 .i4 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3
  .i4 .i6 .i8) (.G .i8 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i8)) (.B .i1 .i5 .i7 (.B .i2 .i5
  .i7 (.B .i4 .i5 .i7 (.C .i2 .i4 .i5 .i6 .i7) (.G .i5 .i0 .i1 .i4 .i7)) (.G .i5 .i0 .i1 .i2
  .i7)) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i5 .i7) (.B .i1 .i3 .i7 (.G .i1 .i0 .i2 .i3 .i7) (.B
  .i1 .i4 .i7 (.G .i1 .i0 .i2 .i4 .i7) (.B .i1 .i5 .i8 (.B .i2 .i5 .i8 (.B .i4 .i5 .i8 (.C .i2
  .i4 .i5 .i6 .i8) (.G .i5 .i0 .i1 .i4 .i8)) (.G .i5 .i0 .i1 .i2 .i8)) (.B .i1 .i2 .i8 (.G .i1
  .i0 .i2 .i5 .i8) (.B .i2 .i7 .i8 (.B .i4 .i7 .i8 (.B .i6 .i7 .i8 (.C .i2 .i4 .i6 .i7 .i8) (.G
  .i7 .i0 .i2 .i6 .i8)) (.G .i7 .i0 .i2 .i4 .i8)) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i2 .i8) (.B
  .i3 .i5 .i7 (.B .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8
  .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.B .i4 .i5 .i7 (.B .i2 .i5 .i7 (.C .i2 .i4 .i5
  .i6 .i7) (.B .i2 .i5 .i8 (.G .i2 .i0 .i5 .i7 .i8) (.C .i1 .i2 .i5 .i7 .i8))) (.G .i5 .i0 .i3
  .i4 .i7))) (.B .i2 .i5 .i7 (.G .i5 .i0 .i2 .i3 .i7) (.B .i2 .i5 .i8 (.G .i2 .i0 .i5 .i7 .i8)
  (.B .i3 .i4 .i7 (.G .i3 .i0 .i4 .i5 .i7) (.B .i5 .i7 .i8 (.B .i4 .i5 .i7 (.B .i4 .i5 .i8 (.B
  .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.C
  .i1 .i3 .i4 .i5 .i7)) (.C .i1 .i2 .i5 .i7 .i8))))))))))))))))) (.C .i2 .i3 .i4 .i5 .i6))) (.G
  .i5 .i0 .i1 .i4 .i6)) (.G .i5 .i0 .i1 .i3 .i6)) (.G .i2 .i0 .i1 .i5 .i6)))) (.G .i1 .i0 .i2
  .i5 .i6)))) (.B .i1 .i3 .i6 (.G .i1 .i0 .i2 .i3 .i6) (.B .i1 .i4 .i6 (.G .i1 .i0 .i2 .i4 .i6)
  (.B .i1 .i2 .i7 (.B .i1 .i5 .i7 (.B .i2 .i5 .i7 (.B .i1 .i6 .i7 (.B .i3 .i5 .i7 (.B .i4 .i5
  .i7 (.B .i3 .i4 .i5 (.B .i3 .i4 .i7 (.C .i0 .i3 .i4 .i5 .i7) (.G .i4 .i0 .i3 .i5 .i7)) (.B .i4
  .i6 .i7 (.B .i3 .i4 .i6 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0
  .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i3 .i4 .i7 (.B .i1 .i3 .i4 (.B .i1 .i3 .i7 (.B
  .i1 .i4 .i7 (.C .i0 .i1 .i3 .i4 .i7) (.G .i7 .i0 .i1 .i3 .i4)) (.G .i3 .i0 .i1 .i4 .i7)) (.B
  .i5 .i6 .i7 (.B .i1 .i5 .i6 (.C .i0 .i1 .i5 .i6 .i7) (.B .i3 .i5 .i6 (.B .i3 .i6 .i7 (.C .i0
  .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.B .i4 .i5 .i6 (.C .i0 .i4 .i5 .i6 .i7) (.C .i1
  .i3 .i4 .i5 .i6)))) (.B .i1 .i5 .i6 (.B .i3 .i5 .i6 (.B .i4 .i5 .i6 (.C .i1 .i3 .i4 .i5 .i6)
  (.G .i5 .i0 .i1 .i4 .i6)) (.G .i5 .i0 .i1 .i3 .i6)) (.G .i5 .i0 .i1 .i6 .i7)))) (.C .i2 .i3
  .i4 .i5 .i7))) (.G .i6 .i0 .i1 .i4 .i7))) (.G .i5 .i0 .i1 .i4 .i7)) (.G .i5 .i0 .i1 .i3 .i7))
  (.G .i1 .i0 .i2 .i6 .i7)) (.G .i2 .i0 .i1 .i5 .i7)) (.G .i1 .i0 .i2 .i5 .i7)) (.B .i1 .i3 .i7
  (.G .i1 .i0 .i2 .i3 .i7) (.B .i1 .i4 .i7 (.G .i1 .i0 .i2 .i4 .i7) (.B .i1 .i2 .i8 (.B .i1 .i5
  .i8 (.B .i2 .i5 .i8 (.B .i1 .i6 .i8 (.B .i1 .i7 .i8 (.B .i3 .i5 .i8 (.B .i4 .i5 .i8 (.B .i3
  .i4 .i5 (.B .i3 .i4 .i8 (.C .i0 .i3 .i4 .i5 .i8) (.G .i4 .i0 .i3 .i5 .i8)) (.B .i4 .i6 .i8 (.B
  .i3 .i4 .i6 (.B .i3 .i4 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i4 .i6 .i8) (.G .i8 .i0 .i3 .i4 .i6))
  (.G .i4 .i0 .i3 .i6 .i8)) (.B .i4 .i7 .i8 (.B .i3 .i4 .i7 (.B .i3 .i4 .i8 (.B .i3 .i7 .i8 (.C
  .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.B .i3 .i4 .i8 (.B
  .i1 .i3 .i4 (.B .i1 .i3 .i8 (.B .i1 .i4 .i8 (.C .i0 .i1 .i3 .i4 .i8) (.G .i8 .i0 .i1 .i3 .i4))
  (.G .i3 .i0 .i1 .i4 .i8)) (.B .i6 .i7 .i8 (.B .i1 .i6 .i7 (.C .i0 .i1 .i6 .i7 .i8) (.B .i3 .i6
  .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G .i6
  .i0 .i3 .i7 .i8)) (.B .i4 .i6 .i7 (.C .i0 .i4 .i6 .i7 .i8) (.C .i1 .i3 .i4 .i6 .i7)))) (.B .i1
  .i6 .i7 (.B .i3 .i6 .i7 (.B .i4 .i6 .i7 (.C .i1 .i3 .i4 .i6 .i7) (.G .i6 .i0 .i1 .i4 .i7)) (.G
  .i6 .i0 .i1 .i3 .i7)) (.G .i6 .i0 .i1 .i7 .i8)))) (.C .i2 .i3 .i4 .i5 .i8))) (.G .i7 .i0 .i1
  .i4 .i8))) (.G .i6 .i0 .i1 .i4 .i8))) (.G .i5 .i0 .i1 .i4 .i8)) (.G .i5 .i0 .i1 .i3 .i8)) (.G
  .i1 .i0 .i2 .i7 .i8)) (.G .i1 .i0 .i2 .i6 .i8)) (.G .i2 .i0 .i1 .i5 .i8)) (.G .i1 .i0 .i2 .i5
  .i8)) (.B .i2 .i5 .i6 (.B .i5 .i6 .i7 (.B .i2 .i5 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i5 .i6 .i7)
  (.G .i7 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i7)) (.B .i3 .i5 .i6 (.B .i4 .i5 .i6 (.B .i3
  .i4 .i5 (.B .i3 .i4 .i6 (.C .i0 .i3 .i4 .i5 .i6) (.G .i4 .i0 .i3 .i5 .i6)) (.B .i3 .i4 .i6 (.B
  .i1 .i3 .i4 (.G .i3 .i0 .i1 .i4 .i6) (.B .i4 .i6 .i7 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0
  .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i2 .i6 .i7 (.G .i6
  .i0 .i2 .i4 .i7) (.B .i3 .i5 .i7 (.B .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3
  .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.B .i4 .i5 .i7 (.B .i2 .i5
  .i7 (.C .i2 .i4 .i5 .i6 .i7) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i2 .i7) (.B .i1 .i5 .i8 (.G .i5
  .i0 .i1 .i7 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B .i2 .i5 .i8 (.G .i5 .i0 .i2 .i7
  .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i5 .i8) (.C .i1 .i2 .i5 .i7 .i8))))))) (.G .i5 .i0 .i3
  .i4 .i7))) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i3 .i7) (.B .i2 .i5 .i7 (.G .i5 .i0 .i2 .i3 .i7)
  (.B .i3 .i4 .i7 (.G .i3 .i0 .i4 .i5 .i7) (.B .i4 .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i5 .i8 (.B
  .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B
  .i1 .i5 .i8 (.G .i5 .i0 .i1 .i7 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B .i2 .i5 .i8
  (.G .i5 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i5 .i8) (.C .i1 .i2 .i5 .i7
  .i8)))))) (.C .i1 .i3 .i4 .i5 .i7))))))))) (.C .i2 .i3 .i4 .i5 .i6))) (.G .i5 .i0 .i2 .i4
  .i6)) (.G .i5 .i0 .i2 .i3 .i6))) (.B .i1 .i5 .i6 (.G .i5 .i0 .i1 .i2 .i6) (.B .i2 .i6 .i7 (.B
  .i4 .i6 .i7 (.B .i3 .i4 .i6 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7
  .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i5 .i6 .i7 (.B .i3 .i5 .i6 (.B .i3 .i5 .i7
  (.B .i3 .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7))
  (.B .i4 .i5 .i6 (.B .i4 .i5 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i3 .i4
  .i5 (.B .i4 .i5 .i7 (.B .i3 .i4 .i7 (.B .i3 .i5 .i7 (.C .i0 .i3 .i4 .i5 .i7) (.G .i7 .i0 .i3
  .i4 .i5)) (.G .i4 .i0 .i3 .i5 .i7)) (.B .i2 .i5 .i7 (.G .i5 .i0 .i2 .i4 .i7) (.C .i2 .i4 .i5
  .i6 .i7))) (.C .i2 .i3 .i4 .i5 .i6)))) (.G .i6 .i0 .i2 .i5 .i7))) (.G .i6 .i0 .i2 .i4 .i7))
  (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i2 .i7) (.B .i1 .i5 .i7 (.G .i1 .i0 .i5 .i6 .i7) (.B .i2 .i5
  .i7 (.G .i2 .i0 .i5 .i6 .i7) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8
  (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i1 .i6 .i8
  (.G .i6 .i0 .i1 .i7 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i6 .i8) (.B .i2 .i6 .i8 (.G .i6 .i0
  .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i6 .i8) (.C .i1 .i2 .i6 .i7 .i8)))))) (.C .i1
  .i2 .i5 .i6 .i7)))))))))))))))))))))) (.B .i1 .i3 .i4 (.G .i1 .i0 .i2 .i3 .i4) (.B .i3 .i4 .i5
  (.B .i4 .i5 .i6 (.B .i3 .i4 .i6 (.B .i3 .i5 .i6 (.C .i0 .i3 .i4 .i5 .i6) (.G .i6 .i0 .i3 .i4
  .i5)) (.G .i4 .i0 .i3 .i5 .i6)) (.B .i4 .i5 .i7 (.B .i3 .i4 .i7 (.B .i3 .i5 .i7 (.C .i0 .i3
  .i4 .i5 .i7) (.G .i7 .i0 .i3 .i4 .i5)) (.G .i4 .i0 .i3 .i5 .i7)) (.B .i4 .i5 .i8 (.B .i3 .i4
  .i8 (.B .i3 .i5 .i8 (.C .i0 .i3 .i4 .i5 .i8) (.G .i8 .i0 .i3 .i4 .i5)) (.G .i4 .i0 .i3 .i5
  .i8)) (.B .i1 .i4 .i6 (.B .i4 .i6 .i7 (.B .i1 .i4 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i4 .i6 .i7)
  (.G .i7 .i0 .i1 .i4 .i6)) (.G .i4 .i0 .i1 .i6 .i7)) (.B .i4 .i6 .i8 (.B .i1 .i4 .i8 (.B .i1
  .i6 .i8 (.C .i0 .i1 .i4 .i6 .i8) (.G .i8 .i0 .i1 .i4 .i6)) (.G .i4 .i0 .i1 .i6 .i8)) (.B .i2
  .i4 .i6 (.B .i3 .i4 .i6 (.B .i1 .i4 .i5 (.B .i2 .i4 .i5 (.B .i1 .i4 .i7 (.B .i4 .i7 .i8 (.B
  .i1 .i4 .i8 (.B .i1 .i7 .i8 (.C .i0 .i1 .i4 .i7 .i8) (.G .i8 .i0 .i1 .i4 .i7)) (.G .i4 .i0 .i1
  .i7 .i8)) (.B .i2 .i4 .i7 (.B .i3 .i4 .i7 (.B .i3 .i5 .i6 (.B .i5 .i6 .i7 (.B .i3 .i5 .i7 (.B
  .i3 .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.B
  .i5 .i6 .i8 (.B .i3 .i5 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3 .i5 .i6))
  (.G .i5 .i0 .i3 .i6 .i8)) (.B .i3 .i6 .i7 (.B .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C
  .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i3 .i5 .i7 (.B
  .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7))
  (.G .i5 .i0 .i3 .i7 .i8)) (.C .i4 .i5 .i6 .i7 .i8)) (.G .i3 .i0 .i5 .i6 .i7))) (.B .i2 .i6 .i7
  (.G .i6 .i0 .i2 .i3 .i7) (.C .i2 .i3 .i4 .i6 .i7))))) (.B .i2 .i5 .i6 (.G .i5 .i0 .i2 .i3 .i6)
  (.C .i2 .i3 .i4 .i5 .i6))) (.G .i4 .i0 .i1 .i3 .i7)) (.G .i4 .i0 .i1 .i2 .i7))) (.B .i1 .i2
  .i7 (.G .i1 .i0 .i2 .i4 .i7) (.B .i1 .i5 .i7 (.G .i1 .i0 .i4 .i5 .i7) (.B .i1 .i6 .i7 (.G .i1
  .i0 .i4 .i6 .i7) (.B .i1 .i7 .i8 (.B .i4 .i7 .i8 (.B .i5 .i7 .i8 (.B .i6 .i7 .i8 (.B .i5 .i6
  .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i5 .i6 .i8 (.B .i2
  .i5 .i6 (.B .i2 .i5 .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i5 .i6 .i8) (.G .i8 .i0 .i2 .i5 .i6)) (.G
  .i5 .i0 .i2 .i6 .i8)) (.B .i3 .i5 .i6 (.B .i3 .i5 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i5 .i6 .i8)
  (.G .i8 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i8)) (.C .i2 .i3 .i4 .i5 .i6))) (.C .i4 .i5 .i6
  .i7 .i8))) (.G .i7 .i0 .i1 .i6 .i8)) (.G .i7 .i0 .i1 .i5 .i8)) (.G .i7 .i0 .i1 .i4 .i8)) (.B
  .i1 .i2 .i8 (.G .i1 .i0 .i2 .i7 .i8) (.B .i1 .i4 .i8 (.G .i1 .i0 .i4 .i7 .i8) (.B .i2 .i4 .i7
  (.B .i4 .i7 .i8 (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8 .i0 .i2 .i4
  .i7)) (.G .i4 .i0 .i2 .i7 .i8)) (.B .i3 .i4 .i7 (.B .i3 .i5 .i6 (.B .i5 .i6 .i7 (.B .i3 .i5
  .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6
  .i7)) (.B .i5 .i6 .i8 (.B .i3 .i5 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3
  .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i8)) (.B .i3 .i6 .i7 (.B .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3
  .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i3
  .i5 .i7 (.B .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0
  .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.C .i4 .i5 .i6 .i7 .i8)) (.G .i3 .i0 .i5 .i6 .i7)))
  (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i3 .i7) (.C .i2 .i3 .i4 .i6 .i7))))) (.B .i2 .i5 .i6 (.G .i5
  .i0 .i2 .i3 .i6) (.C .i2 .i3 .i4 .i5 .i6))) (.G .i4 .i0 .i2 .i3 .i7))) (.B .i2 .i5 .i7 (.G .i2
  .i0 .i4 .i5 .i7) (.B .i2 .i6 .i7 (.G .i2 .i0 .i4 .i6 .i7) (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.B
  .i4 .i7 .i8 (.B .i5 .i7 .i8 (.B .i6 .i7 .i8 (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6
  .i7 .i8) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i5 .i6 .i8 (.B .i2 .i5 .i6 (.B .i2 .i5 .i8 (.B .i2 .i6
  .i8 (.C .i0 .i2 .i5 .i6 .i8) (.G .i8 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i8)) (.B .i3 .i5
  .i6 (.B .i3 .i5 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3 .i5 .i6)) (.G .i5
  .i0 .i3 .i6 .i8)) (.C .i2 .i3 .i4 .i5 .i6))) (.C .i4 .i5 .i6 .i7 .i8))) (.G .i7 .i0 .i2 .i6
  .i8)) (.G .i7 .i0 .i2 .i5 .i8)) (.G .i4 .i0 .i2 .i7 .i8)) (.G .i2 .i0 .i4 .i7 .i8)) (.B .i4
  .i7 .i8 (.B .i5 .i7 .i8 (.B .i6 .i7 .i8 (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7
  .i8) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i5 .i6 .i8 (.B .i2 .i5 .i6 (.B .i2 .i5 .i8 (.B .i2 .i6 .i8
  (.C .i0 .i2 .i5 .i6 .i8) (.G .i8 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i8)) (.B .i3 .i5 .i6
  (.B .i3 .i5 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3 .i5 .i6)) (.G .i5 .i0
  .i3 .i6 .i8)) (.C .i2 .i3 .i4 .i5 .i6))) (.C .i4 .i5 .i6 .i7 .i8))) (.G .i7 .i0 .i4 .i6 .i8))
  (.G .i7 .i0 .i4 .i5 .i8)) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i4 .i8) (.C .i1 .i2 .i4 .i7
  .i8)))))))))))))) (.G .i4 .i0 .i1 .i2 .i5)) (.G .i4 .i0 .i1 .i5 .i6)) (.G .i4 .i0 .i1 .i3
  .i6)) (.G .i4 .i0 .i1 .i2 .i6)))) (.B .i1 .i2 .i6 (.G .i1 .i0 .i2 .i4 .i6) (.B .i1 .i5 .i6 (.G
  .i6 .i0 .i1 .i4 .i5) (.B .i1 .i6 .i7 (.B .i6 .i7 .i8 (.B .i1 .i6 .i8 (.B .i1 .i7 .i8 (.C .i0
  .i1 .i6 .i7 .i8) (.G .i8 .i0 .i1 .i6 .i7)) (.G .i6 .i0 .i1 .i7 .i8)) (.B .i2 .i6 .i7 (.B .i4
  .i6 .i7 (.B .i2 .i4 .i6 (.B .i2 .i4 .i7 (.C .i0 .i2 .i4 .i6 .i7) (.G .i4 .i0 .i2 .i6 .i7)) (.B
  .i3 .i4 .i6 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3 .i4 .i6))
  (.G .i4 .i0 .i3 .i6 .i7)) (.B .i5 .i6 .i7 (.B .i2 .i5 .i6 (.B .i2 .i5 .i7 (.C .i0 .i2 .i5 .i6
  .i7) (.G .i5 .i0 .i2 .i6 .i7)) (.B .i3 .i5 .i6 (.B .i3 .i5 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i5
  .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.B .i1 .i6 .i8 (.B .i4 .i6 .i8
  (.B .i5 .i6 .i8 (.B .i2 .i4 .i7 (.B .i4 .i7 .i8 (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2
  .i4 .i7 .i8) (.G .i8 .i0 .i2 .i4 .i7)) (.G .i4 .i0 .i2 .i7 .i8)) (.B .i3 .i4 .i7 (.B .i2 .i4
  .i5 (.B .i5 .i7 .i8 (.B .i2 .i5 .i7 (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8)
  (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5 .i0 .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i3 .i5 .i8 (.B .i3
  .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.C .i2
  .i3 .i4 .i5 .i7))) (.C .i4 .i5 .i6 .i7 .i8)) (.G .i4 .i0 .i2 .i5 .i7)) (.G .i4 .i0 .i2 .i3
  .i7))) (.B .i1 .i2 .i7 (.G .i2 .i0 .i1 .i4 .i7) (.B .i1 .i4 .i7 (.G .i4 .i0 .i1 .i2 .i7) (.C
  .i1 .i2 .i4 .i6 .i7)))) (.G .i6 .i0 .i1 .i5 .i8)) (.G .i6 .i0 .i1 .i4 .i8)) (.B .i1 .i2 .i8
  (.G .i1 .i0 .i2 .i6 .i8) (.B .i1 .i4 .i8 (.G .i1 .i0 .i4 .i6 .i8) (.B .i2 .i4 .i7 (.B .i4 .i7
  .i8 (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8 .i0 .i2 .i4 .i7)) (.G .i4
  .i0 .i2 .i7 .i8)) (.B .i3 .i4 .i7 (.B .i2 .i4 .i5 (.B .i2 .i4 .i8 (.B .i2 .i6 .i8 (.B .i4 .i6
  .i8 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8 (.B .i2 .i5 .i7 (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0
  .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5 .i0 .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i3
  .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7
  .i8)) (.C .i2 .i3 .i4 .i5 .i7))) (.C .i4 .i5 .i6 .i7 .i8)) (.G .i6 .i0 .i2 .i5 .i8)) (.G .i4
  .i0 .i2 .i6 .i8)) (.G .i2 .i0 .i4 .i6 .i8)) (.B .i3 .i6 .i8 (.B .i4 .i6 .i8 (.B .i5 .i6 .i8
  (.B .i5 .i7 .i8 (.B .i2 .i5 .i7 (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G
  .i8 .i0 .i2 .i5 .i7)) (.G .i5 .i0 .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i3 .i5 .i8 (.B .i3 .i7
  .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.C .i2 .i3
  .i4 .i5 .i7))) (.C .i4 .i5 .i6 .i7 .i8)) (.G .i6 .i0 .i3 .i5 .i8)) (.G .i6 .i0 .i3 .i4 .i8))
  (.B .i2 .i6 .i8 (.G .i6 .i0 .i2 .i3 .i8) (.B .i4 .i6 .i8 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8 (.B
  .i2 .i5 .i7 (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7))
  (.G .i5 .i0 .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7
  .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i4 .i5 .i7))) (.C .i4
  .i5 .i6 .i7 .i8)) (.G .i6 .i0 .i4 .i5 .i8)) (.C .i1 .i2 .i4 .i6 .i8))))) (.G .i4 .i0 .i2 .i5
  .i7)) (.G .i4 .i0 .i2 .i3 .i7))) (.B .i1 .i2 .i7 (.G .i2 .i0 .i1 .i4 .i7) (.B .i1 .i4 .i7 (.G
  .i4 .i0 .i1 .i2 .i7) (.C .i1 .i2 .i4 .i6 .i7))))))))) (.G .i6 .i0 .i1 .i5 .i7)))) (.G .i6 .i0
  .i1 .i4 .i7)) (.G .i6 .i0 .i1 .i2 .i7))) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i6 .i7) (.B .i1 .i4
  .i7 (.G .i1 .i0 .i4 .i6 .i7) (.B .i1 .i5 .i7 (.G .i7 .i0 .i1 .i4 .i5) (.B .i1 .i7 .i8 (.B .i4
  .i7 .i8 (.B .i2 .i4 .i7 (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8 .i0
  .i2 .i4 .i7)) (.G .i4 .i0 .i2 .i7 .i8)) (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6 .i8 (.B
  .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8)) (.B
  .i4 .i6 .i7 (.B .i4 .i6 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i2 .i4 .i6
  (.B .i4 .i6 .i8 (.B .i2 .i4 .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i4 .i6 .i8) (.G .i8 .i0 .i2 .i4
  .i6)) (.G .i4 .i0 .i2 .i6 .i8)) (.B .i1 .i4 .i8 (.G .i4 .i0 .i1 .i6 .i8) (.B .i1 .i6 .i8 (.G
  .i6 .i0 .i1 .i4 .i8) (.C .i1 .i4 .i6 .i7 .i8)))) (.C .i1 .i2 .i4 .i6 .i7)))) (.G .i7 .i0 .i1
  .i6 .i8))) (.G .i7 .i0 .i1 .i4 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i7 .i8) (.B .i1 .i4 .i8
  (.G .i1 .i0 .i4 .i7 .i8) (.B .i1 .i6 .i8 (.G .i1 .i0 .i6 .i7 .i8) (.B .i1 .i2 .i5 (.B .i2 .i5
  .i6 (.G .i2 .i0 .i1 .i5 .i6) (.B .i2 .i5 .i7 (.G .i2 .i0 .i1 .i5 .i7) (.B .i2 .i5 .i8 (.G .i2
  .i0 .i1 .i5 .i8) (.B .i2 .i4 .i5 (.B .i3 .i4 .i6 (.B .i4 .i6 .i7 (.B .i3 .i4 .i7 (.B .i3 .i6
  .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i4 .i6
  .i8 (.B .i3 .i4 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i4 .i6 .i8) (.G .i8 .i0 .i3 .i4 .i6)) (.G .i4
  .i0 .i3 .i6 .i8)) (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2
  .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6
  .i8 (.B .i5 .i7 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7
  .i8)) (.B .i2 .i4 .i6 (.B .i3 .i5 .i6 (.B .i5 .i6 .i8 (.B .i3 .i5 .i8 (.B .i3 .i6 .i8 (.C .i0
  .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i8)) (.B .i2 .i6 .i8 (.G .i6
  .i0 .i2 .i5 .i8) (.B .i2 .i4 .i7 (.C .i2 .i4 .i5 .i6 .i7) (.B .i2 .i4 .i8 (.C .i2 .i4 .i5 .i6
  .i8) (.B .i4 .i7 .i8 (.B .i5 .i7 .i8 (.C .i4 .i5 .i6 .i7 .i8) (.G .i7 .i0 .i4 .i5 .i8)) (.B
  .i2 .i7 .i8 (.G .i7 .i0 .i2 .i4 .i8) (.C .i1 .i2 .i4 .i7 .i8))))))) (.C .i2 .i3 .i4 .i5 .i6))
  (.B .i2 .i4 .i7 (.G .i2 .i0 .i4 .i6 .i7) (.C .i1 .i2 .i4 .i6 .i7))))) (.B .i4 .i7 .i8 (.G .i7
  .i0 .i4 .i6 .i8) (.C .i1 .i4 .i6 .i7 .i8))))) (.B .i2 .i4 .i6 (.G .i4 .i0 .i2 .i3 .i6) (.B .i3
  .i5 .i6 (.G .i3 .i0 .i4 .i5 .i6) (.B .i3 .i4 .i7 (.B .i4 .i7 .i8 (.B .i3 .i4 .i8 (.B .i3 .i7
  .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.B .i3 .i6
  .i7 (.B .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3
  .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i4 .i6 .i7 (.B .i5 .i6 .i7 (.B .i2 .i6 .i8 (.B .i4
  .i6 .i8 (.B .i5 .i6 .i8 (.B .i2 .i6 .i7 (.B .i3 .i5 .i7 (.B .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B
  .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.C
  .i4 .i5 .i6 .i7 .i8)) (.C .i2 .i3 .i5 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8)) (.G .i6 .i0 .i2 .i5
  .i8)) (.G .i6 .i0 .i2 .i4 .i8)) (.B .i2 .i4 .i8 (.G .i2 .i0 .i4 .i6 .i8) (.B .i2 .i7 .i8 (.G
  .i8 .i0 .i2 .i4 .i7) (.B .i4 .i6 .i8 (.B .i5 .i6 .i8 (.B .i2 .i4 .i7 (.B .i3 .i5 .i7 (.B .i5
  .i7 .i8 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G
  .i5 .i0 .i3 .i7 .i8)) (.C .i4 .i5 .i6 .i7 .i8)) (.C .i2 .i3 .i4 .i5 .i7)) (.C .i1 .i2 .i4 .i7
  .i8)) (.G .i6 .i0 .i4 .i5 .i8)) (.C .i1 .i2 .i4 .i6 .i8))))) (.G .i6 .i0 .i3 .i5 .i7)) (.G .i4
  .i0 .i3 .i6 .i7))) (.G .i3 .i0 .i4 .i6 .i7))) (.B .i2 .i4 .i7 (.G .i4 .i0 .i2 .i3 .i7) (.B .i4
  .i6 .i7 (.B .i6 .i7 .i8 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0
  .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i3 .i6 .i8 (.B .i3 .i6 .i7 (.B .i2 .i6 .i7 (.C
  .i2 .i3 .i4 .i6 .i7) (.B .i2 .i6 .i8 (.G .i6 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2
  .i6 .i8) (.C .i1 .i2 .i6 .i7 .i8)))) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i2 .i6 .i8 (.G .i6 .i0 .i2
  .i3 .i8) (.B .i2 .i7 .i8 (.G .i8 .i0 .i2 .i6 .i7) (.B .i2 .i6 .i7 (.B .i3 .i6 .i7 (.C .i2 .i3
  .i4 .i6 .i7) (.G .i6 .i0 .i2 .i3 .i7)) (.C .i1 .i2 .i6 .i7 .i8)))))) (.B .i2 .i6 .i7 (.G .i6
  .i0 .i2 .i4 .i7) (.C .i1 .i2 .i4 .i6 .i7)))))))) (.G .i2 .i0 .i1 .i4 .i5))))) (.B .i3 .i4 .i6
  (.B .i4 .i6 .i7 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3 .i4
  .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i4 .i6 .i8 (.B .i3 .i4 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3
  .i4 .i6 .i8) (.G .i8 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i8)) (.B .i2 .i4 .i7 (.B .i4 .i7
  .i8 (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8 .i0 .i2 .i4 .i7)) (.G .i4
  .i0 .i2 .i7 .i8)) (.B .i3 .i4 .i7 (.B .i2 .i4 .i6 (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6
  .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7
  .i8)) (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3
  .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i4 .i6 .i7))) (.C .i1 .i4 .i6 .i7 .i8)) (.G
  .i4 .i0 .i2 .i6 .i7)) (.G .i4 .i0 .i2 .i3 .i7))) (.B .i2 .i5 .i7 (.G .i7 .i0 .i2 .i4 .i5) (.B
  .i2 .i6 .i7 (.G .i7 .i0 .i2 .i4 .i6) (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.B .i4 .i7 .i8 (.B .i5
  .i7 .i8 (.B .i6 .i7 .i8 (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i6 .i0
  .i5 .i7 .i8)) (.B .i2 .i5 .i6 (.B .i5 .i6 .i8 (.B .i2 .i5 .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i5
  .i6 .i8) (.G .i8 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i8)) (.C .i4 .i5 .i6 .i7 .i8)) (.C .i1
  .i2 .i5 .i6 .i7))) (.G .i7 .i0 .i2 .i6 .i8)) (.G .i7 .i0 .i2 .i5 .i8)) (.G .i4 .i0 .i2 .i7
  .i8)) (.G .i2 .i0 .i4 .i7 .i8)) (.B .i2 .i7 .i8 (.B .i4 .i7 .i8 (.B .i5 .i7 .i8 (.B .i6 .i7
  .i8 (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i2
  .i5 .i6 (.B .i5 .i6 .i8 (.B .i2 .i5 .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i5 .i6 .i8) (.G .i8 .i0
  .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i8)) (.C .i4 .i5 .i6 .i7 .i8)) (.C .i1 .i2 .i5 .i6 .i7)))
  (.G .i7 .i0 .i2 .i6 .i8)) (.G .i7 .i0 .i2 .i5 .i8)) (.G .i7 .i0 .i2 .i4 .i8)) (.B .i4 .i7 .i8
  (.B .i5 .i7 .i8 (.B .i6 .i7 .i8 (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G
  .i6 .i0 .i5 .i7 .i8)) (.B .i2 .i5 .i6 (.B .i5 .i6 .i8 (.B .i2 .i5 .i8 (.B .i2 .i6 .i8 (.C .i0
  .i2 .i5 .i6 .i8) (.G .i8 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i8)) (.C .i4 .i5 .i6 .i7 .i8))
  (.C .i1 .i2 .i5 .i6 .i7))) (.G .i7 .i0 .i4 .i6 .i8)) (.G .i7 .i0 .i4 .i5 .i8)) (.C .i1 .i2 .i4
  .i7 .i8))))))))) (.B .i2 .i4 .i6 (.G .i4 .i0 .i2 .i3 .i6) (.B .i2 .i5 .i6 (.G .i6 .i0 .i2 .i4
  .i5) (.B .i3 .i5 .i6 (.G .i3 .i0 .i4 .i5 .i6) (.B .i3 .i4 .i7 (.B .i4 .i7 .i8 (.B .i3 .i4 .i8
  (.B .i3 .i7 .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8))
  (.B .i3 .i6 .i7 (.B .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G
  .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i4 .i6 .i7 (.B .i5 .i6 .i7 (.B .i2 .i6
  .i8 (.B .i4 .i6 .i8 (.B .i5 .i6 .i8 (.B .i2 .i6 .i7 (.B .i5 .i7 .i8 (.B .i2 .i5 .i7 (.B .i2
  .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5 .i0 .i2 .i7
  .i8)) (.B .i3 .i5 .i7 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3
  .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i5 .i6 .i7))) (.C .i4 .i5 .i6 .i7 .i8)) (.G
  .i6 .i0 .i2 .i7 .i8)) (.G .i6 .i0 .i2 .i5 .i8)) (.G .i6 .i0 .i2 .i4 .i8)) (.B .i2 .i4 .i8 (.G
  .i2 .i0 .i4 .i6 .i8) (.B .i2 .i7 .i8 (.G .i8 .i0 .i2 .i4 .i7) (.B .i4 .i6 .i8 (.B .i5 .i6 .i8
  (.B .i2 .i4 .i7 (.B .i2 .i4 .i5 (.B .i5 .i7 .i8 (.B .i2 .i5 .i7 (.B .i2 .i5 .i8 (.G .i8 .i0
  .i2 .i5 .i7) (.G .i5 .i0 .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0
  .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i4 .i5
  .i7))) (.C .i4 .i5 .i6 .i7 .i8)) (.G .i4 .i0 .i2 .i5 .i7)) (.C .i1 .i2 .i4 .i7 .i8)) (.G .i6
  .i0 .i4 .i5 .i8)) (.C .i1 .i2 .i4 .i6 .i8))))) (.G .i6 .i0 .i3 .i5 .i7)) (.G .i4 .i0 .i3 .i6
  .i7))) (.G .i3 .i0 .i4 .i6 .i7))) (.B .i2 .i4 .i7 (.G .i4 .i0 .i2 .i3 .i7) (.B .i3 .i6 .i7 (.B
  .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7))
  (.G .i6 .i0 .i3 .i7 .i8)) (.B .i4 .i6 .i7 (.B .i2 .i6 .i7 (.C .i2 .i3 .i4 .i6 .i7) (.B .i2 .i6
  .i8 (.G .i6 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i6 .i8) (.C .i1 .i2 .i6 .i7
  .i8)))) (.G .i6 .i0 .i3 .i4 .i7))) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i3 .i7) (.B .i4 .i6 .i7
  (.B .i6 .i7 .i8 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6
  .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i2 .i6 .i8 (.G .i6 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G
  .i7 .i0 .i2 .i6 .i8) (.C .i1 .i2 .i6 .i7 .i8)))) (.C .i1 .i2 .i4 .i6
  .i7))))))))))))))))))))))))) (.B .i1 .i3 .i5 (.G .i3 .i0 .i1 .i4 .i5) (.B .i1 .i4 .i5 (.G .i4
  .i0 .i1 .i3 .i5) (.B .i1 .i2 .i5 (.G .i1 .i0 .i2 .i4 .i5) (.B .i2 .i4 .i5 (.G .i4 .i0 .i2 .i3
  .i5) (.B .i3 .i4 .i6 (.B .i4 .i6 .i7 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i4 .i6 .i7)
  (.G .i7 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i4 .i6 .i8 (.B .i3 .i4 .i8 (.B .i3
  .i6 .i8 (.C .i0 .i3 .i4 .i6 .i8) (.G .i8 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i8)) (.B .i3
  .i5 .i6 (.B .i5 .i6 .i7 (.B .i3 .i5 .i7 (.B .i3 .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0
  .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.B .i5 .i6 .i8 (.B .i3 .i5 .i8 (.B .i3 .i6 .i8 (.C
  .i0 .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i8)) (.B .i4 .i5 .i6 (.B
  .i1 .i4 .i6 (.B .i2 .i4 .i6 (.B .i1 .i5 .i6 (.B .i2 .i5 .i6 (.B .i1 .i4 .i7 (.B .i4 .i7 .i8
  (.B .i1 .i4 .i8 (.B .i1 .i7 .i8 (.C .i0 .i1 .i4 .i7 .i8) (.G .i8 .i0 .i1 .i4 .i7)) (.G .i4 .i0
  .i1 .i7 .i8)) (.B .i2 .i4 .i7 (.B .i3 .i4 .i7 (.B .i1 .i5 .i7 (.B .i5 .i7 .i8 (.B .i1 .i5 .i8
  (.B .i1 .i7 .i8 (.C .i0 .i1 .i5 .i7 .i8) (.G .i8 .i0 .i1 .i5 .i7)) (.G .i5 .i0 .i1 .i7 .i8))
  (.B .i4 .i5 .i7 (.B .i1 .i4 .i8 (.B .i4 .i5 .i8 (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6
  .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7
  .i8)) (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3
  .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i4 .i6 .i7))) (.C .i4 .i5 .i6 .i7 .i8)) (.G
  .i4 .i0 .i1 .i5 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i4 .i8) (.B .i2 .i5 .i8 (.B .i4 .i5 .i8
  (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G
  .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8)) (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7
  .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.C .i2 .i3
  .i4 .i6 .i7))) (.C .i4 .i5 .i6 .i7 .i8)) (.G .i5 .i0 .i2 .i4 .i8)) (.B .i1 .i5 .i8 (.G .i5 .i0
  .i1 .i2 .i8) (.B .i2 .i4 .i8 (.G .i2 .i0 .i4 .i5 .i8) (.B .i4 .i5 .i8 (.B .i6 .i7 .i8 (.B .i2
  .i6 .i7 (.B .i2 .i6 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G
  .i6 .i0 .i2 .i7 .i8)) (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8)
  (.G .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i4 .i6 .i7))) (.C .i4 .i5 .i6
  .i7 .i8)) (.C .i1 .i2 .i4 .i5 .i8))))))) (.G .i4 .i0 .i1 .i5 .i7))) (.G .i1 .i0 .i4 .i5 .i7))
  (.G .i4 .i0 .i1 .i3 .i7)) (.G .i4 .i0 .i1 .i2 .i7))) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i4 .i7)
  (.B .i1 .i6 .i7 (.G .i1 .i0 .i4 .i6 .i7) (.B .i1 .i4 .i8 (.B .i1 .i5 .i8 (.B .i1 .i7 .i8 (.B
  .i4 .i7 .i8 (.B .i2 .i4 .i7 (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8
  .i0 .i2 .i4 .i7)) (.G .i4 .i0 .i2 .i7 .i8)) (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6 .i8
  (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8))
  (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6
  .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i5 .i7 .i8 (.B .i1 .i5 .i7 (.C .i0 .i1 .i5 .i7 .i8) (.B
  .i2 .i5 .i7 (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7))
  (.G .i5 .i0 .i2 .i7 .i8)) (.B .i4 .i5 .i7 (.B .i4 .i5 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i5 .i0
  .i4 .i7 .i8)) (.C .i1 .i2 .i4 .i5 .i7)))) (.B .i1 .i5 .i7 (.B .i2 .i5 .i7 (.B .i3 .i5 .i7 (.C
  .i2 .i3 .i5 .i6 .i7) (.G .i5 .i0 .i1 .i3 .i7)) (.G .i5 .i0 .i1 .i2 .i7)) (.G .i5 .i0 .i1 .i7
  .i8))))) (.G .i7 .i0 .i1 .i6 .i8))) (.G .i4 .i0 .i1 .i7 .i8)) (.G .i1 .i0 .i4 .i7 .i8)) (.G
  .i1 .i0 .i4 .i5 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i4 .i8) (.B .i2 .i5 .i7 (.B .i5 .i7 .i8
  (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5 .i0
  .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i4 .i5 .i7 (.B .i2 .i5 .i8 (.B .i4 .i5 .i8 (.B .i3 .i6 .i7
  (.B .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6
  .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i3 .i4 .i7 (.B .i4 .i7 .i8 (.B .i3 .i4 .i8 (.B .i3 .i7
  .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.C .i4 .i5
  .i6 .i7 .i8)) (.G .i3 .i0 .i4 .i6 .i7))) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i3 .i7) (.C .i2 .i3
  .i5 .i6 .i7))) (.G .i5 .i0 .i2 .i4 .i8)) (.B .i1 .i5 .i8 (.G .i5 .i0 .i1 .i2 .i8) (.B .i1 .i7
  .i8 (.G .i8 .i0 .i1 .i5 .i7) (.B .i2 .i4 .i8 (.G .i2 .i0 .i4 .i5 .i8) (.B .i2 .i7 .i8 (.G .i2
  .i0 .i5 .i7 .i8) (.B .i4 .i5 .i8 (.B .i2 .i4 .i7 (.B .i4 .i7 .i8 (.G .i4 .i0 .i2 .i7 .i8) (.B
  .i3 .i4 .i7 (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6 .i8 (.G .i8 .i0 .i2 .i6 .i7) (.G .i6
  .i0 .i2 .i7 .i8)) (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G
  .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i4 .i6 .i7))) (.C .i4 .i5 .i6 .i7
  .i8)) (.G .i4 .i0 .i2 .i3 .i7))) (.B .i4 .i7 .i8 (.B .i3 .i4 .i7 (.B .i3 .i4 .i8 (.B .i3 .i7
  .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.C .i2 .i3
  .i4 .i5 .i7)) (.C .i1 .i2 .i4 .i7 .i8))) (.C .i1 .i2 .i4 .i5 .i8))))))) (.G .i5 .i0 .i2 .i4
  .i7)) (.G .i5 .i0 .i2 .i3 .i7))) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i2 .i7) (.B .i2 .i4 .i7 (.G
  .i2 .i0 .i4 .i5 .i7) (.B .i4 .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0
  .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i1 .i5 .i8 (.G .i5
  .i0 .i1 .i7 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B .i2 .i5 .i8 (.G .i5 .i0 .i2 .i7
  .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i5 .i8) (.C .i1 .i2 .i5 .i7 .i8)))))) (.C .i1 .i2 .i4
  .i5 .i7)))))))))) (.G .i5 .i0 .i1 .i2 .i6)) (.G .i1 .i0 .i4 .i5 .i6)) (.G .i4 .i0 .i1 .i2
  .i6)) (.B .i1 .i4 .i7 (.G .i4 .i0 .i1 .i6 .i7) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i4 .i7) (.B
  .i1 .i6 .i7 (.G .i6 .i0 .i1 .i4 .i7) (.B .i1 .i4 .i8 (.G .i4 .i0 .i1 .i6 .i8) (.B .i1 .i2 .i8
  (.G .i1 .i0 .i2 .i4 .i8) (.B .i1 .i6 .i8 (.G .i6 .i0 .i1 .i4 .i8) (.B .i2 .i5 .i7 (.B .i5 .i7
  .i8 (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5
  .i0 .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i4 .i5 .i7 (.B .i2 .i5 .i6 (.B .i1 .i5 .i6 (.B .i1 .i5
  .i7 (.C .i1 .i4 .i5 .i6 .i7) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B .i3 .i6 .i7 (.B .i6
  .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G
  .i6 .i0 .i3 .i7 .i8)) (.B .i3 .i4 .i7 (.B .i4 .i7 .i8 (.B .i3 .i4 .i8 (.B .i3 .i7 .i8 (.C .i0
  .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.C .i1 .i4 .i6 .i7 .i8))
  (.G .i3 .i0 .i4 .i6 .i7))) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i3 .i7) (.C .i2 .i3 .i5 .i6
  .i7))))) (.B .i1 .i5 .i7 (.G .i1 .i0 .i5 .i6 .i7) (.B .i1 .i5 .i8 (.G .i1 .i0 .i5 .i6 .i8) (.B
  .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.B .i2 .i6 .i8 (.B .i2
  .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8)) (.B .i3
  .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G
  .i6 .i0 .i3 .i7 .i8)) (.C .i2 .i3 .i5 .i6 .i7))) (.C .i1 .i5 .i6 .i7 .i8)))))) (.G .i5 .i0 .i2
  .i6 .i7)) (.G .i5 .i0 .i2 .i4 .i7)) (.G .i5 .i0 .i2 .i3 .i7))) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1
  .i2 .i7) (.B .i2 .i4 .i7 (.G .i2 .i0 .i4 .i5 .i7) (.B .i4 .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i5
  .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7
  .i8)) (.B .i1 .i5 .i8 (.G .i5 .i0 .i1 .i7 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B
  .i2 .i5 .i8 (.G .i5 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i5 .i8) (.C .i1 .i2 .i5
  .i7 .i8)))))) (.C .i1 .i2 .i4 .i5 .i7)))))))))))) (.G .i4 .i0 .i3 .i5 .i6)))) (.G .i3 .i0 .i4
  .i5 .i6)))) (.B .i1 .i3 .i6 (.G .i3 .i0 .i1 .i4 .i6) (.B .i1 .i4 .i6 (.G .i4 .i0 .i1 .i3 .i6)
  (.B .i1 .i2 .i6 (.G .i1 .i0 .i2 .i4 .i6) (.B .i2 .i4 .i6 (.G .i4 .i0 .i2 .i3 .i6) (.B .i3 .i4
  .i7 (.B .i4 .i7 .i8 (.B .i3 .i4 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3
  .i4 .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B .i3
  .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.B .i3
  .i6 .i7 (.B .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0
  .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i1 .i4 .i7 (.B .i1 .i5 .i7 (.B .i5 .i6 .i7 (.B
  .i1 .i5 .i6 (.B .i1 .i6 .i7 (.C .i0 .i1 .i5 .i6 .i7) (.G .i7 .i0 .i1 .i5 .i6)) (.B .i2 .i5 .i6
  (.B .i2 .i5 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i5 .i6 .i7) (.G .i7 .i0 .i2 .i5 .i6)) (.G .i5 .i0
  .i2 .i6 .i7)) (.B .i4 .i5 .i6 (.B .i4 .i5 .i7 (.B .i4 .i6 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i7
  .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i7)) (.C .i1 .i2 .i4 .i5 .i6)))) (.B .i1 .i5 .i6 (.B
  .i2 .i5 .i6 (.B .i4 .i5 .i6 (.C .i1 .i2 .i4 .i5 .i6) (.G .i5 .i0 .i1 .i4 .i6)) (.G .i5 .i0 .i1
  .i2 .i6)) (.G .i5 .i0 .i1 .i6 .i7))) (.G .i1 .i0 .i4 .i5 .i7)) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1
  .i4 .i8) (.B .i3 .i5 .i6 (.B .i5 .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.B .i5 .i6 .i8 (.B .i3 .i5
  .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6
  .i8)) (.B .i4 .i5 .i6 (.B .i1 .i5 .i6 (.C .i1 .i3 .i4 .i5 .i6) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1
  .i6 .i7) (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i5 .i7) (.B .i1 .i5 .i8 (.G .i5 .i0 .i1 .i6 .i8) (.B
  .i1 .i6 .i8 (.G .i6 .i0 .i1 .i5 .i8) (.C .i1 .i5 .i6 .i7 .i8)))))) (.G .i5 .i0 .i3 .i4 .i6))))
  (.B .i1 .i5 .i6 (.G .i5 .i0 .i1 .i3 .i6) (.B .i2 .i5 .i6 (.G .i5 .i0 .i2 .i3 .i6) (.B .i5 .i6
  .i7 (.B .i4 .i5 .i6 (.B .i4 .i5 .i7 (.B .i4 .i6 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i7 .i0 .i4
  .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i7)) (.C .i1 .i2 .i4 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7))))))))
  (.G .i3 .i0 .i4 .i6 .i7))) (.G .i3 .i0 .i4 .i5 .i7))) (.B .i1 .i4 .i7 (.G .i4 .i0 .i1 .i3 .i7)
  (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i4 .i7) (.B .i3 .i5 .i6 (.B .i5 .i6 .i7 (.B .i3 .i5 .i7 (.B
  .i3 .i6 .i7 (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.B
  .i4 .i5 .i6 (.B .i1 .i5 .i6 (.C .i1 .i3 .i4 .i5 .i6) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i6 .i7)
  (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i5 .i7) (.B .i2 .i5 .i6 (.C .i2 .i3 .i4 .i5 .i6) (.B .i2 .i5
  .i7 (.G .i5 .i0 .i2 .i6 .i7) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i5 .i7) (.C .i1 .i2 .i5 .i6
  .i7))))))) (.G .i5 .i0 .i3 .i4 .i6))) (.B .i1 .i5 .i6 (.G .i5 .i0 .i1 .i3 .i6) (.B .i2 .i5 .i6
  (.G .i5 .i0 .i2 .i3 .i6) (.B .i4 .i5 .i6 (.B .i5 .i6 .i7 (.B .i4 .i5 .i7 (.B .i4 .i6 .i7 (.C
  .i0 .i4 .i5 .i6 .i7) (.G .i7 .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i1 .i5 .i7 (.G
  .i5 .i0 .i1 .i6 .i7) (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i5 .i7) (.B .i2 .i5 .i7 (.G .i5 .i0 .i2
  .i6 .i7) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i5 .i7) (.C .i1 .i2 .i5 .i6 .i7)))))) (.C .i1 .i2
  .i4 .i5 .i6))))))))))))))))))))))))) (.B .i2 .i3 .i4 (.B .i3 .i4 .i5 (.B .i2 .i3 .i5 (.B .i2
  .i4 .i5 (.C .i0 .i2 .i3 .i4 .i5) (.G .i5 .i0 .i2 .i3 .i4)) (.G .i3 .i0 .i2 .i4 .i5)) (.B .i3
  .i4 .i6 (.B .i2 .i3 .i6 (.B .i2 .i4 .i6 (.C .i0 .i2 .i3 .i4 .i6) (.G .i6 .i0 .i2 .i3 .i4)) (.G
  .i3 .i0 .i2 .i4 .i6)) (.B .i3 .i4 .i7 (.B .i2 .i3 .i7 (.B .i2 .i4 .i7 (.C .i0 .i2 .i3 .i4 .i7)
  (.G .i7 .i0 .i2 .i3 .i4)) (.G .i3 .i0 .i2 .i4 .i7)) (.B .i3 .i4 .i8 (.B .i2 .i3 .i8 (.B .i2
  .i4 .i8 (.C .i0 .i2 .i3 .i4 .i8) (.G .i8 .i0 .i2 .i3 .i4)) (.G .i3 .i0 .i2 .i4 .i8)) (.B .i2
  .i3 .i5 (.B .i3 .i5 .i6 (.B .i2 .i3 .i6 (.B .i2 .i5 .i6 (.C .i0 .i2 .i3 .i5 .i6) (.G .i6 .i0
  .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i6)) (.B .i3 .i5 .i7 (.B .i2 .i3 .i7 (.B .i2 .i5 .i7 (.C
  .i0 .i2 .i3 .i5 .i7) (.G .i7 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i7)) (.B .i3 .i5 .i8 (.B
  .i2 .i3 .i8 (.B .i2 .i5 .i8 (.C .i0 .i2 .i3 .i5 .i8) (.G .i8 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2
  .i5 .i8)) (.B .i1 .i3 .i6 (.B .i3 .i6 .i7 (.B .i1 .i3 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i3 .i6
  .i7) (.G .i7 .i0 .i1 .i3 .i6)) (.G .i3 .i0 .i1 .i6 .i7)) (.B .i3 .i6 .i8 (.B .i1 .i3 .i8 (.B
  .i1 .i6 .i8 (.C .i0 .i1 .i3 .i6 .i8) (.G .i8 .i0 .i1 .i3 .i6)) (.G .i3 .i0 .i1 .i6 .i8)) (.B
  .i2 .i3 .i6 (.B .i1 .i3 .i4 (.B .i1 .i3 .i5 (.B .i1 .i3 .i7 (.B .i3 .i7 .i8 (.B .i1 .i3 .i8
  (.B .i1 .i7 .i8 (.C .i0 .i1 .i3 .i7 .i8) (.G .i8 .i0 .i1 .i3 .i7)) (.G .i3 .i0 .i1 .i7 .i8))
  (.B .i2 .i3 .i7 (.B .i1 .i2 .i4 (.B .i2 .i4 .i5 (.B .i1 .i2 .i5 (.B .i1 .i4 .i5 (.C .i0 .i1
  .i2 .i4 .i5) (.G .i5 .i0 .i1 .i2 .i4)) (.G .i2 .i0 .i1 .i4 .i5)) (.B .i2 .i4 .i6 (.B .i1 .i2
  .i6 (.B .i1 .i4 .i6 (.C .i0 .i1 .i2 .i4 .i6) (.G .i6 .i0 .i1 .i2 .i4)) (.G .i2 .i0 .i1 .i4
  .i6)) (.B .i2 .i4 .i7 (.B .i1 .i2 .i7 (.B .i1 .i4 .i7 (.C .i0 .i1 .i2 .i4 .i7) (.G .i7 .i0 .i1
  .i2 .i4)) (.G .i2 .i0 .i1 .i4 .i7)) (.B .i4 .i5 .i6 (.B .i5 .i6 .i7 (.B .i4 .i5 .i7 (.B .i4
  .i6 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i7 .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i5
  .i6 .i8 (.B .i4 .i5 .i8 (.B .i4 .i6 .i8 (.C .i0 .i4 .i5 .i6 .i8) (.G .i8 .i0 .i4 .i5 .i6)) (.G
  .i5 .i0 .i4 .i6 .i8)) (.B .i4 .i6 .i7 (.B .i6 .i7 .i8 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0
  .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i4 .i5 .i7 (.B .i5
  .i7 .i8 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G
  .i5 .i0 .i4 .i7 .i8)) (.C .i3 .i5 .i6 .i7 .i8)) (.G .i4 .i0 .i5 .i6 .i7))) (.B .i2 .i6 .i7 (.G
  .i6 .i0 .i2 .i4 .i7) (.C .i2 .i3 .i4 .i6 .i7))))) (.B .i2 .i5 .i6 (.G .i5 .i0 .i2 .i4 .i6) (.C
  .i2 .i3 .i4 .i5 .i6)))))) (.B .i2 .i4 .i5 (.B .i4 .i5 .i6 (.B .i2 .i4 .i6 (.B .i2 .i5 .i6 (.C
  .i0 .i2 .i4 .i5 .i6) (.G .i6 .i0 .i2 .i4 .i5)) (.G .i4 .i0 .i2 .i5 .i6)) (.B .i4 .i5 .i7 (.B
  .i2 .i4 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i4 .i5 .i7) (.G .i7 .i0 .i2 .i4 .i5)) (.G .i4 .i0 .i2
  .i5 .i7)) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8 (.C .i0 .i5 .i6 .i7
  .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i4 .i6 .i7 (.B .i1 .i4 .i6 (.B
  .i1 .i4 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i4 .i6 .i7) (.G .i7 .i0 .i1 .i4 .i6)) (.G .i4 .i0 .i1
  .i6 .i7)) (.B .i2 .i4 .i6 (.B .i2 .i4 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i4 .i6 .i7) (.G .i7 .i0
  .i2 .i4 .i6)) (.G .i4 .i0 .i2 .i6 .i7)) (.B .i1 .i2 .i6 (.G .i1 .i0 .i2 .i4 .i6) (.C .i1 .i2
  .i3 .i4 .i6)))) (.B .i4 .i6 .i8 (.G .i6 .i0 .i4 .i7 .i8) (.B .i4 .i7 .i8 (.G .i7 .i0 .i4 .i6
  .i8) (.C .i3 .i4 .i6 .i7 .i8))))) (.B .i4 .i6 .i7 (.G .i6 .i0 .i4 .i5 .i7) (.C .i3 .i4 .i5 .i6
  .i7))))) (.B .i1 .i2 .i5 (.G .i2 .i0 .i1 .i4 .i5) (.B .i1 .i4 .i5 (.G .i4 .i0 .i1 .i2 .i5) (.C
  .i1 .i2 .i3 .i4 .i5))))) (.G .i3 .i0 .i1 .i2 .i7))) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i3 .i7)
  (.B .i1 .i5 .i7 (.G .i1 .i0 .i3 .i5 .i7) (.B .i1 .i6 .i7 (.G .i1 .i0 .i3 .i6 .i7) (.B .i1 .i7
  .i8 (.B .i3 .i7 .i8 (.B .i5 .i7 .i8 (.B .i4 .i5 .i7 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0
  .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i6 .i7 .i8 (.B .i4
  .i6 .i7 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G
  .i6 .i0 .i4 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i5
  .i7 .i8)) (.B .i4 .i5 .i6 (.B .i5 .i6 .i8 (.B .i4 .i5 .i8 (.B .i4 .i6 .i8 (.C .i0 .i4 .i5 .i6
  .i8) (.G .i8 .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i8)) (.C .i3 .i5 .i6 .i7 .i8)) (.C .i3 .i4
  .i5 .i6 .i7)))) (.G .i7 .i0 .i1 .i6 .i8))) (.G .i7 .i0 .i1 .i5 .i8)) (.G .i7 .i0 .i1 .i3 .i8))
  (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i7 .i8) (.B .i1 .i3 .i8 (.G .i1 .i0 .i3 .i7 .i8) (.B .i2 .i3
  .i7 (.B .i3 .i7 .i8 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i3 .i7 .i8) (.G .i8 .i0 .i2
  .i3 .i7)) (.G .i3 .i0 .i2 .i7 .i8)) (.B .i1 .i2 .i4 (.B .i2 .i4 .i5 (.B .i1 .i2 .i5 (.B .i1
  .i4 .i5 (.C .i0 .i1 .i2 .i4 .i5) (.G .i5 .i0 .i1 .i2 .i4)) (.G .i2 .i0 .i1 .i4 .i5)) (.B .i2
  .i4 .i6 (.B .i1 .i2 .i6 (.B .i1 .i4 .i6 (.C .i0 .i1 .i2 .i4 .i6) (.G .i6 .i0 .i1 .i2 .i4)) (.G
  .i2 .i0 .i1 .i4 .i6)) (.B .i2 .i4 .i7 (.G .i2 .i0 .i1 .i4 .i7) (.B .i4 .i5 .i6 (.B .i5 .i6 .i7
  (.B .i4 .i5 .i7 (.B .i4 .i6 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i7 .i0 .i4 .i5 .i6)) (.G .i5 .i0
  .i4 .i6 .i7)) (.B .i5 .i6 .i8 (.B .i4 .i5 .i8 (.B .i4 .i6 .i8 (.C .i0 .i4 .i5 .i6 .i8) (.G .i8
  .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i8)) (.B .i4 .i6 .i7 (.B .i6 .i7 .i8 (.B .i4 .i6 .i8
  (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8))
  (.B .i4 .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G
  .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.C .i3 .i5 .i6 .i7 .i8)) (.G .i4 .i0 .i5 .i6
  .i7))) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i4 .i7) (.C .i2 .i3 .i4 .i6 .i7))))) (.B .i2 .i5 .i6
  (.G .i5 .i0 .i2 .i4 .i6) (.C .i2 .i3 .i4 .i5 .i6)))))) (.B .i2 .i4 .i5 (.B .i4 .i5 .i6 (.B .i2
  .i4 .i6 (.B .i2 .i5 .i6 (.C .i0 .i2 .i4 .i5 .i6) (.G .i6 .i0 .i2 .i4 .i5)) (.G .i4 .i0 .i2 .i5
  .i6)) (.B .i4 .i5 .i7 (.B .i2 .i4 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i4 .i5 .i7) (.G .i7 .i0 .i2
  .i4 .i5)) (.G .i4 .i0 .i2 .i5 .i7)) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5
  .i7 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i4
  .i6 .i7 (.B .i1 .i4 .i6 (.B .i1 .i4 .i7 (.G .i7 .i0 .i1 .i4 .i6) (.G .i4 .i0 .i1 .i6 .i7)) (.B
  .i2 .i4 .i6 (.B .i2 .i4 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i4 .i6 .i7) (.G .i7 .i0 .i2 .i4 .i6))
  (.G .i4 .i0 .i2 .i6 .i7)) (.B .i1 .i2 .i6 (.G .i1 .i0 .i2 .i4 .i6) (.C .i1 .i2 .i3 .i4 .i6))))
  (.B .i4 .i6 .i8 (.G .i6 .i0 .i4 .i7 .i8) (.B .i4 .i7 .i8 (.G .i7 .i0 .i4 .i6 .i8) (.C .i3 .i4
  .i6 .i7 .i8))))) (.B .i4 .i6 .i7 (.G .i6 .i0 .i4 .i5 .i7) (.C .i3 .i4 .i5 .i6 .i7))))) (.B .i1
  .i2 .i5 (.G .i2 .i0 .i1 .i4 .i5) (.B .i1 .i4 .i5 (.G .i4 .i0 .i1 .i2 .i5) (.C .i1 .i2 .i3 .i4
  .i5)))))) (.B .i2 .i5 .i7 (.G .i2 .i0 .i3 .i5 .i7) (.B .i2 .i6 .i7 (.G .i2 .i0 .i3 .i6 .i7)
  (.B .i2 .i7 .i8 (.B .i3 .i7 .i8 (.B .i5 .i7 .i8 (.B .i4 .i5 .i7 (.B .i4 .i5 .i8 (.B .i4 .i7
  .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i6 .i7
  .i8 (.B .i4 .i6 .i7 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4
  .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8)
  (.G .i6 .i0 .i5 .i7 .i8)) (.B .i4 .i5 .i6 (.B .i5 .i6 .i8 (.B .i4 .i5 .i8 (.B .i4 .i6 .i8 (.C
  .i0 .i4 .i5 .i6 .i8) (.G .i8 .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i8)) (.C .i3 .i5 .i6 .i7
  .i8)) (.C .i3 .i4 .i5 .i6 .i7)))) (.G .i7 .i0 .i2 .i6 .i8))) (.G .i7 .i0 .i2 .i5 .i8)) (.G .i7
  .i0 .i2 .i3 .i8)) (.B .i2 .i3 .i8 (.G .i2 .i0 .i3 .i7 .i8) (.B .i3 .i7 .i8 (.B .i5 .i7 .i8 (.B
  .i4 .i5 .i7 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7))
  (.G .i5 .i0 .i4 .i7 .i8)) (.B .i6 .i7 .i8 (.B .i4 .i6 .i7 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C
  .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i5 .i6 .i7 (.B
  .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i4 .i5 .i6 (.B .i5 .i6 .i8
  (.B .i4 .i5 .i8 (.B .i4 .i6 .i8 (.C .i0 .i4 .i5 .i6 .i8) (.G .i8 .i0 .i4 .i5 .i6)) (.G .i5 .i0
  .i4 .i6 .i8)) (.C .i3 .i5 .i6 .i7 .i8)) (.C .i3 .i4 .i5 .i6 .i7)))) (.G .i7 .i0 .i3 .i6 .i8)))
  (.G .i7 .i0 .i3 .i5 .i8)) (.C .i1 .i2 .i3 .i7 .i8)))))))))))))) (.G .i3 .i0 .i1 .i5 .i6)) (.G
  .i3 .i0 .i1 .i4 .i6)) (.G .i3 .i0 .i1 .i2 .i6)))) (.B .i1 .i2 .i6 (.G .i1 .i0 .i2 .i3 .i6) (.B
  .i1 .i4 .i6 (.G .i6 .i0 .i1 .i3 .i4) (.B .i1 .i5 .i6 (.G .i6 .i0 .i1 .i3 .i5) (.B .i1 .i6 .i7
  (.B .i6 .i7 .i8 (.B .i1 .i6 .i8 (.B .i1 .i7 .i8 (.C .i0 .i1 .i6 .i7 .i8) (.G .i8 .i0 .i1 .i6
  .i7)) (.G .i6 .i0 .i1 .i7 .i8)) (.B .i3 .i6 .i7 (.B .i2 .i3 .i6 (.B .i2 .i3 .i7 (.B .i2 .i6
  .i7 (.C .i0 .i2 .i3 .i6 .i7) (.G .i7 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i7)) (.B .i4 .i6
  .i7 (.B .i5 .i6 .i7 (.B .i2 .i5 .i6 (.B .i2 .i5 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i5 .i6 .i7)
  (.G .i7 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i7)) (.B .i4 .i5 .i6 (.B .i4 .i5 .i7 (.C .i0
  .i4 .i5 .i6 .i7) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i4 .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i5 .i8 (.B
  .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B
  .i3 .i7 .i8 (.G .i7 .i0 .i3 .i5 .i8) (.B .i1 .i3 .i8 (.B .i1 .i6 .i8 (.B .i3 .i6 .i8 (.B .i5
  .i6 .i8 (.C .i3 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i1 .i5 .i8)) (.G .i3 .i0 .i1 .i6 .i8)) (.G .i1
  .i0 .i3 .i6 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i3 .i8) (.B .i2 .i6 .i8 (.B .i3 .i6 .i8 (.B
  .i5 .i6 .i8 (.C .i3 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i2 .i5 .i8)) (.G .i6 .i0 .i2 .i3 .i8)) (.B
  .i1 .i6 .i8 (.G .i6 .i0 .i1 .i2 .i8) (.B .i2 .i3 .i8 (.G .i2 .i0 .i3 .i6 .i8) (.B .i3 .i6 .i8
  (.B .i5 .i6 .i8 (.C .i3 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i3 .i5 .i8)) (.C .i1 .i2 .i3 .i6
  .i8))))))))) (.C .i3 .i4 .i5 .i6 .i7)))) (.G .i6 .i0 .i1 .i5 .i7)) (.G .i6 .i0 .i1 .i4 .i7)))
  (.G .i6 .i0 .i1 .i3 .i7))) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i6 .i7) (.B .i1 .i3 .i7 (.G .i1
  .i0 .i3 .i6 .i7) (.B .i1 .i4 .i7 (.G .i7 .i0 .i1 .i3 .i4) (.B .i1 .i5 .i7 (.G .i7 .i0 .i1 .i3
  .i5) (.B .i1 .i7 .i8 (.B .i3 .i7 .i8 (.B .i2 .i3 .i7 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0
  .i2 .i3 .i7 .i8) (.G .i8 .i0 .i2 .i3 .i7)) (.G .i3 .i0 .i2 .i7 .i8)) (.B .i6 .i7 .i8 (.B .i2
  .i6 .i7 (.B .i2 .i6 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G
  .i6 .i0 .i2 .i7 .i8)) (.B .i3 .i6 .i7 (.B .i3 .i6 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i6 .i0 .i3
  .i7 .i8)) (.B .i2 .i3 .i6 (.B .i3 .i6 .i8 (.B .i2 .i3 .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i3 .i6
  .i8) (.G .i8 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i8)) (.B .i1 .i3 .i8 (.G .i3 .i0 .i1 .i6
  .i8) (.B .i1 .i6 .i8 (.G .i6 .i0 .i1 .i3 .i8) (.C .i1 .i3 .i6 .i7 .i8)))) (.C .i1 .i2 .i3 .i6
  .i7)))) (.G .i7 .i0 .i1 .i6 .i8))) (.G .i7 .i0 .i1 .i3 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2
  .i7 .i8) (.B .i1 .i3 .i8 (.G .i1 .i0 .i3 .i7 .i8) (.B .i1 .i6 .i8 (.G .i1 .i0 .i6 .i7 .i8) (.B
  .i2 .i3 .i6 (.B .i3 .i6 .i7 (.B .i2 .i3 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i3 .i6 .i7) (.G .i7
  .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i7)) (.B .i3 .i6 .i8 (.B .i2 .i3 .i8 (.B .i2 .i6 .i8
  (.C .i0 .i2 .i3 .i6 .i8) (.G .i8 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i8)) (.B .i3 .i7 .i8
  (.B .i5 .i7 .i8 (.B .i4 .i5 .i7 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G
  .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i6 .i7 .i8 (.B .i4 .i6 .i7 (.B .i4 .i6
  .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7
  .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i5 .i7 .i8)) (.B
  .i4 .i5 .i6 (.B .i5 .i6 .i8 (.B .i4 .i5 .i8 (.B .i4 .i6 .i8 (.C .i0 .i4 .i5 .i6 .i8) (.G .i8
  .i0 .i4 .i5 .i6)) (.G .i5 .i0 .i4 .i6 .i8)) (.C .i3 .i5 .i6 .i7 .i8)) (.C .i3 .i4 .i5 .i6
  .i7)))) (.G .i7 .i0 .i3 .i6 .i8))) (.G .i7 .i0 .i3 .i5 .i8)) (.B .i6 .i7 .i8 (.B .i2 .i6 .i7
  (.B .i2 .i6 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0
  .i2 .i7 .i8)) (.B .i4 .i6 .i7 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8
  .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8
  (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i1 .i3 .i4
  (.B .i1 .i3 .i5 (.B .i2 .i3 .i8 (.B .i2 .i3 .i7 (.B .i4 .i5 .i6 (.B .i1 .i4 .i5 (.G .i4 .i0
  .i1 .i5 .i6) (.B .i2 .i4 .i5 (.B .i2 .i4 .i6 (.B .i2 .i5 .i6 (.C .i0 .i2 .i4 .i5 .i6) (.G .i6
  .i0 .i2 .i4 .i5)) (.G .i4 .i0 .i2 .i5 .i6)) (.B .i2 .i4 .i6 (.B .i1 .i2 .i4 (.G .i2 .i0 .i1
  .i4 .i6) (.B .i1 .i2 .i5 (.G .i1 .i0 .i2 .i4 .i5) (.C .i1 .i2 .i3 .i4 .i5))) (.B .i2 .i4 .i7
  (.G .i2 .i0 .i4 .i6 .i7) (.C .i2 .i3 .i4 .i6 .i7))))) (.B .i4 .i5 .i7 (.G .i4 .i0 .i5 .i6 .i7)
  (.C .i3 .i4 .i5 .i6 .i7))) (.G .i3 .i0 .i2 .i7 .i8)) (.B .i2 .i7 .i8 (.G .i8 .i0 .i2 .i3 .i7)
  (.B .i2 .i3 .i7 (.B .i4 .i5 .i6 (.B .i1 .i4 .i5 (.G .i4 .i0 .i1 .i5 .i6) (.B .i2 .i4 .i5 (.B
  .i2 .i4 .i6 (.B .i2 .i5 .i6 (.C .i0 .i2 .i4 .i5 .i6) (.G .i6 .i0 .i2 .i4 .i5)) (.G .i4 .i0 .i2
  .i5 .i6)) (.B .i2 .i4 .i6 (.B .i1 .i2 .i4 (.G .i2 .i0 .i1 .i4 .i6) (.B .i1 .i2 .i5 (.G .i1 .i0
  .i2 .i4 .i5) (.C .i1 .i2 .i3 .i4 .i5))) (.B .i2 .i4 .i7 (.G .i2 .i0 .i4 .i6 .i7) (.C .i2 .i3
  .i4 .i6 .i7))))) (.B .i4 .i5 .i7 (.G .i4 .i0 .i5 .i6 .i7) (.C .i3 .i4 .i5 .i6 .i7))) (.C .i1
  .i2 .i3 .i7 .i8)))) (.C .i1 .i3 .i5 .i6 .i7)) (.C .i1 .i3 .i4 .i6 .i7))))) (.C .i1 .i3 .i6 .i7
  .i8))))) (.B .i2 .i4 .i6 (.G .i2 .i0 .i3 .i4 .i6) (.B .i2 .i5 .i6 (.G .i2 .i0 .i3 .i5 .i6) (.B
  .i2 .i3 .i7 (.B .i3 .i7 .i8 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i3 .i7 .i8) (.G .i8
  .i0 .i2 .i3 .i7)) (.G .i3 .i0 .i2 .i7 .i8)) (.B .i2 .i6 .i7 (.B .i6 .i7 .i8 (.B .i2 .i6 .i8
  (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8) (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8))
  (.B .i3 .i6 .i7 (.B .i4 .i6 .i7 (.B .i5 .i6 .i7 (.B .i4 .i5 .i6 (.B .i4 .i5 .i7 (.C .i0 .i4
  .i5 .i6 .i7) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i4 .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i5 .i8 (.B .i4
  .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i3
  .i6 .i8 (.B .i5 .i6 .i8 (.C .i3 .i5 .i6 .i7 .i8) (.G .i6 .i0 .i3 .i5 .i8)) (.B .i2 .i3 .i8 (.G
  .i3 .i0 .i2 .i6 .i8) (.B .i2 .i6 .i8 (.G .i6 .i0 .i2 .i3 .i8) (.C .i1 .i2 .i3 .i6 .i8))))) (.C
  .i3 .i4 .i5 .i6 .i7))) (.G .i6 .i0 .i2 .i5 .i7)) (.G .i6 .i0 .i2 .i4 .i7)) (.G .i3 .i0 .i2 .i6
  .i7))) (.G .i2 .i0 .i3 .i6 .i7))) (.B .i2 .i4 .i7 (.G .i2 .i0 .i3 .i4 .i7) (.B .i2 .i5 .i7 (.G
  .i2 .i0 .i3 .i5 .i7) (.B .i2 .i3 .i8 (.B .i2 .i6 .i8 (.B .i3 .i6 .i8 (.B .i2 .i7 .i8 (.B .i4
  .i6 .i8 (.B .i5 .i6 .i8 (.B .i4 .i5 .i6 (.B .i4 .i5 .i8 (.C .i0 .i4 .i5 .i6 .i8) (.G .i5 .i0
  .i4 .i6 .i8)) (.B .i5 .i7 .i8 (.B .i4 .i5 .i7 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i5
  .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i4 .i5 .i8 (.B .i2 .i4 .i5
  (.B .i2 .i4 .i8 (.B .i2 .i5 .i8 (.C .i0 .i2 .i4 .i5 .i8) (.G .i8 .i0 .i2 .i4 .i5)) (.G .i4 .i0
  .i2 .i5 .i8)) (.B .i6 .i7 .i8 (.B .i2 .i6 .i7 (.C .i0 .i2 .i6 .i7 .i8) (.B .i3 .i6 .i7 (.B .i3
  .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.C .i1 .i2 .i3 .i6 .i7))) (.B .i2
  .i6 .i7 (.B .i4 .i6 .i7 (.B .i5 .i6 .i7 (.C .i2 .i4 .i5 .i6 .i7) (.G .i6 .i0 .i2 .i5 .i7)) (.G
  .i6 .i0 .i2 .i4 .i7)) (.G .i6 .i0 .i2 .i7 .i8)))) (.C .i3 .i4 .i5 .i6 .i8))) (.G .i7 .i0 .i2
  .i5 .i8))) (.G .i6 .i0 .i2 .i5 .i8)) (.G .i6 .i0 .i2 .i4 .i8)) (.G .i2 .i0 .i3 .i7 .i8)) (.G
  .i3 .i0 .i2 .i6 .i8)) (.G .i2 .i0 .i3 .i6 .i8)) (.B .i3 .i6 .i7 (.B .i4 .i6 .i7 (.B .i5 .i6
  .i7 (.B .i4 .i5 .i6 (.B .i4 .i5 .i7 (.C .i0 .i4 .i5 .i6 .i7) (.G .i5 .i0 .i4 .i6 .i7)) (.B .i4
  .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i5 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0
  .i4 .i5 .i7)) (.G .i5 .i0 .i4 .i7 .i8)) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i5 .i8) (.B .i3 .i7
  .i8 (.G .i7 .i0 .i3 .i5 .i8) (.C .i1 .i2 .i3 .i7 .i8)))) (.C .i3 .i4 .i5 .i6 .i7))) (.G .i6
  .i0 .i3 .i5 .i7)) (.G .i6 .i0 .i3 .i4 .i7)) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i3 .i7) (.C .i1
  .i2 .i3 .i6 .i7)))))))))))))))))))))))))) (.B .i1 .i2 .i5 (.G .i2 .i0 .i1 .i3 .i5) (.B .i1 .i3
  .i5 (.G .i3 .i0 .i1 .i2 .i5) (.B .i1 .i4 .i5 (.G .i5 .i0 .i1 .i3 .i4) (.B .i2 .i4 .i5 (.G .i2
  .i0 .i3 .i4 .i5) (.B .i2 .i3 .i6 (.B .i3 .i6 .i7 (.B .i2 .i3 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2
  .i3 .i6 .i7) (.G .i7 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i7)) (.B .i3 .i6 .i8 (.B .i2 .i3
  .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i3 .i6 .i8) (.G .i8 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6
  .i8)) (.B .i2 .i5 .i6 (.B .i5 .i6 .i7 (.B .i2 .i5 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i5 .i6 .i7)
  (.G .i7 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i7)) (.B .i5 .i6 .i8 (.B .i2 .i5 .i8 (.B .i2
  .i6 .i8 (.C .i0 .i2 .i5 .i6 .i8) (.G .i8 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i8)) (.B .i3
  .i5 .i6 (.B .i4 .i5 .i6 (.B .i1 .i3 .i6 (.B .i1 .i3 .i4 (.B .i1 .i5 .i6 (.B .i1 .i3 .i7 (.B
  .i3 .i7 .i8 (.B .i1 .i3 .i8 (.B .i1 .i7 .i8 (.C .i0 .i1 .i3 .i7 .i8) (.G .i8 .i0 .i1 .i3 .i7))
  (.G .i3 .i0 .i1 .i7 .i8)) (.B .i1 .i5 .i7 (.B .i5 .i7 .i8 (.B .i1 .i5 .i8 (.B .i1 .i7 .i8 (.C
  .i0 .i1 .i5 .i7 .i8) (.G .i8 .i0 .i1 .i5 .i7)) (.G .i5 .i0 .i1 .i7 .i8)) (.B .i3 .i5 .i7 (.B
  .i4 .i5 .i7 (.B .i4 .i6 .i7 (.B .i6 .i7 .i8 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6
  .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i3 .i5 .i8 (.C .i3 .i5 .i6
  .i7 .i8) (.B .i1 .i3 .i8 (.G .i3 .i0 .i1 .i5 .i8) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i3 .i8) (.B
  .i1 .i5 .i8 (.G .i5 .i0 .i1 .i3 .i8) (.B .i2 .i3 .i8 (.G .i3 .i0 .i2 .i5 .i8) (.B .i2 .i5 .i8
  (.G .i5 .i0 .i2 .i3 .i8) (.C .i1 .i2 .i3 .i5 .i8)))))))) (.C .i3 .i4 .i5 .i6 .i7)) (.G .i5 .i0
  .i1 .i4 .i7)) (.G .i3 .i0 .i1 .i5 .i7))) (.G .i1 .i0 .i3 .i5 .i7))) (.B .i1 .i2 .i7 (.G .i1
  .i0 .i2 .i3 .i7) (.B .i1 .i4 .i7 (.G .i1 .i0 .i3 .i4 .i7) (.B .i1 .i6 .i7 (.G .i1 .i0 .i3 .i6
  .i7) (.B .i1 .i3 .i8 (.B .i1 .i5 .i8 (.B .i3 .i5 .i8 (.B .i1 .i7 .i8 (.B .i3 .i7 .i8 (.B .i2
  .i3 .i7 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i3 .i7 .i8) (.G .i8 .i0 .i2 .i3 .i7)) (.G
  .i3 .i0 .i2 .i7 .i8)) (.B .i4 .i5 .i8 (.B .i6 .i7 .i8 (.B .i4 .i6 .i7 (.B .i4 .i6 .i8 (.B .i4
  .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i4
  .i6 .i8 (.B .i1 .i4 .i6 (.B .i1 .i4 .i8 (.B .i1 .i6 .i8 (.C .i0 .i1 .i4 .i6 .i8) (.G .i8 .i0
  .i1 .i4 .i6)) (.G .i4 .i0 .i1 .i6 .i8)) (.B .i4 .i5 .i7 (.B .i5 .i7 .i8 (.B .i4 .i7 .i8 (.C
  .i0 .i4 .i5 .i7 .i8) (.G .i8 .i0 .i4 .i5 .i7)) (.B .i1 .i5 .i7 (.C .i1 .i4 .i5 .i6 .i7) (.G
  .i5 .i0 .i1 .i7 .i8))) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i4 .i7) (.B .i5 .i7 .i8 (.B .i2 .i5
  .i7 (.B .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5
  .i0 .i2 .i7 .i8)) (.B .i3 .i5 .i7 (.C .i0 .i3 .i5 .i7 .i8) (.C .i1 .i2 .i3 .i5 .i7))) (.G .i5
  .i0 .i1 .i7 .i8))))) (.C .i3 .i4 .i5 .i6 .i8))) (.G .i7 .i0 .i1 .i6 .i8)) (.G .i5 .i0 .i1 .i4
  .i8))) (.G .i3 .i0 .i1 .i7 .i8)) (.G .i1 .i0 .i3 .i7 .i8)) (.G .i3 .i0 .i1 .i5 .i8)) (.G .i1
  .i0 .i3 .i5 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i3 .i8) (.B .i2 .i5 .i7 (.B .i5 .i7 .i8 (.B
  .i2 .i5 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5 .i0 .i2
  .i7 .i8)) (.B .i3 .i5 .i7 (.B .i4 .i5 .i7 (.B .i4 .i6 .i7 (.B .i6 .i7 .i8 (.B .i4 .i6 .i8 (.B
  .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4 .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B
  .i3 .i7 .i8 (.G .i7 .i0 .i3 .i6 .i8) (.B .i3 .i5 .i8 (.C .i3 .i5 .i6 .i7 .i8) (.B .i1 .i5 .i8
  (.G .i5 .i0 .i1 .i3 .i8) (.B .i2 .i3 .i8 (.G .i3 .i0 .i2 .i5 .i8) (.B .i2 .i5 .i8 (.G .i5 .i0
  .i2 .i3 .i8) (.C .i1 .i2 .i3 .i5 .i8))))))) (.C .i3 .i4 .i5 .i6 .i7)) (.G .i5 .i0 .i2 .i4
  .i7)) (.G .i5 .i0 .i2 .i3 .i7))) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i2 .i7) (.B .i2 .i3 .i7 (.G
  .i2 .i0 .i3 .i5 .i7) (.B .i3 .i5 .i7 (.B .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C .i0
  .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.B .i1 .i5 .i8 (.G .i5
  .i0 .i1 .i7 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B .i2 .i5 .i8 (.G .i5 .i0 .i2 .i7
  .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i5 .i8) (.C .i1 .i2 .i5 .i7 .i8)))))) (.C .i1 .i2 .i3
  .i5 .i7))))))))))) (.G .i1 .i0 .i3 .i5 .i6)) (.G .i3 .i0 .i1 .i4 .i6)) (.B .i1 .i3 .i7 (.G .i3
  .i0 .i1 .i6 .i7) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i3 .i7) (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i3
  .i7) (.B .i1 .i3 .i8 (.G .i3 .i0 .i1 .i6 .i8) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i3 .i8) (.B .i1
  .i6 .i8 (.G .i6 .i0 .i1 .i3 .i8) (.B .i2 .i5 .i7 (.B .i3 .i5 .i7 (.B .i4 .i5 .i7 (.B .i4 .i6
  .i7 (.B .i6 .i7 .i8 (.B .i4 .i6 .i8 (.B .i4 .i7 .i8 (.C .i0 .i4 .i6 .i7 .i8) (.G .i8 .i0 .i4
  .i6 .i7)) (.G .i6 .i0 .i4 .i7 .i8)) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i6 .i8) (.B .i3 .i7 .i8
  (.G .i7 .i0 .i3 .i6 .i8) (.C .i1 .i3 .i6 .i7 .i8)))) (.C .i3 .i4 .i5 .i6 .i7)) (.G .i5 .i0 .i2
  .i4 .i7)) (.G .i5 .i0 .i2 .i3 .i7)) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i2 .i7) (.B .i2 .i3 .i7
  (.G .i2 .i0 .i3 .i5 .i7) (.B .i3 .i5 .i7 (.B .i5 .i7 .i8 (.B .i3 .i5 .i8 (.B .i3 .i7 .i8 (.C
  .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7 .i8)) (.B .i1 .i5 .i8 (.G
  .i5 .i0 .i1 .i7 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8) (.B .i2 .i5 .i8 (.G .i5 .i0 .i2
  .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i5 .i8) (.C .i1 .i2 .i5 .i7 .i8)))))) (.C .i1 .i2
  .i3 .i5 .i7)))))))))))) (.G .i5 .i0 .i2 .i4 .i6)) (.G .i3 .i0 .i2 .i5 .i6)))) (.G .i2 .i0 .i3
  .i5 .i6)))) (.B .i1 .i2 .i6 (.G .i2 .i0 .i1 .i3 .i6) (.B .i1 .i3 .i6 (.G .i3 .i0 .i1 .i2 .i6)
  (.B .i2 .i3 .i7 (.B .i3 .i7 .i8 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i3 .i7 .i8) (.G
  .i8 .i0 .i2 .i3 .i7)) (.G .i3 .i0 .i2 .i7 .i8)) (.B .i2 .i5 .i7 (.B .i5 .i7 .i8 (.B .i2 .i5
  .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i5 .i7 .i8) (.G .i8 .i0 .i2 .i5 .i7)) (.G .i5 .i0 .i2 .i7
  .i8)) (.B .i2 .i6 .i7 (.B .i6 .i7 .i8 (.B .i2 .i6 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i6 .i7 .i8)
  (.G .i8 .i0 .i2 .i6 .i7)) (.G .i6 .i0 .i2 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i1 .i5 .i6 (.B .i1
  .i5 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i5 .i6 .i7) (.G .i7 .i0 .i1 .i5 .i6)) (.G .i5 .i0 .i1 .i6
  .i7)) (.B .i2 .i5 .i6 (.C .i0 .i2 .i5 .i6 .i7) (.B .i3 .i5 .i6 (.B .i3 .i5 .i7 (.B .i3 .i6 .i7
  (.C .i0 .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.C .i1 .i2 .i3
  .i5 .i6)))) (.B .i2 .i5 .i6 (.B .i5 .i6 .i8 (.B .i2 .i5 .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i5
  .i6 .i8) (.G .i8 .i0 .i2 .i5 .i6)) (.G .i5 .i0 .i2 .i6 .i8)) (.B .i3 .i5 .i6 (.B .i1 .i5 .i6
  (.C .i1 .i2 .i3 .i5 .i6) (.B .i1 .i5 .i7 (.G .i5 .i0 .i1 .i6 .i7) (.B .i1 .i3 .i7 (.G .i1 .i0
  .i3 .i5 .i7) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i3 .i8) (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i5 .i7)
  (.B .i1 .i5 .i8 (.G .i5 .i0 .i1 .i6 .i8) (.B .i1 .i6 .i8 (.G .i6 .i0 .i1 .i5 .i8) (.C .i1 .i5
  .i6 .i7 .i8)))))))) (.G .i5 .i0 .i2 .i3 .i6))) (.G .i5 .i0 .i2 .i6 .i7)))) (.G .i2 .i0 .i3 .i6
  .i7))) (.G .i2 .i0 .i3 .i5 .i7))) (.B .i1 .i2 .i7 (.G .i2 .i0 .i1 .i3 .i7) (.B .i1 .i3 .i7 (.G
  .i3 .i0 .i1 .i2 .i7) (.B .i3 .i5 .i6 (.B .i5 .i6 .i7 (.B .i3 .i5 .i7 (.B .i3 .i6 .i7 (.C .i0
  .i3 .i5 .i6 .i7) (.G .i7 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6 .i7)) (.B .i5 .i6 .i8 (.B .i3
  .i5 .i8 (.B .i3 .i6 .i8 (.C .i0 .i3 .i5 .i6 .i8) (.G .i8 .i0 .i3 .i5 .i6)) (.G .i5 .i0 .i3 .i6
  .i8)) (.B .i3 .i6 .i7 (.B .i6 .i7 .i8 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8)
  (.G .i8 .i0 .i3 .i6 .i7)) (.G .i6 .i0 .i3 .i7 .i8)) (.B .i3 .i5 .i7 (.B .i5 .i7 .i8 (.B .i3
  .i5 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i5 .i7 .i8) (.G .i8 .i0 .i3 .i5 .i7)) (.G .i5 .i0 .i3 .i7
  .i8)) (.B .i2 .i5 .i8 (.B .i2 .i5 .i6 (.B .i1 .i5 .i6 (.C .i1 .i2 .i3 .i5 .i6) (.B .i1 .i5 .i7
  (.G .i5 .i0 .i1 .i6 .i7) (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i5 .i7) (.B .i1 .i5 .i8 (.G .i5 .i0
  .i1 .i6 .i8) (.B .i1 .i6 .i8 (.G .i6 .i0 .i1 .i5 .i8) (.B .i1 .i7 .i8 (.G .i7 .i0 .i1 .i5 .i8)
  (.C .i1 .i5 .i6 .i7 .i8))))))) (.G .i5 .i0 .i2 .i6 .i8)) (.B .i1 .i5 .i8 (.G .i5 .i0 .i1 .i2
  .i8) (.B .i1 .i6 .i8 (.G .i8 .i0 .i1 .i5 .i6) (.B .i1 .i7 .i8 (.G .i8 .i0 .i1 .i5 .i7) (.B .i1
  .i5 .i6 (.B .i2 .i5 .i6 (.C .i1 .i2 .i3 .i5 .i6) (.G .i5 .i0 .i1 .i2 .i6)) (.B .i1 .i5 .i7 (.G
  .i5 .i0 .i1 .i6 .i7) (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i5 .i7) (.C .i1 .i5 .i6 .i7 .i8)))))))))
  (.G .i3 .i0 .i5 .i6 .i7))) (.B .i1 .i6 .i7 (.G .i6 .i0 .i1 .i3 .i7) (.B .i2 .i6 .i7 (.G .i6
  .i0 .i2 .i3 .i7) (.C .i1 .i2 .i3 .i6 .i7)))))) (.B .i1 .i5 .i6 (.G .i5 .i0 .i1 .i3 .i6) (.B
  .i2 .i5 .i6 (.G .i5 .i0 .i2 .i3 .i6) (.C .i1 .i2 .i3 .i5 .i6))))))))))))))))))) (.B .i1 .i2
  .i4 (.G .i2 .i0 .i1 .i3 .i4) (.B .i1 .i3 .i4 (.G .i3 .i0 .i1 .i2 .i4) (.B .i2 .i4 .i5 (.B .i4
  .i5 .i6 (.B .i2 .i4 .i6 (.B .i2 .i5 .i6 (.C .i0 .i2 .i4 .i5 .i6) (.G .i6 .i0 .i2 .i4 .i5)) (.G
  .i4 .i0 .i2 .i5 .i6)) (.B .i4 .i5 .i7 (.B .i2 .i4 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i4 .i5 .i7)
  (.G .i7 .i0 .i2 .i4 .i5)) (.G .i4 .i0 .i2 .i5 .i7)) (.B .i3 .i4 .i5 (.B .i1 .i4 .i6 (.B .i4
  .i6 .i7 (.B .i1 .i4 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i4 .i6 .i7) (.G .i7 .i0 .i1 .i4 .i6)) (.G
  .i4 .i0 .i1 .i6 .i7)) (.B .i4 .i6 .i8 (.B .i1 .i4 .i8 (.B .i1 .i6 .i8 (.C .i0 .i1 .i4 .i6 .i8)
  (.G .i8 .i0 .i1 .i4 .i6)) (.G .i4 .i0 .i1 .i6 .i8)) (.B .i2 .i4 .i6 (.B .i3 .i4 .i6 (.B .i1
  .i4 .i5 (.B .i1 .i4 .i7 (.B .i4 .i7 .i8 (.B .i1 .i4 .i8 (.B .i1 .i7 .i8 (.C .i0 .i1 .i4 .i7
  .i8) (.G .i8 .i0 .i1 .i4 .i7)) (.G .i4 .i0 .i1 .i7 .i8)) (.B .i2 .i4 .i7 (.B .i3 .i4 .i7 (.B
  .i1 .i4 .i8 (.B .i2 .i4 .i8 (.B .i3 .i4 .i8 (.B .i2 .i3 .i5 (.B .i3 .i5 .i6 (.B .i2 .i3 .i6
  (.B .i2 .i5 .i6 (.C .i0 .i2 .i3 .i5 .i6) (.G .i6 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i6))
  (.B .i3 .i5 .i7 (.B .i2 .i3 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i3 .i5 .i7) (.G .i7 .i0 .i2 .i3
  .i5)) (.G .i3 .i0 .i2 .i5 .i7)) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5 .i7
  .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i1 .i2
  .i8 (.B .i1 .i3 .i8 (.B .i3 .i6 .i8 (.B .i1 .i3 .i6 (.B .i1 .i6 .i8 (.C .i0 .i1 .i3 .i6 .i8)
  (.G .i8 .i0 .i1 .i3 .i6)) (.B .i2 .i3 .i6 (.B .i2 .i3 .i8 (.B .i2 .i6 .i8 (.C .i0 .i2 .i3 .i6
  .i8) (.G .i8 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i8)) (.B .i1 .i2 .i6 (.G .i1 .i0 .i2 .i3
  .i6) (.C .i1 .i2 .i3 .i4 .i6)))) (.B .i1 .i3 .i6 (.B .i3 .i6 .i7 (.B .i1 .i3 .i7 (.B .i1 .i6
  .i7 (.C .i0 .i1 .i3 .i6 .i7) (.G .i7 .i0 .i1 .i3 .i6)) (.G .i3 .i0 .i1 .i6 .i7)) (.B .i3 .i7
  .i8 (.G .i7 .i0 .i3 .i6 .i8) (.C .i3 .i4 .i6 .i7 .i8))) (.G .i3 .i0 .i1 .i6 .i8))) (.G .i1 .i0
  .i2 .i3 .i8)) (.B .i2 .i6 .i8 (.B .i1 .i2 .i6 (.G .i2 .i0 .i1 .i6 .i8) (.B .i2 .i6 .i7 (.B .i2
  .i3 .i6 (.B .i3 .i6 .i7 (.B .i2 .i3 .i7 (.C .i0 .i2 .i3 .i6 .i7) (.G .i3 .i0 .i2 .i6 .i7)) (.B
  .i3 .i6 .i8 (.B .i2 .i3 .i8 (.C .i0 .i2 .i3 .i6 .i8) (.G .i3 .i0 .i2 .i6 .i8)) (.B .i2 .i3 .i7
  (.B .i3 .i7 .i8 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i3 .i7 .i8) (.G .i8 .i0 .i2 .i3
  .i7)) (.G .i3 .i0 .i2 .i7 .i8)) (.C .i3 .i4 .i6 .i7 .i8)) (.G .i2 .i0 .i3 .i6 .i7)))) (.B .i1
  .i3 .i6 (.G .i3 .i0 .i1 .i2 .i6) (.C .i1 .i2 .i3 .i4 .i6))) (.G .i6 .i0 .i2 .i7 .i8))) (.B .i1
  .i6 .i8 (.G .i8 .i0 .i1 .i2 .i6) (.B .i2 .i7 .i8 (.G .i8 .i0 .i2 .i6 .i7) (.B .i1 .i2 .i6 (.B
  .i2 .i6 .i7 (.B .i1 .i2 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i2 .i6 .i7) (.G .i7 .i0 .i1 .i2 .i6))
  (.G .i2 .i0 .i1 .i6 .i7)) (.C .i2 .i4 .i6 .i7 .i8)) (.C .i1 .i2 .i4 .i6 .i8))))))) (.B .i3 .i6
  .i7 (.G .i6 .i0 .i3 .i5 .i7) (.C .i3 .i4 .i5 .i6 .i7))))) (.B .i1 .i2 .i5 (.G .i2 .i0 .i1 .i3
  .i5) (.B .i1 .i3 .i5 (.G .i3 .i0 .i1 .i2 .i5) (.C .i1 .i2 .i3 .i4 .i5)))) (.G .i4 .i0 .i1 .i3
  .i8)) (.G .i4 .i0 .i1 .i2 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0 .i2 .i4 .i8) (.B .i1 .i3 .i8 (.G
  .i1 .i0 .i3 .i4 .i8) (.B .i2 .i4 .i8 (.B .i3 .i4 .i8 (.B .i2 .i3 .i5 (.B .i3 .i5 .i6 (.B .i2
  .i3 .i6 (.B .i2 .i5 .i6 (.C .i0 .i2 .i3 .i5 .i6) (.G .i6 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5
  .i6)) (.B .i3 .i5 .i7 (.B .i2 .i3 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i3 .i5 .i7) (.G .i7 .i0 .i2
  .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i7)) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5
  .i7 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i3
  .i6 .i7 (.B .i1 .i3 .i6 (.B .i1 .i3 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i3 .i6 .i7) (.G .i7 .i0
  .i1 .i3 .i6)) (.G .i3 .i0 .i1 .i6 .i7)) (.B .i2 .i3 .i6 (.B .i2 .i3 .i7 (.B .i2 .i6 .i7 (.C
  .i0 .i2 .i3 .i6 .i7) (.G .i7 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i7)) (.B .i1 .i2 .i6 (.G
  .i1 .i0 .i2 .i3 .i6) (.C .i1 .i2 .i3 .i4 .i6)))) (.B .i3 .i6 .i8 (.G .i6 .i0 .i3 .i7 .i8) (.B
  .i3 .i7 .i8 (.G .i7 .i0 .i3 .i6 .i8) (.C .i3 .i4 .i6 .i7 .i8))))) (.B .i3 .i6 .i7 (.G .i6 .i0
  .i3 .i5 .i7) (.C .i3 .i4 .i5 .i6 .i7))))) (.B .i1 .i2 .i5 (.G .i2 .i0 .i1 .i3 .i5) (.B .i1 .i3
  .i5 (.G .i3 .i0 .i1 .i2 .i5) (.C .i1 .i2 .i3 .i4 .i5)))) (.G .i4 .i0 .i2 .i3 .i8)) (.B .i2 .i3
  .i8 (.G .i2 .i0 .i3 .i4 .i8) (.B .i3 .i4 .i8 (.B .i2 .i3 .i5 (.B .i3 .i5 .i6 (.B .i2 .i3 .i6
  (.B .i2 .i5 .i6 (.C .i0 .i2 .i3 .i5 .i6) (.G .i6 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i6))
  (.B .i3 .i5 .i7 (.B .i2 .i3 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i3 .i5 .i7) (.G .i7 .i0 .i2 .i3
  .i5)) (.G .i3 .i0 .i2 .i5 .i7)) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5 .i7
  .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i3 .i6
  .i7 (.B .i1 .i3 .i6 (.B .i1 .i3 .i7 (.B .i1 .i6 .i7 (.C .i0 .i1 .i3 .i6 .i7) (.G .i7 .i0 .i1
  .i3 .i6)) (.G .i3 .i0 .i1 .i6 .i7)) (.B .i2 .i3 .i6 (.B .i2 .i3 .i7 (.B .i2 .i6 .i7 (.C .i0
  .i2 .i3 .i6 .i7) (.G .i7 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i7)) (.B .i1 .i2 .i6 (.G .i1
  .i0 .i2 .i3 .i6) (.C .i1 .i2 .i3 .i4 .i6)))) (.B .i3 .i6 .i8 (.G .i6 .i0 .i3 .i7 .i8) (.B .i3
  .i7 .i8 (.G .i7 .i0 .i3 .i6 .i8) (.C .i3 .i4 .i6 .i7 .i8))))) (.B .i3 .i6 .i7 (.G .i6 .i0 .i3
  .i5 .i7) (.C .i3 .i4 .i5 .i6 .i7))))) (.B .i1 .i2 .i5 (.G .i2 .i0 .i1 .i3 .i5) (.B .i1 .i3 .i5
  (.G .i3 .i0 .i1 .i2 .i5) (.C .i1 .i2 .i3 .i4 .i5)))) (.C .i1 .i2 .i3 .i4 .i8))))))) (.G .i4
  .i0 .i1 .i3 .i7)) (.G .i4 .i0 .i1 .i2 .i7))) (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i4 .i7) (.B .i1
  .i3 .i7 (.G .i1 .i0 .i3 .i4 .i7) (.B .i1 .i6 .i7 (.G .i1 .i0 .i4 .i6 .i7) (.B .i1 .i7 .i8 (.B
  .i3 .i7 .i8 (.B .i2 .i3 .i7 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i3 .i7 .i8) (.G .i8
  .i0 .i2 .i3 .i7)) (.G .i3 .i0 .i2 .i7 .i8)) (.B .i4 .i7 .i8 (.B .i2 .i4 .i7 (.B .i2 .i4 .i8
  (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8 .i0 .i2 .i4 .i7)) (.G .i4 .i0 .i2 .i7 .i8))
  (.B .i3 .i4 .i7 (.B .i3 .i4 .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i4 .i0 .i3 .i7 .i8)) (.C .i1 .i2
  .i3 .i4 .i7))) (.G .i7 .i0 .i1 .i4 .i8))) (.G .i7 .i0 .i1 .i3 .i8)) (.B .i1 .i2 .i8 (.G .i1
  .i0 .i2 .i7 .i8) (.B .i1 .i3 .i8 (.G .i1 .i0 .i3 .i7 .i8) (.B .i1 .i4 .i8 (.G .i1 .i0 .i4 .i7
  .i8) (.B .i1 .i6 .i8 (.G .i1 .i0 .i4 .i6 .i8) (.B .i2 .i4 .i7 (.B .i4 .i7 .i8 (.B .i2 .i4 .i8
  (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8 .i0 .i2 .i4 .i7)) (.G .i4 .i0 .i2 .i7 .i8))
  (.B .i3 .i4 .i7 (.B .i2 .i4 .i8 (.B .i3 .i4 .i8 (.B .i2 .i3 .i5 (.B .i3 .i5 .i6 (.B .i2 .i3
  .i6 (.B .i2 .i5 .i6 (.C .i0 .i2 .i3 .i5 .i6) (.G .i6 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5
  .i6)) (.B .i3 .i5 .i7 (.B .i2 .i3 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i3 .i5 .i7) (.G .i7 .i0 .i2
  .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i7)) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5
  .i7 .i8 (.C .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i3
  .i6 .i7 (.B .i1 .i3 .i6 (.G .i3 .i0 .i1 .i6 .i7) (.B .i2 .i3 .i6 (.B .i2 .i3 .i7 (.B .i2 .i6
  .i7 (.C .i0 .i2 .i3 .i6 .i7) (.G .i7 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i7)) (.B .i1 .i2
  .i6 (.G .i1 .i0 .i2 .i3 .i6) (.C .i1 .i2 .i3 .i4 .i6)))) (.B .i3 .i6 .i8 (.G .i6 .i0 .i3 .i7
  .i8) (.B .i3 .i7 .i8 (.G .i7 .i0 .i3 .i6 .i8) (.C .i3 .i4 .i6 .i7 .i8))))) (.B .i3 .i6 .i7 (.G
  .i6 .i0 .i3 .i5 .i7) (.C .i3 .i4 .i5 .i6 .i7))))) (.B .i1 .i2 .i5 (.G .i2 .i0 .i1 .i3 .i5) (.B
  .i1 .i3 .i5 (.G .i3 .i0 .i1 .i2 .i5) (.C .i1 .i2 .i3 .i4 .i5)))) (.G .i4 .i0 .i2 .i3 .i8)) (.B
  .i2 .i3 .i8 (.G .i2 .i0 .i3 .i4 .i8) (.B .i2 .i6 .i8 (.G .i2 .i0 .i4 .i6 .i8) (.B .i2 .i7 .i8
  (.G .i2 .i0 .i4 .i7 .i8) (.B .i3 .i4 .i8 (.B .i2 .i3 .i5 (.B .i3 .i5 .i6 (.B .i2 .i3 .i6 (.B
  .i2 .i5 .i6 (.C .i0 .i2 .i3 .i5 .i6) (.G .i6 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i6)) (.B
  .i3 .i5 .i7 (.B .i2 .i3 .i7 (.B .i2 .i5 .i7 (.C .i0 .i2 .i3 .i5 .i7) (.G .i7 .i0 .i2 .i3 .i5))
  (.G .i3 .i0 .i2 .i5 .i7)) (.B .i5 .i6 .i7 (.B .i6 .i7 .i8 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8 (.C
  .i0 .i5 .i6 .i7 .i8) (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i1 .i2 .i6 (.B
  .i1 .i3 .i6 (.B .i3 .i6 .i7 (.G .i3 .i0 .i1 .i6 .i7) (.B .i3 .i6 .i8 (.G .i3 .i0 .i1 .i6 .i8)
  (.B .i3 .i7 .i8 (.G .i7 .i0 .i3 .i6 .i8) (.C .i3 .i4 .i6 .i7 .i8)))) (.G .i1 .i0 .i2 .i3 .i6))
  (.B .i2 .i6 .i7 (.B .i2 .i3 .i6 (.B .i3 .i6 .i7 (.B .i2 .i3 .i7 (.C .i0 .i2 .i3 .i6 .i7) (.G
  .i3 .i0 .i2 .i6 .i7)) (.B .i3 .i6 .i8 (.G .i3 .i0 .i2 .i6 .i8) (.B .i2 .i3 .i7 (.B .i3 .i7 .i8
  (.G .i3 .i0 .i2 .i7 .i8) (.C .i3 .i4 .i6 .i7 .i8)) (.G .i2 .i0 .i3 .i6 .i7)))) (.B .i1 .i3 .i6
  (.G .i3 .i0 .i1 .i2 .i6) (.C .i1 .i2 .i3 .i4 .i6))) (.C .i1 .i2 .i6 .i7 .i8)))) (.B .i3 .i6
  .i7 (.G .i6 .i0 .i3 .i5 .i7) (.C .i3 .i4 .i5 .i6 .i7))))) (.B .i1 .i2 .i5 (.G .i2 .i0 .i1 .i3
  .i5) (.B .i1 .i3 .i5 (.G .i3 .i0 .i1 .i2 .i5) (.C .i1 .i2 .i3 .i4 .i5)))) (.C .i1 .i2 .i3 .i4
  .i8)))))) (.G .i4 .i0 .i2 .i3 .i7))) (.B .i2 .i3 .i7 (.G .i2 .i0 .i3 .i4 .i7) (.B .i3 .i4 .i7
  (.B .i4 .i7 .i8 (.B .i3 .i4 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4
  .i7)) (.G .i4 .i0 .i3 .i7 .i8)) (.B .i2 .i4 .i8 (.G .i4 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G
  .i7 .i0 .i2 .i4 .i8) (.C .i1 .i2 .i4 .i7 .i8)))) (.C .i1 .i2 .i3 .i4 .i7))))))))))))) (.G .i4
  .i0 .i1 .i5 .i6)) (.G .i4 .i0 .i1 .i3 .i6)) (.G .i4 .i0 .i1 .i2 .i6)))) (.B .i1 .i2 .i6 (.G
  .i1 .i0 .i2 .i4 .i6) (.B .i1 .i3 .i6 (.G .i1 .i0 .i3 .i4 .i6) (.B .i1 .i5 .i6 (.G .i6 .i0 .i1
  .i4 .i5) (.B .i1 .i6 .i7 (.B .i3 .i6 .i7 (.B .i2 .i3 .i6 (.B .i2 .i3 .i7 (.B .i2 .i6 .i7 (.C
  .i0 .i2 .i3 .i6 .i7) (.G .i7 .i0 .i2 .i3 .i6)) (.G .i3 .i0 .i2 .i6 .i7)) (.B .i4 .i6 .i7 (.B
  .i2 .i4 .i6 (.B .i2 .i4 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i4 .i6 .i7) (.G .i7 .i0 .i2 .i4 .i6))
  (.G .i4 .i0 .i2 .i6 .i7)) (.B .i3 .i4 .i6 (.B .i3 .i4 .i7 (.C .i0 .i3 .i4 .i6 .i7) (.G .i4 .i0
  .i3 .i6 .i7)) (.C .i1 .i2 .i3 .i4 .i6))) (.G .i6 .i0 .i1 .i4 .i7))) (.G .i6 .i0 .i1 .i3 .i7))
  (.B .i1 .i2 .i7 (.G .i1 .i0 .i2 .i6 .i7) (.B .i1 .i3 .i7 (.G .i1 .i0 .i3 .i6 .i7) (.B .i1 .i4
  .i7 (.G .i1 .i0 .i4 .i6 .i7) (.B .i1 .i5 .i7 (.G .i7 .i0 .i1 .i4 .i5) (.B .i1 .i7 .i8 (.B .i3
  .i7 .i8 (.B .i2 .i3 .i7 (.B .i2 .i3 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i3 .i7 .i8) (.G .i8 .i0
  .i2 .i3 .i7)) (.G .i3 .i0 .i2 .i7 .i8)) (.B .i4 .i7 .i8 (.B .i2 .i4 .i7 (.B .i2 .i4 .i8 (.B
  .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8) (.G .i8 .i0 .i2 .i4 .i7)) (.G .i4 .i0 .i2 .i7 .i8)) (.B
  .i3 .i4 .i7 (.B .i3 .i4 .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i4 .i0 .i3 .i7 .i8)) (.C .i1 .i2 .i3
  .i4 .i7))) (.G .i7 .i0 .i1 .i4 .i8))) (.G .i7 .i0 .i1 .i3 .i8)) (.B .i1 .i2 .i8 (.G .i1 .i0
  .i2 .i7 .i8) (.B .i1 .i4 .i8 (.G .i1 .i0 .i4 .i7 .i8) (.B .i1 .i6 .i8 (.G .i1 .i0 .i6 .i7 .i8)
  (.B .i2 .i4 .i6 (.B .i4 .i6 .i7 (.B .i2 .i4 .i7 (.B .i2 .i6 .i7 (.C .i0 .i2 .i4 .i6 .i7) (.G
  .i7 .i0 .i2 .i4 .i6)) (.G .i4 .i0 .i2 .i6 .i7)) (.B .i4 .i6 .i8 (.B .i2 .i4 .i8 (.B .i2 .i6
  .i8 (.C .i0 .i2 .i4 .i6 .i8) (.G .i8 .i0 .i2 .i4 .i6)) (.G .i4 .i0 .i2 .i6 .i8)) (.B .i3 .i4
  .i6 (.B .i2 .i4 .i7 (.B .i4 .i7 .i8 (.B .i2 .i4 .i8 (.B .i2 .i7 .i8 (.C .i0 .i2 .i4 .i7 .i8)
  (.G .i8 .i0 .i2 .i4 .i7)) (.G .i4 .i0 .i2 .i7 .i8)) (.B .i3 .i4 .i7 (.B .i6 .i7 .i8 (.B .i3
  .i6 .i7 (.B .i3 .i6 .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i6 .i7 .i8) (.G .i8 .i0 .i3 .i6 .i7)) (.G
  .i6 .i0 .i3 .i7 .i8)) (.B .i5 .i6 .i7 (.B .i5 .i6 .i8 (.B .i5 .i7 .i8 (.C .i0 .i5 .i6 .i7 .i8)
  (.G .i8 .i0 .i5 .i6 .i7)) (.G .i6 .i0 .i5 .i7 .i8)) (.B .i1 .i4 .i5 (.B .i3 .i5 .i6 (.B .i1
  .i3 .i5 (.G .i3 .i0 .i1 .i5 .i6) (.B .i2 .i3 .i5 (.B .i2 .i3 .i6 (.B .i2 .i5 .i6 (.C .i0 .i2
  .i3 .i5 .i6) (.G .i6 .i0 .i2 .i3 .i5)) (.G .i3 .i0 .i2 .i5 .i6)) (.B .i1 .i2 .i5 (.G .i1 .i0
  .i2 .i3 .i5) (.C .i1 .i2 .i3 .i4 .i5)))) (.B .i3 .i5 .i7 (.G .i3 .i0 .i5 .i6 .i7) (.C .i3 .i4
  .i5 .i6 .i7))) (.C .i1 .i4 .i5 .i6 .i7)))) (.C .i1 .i4 .i6 .i7 .i8)) (.G .i4 .i0 .i2 .i3
  .i7))) (.B .i2 .i3 .i7 (.G .i2 .i0 .i3 .i4 .i7) (.B .i3 .i4 .i7 (.B .i4 .i7 .i8 (.B .i3 .i4
  .i8 (.B .i3 .i7 .i8 (.C .i0 .i3 .i4 .i7 .i8) (.G .i8 .i0 .i3 .i4 .i7)) (.G .i4 .i0 .i3 .i7
  .i8)) (.B .i2 .i4 .i8 (.G .i4 .i0 .i2 .i7 .i8) (.B .i2 .i7 .i8 (.G .i7 .i0 .i2 .i4 .i8) (.C
  .i1 .i2 .i4 .i7 .i8)))) (.C .i1 .i2 .i3 .i4 .i7)))) (.G .i4 .i0 .i2 .i3 .i6)))) (.B .i2 .i3
  .i6 (.G .i2 .i0 .i3 .i4 .i6) (.B .i3 .i4 .i6 (.B .i4 .i6 .i7 (.B .i3 .i4 .i7 (.B .i3 .i6 .i7
  (.C .i0 .i3 .i4 .i6 .i7) (.G .i7 .i0 .i3 .i4 .i6)) (.G .i4 .i0 .i3 .i6 .i7)) (.B .i2 .i4 .i7
  (.G .i4 .i0 .i2 .i6 .i7) (.B .i2 .i6 .i7 (.G .i6 .i0 .i2 .i4 .i7) (.C .i1 .i2 .i4 .i6 .i7))))
  (.C .i1 .i2 .i3 .i4 .i6))))))))))))))))) (.G .i4 .i0 .i2 .i3 .i5)))) (.B .i1 .i2 .i5 (.G .i2
  .i0 .i1 .i4 .i5) (.B .i1 .i4 .i5 (.G .i4 .i0 .i1 .i2 .i5) (.B .i1 .i3 .i5 (.G .i1 .i0 .i3 .i4
  .i5) (.B .i2 .i3 .i5 (.G .i2 .i0 .i3 .i4 .i5) (.B .i3 .i4 .i5 (.B .i4 .i5 .i6 (.B .i3 .i4 .i6
  (.B .i3 .i5 .i6 (.C .i0 .i3 .i4 .i5 .i6) (.G .i6 .i0 .i3 .i4 .i5)) (.G .i4 .i0 .i3 .i5 .i6))
  (.B .i1 .i4 .i6 (.G .i4 .i0 .i1 .i5 .i6) (.B .i1 .i2 .i6 (.G .i1 .i0 .i2 .i4 .i6) (.B .i1 .i5
  .i6 (.G .i5 .i0 .i1 .i4 .i6) (.B .i2 .i4 .i6 (.G .i4 .i0 .i2 .i5 .i6) (.B .i2 .i5 .i6 (.G .i5
  .i0 .i2 .i4 .i6) (.C .i1 .i2 .i4 .i5 .i6))))))) (.C .i1 .i2 .i3 .i4 .i5)))))))))))

private theorem cert_ok : checkCert theCert initCube = true := by decide

private def SignAgree (val : ℝ) (b : Bool) : Prop :=
  if b then 0 < val else val < 0

private lemma signAgree_neg {val : ℝ} {b : Bool} (h : SignAgree val b) :
    SignAgree (-val) (!b) := by
  cases b
  · change val < 0 at h
    change 0 < -val
    linarith
  · change 0 < val at h
    change -val < 0
    linarith

private lemma signAgree_mul {x y : ℝ} {b1 b2 : Bool}
    (hx : SignAgree x b1) (hy : SignAgree y b2) :
    SignAgree (x * y) (b1 == b2) := by
  cases b1 <;> cases b2
  · change x < 0 at hx; change y < 0 at hy; change 0 < x * y
    exact mul_pos_of_neg_of_neg hx hy
  · change x < 0 at hx; change 0 < y at hy; change x * y < 0
    exact mul_neg_of_neg_of_pos hx hy
  · change 0 < x at hx; change y < 0 at hy; change x * y < 0
    exact mul_neg_of_pos_of_neg hx hy
  · change 0 < x at hx; change 0 < y at hy; change 0 < x * y
    exact mul_pos hx hy

private def EnvSound (p : Idx → Plane) (env : Cube) : Prop :=
  ∀ x y z : Idx, ∀ b : Bool, cubeGet env x y z = some b →
    SignAgree (orient (p x) (p y) (p z)) b

private lemma envSound_empty (p : Idx → Plane) : EnvSound p emptyCube := by
  intro x y z b h
  rw [cubeGet_empty] at h
  simp at h

private lemma envSound_set1 {p : Idx → Plane} {env : Cube} (henv : EnvSound p env)
    (i j k : Idx) (b : Bool) (hb : SignAgree (orient (p i) (p j) (p k)) b) :
    EnvSound p (cubeSet1 env i j k (some b)) := by
  intro x y z b' hget
  rw [cubeGet_set1] at hget
  split_ifs at hget with h
  · rcases h with ⟨rfl, rfl, rfl⟩
    have heq : b = b' := Option.some.inj hget
    subst heq
    exact hb
  · exact henv x y z b' hget

private lemma envSound_set6 {p : Idx → Plane} {env : Cube} (henv : EnvSound p env)
    (i j k : Idx) (b : Bool) (hb : SignAgree (orient (p i) (p j) (p k)) b) :
    EnvSound p (cubeSet6 env i j k b) := by
  have hjki : SignAgree (orient (p j) (p k) (p i)) b := by
    have heq : orient (p j) (p k) (p i) = orient (p i) (p j) (p k) := by dsimp [orient]; ring
    rwa [heq]
  have hkij : SignAgree (orient (p k) (p i) (p j)) b := by
    have heq : orient (p k) (p i) (p j) = orient (p i) (p j) (p k) := by dsimp [orient]; ring
    rwa [heq]
  have hjik : SignAgree (orient (p j) (p i) (p k)) (!b) := by
    have heq : orient (p j) (p i) (p k) = -orient (p i) (p j) (p k) := by dsimp [orient]; ring
    rw [heq]; exact signAgree_neg hb
  have hikj : SignAgree (orient (p i) (p k) (p j)) (!b) := by
    have heq : orient (p i) (p k) (p j) = -orient (p i) (p j) (p k) := by dsimp [orient]; ring
    rw [heq]; exact signAgree_neg hb
  have hkji : SignAgree (orient (p k) (p j) (p i)) (!b) := by
    have heq : orient (p k) (p j) (p i) = -orient (p i) (p j) (p k) := by dsimp [orient]; ring
    rw [heq]; exact signAgree_neg hb
  unfold cubeSet6
  exact envSound_set1 (envSound_set1 (envSound_set1 (envSound_set1 (envSound_set1
    (envSound_set1 henv i j k b hb) j k i b hjki) k i j b hkij)
    j i k (!b) hjik) i k j (!b) hikj) k j i (!b) hkji

private lemma initPairs_lt :
    ∀ pr ∈ initPairs, (idxLt .i0 pr.1 && idxLt pr.1 pr.2) = true := by decide

private lemma envSound_init {p : Idx → Plane}
    (hp0 : ∀ a b : Idx, idxToFin .i0 < idxToFin a → idxToFin a < idxToFin b →
      0 < orient (p .i0) (p a) (p b)) :
    EnvSound p initCube := by
  have hfold : ∀ (L : List (Idx × Idx)),
      (∀ pr ∈ L, (idxLt .i0 pr.1 && idxLt pr.1 pr.2) = true) →
      ∀ c : Cube, EnvSound p c →
      EnvSound p (L.foldl (fun acc pr => cubeSet6 acc .i0 pr.1 pr.2 true) c) := by
    intro L
    induction L with
    | nil => intro _ c hc; exact hc
    | cons pr tl ih =>
      intro hL c hc
      have hpr := hL pr (List.mem_cons_self ..)
      rw [Bool.and_eq_true, idxLt_iff, idxLt_iff] at hpr
      have hpos : SignAgree (orient (p .i0) (p pr.1) (p pr.2)) true := hp0 pr.1 pr.2 hpr.1 hpr.2
      exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ (envSound_set6 hc .i0 pr.1 pr.2 true hpos)
  exact hfold initPairs initPairs_lt emptyCube (envSound_empty p)

private lemma checkGP_sound {p : Idx → Plane} {env : Cube} (henv : EnvSound p env)
    (p0 q r u v : Idx) (hgp : checkGP env p0 q r u v = true) : False := by
  unfold checkGP at hgp
  cases h1a : cubeGet env p0 q r with
  | none => simp [h1a] at hgp
  | some s1a =>
    cases h1b : cubeGet env p0 u v with
    | none => simp [h1a, h1b] at hgp
    | some s1b =>
      cases h2a : cubeGet env p0 q u with
      | none => simp [h1a, h1b, h2a] at hgp
      | some s2a =>
        cases h2b : cubeGet env p0 r v with
        | none => simp [h1a, h1b, h2a, h2b] at hgp
        | some s2b =>
          cases h3a : cubeGet env p0 q v with
          | none => simp [h1a, h1b, h2a, h2b, h3a] at hgp
          | some s3a =>
            cases h3b : cubeGet env p0 r u with
            | none => simp [h1a, h1b, h2a, h2b, h3a, h3b] at hgp
            | some s3b =>
              simp only [h1a, h1b, h2a, h2b, h3a, h3b, Bool.and_eq_true] at hgp
              have he1 : (!(s2a == s2b)) = (s1a == s1b) := (beq_iff_eq.mp hgp.1).symm
              have he2 : (s3a == s3b) = (s1a == s1b) :=
                (beq_iff_eq.mp hgp.2).symm.trans he1
              have t1 := signAgree_mul (henv _ _ _ _ h1a) (henv _ _ _ _ h1b)
              have t2 := signAgree_neg (signAgree_mul (henv _ _ _ _ h2a) (henv _ _ _ _ h2b))
              have t3 := signAgree_mul (henv _ _ _ _ h3a) (henv _ _ _ _ h3b)
              rw [he1] at t2
              rw [he2] at t3
              have hsum := grassmann_plucker (p p0) (p q) (p r) (p u) (p v)
              cases hb : (s1a == s1b)
              · rw [hb] at t1 t2 t3
                change _ < 0 at t1
                change _ < 0 at t2
                change _ < 0 at t3
                linarith
              · rw [hb] at t1 t2 t3
                change 0 < _ at t1
                change 0 < _ at t2
                change 0 < _ at t3
                linarith

private lemma checkQuad_sound {p : Idx → Plane} {env : Cube} (henv : EnvSound p env)
    (a b c d : Idx) (hq : checkQuad env a b c d = true) :
    0 < quad (p a) (p b) (p c) (p d) := by
  unfold checkQuad at hq
  cases h1 : cubeGet env a b c with
  | none => simp [h1] at hq
  | some s1 =>
    cases h2 : cubeGet env a b d with
    | none => simp [h1, h2] at hq
    | some s2 =>
      cases h3 : cubeGet env a c d with
      | none => simp [h1, h2, h3] at hq
      | some s3 =>
        cases h4 : cubeGet env b c d with
        | none => simp [h1, h2, h3, h4] at hq
        | some s4 =>
          simp only [h1, h2, h3, h4] at hq
          have h12 := signAgree_mul (henv _ _ _ _ h1) (henv _ _ _ _ h2)
          have h34 := signAgree_mul (henv _ _ _ _ h3) (henv _ _ _ _ h4)
          have h1234 := signAgree_mul h12 h34
          rw [hq] at h1234
          simp only [SignAgree, ite_true] at h1234
          have heq : (orient (p a) (p b) (p c) * orient (p a) (p b) (p d)) *
              (orient (p a) (p c) (p d) * orient (p b) (p c) (p d)) =
              quad (p a) (p b) (p c) (p d) := by
            dsimp only [quad]; ring
          rwa [heq] at h1234

private lemma rotate5 (x₁ x₂ x₃ x₄ x₅ : Plane) :
    ({x₁, x₂, x₃, x₄, x₅} : Finset Plane) = {x₂, x₃, x₄, x₅, x₁} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma erase_fifth {x₁ x₂ x₃ x₄ x₅ : Plane}
    (h15 : x₁ ≠ x₅) (h25 : x₂ ≠ x₅) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅) :
    ({x₁, x₂, x₃, x₄, x₅} : Finset Plane).erase x₅ = {x₁, x₂, x₃, x₄} := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact False.elim (hne rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨h15, Or.inl rfl⟩
    · exact ⟨h25, Or.inr (Or.inl rfl)⟩
    · exact ⟨h35, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨h45, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

private lemma quad_scale_pos {c : ℝ} (hc : 0 < c) {p v : Idx → Plane}
    (hscale : ∀ x y z : Idx, orient (p x) (p y) (p z) = c * orient (v x) (v y) (v z))
    {a b d e : Idx} (hq : 0 < quad (p a) (p b) (p d) (p e)) :
    0 < quad (v a) (v b) (v d) (v e) := by
  have heq : quad (p a) (p b) (p d) (p e) = c ^ 4 * quad (v a) (v b) (v d) (v e) := by
    dsimp only [quad]
    rw [hscale, hscale, hscale, hscale]
    ring
  rw [heq] at hq
  have hc4 : 0 < c ^ 4 := pow_pos hc 4
  by_contra hle
  have : c ^ 4 * quad (v a) (v b) (v d) (v e) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc4.le (le_of_not_gt hle)
  linarith

private lemma checkC5_sound {S : Finset Plane}
    (hno : ¬ ∃ T ⊆ S, T.card = 5 ∧ InConvexPosition T)
    {v p : Idx → Plane} (hv_inj : Function.Injective v) (hv_mem : ∀ i, v i ∈ S)
    {c : ℝ} (hc : 0 < c)
    (hscale : ∀ x y z : Idx, orient (p x) (p y) (p z) = c * orient (v x) (v y) (v z))
    {env : Cube} (henv : EnvSound p env)
    (a b d e f : Idx) (hc5 : checkC5 env a b d e f = true) : False := by
  classical
  unfold checkC5 at hc5
  simp only [Bool.and_eq_true, idxLt_iff] at hc5
  rcases hc5 with ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbd⟩, hde⟩, hef⟩, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩
  have v_ne {x y : Idx} (hlt : idxToFin x < idxToFin y) : v x ≠ v y :=
    fun heq => hlt.ne (congrArg idxToFin (hv_inj heq))
  have h_ab : v a ≠ v b := v_ne hab
  have h_ad : v a ≠ v d := v_ne (hab.trans hbd)
  have h_ae : v a ≠ v e := v_ne ((hab.trans hbd).trans hde)
  have h_af : v a ≠ v f := v_ne (((hab.trans hbd).trans hde).trans hef)
  have h_bd : v b ≠ v d := v_ne hbd
  have h_be : v b ≠ v e := v_ne (hbd.trans hde)
  have h_bf : v b ≠ v f := v_ne ((hbd.trans hde).trans hef)
  have h_de : v d ≠ v e := v_ne hde
  have h_df : v d ≠ v f := v_ne (hde.trans hef)
  have h_ef : v e ≠ v f := v_ne hef
  have q1 : 0 < quad (v a) (v b) (v d) (v e) :=
    quad_scale_pos hc hscale (checkQuad_sound henv a b d e hq1)
  have q2 : 0 < quad (v a) (v b) (v d) (v f) :=
    quad_scale_pos hc hscale (checkQuad_sound henv a b d f hq2)
  have q3 : 0 < quad (v a) (v b) (v e) (v f) :=
    quad_scale_pos hc hscale (checkQuad_sound henv a b e f hq3)
  have q4 : 0 < quad (v a) (v d) (v e) (v f) :=
    quad_scale_pos hc hscale (checkQuad_sound henv a d e f hq4)
  have q5 : 0 < quad (v b) (v d) (v e) (v f) :=
    quad_scale_pos hc hscale (checkQuad_sound henv b d e f hq5)
  let T : Finset Plane := {v a, v b, v d, v e, v f}
  have hTS : T ⊆ S := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hv_mem _
  have hTcard : T.card = 5 := by
    simp [T, Finset.card_insert_of_notMem, h_ab, h_ad, h_ae, h_af, h_bd, h_be, h_bf, h_de, h_df, h_ef]
  apply hno
  refine ⟨T, hTS, hTcard, OMA.R_opg_erdos_szekeres_conjecture_R2.convex_of_four T (by omega) ?_⟩
  intro U hUT hUcard
  have hdiff : (T \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUT, hTcard, hUcard]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hx_mem : x ∈ T \ U := by rw [hx]; exact Finset.mem_singleton_self x
  obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp hx_mem
  have hU_eq : U = T.erase x := by
    ext z
    simp only [Finset.mem_erase]
    constructor
    · intro hzU
      exact ⟨fun hzx => hxU (hzx ▸ hzU), hUT hzU⟩
    · rintro ⟨hzx, hzT⟩
      by_contra hzU
      have hzs : z ∈ T \ U := Finset.mem_sdiff.mpr ⟨hzT, hzU⟩
      rw [hx, Finset.mem_singleton] at hzs
      exact hzx hzs
  rw [hU_eq]
  change ∀ z ∈ ({v a, v b, v d, v e, v f} : Finset Plane).erase x,
    z ∉ convexHull ℝ ↑((({v a, v b, v d, v e, v f} : Finset Plane).erase x).erase z)
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
  rcases hxT with rfl | rfl | rfl | rfl | rfl
  · rw [rotate5 (v a) (v b) (v d) (v e) (v f),
      erase_fifth h_ab.symm h_ad.symm h_ae.symm h_af.symm]
    exact OMA.R_opg_erdos_szekeres_conjecture_R2.convex_four hO_def hQ_def q5
  · rw [rotate5 (v a) (v b) (v d) (v e) (v f), rotate5 (v b) (v d) (v e) (v f) (v a),
      erase_fifth h_bd.symm h_be.symm h_bf.symm h_ab]
    have hq4' : 0 < quad (v d) (v e) (v f) (v a) := by
      have heq : quad (v d) (v e) (v f) (v a) = quad (v a) (v d) (v e) (v f) := by
        dsimp only [quad, orient]; ring
      rwa [heq]
    exact OMA.R_opg_erdos_szekeres_conjecture_R2.convex_four hO_def hQ_def hq4'
  · rw [rotate5 (v a) (v b) (v d) (v e) (v f), rotate5 (v b) (v d) (v e) (v f) (v a),
      rotate5 (v d) (v e) (v f) (v a) (v b), erase_fifth h_de.symm h_df.symm h_ad h_bd]
    have hq3' : 0 < quad (v e) (v f) (v a) (v b) := by
      have heq : quad (v e) (v f) (v a) (v b) = quad (v a) (v b) (v e) (v f) := by
        dsimp only [quad, orient]; ring
      rwa [heq]
    exact OMA.R_opg_erdos_szekeres_conjecture_R2.convex_four hO_def hQ_def hq3'
  · rw [rotate5 (v a) (v b) (v d) (v e) (v f), rotate5 (v b) (v d) (v e) (v f) (v a),
      rotate5 (v d) (v e) (v f) (v a) (v b), rotate5 (v e) (v f) (v a) (v b) (v d),
      erase_fifth h_ef.symm h_ae h_be h_de]
    have hq2' : 0 < quad (v f) (v a) (v b) (v d) := by
      have heq : quad (v f) (v a) (v b) (v d) = quad (v a) (v b) (v d) (v f) := by
        dsimp only [quad, orient]; ring
      rwa [heq]
    exact OMA.R_opg_erdos_szekeres_conjecture_R2.convex_four hO_def hQ_def hq2'
  · rw [erase_fifth h_af h_bf h_df h_ef]
    exact OMA.R_opg_erdos_szekeres_conjecture_R2.convex_four hO_def hQ_def q1

private lemma checkCert_sound {S : Finset Plane} (gp : IsGeneralPosition S)
    (hno : ¬ ∃ T ⊆ S, T.card = 5 ∧ InConvexPosition T)
    {v p : Idx → Plane} (hv_inj : Function.Injective v) (hv_mem : ∀ i, v i ∈ S)
    {c : ℝ} (hc : 0 < c)
    (hscale : ∀ x y z : Idx, orient (p x) (p y) (p z) = c * orient (v x) (v y) (v z)) :
    ∀ (cert : Cert) (env : Cube), checkCert cert env = true → EnvSound p env → False := by
  intro cert
  induction cert with
  | G p0 q r u w =>
    intro env hcert henv
    exact checkGP_sound henv p0 q r u w hcert
  | C a b d e f =>
    intro env hcert henv
    exact checkC5_sound hno hv_inj hv_mem hc hscale henv a b d e f hcert
  | B i j k tPos tNeg ihPos ihNeg =>
    intro env hcert henv
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, idxLt_iff] at hcert
    rcases hcert with ⟨⟨⟨hij, hjk⟩, hpos_cert⟩, hneg_cert⟩
    have v_ne {x y : Idx} (hlt : idxToFin x < idxToFin y) : v x ≠ v y :=
      fun heq => hlt.ne (congrArg idxToFin (hv_inj heq))
    have h_ij : v i ≠ v j := v_ne hij
    have h_jk : v j ≠ v k := v_ne hjk
    have h_ik : v i ≠ v k := v_ne (hij.trans hjk)
    have ho_v : orient (v i) (v j) (v k) ≠ 0 :=
      OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne hO_def h_ij
        (gp (v i) (hv_mem i) (v j) (hv_mem j) (v k) (hv_mem k) h_ij h_jk h_ik)
    have ho_p : orient (p i) (p j) (p k) ≠ 0 := by
      rw [hscale]
      exact mul_ne_zero hc.ne' ho_v
    rcases lt_or_gt_of_ne ho_p with hneg | hpos
    · exact ihNeg (cubeSet6 env i j k false) hneg_cert (envSound_set6 henv i j k false hneg)
    · exact ihPos (cubeSet6 env i j k true) hpos_cert (envSound_set6 henv i j k true hpos)

private noncomputable def rot (t : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => if i = 0 then x 0 + t * x 1 else -t * x 0 + x 1)

private lemma rot_zero (t : ℝ) (x : Plane) : rot t x 0 = x 0 + t * x 1 := rfl

private lemma rot_one (t : ℝ) (x : Plane) : rot t x 1 = -t * x 0 + x 1 := rfl

private lemma orient_rot (t : ℝ) (a b c : Plane) :
    orient (rot t a) (rot t b) (rot t c) = (1 + t ^ 2) * orient a b c := by
  dsimp only [orient]
  rw [rot_zero, rot_zero, rot_zero, rot_one, rot_one, rot_one]
  ring

theorem h3_proof (S : Finset Plane) (gp : IsGeneralPosition S) (hcard : 9 ≤ S.card) :
    ∃ T ⊆ S, T.card = 5 ∧ InConvexPosition T := by
  classical
  by_contra hno
  let e₀ : Fin 9 ↪ Plane :=
    (Fin.castLEEmb (show 9 ≤ Fintype.card (↥S) by simpa using hcard)).trans
      ((Fintype.equivFin (↥S)).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have he₀_mem (i : Fin 9) : e₀ i ∈ S := ((Fintype.equivFin (↥S)).symm _).property
  let bad : Finset ℝ :=
    (Finset.univ : Finset (Fin 9 × Fin 9)).image
      (fun pr => -(e₀ pr.1 0 - e₀ pr.2 0) / (e₀ pr.1 1 - e₀ pr.2 1))
  let t : ℝ := 1 + ∑ x ∈ bad, |x|
  have ht_notMem : t ∉ bad := by
    intro hmem
    have hle : t ≤ ∑ x ∈ bad, |x| :=
      le_trans (le_abs_self t) (Finset.single_le_sum (fun x _ => abs_nonneg x) hmem)
    dsimp only [t] at hle
    linarith
  have hrot_inj : Function.Injective (fun i : Fin 9 => rot t (e₀ i) 0) := by
    intro i j hij
    dsimp only at hij
    rw [rot_zero, rot_zero] at hij
    by_cases h1 : e₀ i 1 = e₀ j 1
    · have h0 : e₀ i 0 = e₀ j 0 := by
        rw [h1] at hij
        linarith
      apply e₀.injective
      ext k
      fin_cases k
      · exact h0
      · exact h1
    · have hsub : e₀ i 1 - e₀ j 1 ≠ 0 := sub_ne_zero.mpr h1
      have ht_eq : t = -(e₀ i 0 - e₀ j 0) / (e₀ i 1 - e₀ j 1) := by
        rw [eq_div_iff hsub]
        linarith
      apply False.elim (ht_notMem _)
      rw [ht_eq]
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  let σ₁ : Equiv.Perm (Fin 9) := Tuple.sort (fun i : Fin 9 => rot t (e₀ i) 0)
  let q : Fin 9 → Plane := fun i => rot t (e₀ (σ₁ i))
  have hq_lt (j : Fin 8) : q 0 0 < q j.succ 0 := by
    have hle : q 0 0 ≤ q j.succ 0 :=
      Tuple.monotone_sort (fun i : Fin 9 => rot t (e₀ i) 0) (Fin.zero_le j.succ)
    have hne : q 0 0 ≠ q j.succ 0 :=
      fun h => (Fin.succ_ne_zero j).symm (σ₁.injective (hrot_inj h))
    exact lt_of_le_of_ne hle hne
  let slope : Fin 8 → ℝ := fun j => (q j.succ 1 - q 0 1) / (q j.succ 0 - q 0 0)
  let σ₂ : Equiv.Perm (Fin 8) := Tuple.sort slope
  let peel : Fin 9 ≃ Fin 9 :=
    { toFun := Fin.cases 0 (fun j => (σ₂ j).succ)
      invFun := Fin.cases 0 (fun j => (σ₂.symm j).succ)
      left_inv := fun i => Fin.cases rfl (fun j => by simp) i
      right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
  let v : Idx → Plane := fun a => e₀ (σ₁ (peel (idxToFin a)))
  let p : Idx → Plane := fun a => rot t (v a)
  have hv_inj : Function.Injective v :=
    e₀.injective.comp (σ₁.injective.comp (peel.injective.comp idxToFin_injective))
  have hv_mem (a : Idx) : v a ∈ S := he₀_mem _
  have hc_pos : 0 < 1 + t ^ 2 := by positivity
  have hscale (x y z : Idx) : orient (p x) (p y) (p z) = (1 + t ^ 2) * orient (v x) (v y) (v z) :=
    orient_rot t (v x) (v y) (v z)
  have hp0 : ∀ a b : Idx, idxToFin .i0 < idxToFin a → idxToFin a < idxToFin b →
      0 < orient (p .i0) (p a) (p b) := by
    intro a b h0a hab
    have v_ne {x y : Idx} (hlt : idxToFin x < idxToFin y) : v x ≠ v y :=
      fun heq => hlt.ne (congrArg idxToFin (hv_inj heq))
    have h_0a : v .i0 ≠ v a := v_ne h0a
    have h_ab : v a ≠ v b := v_ne hab
    have h_0b : v .i0 ≠ v b := v_ne (h0a.trans hab)
    have ho_v : orient (v .i0) (v a) (v b) ≠ 0 :=
      OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne hO_def h_0a
        (gp (v .i0) (hv_mem .i0) (v a) (hv_mem a) (v b) (hv_mem b) h_0a h_ab h_0b)
    have ho_p : orient (p .i0) (p a) (p b) ≠ 0 := by
      rw [hscale]
      exact mul_ne_zero hc_pos.ne' ho_v
    have h0_eq : idxToFin .i0 = 0 := rfl
    rw [h0_eq] at h0a
    have hnonneg : 0 ≤ orient (q (peel 0)) (q (peel (idxToFin a))) (q (peel (idxToFin b))) := by
      revert h0a hab
      refine Fin.cases ?_ ?_ (idxToFin a)
      · intro h00
        exact absurd h00 (lt_irrefl 0)
      · intro ja h0ja
        refine Fin.cases ?_ ?_ (idxToFin b)
        · intro hja0
          exact absurd (lt_trans h0ja hja0) (lt_irrefl 0)
        · intro jb hjajb
          have hlt8 : ja < jb := Fin.succ_lt_succ_iff.mp hjajb
          have hmono : slope (σ₂ ja) ≤ slope (σ₂ jb) := Tuple.monotone_sort slope hlt8.le
          have hdxa : 0 < q (σ₂ ja).succ 0 - q 0 0 := sub_pos.mpr (hq_lt (σ₂ ja))
          have hdxb : 0 < q (σ₂ jb).succ 0 - q 0 0 := sub_pos.mpr (hq_lt (σ₂ jb))
          have hp0_peel : peel 0 = 0 := rfl
          have hpa_peel : peel ja.succ = (σ₂ ja).succ := rfl
          have hpb_peel : peel jb.succ = (σ₂ jb).succ := rfl
          rw [hp0_peel, hpa_peel, hpb_peel]
          have hid : orient (q 0) (q (σ₂ ja).succ) (q (σ₂ jb).succ) =
              (q (σ₂ ja).succ 0 - q 0 0) * (q (σ₂ jb).succ 0 - q 0 0) *
                (slope (σ₂ jb) - slope (σ₂ ja)) := by
            dsimp only [orient, slope]
            field_simp [hdxa.ne', hdxb.ne']
          rw [hid]
          exact mul_nonneg (mul_nonneg hdxa.le hdxb.le) (sub_nonneg.mpr hmono)
    have hpeq : orient (p .i0) (p a) (p b) =
        orient (q (peel 0)) (q (peel (idxToFin a))) (q (peel (idxToFin b))) := rfl
    rw [← hpeq] at hnonneg
    exact lt_of_le_of_ne hnonneg ho_p.symm
  exact checkCert_sound gp hno hv_inj hv_mem hc_pos hscale theCert initCube cert_ok
    (envSound_init hp0)

end OMA.P_opg_erdos_szekeres_conjecture_R2_H3

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R2.H3 :=
  OMA.P_opg_erdos_szekeres_conjecture_R2_H3.h3_proof
