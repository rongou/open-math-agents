import OMAStatements.S_mo_390888
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Crux: for every x and every y in (groupAlg f3Ring sym3Group).Carrier,
-- map3 ((groupAlg f3Ring sym3Group).mul x y) = quiverMul (map3 x) (map3 y),
-- where map3 is the explicit linear change of coordinates defined below.

open OMA.S_mo_390888

namespace OMA.Mo390888

private theorem permExt' {n : Nat} {p q : Perm n}
    (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  have hf := funext h
  have hi : p.invFun = q.invFun := by
    funext i
    have hp := p.left_inv (q.invFun i)
    rwa [hf, q.right_inv] at hp
  cases p
  cases q
  cases hf
  cases hi
  rfl

private theorem ext3 {R : CommRingData} {x y : (groupAlg R sym3Group).Carrier}
    (hI : x sym3Id = y sym3Id) (hS : x sym3S1 = y sym3S1)
    (hT : x sym3S2 = y sym3S2) (hC : x sym3C = y sym3C)
    (hD : x sym3C2 = y sym3C2) (hU : x sym3S3 = y sym3S3) : x = y := by
  change (Perm 3 → R.Carrier) at x y
  funext g
  have hg := sym3Group.elems_complete g
  change g ∈ [sym3Id, sym3S1, sym3S2, sym3C, sym3C2, sym3S3] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem ext2 {R : CommRingData} {x y : (groupAlg R sym2Group).Carrier}
    (hI : x sym2Id = y sym2Id) (hS : x sym2Swap = y sym2Swap) : x = y := by
  change (Perm 2 → R.Carrier) at x y
  funext g
  have hg := sym2Group.elems_complete g
  change g ∈ [sym2Id, sym2Swap] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  all_goals assumption

private theorem mul3I {R : CommRingData} (x y : (groupAlg R sym3Group).Carrier) :
    (groupAlg R sym3Group).mul x y sym3Id =
      R.add (R.mul (x sym3Id) (y sym3Id))
        (R.add (R.mul (x sym3S1) (y sym3S1))
        (R.add (R.mul (x sym3S2) (y sym3S2))
        (R.add (R.mul (x sym3C) (y sym3C2))
        (R.add (R.mul (x sym3C2) (y sym3C))
        (R.add (R.mul (x sym3S3) (y sym3S3)) R.zero))))) := by
  have h0 : sym3Group.mul (sym3Group.inv sym3Id) sym3Id = sym3Id :=
    permExt' (by decide)
  have h1 : sym3Group.mul (sym3Group.inv sym3S1) sym3Id = sym3S1 :=
    permExt' (by decide)
  have h2 : sym3Group.mul (sym3Group.inv sym3S2) sym3Id = sym3S2 :=
    permExt' (by decide)
  have h3 : sym3Group.mul (sym3Group.inv sym3C) sym3Id = sym3C2 :=
    permExt' (by decide)
  have h4 : sym3Group.mul (sym3Group.inv sym3C2) sym3Id = sym3C :=
    permExt' (by decide)
  have h5 : sym3Group.mul (sym3Group.inv sym3S3) sym3Id = sym3S3 :=
    permExt' (by decide)
  change R.add (R.mul (x sym3Id) (y (sym3Group.mul (sym3Group.inv sym3Id) sym3Id)))
        (R.add (R.mul (x sym3S1) (y (sym3Group.mul (sym3Group.inv sym3S1) sym3Id)))
        (R.add (R.mul (x sym3S2) (y (sym3Group.mul (sym3Group.inv sym3S2) sym3Id)))
        (R.add (R.mul (x sym3C) (y (sym3Group.mul (sym3Group.inv sym3C) sym3Id)))
        (R.add (R.mul (x sym3C2) (y (sym3Group.mul (sym3Group.inv sym3C2) sym3Id)))
        (R.add (R.mul (x sym3S3) (y (sym3Group.mul (sym3Group.inv sym3S3) sym3Id))) R.zero))))) = _
  rw [h0, h1, h2, h3, h4, h5]

private theorem mul3S {R : CommRingData} (x y : (groupAlg R sym3Group).Carrier) :
    (groupAlg R sym3Group).mul x y sym3S1 =
      R.add (R.mul (x sym3Id) (y sym3S1))
        (R.add (R.mul (x sym3S1) (y sym3Id))
        (R.add (R.mul (x sym3S2) (y sym3C2))
        (R.add (R.mul (x sym3C) (y sym3S2))
        (R.add (R.mul (x sym3C2) (y sym3S3))
        (R.add (R.mul (x sym3S3) (y sym3C)) R.zero))))) := by
  have h0 : sym3Group.mul (sym3Group.inv sym3Id) sym3S1 = sym3S1 :=
    permExt' (by decide)
  have h1 : sym3Group.mul (sym3Group.inv sym3S1) sym3S1 = sym3Id :=
    permExt' (by decide)
  have h2 : sym3Group.mul (sym3Group.inv sym3S2) sym3S1 = sym3C2 :=
    permExt' (by decide)
  have h3 : sym3Group.mul (sym3Group.inv sym3C) sym3S1 = sym3S2 :=
    permExt' (by decide)
  have h4 : sym3Group.mul (sym3Group.inv sym3C2) sym3S1 = sym3S3 :=
    permExt' (by decide)
  have h5 : sym3Group.mul (sym3Group.inv sym3S3) sym3S1 = sym3C :=
    permExt' (by decide)
  change R.add (R.mul (x sym3Id) (y (sym3Group.mul (sym3Group.inv sym3Id) sym3S1)))
        (R.add (R.mul (x sym3S1) (y (sym3Group.mul (sym3Group.inv sym3S1) sym3S1)))
        (R.add (R.mul (x sym3S2) (y (sym3Group.mul (sym3Group.inv sym3S2) sym3S1)))
        (R.add (R.mul (x sym3C) (y (sym3Group.mul (sym3Group.inv sym3C) sym3S1)))
        (R.add (R.mul (x sym3C2) (y (sym3Group.mul (sym3Group.inv sym3C2) sym3S1)))
        (R.add (R.mul (x sym3S3) (y (sym3Group.mul (sym3Group.inv sym3S3) sym3S1))) R.zero))))) = _
  rw [h0, h1, h2, h3, h4, h5]

private theorem mul3T {R : CommRingData} (x y : (groupAlg R sym3Group).Carrier) :
    (groupAlg R sym3Group).mul x y sym3S2 =
      R.add (R.mul (x sym3Id) (y sym3S2))
        (R.add (R.mul (x sym3S1) (y sym3C))
        (R.add (R.mul (x sym3S2) (y sym3Id))
        (R.add (R.mul (x sym3C) (y sym3S3))
        (R.add (R.mul (x sym3C2) (y sym3S1))
        (R.add (R.mul (x sym3S3) (y sym3C2)) R.zero))))) := by
  have h0 : sym3Group.mul (sym3Group.inv sym3Id) sym3S2 = sym3S2 :=
    permExt' (by decide)
  have h1 : sym3Group.mul (sym3Group.inv sym3S1) sym3S2 = sym3C :=
    permExt' (by decide)
  have h2 : sym3Group.mul (sym3Group.inv sym3S2) sym3S2 = sym3Id :=
    permExt' (by decide)
  have h3 : sym3Group.mul (sym3Group.inv sym3C) sym3S2 = sym3S3 :=
    permExt' (by decide)
  have h4 : sym3Group.mul (sym3Group.inv sym3C2) sym3S2 = sym3S1 :=
    permExt' (by decide)
  have h5 : sym3Group.mul (sym3Group.inv sym3S3) sym3S2 = sym3C2 :=
    permExt' (by decide)
  change R.add (R.mul (x sym3Id) (y (sym3Group.mul (sym3Group.inv sym3Id) sym3S2)))
        (R.add (R.mul (x sym3S1) (y (sym3Group.mul (sym3Group.inv sym3S1) sym3S2)))
        (R.add (R.mul (x sym3S2) (y (sym3Group.mul (sym3Group.inv sym3S2) sym3S2)))
        (R.add (R.mul (x sym3C) (y (sym3Group.mul (sym3Group.inv sym3C) sym3S2)))
        (R.add (R.mul (x sym3C2) (y (sym3Group.mul (sym3Group.inv sym3C2) sym3S2)))
        (R.add (R.mul (x sym3S3) (y (sym3Group.mul (sym3Group.inv sym3S3) sym3S2))) R.zero))))) = _
  rw [h0, h1, h2, h3, h4, h5]

private theorem mul3C {R : CommRingData} (x y : (groupAlg R sym3Group).Carrier) :
    (groupAlg R sym3Group).mul x y sym3C =
      R.add (R.mul (x sym3Id) (y sym3C))
        (R.add (R.mul (x sym3S1) (y sym3S2))
        (R.add (R.mul (x sym3S2) (y sym3S3))
        (R.add (R.mul (x sym3C) (y sym3Id))
        (R.add (R.mul (x sym3C2) (y sym3C2))
        (R.add (R.mul (x sym3S3) (y sym3S1)) R.zero))))) := by
  have h0 : sym3Group.mul (sym3Group.inv sym3Id) sym3C = sym3C :=
    permExt' (by decide)
  have h1 : sym3Group.mul (sym3Group.inv sym3S1) sym3C = sym3S2 :=
    permExt' (by decide)
  have h2 : sym3Group.mul (sym3Group.inv sym3S2) sym3C = sym3S3 :=
    permExt' (by decide)
  have h3 : sym3Group.mul (sym3Group.inv sym3C) sym3C = sym3Id :=
    permExt' (by decide)
  have h4 : sym3Group.mul (sym3Group.inv sym3C2) sym3C = sym3C2 :=
    permExt' (by decide)
  have h5 : sym3Group.mul (sym3Group.inv sym3S3) sym3C = sym3S1 :=
    permExt' (by decide)
  change R.add (R.mul (x sym3Id) (y (sym3Group.mul (sym3Group.inv sym3Id) sym3C)))
        (R.add (R.mul (x sym3S1) (y (sym3Group.mul (sym3Group.inv sym3S1) sym3C)))
        (R.add (R.mul (x sym3S2) (y (sym3Group.mul (sym3Group.inv sym3S2) sym3C)))
        (R.add (R.mul (x sym3C) (y (sym3Group.mul (sym3Group.inv sym3C) sym3C)))
        (R.add (R.mul (x sym3C2) (y (sym3Group.mul (sym3Group.inv sym3C2) sym3C)))
        (R.add (R.mul (x sym3S3) (y (sym3Group.mul (sym3Group.inv sym3S3) sym3C))) R.zero))))) = _
  rw [h0, h1, h2, h3, h4, h5]

private theorem mul3D {R : CommRingData} (x y : (groupAlg R sym3Group).Carrier) :
    (groupAlg R sym3Group).mul x y sym3C2 =
      R.add (R.mul (x sym3Id) (y sym3C2))
        (R.add (R.mul (x sym3S1) (y sym3S3))
        (R.add (R.mul (x sym3S2) (y sym3S1))
        (R.add (R.mul (x sym3C) (y sym3C))
        (R.add (R.mul (x sym3C2) (y sym3Id))
        (R.add (R.mul (x sym3S3) (y sym3S2)) R.zero))))) := by
  have h0 : sym3Group.mul (sym3Group.inv sym3Id) sym3C2 = sym3C2 :=
    permExt' (by decide)
  have h1 : sym3Group.mul (sym3Group.inv sym3S1) sym3C2 = sym3S3 :=
    permExt' (by decide)
  have h2 : sym3Group.mul (sym3Group.inv sym3S2) sym3C2 = sym3S1 :=
    permExt' (by decide)
  have h3 : sym3Group.mul (sym3Group.inv sym3C) sym3C2 = sym3C :=
    permExt' (by decide)
  have h4 : sym3Group.mul (sym3Group.inv sym3C2) sym3C2 = sym3Id :=
    permExt' (by decide)
  have h5 : sym3Group.mul (sym3Group.inv sym3S3) sym3C2 = sym3S2 :=
    permExt' (by decide)
  change R.add (R.mul (x sym3Id) (y (sym3Group.mul (sym3Group.inv sym3Id) sym3C2)))
        (R.add (R.mul (x sym3S1) (y (sym3Group.mul (sym3Group.inv sym3S1) sym3C2)))
        (R.add (R.mul (x sym3S2) (y (sym3Group.mul (sym3Group.inv sym3S2) sym3C2)))
        (R.add (R.mul (x sym3C) (y (sym3Group.mul (sym3Group.inv sym3C) sym3C2)))
        (R.add (R.mul (x sym3C2) (y (sym3Group.mul (sym3Group.inv sym3C2) sym3C2)))
        (R.add (R.mul (x sym3S3) (y (sym3Group.mul (sym3Group.inv sym3S3) sym3C2))) R.zero))))) = _
  rw [h0, h1, h2, h3, h4, h5]

private theorem mul3U {R : CommRingData} (x y : (groupAlg R sym3Group).Carrier) :
    (groupAlg R sym3Group).mul x y sym3S3 =
      R.add (R.mul (x sym3Id) (y sym3S3))
        (R.add (R.mul (x sym3S1) (y sym3C2))
        (R.add (R.mul (x sym3S2) (y sym3C))
        (R.add (R.mul (x sym3C) (y sym3S1))
        (R.add (R.mul (x sym3C2) (y sym3S2))
        (R.add (R.mul (x sym3S3) (y sym3Id)) R.zero))))) := by
  have h0 : sym3Group.mul (sym3Group.inv sym3Id) sym3S3 = sym3S3 :=
    permExt' (by decide)
  have h1 : sym3Group.mul (sym3Group.inv sym3S1) sym3S3 = sym3C2 :=
    permExt' (by decide)
  have h2 : sym3Group.mul (sym3Group.inv sym3S2) sym3S3 = sym3C :=
    permExt' (by decide)
  have h3 : sym3Group.mul (sym3Group.inv sym3C) sym3S3 = sym3S1 :=
    permExt' (by decide)
  have h4 : sym3Group.mul (sym3Group.inv sym3C2) sym3S3 = sym3S2 :=
    permExt' (by decide)
  have h5 : sym3Group.mul (sym3Group.inv sym3S3) sym3S3 = sym3Id :=
    permExt' (by decide)
  change R.add (R.mul (x sym3Id) (y (sym3Group.mul (sym3Group.inv sym3Id) sym3S3)))
        (R.add (R.mul (x sym3S1) (y (sym3Group.mul (sym3Group.inv sym3S1) sym3S3)))
        (R.add (R.mul (x sym3S2) (y (sym3Group.mul (sym3Group.inv sym3S2) sym3S3)))
        (R.add (R.mul (x sym3C) (y (sym3Group.mul (sym3Group.inv sym3C) sym3S3)))
        (R.add (R.mul (x sym3C2) (y (sym3Group.mul (sym3Group.inv sym3C2) sym3S3)))
        (R.add (R.mul (x sym3S3) (y (sym3Group.mul (sym3Group.inv sym3S3) sym3S3))) R.zero))))) = _
  rw [h0, h1, h2, h3, h4, h5]

private theorem mul2I {R : CommRingData} (x y : (groupAlg R sym2Group).Carrier) :
    (groupAlg R sym2Group).mul x y sym2Id =
      R.add (R.mul (x sym2Id) (y sym2Id))
        (R.add (R.mul (x sym2Swap) (y sym2Swap)) R.zero) := by
  have h0 : sym2Group.mul (sym2Group.inv sym2Id) sym2Id = sym2Id :=
    permExt' (by decide)
  have h1 : sym2Group.mul (sym2Group.inv sym2Swap) sym2Id = sym2Swap :=
    permExt' (by decide)
  change R.add (R.mul (x sym2Id) (y (sym2Group.mul (sym2Group.inv sym2Id) sym2Id)))
        (R.add (R.mul (x sym2Swap) (y (sym2Group.mul (sym2Group.inv sym2Swap) sym2Id))) R.zero) = _
  rw [h0, h1]

private theorem mul2S {R : CommRingData} (x y : (groupAlg R sym2Group).Carrier) :
    (groupAlg R sym2Group).mul x y sym2Swap =
      R.add (R.mul (x sym2Id) (y sym2Swap))
        (R.add (R.mul (x sym2Swap) (y sym2Id)) R.zero) := by
  have h0 : sym2Group.mul (sym2Group.inv sym2Id) sym2Swap = sym2Swap :=
    permExt' (by decide)
  have h1 : sym2Group.mul (sym2Group.inv sym2Swap) sym2Swap = sym2Id :=
    permExt' (by decide)
  change R.add (R.mul (x sym2Id) (y (sym2Group.mul (sym2Group.inv sym2Id) sym2Swap)))
        (R.add (R.mul (x sym2Swap) (y (sym2Group.mul (sym2Group.inv sym2Swap) sym2Swap))) R.zero) = _
  rw [h0, h1]

private abbrev A3 := groupAlg f3Ring sym3Group

private def map3 (x : A3.Carrier) : quiverAlgF3.Carrier :=
  let a : ZMod 3 := x sym3Id
  let b : ZMod 3 := x sym3S1
  let c : ZMod 3 := x sym3S2
  let d : ZMod 3 := x sym3C
  let e : ZMod 3 := x sym3C2
  let f : ZMod 3 := x sym3S3
  ⟨a + b + c + d + e + f, a + (2 : ZMod 3) * b + (2 : ZMod 3) * c + d + e + (2 : ZMod 3) * f,
    (2 : ZMod 3) * c + d + (2 : ZMod 3) * e + f, c + d + (2 : ZMod 3) * e + (2 : ZMod 3) * f,
    c + (2 : ZMod 3) * d + (2 : ZMod 3) * e + f, (2 : ZMod 3) * c + (2 : ZMod 3) * d + (2 : ZMod 3) * e + (2 : ZMod 3) * f⟩

private theorem add3_as (x y : ZMod 3) : f3Ring.add x y = (x + y : ZMod 3) := rfl
private theorem mul3_as (x y : ZMod 3) : f3Ring.mul x y = (x * y : ZMod 3) := rfl
private theorem qadd_as (x y : ZMod 3) : f3Add x y = (x + y : ZMod 3) := rfl
private theorem qmul_as (x y : ZMod 3) : f3Mul x y = (x * y : ZMod 3) := rfl

private theorem quiverExt {x y : QuiverElemF3}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (ha : x.ca = y.ca)
    (hb : x.cb = y.cb) (hab : x.cab = y.cab) (hba : x.cba = y.cba) : x = y := by
  cases x
  cases y
  cases h0
  cases h1
  cases ha
  cases hb
  cases hab
  cases hba
  rfl

private theorem map3_mul (x y : A3.Carrier) :
    map3 (A3.mul x y) = quiverMul (map3 x) (map3 y) := by
  change (Perm 3 → ZMod 3) at x y
  apply quiverExt <;> dsimp only [map3, quiverMul]
  all_goals
    try erw [mul3I (R := f3Ring) x y]
    try erw [mul3S (R := f3Ring) x y]
    try erw [mul3T (R := f3Ring) x y]
    try erw [mul3C (R := f3Ring) x y]
    try erw [mul3D (R := f3Ring) x y]
    try erw [mul3U (R := f3Ring) x y]
    simp only [add3_as, mul3_as, qadd_as, qmul_as,
      show f3Ring.zero = (0 : ZMod 3) from rfl, add_zero]
    change @Eq (ZMod 3) _ _
  all_goals ring_nf
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide, show (4 : ZMod 3) = 1 by decide,
      show (5 : ZMod 3) = 2 by decide, show (6 : ZMod 3) = 0 by decide,
      show (7 : ZMod 3) = 1 by decide, show (8 : ZMod 3) = 2 by decide,
      show (9 : ZMod 3) = 0 by decide, show (10 : ZMod 3) = 1 by decide,
      show (11 : ZMod 3) = 2 by decide, show (12 : ZMod 3) = 0 by decide,
      mul_zero, mul_one, zero_add, add_zero]


private def vector3 {α : Type} (a b c d e f : α) (g : Perm 3) : α :=
  letI := Perm.decEq 3
  if g = sym3Id then a else if g = sym3S1 then b else if g = sym3S2 then c
  else if g = sym3C then d else if g = sym3C2 then e else f

private theorem vector3I {α : Type} (a b c d e f : α) :
    vector3 a b c d e f sym3Id = a := rfl
private theorem vector3S {α : Type} (a b c d e f : α) :
    vector3 a b c d e f sym3S1 = b := rfl
private theorem vector3T {α : Type} (a b c d e f : α) :
    vector3 a b c d e f sym3S2 = c := rfl
private theorem vector3C {α : Type} (a b c d e f : α) :
    vector3 a b c d e f sym3C = d := rfl
private theorem vector3D {α : Type} (a b c d e f : α) :
    vector3 a b c d e f sym3C2 = e := rfl
private theorem vector3U {α : Type} (a b c d e f : α) :
    vector3 a b c d e f sym3S3 = f := rfl

private def inv3 (x : quiverAlgF3.Carrier) : A3.Carrier :=
  let a : ZMod 3 := x.c0
  let b : ZMod 3 := x.c1
  let c : ZMod 3 := x.ca
  let d : ZMod 3 := x.cb
  let e : ZMod 3 := x.cab
  let f : ZMod 3 := x.cba
  let k : ZMod 3 := 2
  vector3 (α := ZMod 3) (k * a + k * b + k * e + k * f) (k * a + b + e + k * f)
    (k * c + d + e + k * f) (c + d + k * e + k * f)
    (k * c + k * d + k * e + k * f) (c + k * d + e + k * f)

private theorem map3_inv (x : quiverAlgF3.Carrier) : map3 (inv3 x) = x := by
  obtain ⟨a, b, c, d, e, f⟩ := x
  change ZMod 3 at a b c d e f
  apply quiverExt <;> dsimp only [map3, inv3]
  all_goals
    simp only [vector3I, vector3S, vector3T, vector3C, vector3D, vector3U]
    change @Eq (ZMod 3) _ _
    ring_nf
    simp only [show (3 : ZMod 3) = 0 by decide, show (4 : ZMod 3) = 1 by decide,
      show (5 : ZMod 3) = 2 by decide, show (6 : ZMod 3) = 0 by decide,
      show (7 : ZMod 3) = 1 by decide, show (8 : ZMod 3) = 2 by decide,
      show (9 : ZMod 3) = 0 by decide, show (10 : ZMod 3) = 1 by decide,
      show (11 : ZMod 3) = 2 by decide, show (12 : ZMod 3) = 0 by decide,
      show (13 : ZMod 3) = 1 by decide, show (14 : ZMod 3) = 2 by decide,
      show (15 : ZMod 3) = 0 by decide, show (16 : ZMod 3) = 1 by decide,
      show (18 : ZMod 3) = 0 by decide,
      mul_zero, mul_one, zero_add, add_zero]

private theorem inv3_map (x : A3.Carrier) : inv3 (map3 x) = x := by
  change (Perm 3 → ZMod 3) at x
  apply ext3 (R := f3Ring) <;> dsimp only [inv3, map3]
  all_goals
    simp only [vector3I, vector3S, vector3T, vector3C, vector3D, vector3U]
    change @Eq (ZMod 3) _ _
    ring_nf
    simp only [show (3 : ZMod 3) = 0 by decide, show (4 : ZMod 3) = 1 by decide,
      show (5 : ZMod 3) = 2 by decide, show (6 : ZMod 3) = 0 by decide,
      show (7 : ZMod 3) = 1 by decide, show (8 : ZMod 3) = 2 by decide,
      show (9 : ZMod 3) = 0 by decide, show (10 : ZMod 3) = 1 by decide,
      show (11 : ZMod 3) = 2 by decide, show (12 : ZMod 3) = 0 by decide,
      show (13 : ZMod 3) = 1 by decide, show (14 : ZMod 3) = 2 by decide,
      show (15 : ZMod 3) = 0 by decide, show (16 : ZMod 3) = 1 by decide,
      mul_zero, mul_one, zero_add, add_zero]

private theorem map3_inj : Function.Injective map3 :=
  Function.LeftInverse.injective inv3_map

private theorem map3_zero : map3 A3.zero = quiverAlgF3.zero := rfl
private theorem map3_one : map3 A3.one = quiverAlgF3.one := rfl

private theorem map3_add (x y : A3.Carrier) :
    map3 (A3.add x y) = quiverAlgF3.add (map3 x) (map3 y) := by
  change (Perm 3 → ZMod 3) at x y
  apply quiverExt <;> dsimp only [map3, quiverAlgF3, A3, groupAlg]
  all_goals
    simp only [add3_as, qadd_as]
    change @Eq (ZMod 3) _ _
    ring

private theorem map3_smul (r : f3Ring.Carrier) (x : A3.Carrier) :
    map3 (A3.smul r x) = quiverAlgF3.smul r (map3 x) := by
  change (ZMod 3) at r
  change (Perm 3 → ZMod 3) at x
  apply quiverExt <;> dsimp only [map3, quiverAlgF3, A3, groupAlg]
  all_goals
    simp only [mul3_as, qmul_as]
    change @Eq (ZMod 3) _ _
    ring

private theorem map3_sum (xs : List A3.Carrier) :
    map3 (algListSum A3 xs) = algListSum quiverAlgF3 (xs.map map3) := by
  induction xs with
  | nil => exact map3_zero
  | cons x xs ih =>
    change map3 (A3.add x (algListSum A3 xs)) =
      quiverAlgF3.add (map3 x) (algListSum quiverAlgF3 (xs.map map3))
    rw [map3_add, ih]

private def grading3 : ZGrading A3 where
  isHomog d x := quiverAlgF3Grading.isHomog d (map3 x)
  zero_mem d := by rw [map3_zero]; exact quiverAlgF3Grading.zero_mem d
  add_mem d x y hx hy := by rw [map3_add]; exact quiverAlgF3Grading.add_mem d _ _ hx hy
  smul_mem d r x hx := by rw [map3_smul]; exact quiverAlgF3Grading.smul_mem d _ _ hx
  one_mem := by rw [map3_one]; exact quiverAlgF3Grading.one_mem
  mul_mem d e x y hx hy := by
    rw [map3_mul]
    exact quiverAlgF3Grading.mul_mem d e _ _ hx hy
  decomp x d := inv3 (quiverAlgF3Grading.decomp (map3 x) d)
  support x := quiverAlgF3Grading.support (map3 x)
  decomp_mem x d := by
    rw [map3_inv]
    exact quiverAlgF3Grading.decomp_mem (map3 x) d
  decomp_sum x := by
    apply map3_inj
    rw [map3_sum, List.map_map]
    have hp : (map3 ∘ fun d => inv3 (quiverAlgF3Grading.decomp (map3 x) d)) =
        quiverAlgF3Grading.decomp (map3 x) :=
      funext (fun d => map3_inv (quiverAlgF3Grading.decomp (map3 x) d))
    rw [hp]
    exact quiverAlgF3Grading.decomp_sum (map3 x)
  decomp_homog_eq d x hx := by
    rw [quiverAlgF3Grading.decomp_homog_eq d (map3 x) hx]
    exact inv3_map x
  decomp_homog_ne d e x hx h := by
    apply map3_inj
    rw [map3_inv, map3_zero]
    exact quiverAlgF3Grading.decomp_homog_ne d e (map3 x) hx h

private def grading3Iso : GradedAlgIso A3 grading3 quiverAlgF3 quiverAlgF3Grading where
  toFun := map3
  invFun := inv3
  left_inv := inv3_map
  right_inv := map3_inv
  map_one := map3_one
  map_add := map3_add
  map_mul := map3_mul
  map_smul := map3_smul
  map_homog _ _ := Iff.rfl

private theorem grading3_not_S2 :
    ¬ IsHomogeneous grading3 (groupBasis f3Ring sym3Group sym3S2) := by
  rintro ⟨d, hd⟩
  have hs : map3 (groupBasis f3Ring sym3Group sym3S2) = ⟨1, 2, 2, 1, 1, 2⟩ := rfl
  change quiverIsHomog d (map3 (groupBasis f3Ring sym3Group sym3S2)) at hd
  rw [hs] at hd
  match d with
  | 0 => exact (by decide : (2 : Fin 3) ≠ 0) hd.1
  | 1 => exact (by decide : (1 : Fin 3) ≠ 0) hd.1
  | 2 => exact (by decide : (1 : Fin 3) ≠ 0) hd.1
  | Int.ofNat (_ + 3) => exact (by decide : (1 : Fin 3) ≠ 0) (congrArg QuiverElemF3.c0 hd)
  | Int.negSucc _ => exact (by decide : (1 : Fin 3) ≠ 0) (congrArg QuiverElemF3.c0 hd)

private theorem grading3_one_exists :
    ∃ x : A3.Carrier, grading3.isHomog 1 x ∧ x ≠ A3.zero := by
  let q : quiverAlgF3.Carrier := ⟨0, 0, 1, 0, 0, 0⟩
  refine ⟨inv3 q, ?_, ?_⟩
  · change quiverIsHomog 1 (map3 (inv3 q))
    rw [map3_inv]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro h
    have heq : q = quiverAlgF3.zero := by
      rw [← map3_inv q, h, map3_zero]
    exact (by decide : (1 : Fin 3) ≠ 0) (congrArg QuiverElemF3.ca heq)

private theorem grading3_results :
    IsNontrivialGrading grading3 ∧
    Nonempty (GradedAlgIso A3 grading3 quiverAlgF3 quiverAlgF3Grading) ∧
    grading3.isHomog 0 (groupBasis f3Ring sym3Group sym3S1) ∧
    (∃ x : A3.Carrier, grading3.isHomog 1 x ∧ x ≠ A3.zero) ∧
    grading3.isHomog 2 (groupSumAll f3Ring sym3Group) ∧
    ¬ IsHomogeneous grading3 (groupBasis f3Ring sym3Group sym3S2) := by
  have hn : IsNontrivialGrading grading3 := by
    obtain ⟨x, hx, hne⟩ := grading3_one_exists
    exact ⟨1, x, by decide, hx, hne⟩
  exact ⟨hn, ⟨grading3Iso⟩, ⟨rfl, rfl, rfl, rfl⟩, grading3_one_exists,
    ⟨rfl, rfl, rfl, rfl⟩, grading3_not_S2⟩


private theorem algAddRightZero {R : CommRingData} (A : AlgData R) (x : A.Carrier) :
    A.add x A.zero = x := by rw [A.add_comm, A.zero_add]

private theorem algAddCancel {R : CommRingData} (A : AlgData R) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have hh := congrArg (A.add (A.neg x)) h
  simpa only [← A.add_assoc, A.add_left_neg, A.zero_add] using hh

private theorem algAddIdem {R : CommRingData} (A : AlgData R) {x : A.Carrier}
    (h : A.add x x = x) : x = A.zero :=
  algAddCancel A (h.trans (algAddRightZero A x).symm)

private theorem algMulZero {R : CommRingData} (A : AlgData R) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  apply algAddIdem A
  rw [← A.left_distrib, A.zero_add]

private theorem algZeroMul {R : CommRingData} (A : AlgData R) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  apply algAddIdem A
  rw [← A.right_distrib, A.zero_add]

private theorem f2ZeroSmul (A : AlgData f2Ring) (x : A.Carrier) :
    A.smul false x = A.zero := by
  apply algAddIdem A
  exact (A.add_smul false false x).symm

private theorem f2AddSelf (A : AlgData f2Ring) (x : A.Carrier) :
    A.add x x = A.zero := by
  calc
    A.add x x = A.add (A.smul f2Ring.one x) (A.smul f2Ring.one x) := by rw [A.one_smul]
    _ = A.smul false x := (A.add_smul true true x).symm
    _ = A.zero := f2ZeroSmul A x

private structure F2Split (A : AlgData f2Ring) where
  oddCoeff : A.Carrier → Bool
  j : A.Carrier
  odd_zero : oddCoeff A.zero = false
  odd_one : oddCoeff A.one = false
  odd_j : oddCoeff j = true
  odd_add : ∀ x y, oddCoeff (A.add x y) = xor (oddCoeff x) (oddCoeff y)
  mul_even : ∀ x y, oddCoeff x = false → oddCoeff y = false → oddCoeff (A.mul x y) = false
  j_mul : ∀ x, A.mul j x = A.zero ∨ A.mul j x = j
  mul_j : ∀ x, A.mul x j = A.zero ∨ A.mul x j = j
  j_sq : A.mul j j = A.zero

private def F2Split.grading {A : AlgData f2Ring} (D : F2Split A) : ZGrading A := by
  let P : A.Carrier → A.Carrier := fun x => if D.oddCoeff x then D.j else A.zero
  let hom : Int → A.Carrier → Prop := fun d x =>
    if d = 0 then D.oddCoeff x = false else if d = 2 then x = A.zero ∨ x = D.j else x = A.zero
  let piece : A.Carrier → Int → A.Carrier := fun x d =>
    if d = 0 then A.add x (P x) else if d = 2 then P x else A.zero
  have hom0 (x) : hom 0 x ↔ D.oddCoeff x = false := by simp [hom]
  have hom2 (x) : hom 2 x ↔ x = A.zero ∨ x = D.j := by simp [hom]
  have homOther {d} (h0 : d ≠ 0) (h2 : d ≠ 2) (x) : hom d x ↔ x = A.zero := by
    simp only [hom, if_neg h0, if_neg h2]
  have hz (d) : hom d A.zero := by simp [hom, D.odd_zero]
  have hP (x) : P x = A.zero ∨ P x = D.j := by
    cases h : D.oddCoeff x <;> simp [P, h]
  have hoddP (x) : D.oddCoeff (P x) = D.oddCoeff x := by
    cases h : D.oddCoeff x <;> simp [P, h, D.odd_zero, D.odd_j]
  have hevenPart (x) : D.oddCoeff (A.add x (P x)) = false := by
    rw [D.odd_add, hoddP]
    exact Bool.xor_self _
  have deg {d x} (hx : hom d x) (hn : x ≠ A.zero) : d = 0 ∨ d = 2 := by
    by_cases h0 : d = 0
    · exact Or.inl h0
    by_cases h2 : d = 2
    · exact Or.inr h2
    exact False.elim (hn ((homOther h0 h2 x).mp hx))
  refine {
    isHomog := hom
    zero_mem := hz
    add_mem := ?_
    smul_mem := ?_
    one_mem := (hom0 _).mpr D.odd_one
    mul_mem := ?_
    decomp := piece
    support := fun _ => [0, 2]
    decomp_mem := ?_
    decomp_sum := ?_
    decomp_homog_eq := ?_
    decomp_homog_ne := ?_ }
  · intro d x y hx hy
    by_cases h0 : d = 0
    · subst d
      apply (hom0 _).mpr
      rw [D.odd_add, (hom0 _).mp hx, (hom0 _).mp hy]
      rfl
    by_cases h2 : d = 2
    · subst d
      apply (hom2 _).mpr
      rcases (hom2 _).mp hx with rfl | rfl <;> rcases (hom2 _).mp hy with rfl | rfl <;>
        simp [A.zero_add, algAddRightZero, f2AddSelf]
    rw [(homOther h0 h2 _).mp hx, (homOther h0 h2 _).mp hy, A.zero_add]
    exact hz d
  · intro d r x hx
    change Bool at r
    cases r
    · rw [f2ZeroSmul]
      exact hz d
    · exact (A.one_smul x).symm ▸ hx
  · intro d e x y hx hy
    by_cases hx0 : x = A.zero
    · rw [hx0, algZeroMul]
      exact hz _
    by_cases hy0 : y = A.zero
    · rw [hy0, algMulZero]
      exact hz _
    rcases deg hx hx0 with rfl | rfl <;> rcases deg hy hy0 with rfl | rfl
    · exact (hom0 _).mpr (D.mul_even _ _ ((hom0 _).mp hx) ((hom0 _).mp hy))
    · rw [((hom2 _).mp hy).resolve_left hy0]
      exact (hom2 _).mpr (D.mul_j x)
    · rw [((hom2 _).mp hx).resolve_left hx0]
      exact (hom2 _).mpr (D.j_mul y)
    · rw [((hom2 _).mp hx).resolve_left hx0, ((hom2 _).mp hy).resolve_left hy0, D.j_sq]
      exact hz _
  · intro x d
    by_cases h0 : d = 0
    · subst d
      exact (hom0 _).mpr (hevenPart x)
    by_cases h2 : d = 2
    · subst d
      exact (hom2 _).mpr (hP x)
    show hom d (piece x d)
    simpa only [piece, if_neg h0, if_neg h2] using hz d
  · intro x
    change A.add (A.add x (P x)) (A.add (P x) A.zero) = x
    rw [algAddRightZero, A.add_assoc, f2AddSelf, algAddRightZero]
  · intro d x hx
    change piece x d = x
    by_cases h0 : d = 0
    · subst d
      have h := (hom0 _).mp hx
      simp only [piece, P, h, if_pos, if_false, Bool.false_eq_true, algAddRightZero]
    by_cases h2 : d = 2
    · subst d
      rcases (hom2 _).mp hx with rfl | rfl
      · simp [piece, P, D.odd_zero]
      · simp [piece, P, D.odd_j]
    simp only [piece, if_neg h0, if_neg h2]
    exact ((homOther h0 h2 _).mp hx).symm
  · intro d e x hx hne
    change piece x e = A.zero
    have hPzero : P A.zero = A.zero := by simp [P, D.odd_zero]
    by_cases hx0 : x = A.zero
    · subst x
      simp [piece, hPzero, A.zero_add]
    rcases deg hx hx0 with rfl | rfl
    · have hp : P x = A.zero := by simp [P, (hom0 _).mp hx]
      simp [piece, hne, hp]
    · rw [((hom2 _).mp hx).resolve_left hx0]
      by_cases he : e = 0
      · subst e
        simp [piece, P, D.odd_j, f2AddSelf]
      · simp [piece, he, hne]

private theorem F2Split.hom0 {A : AlgData f2Ring} (D : F2Split A) (x : A.Carrier) :
    D.grading.isHomog 0 x ↔ D.oddCoeff x = false := Iff.rfl

private theorem F2Split.j_homog {A : AlgData f2Ring} (D : F2Split A) :
    D.grading.isHomog 2 D.j := Or.inr rfl

private theorem F2Split.j_ne_zero {A : AlgData f2Ring} (D : F2Split A) : D.j ≠ A.zero := by
  intro h
  have hj := D.odd_j
  rw [h, D.odd_zero] at hj
  cases hj

private theorem F2Split.nontrivial {A : AlgData f2Ring} (D : F2Split A) :
    IsNontrivialGrading D.grading :=
  ⟨2, D.j, by decide, D.j_homog, D.j_ne_zero⟩

private theorem F2Split.not_homog {A : AlgData f2Ring} (D : F2Split A) {x : A.Carrier}
    (ho : D.oddCoeff x = true) (hj : x ≠ D.j) : ¬ IsHomogeneous D.grading x := by
  rintro ⟨d, hd⟩
  have hz : x ≠ A.zero := by
    intro h
    rw [h, D.odd_zero] at ho
    cases ho
  change (if d = 0 then D.oddCoeff x = false else if d = 2 then x = A.zero ∨ x = D.j
    else x = A.zero) at hd
  split at hd
  · rw [ho] at hd
    cases hd
  · split at hd
    · exact (hd.elim hz hj)
    · exact hz hd


private abbrev B2 := groupAlg f2Ring sym2Group
private abbrev B3 := groupAlg f2Ring sym3Group
private abbrev J2 := groupSumAll f2Ring sym2Group
private abbrev J3 := groupSumAll f2Ring sym3Group

private def odd2 (x : B2.Carrier) : Bool := x sym2Swap
private def odd3 (x : B3.Carrier) : Bool := xor (x sym3S1) (xor (x sym3S2) (x sym3S3))
private def even3 (x : B3.Carrier) : Bool := xor (x sym3Id) (xor (x sym3C) (x sym3C2))

private def aug2 (x : B2.Carrier) : Bool := xor (x sym2Id) (x sym2Swap)
private def aug3 (x : B3.Carrier) : Bool :=
  xor (x sym3Id) (xor (x sym3S1) (xor (x sym3S2) (xor (x sym3C) (xor (x sym3C2) (x sym3S3)))))

private theorem odd2_mul (x y : B2.Carrier) (hx : odd2 x = false) (hy : odd2 y = false) :
    odd2 (B2.mul x y) = false := by
  change B2.mul x y sym2Swap = false
  erw [mul2S (R := f2Ring) x y]
  change x sym2Swap = false at hx
  change y sym2Swap = false at hy
  erw [hx, hy]
  exact (by decide : ∀ a b : Bool, xor (a && false) (xor (false && b) false) = false)
    (x sym2Id) (y sym2Id)

private def boolToMod (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToMod_inj : Function.Injective boolToMod := by
  intro a b
  cases a <;> cases b <;> decide

private theorem boolToMod_xor :
    ∀ a b : Bool, boolToMod (xor a b) = boolToMod a + boolToMod b := by decide

private theorem boolToMod_and :
    ∀ a b : Bool, boolToMod (a && b) = boolToMod a * boolToMod b := by decide

private theorem odd3_product (x y : B3.Carrier) :
    odd3 (B3.mul x y) =
      xor (even3 x && odd3 y) (odd3 x && even3 y) := by
  change (Perm 3 → Bool) at x y
  unfold odd3 even3
  erw [mul3S (R := f2Ring) x y, mul3T (R := f2Ring) x y, mul3U (R := f2Ring) x y]
  dsimp only [f2Ring]
  apply boolToMod_inj
  simp only [Bool.xor_false, boolToMod_xor, boolToMod_and]
  ring

private theorem odd3_add (x y : B3.Carrier) :
    odd3 (B3.add x y) = xor (odd3 x) (odd3 y) := by
  change (Perm 3 → Bool) at x y
  dsimp only [odd3, B3, groupAlg, f2Ring]
  apply boolToMod_inj
  simp only [boolToMod_xor]
  ring

private theorem aug2_mulJ (x : B2.Carrier) :
    B2.mul x J2 = fun _ => aug2 x := by
  change (Perm 2 → Bool) at x
  apply ext2 (R := f2Ring)
  · erw [mul2I (R := f2Ring) x J2]
    dsimp only [J2, groupSumAll, f2Ring, aug2]
    simp only [Bool.and_true, Bool.xor_false]
  · erw [mul2S (R := f2Ring) x J2]
    dsimp only [J2, groupSumAll, f2Ring, aug2]
    simp only [Bool.and_true, Bool.xor_false]

private theorem aug2_Jmul (x : B2.Carrier) :
    B2.mul J2 x = fun _ => aug2 x := by
  change (Perm 2 → Bool) at x
  apply ext2 (R := f2Ring)
  · erw [mul2I (R := f2Ring) J2 x]
    dsimp only [J2, groupSumAll, f2Ring, aug2]
    simp only [Bool.true_and, Bool.xor_false]
  · erw [mul2S (R := f2Ring) J2 x]
    dsimp only [J2, groupSumAll, f2Ring, aug2]
    simp only [Bool.true_and, Bool.xor_false]
    exact Bool.xor_comm _ _

private theorem aug3_mulJ (x : B3.Carrier) :
    B3.mul x J3 = fun _ => aug3 x := by
  change (Perm 3 → Bool) at x
  apply ext3 (R := f2Ring) <;>
    first
    | erw [mul3I (R := f2Ring) x J3]
    | erw [mul3S (R := f2Ring) x J3]
    | erw [mul3T (R := f2Ring) x J3]
    | erw [mul3C (R := f2Ring) x J3]
    | erw [mul3D (R := f2Ring) x J3]
    | erw [mul3U (R := f2Ring) x J3]
  all_goals
    dsimp only [J3, groupSumAll, f2Ring, aug3]
    simp only [Bool.and_true, Bool.xor_false]

private theorem aug3_Jmul (x : B3.Carrier) :
    B3.mul J3 x = fun _ => aug3 x := by
  change (Perm 3 → Bool) at x
  apply ext3 (R := f2Ring) <;>
    first
    | erw [mul3I (R := f2Ring) J3 x]
    | erw [mul3S (R := f2Ring) J3 x]
    | erw [mul3T (R := f2Ring) J3 x]
    | erw [mul3C (R := f2Ring) J3 x]
    | erw [mul3D (R := f2Ring) J3 x]
    | erw [mul3U (R := f2Ring) J3 x]
  all_goals
    dsimp only [J3, groupSumAll, f2Ring, aug3]
    simp only [Bool.true_and, Bool.xor_false]
    apply boolToMod_inj
    simp only [boolToMod_xor]
    ring

private theorem f2Const {G : FinGroup} (b : Bool) :
    (fun _ : G.Elem => b) = (groupAlg f2Ring G).zero ∨
      (fun _ : G.Elem => b) = groupSumAll f2Ring G := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private def split2 : F2Split B2 where
  oddCoeff := odd2
  j := J2
  odd_zero := rfl
  odd_one := rfl
  odd_j := rfl
  odd_add _ _ := rfl
  mul_even := odd2_mul
  j_mul x := by rw [aug2_Jmul]; exact f2Const (aug2 x)
  mul_j x := by rw [aug2_mulJ]; exact f2Const (aug2 x)
  j_sq := aug2_mulJ J2

private def split3 : F2Split B3 where
  oddCoeff := odd3
  j := J3
  odd_zero := rfl
  odd_one := rfl
  odd_j := rfl
  odd_add := odd3_add
  mul_even x y hx hy := by
    rw [odd3_product, hx, hy]
    exact (by decide : ∀ a : Bool, xor (a && false) (false && false) = false) (even3 x)
  j_mul x := by rw [aug3_Jmul]; exact f2Const (aug3 x)
  mul_j x := by rw [aug3_mulJ]; exact f2Const (aug3 x)
  j_sq := aug3_mulJ J3

private theorem split2_basisSum :
    B2.add (groupBasis f2Ring sym2Group sym2Id) (groupBasis f2Ring sym2Group sym2Swap) = J2 :=
  ext2 (R := f2Ring) rfl rfl

private theorem split2_results :
    IsNontrivialGrading split2.grading ∧
    split2.grading.isHomog 0 (groupBasis f2Ring sym2Group sym2Id) ∧
    split2.grading.isHomog 2 (B2.add
      (groupBasis f2Ring sym2Group sym2Id) (groupBasis f2Ring sym2Group sym2Swap)) ∧
    ¬ IsHomogeneous split2.grading (groupBasis f2Ring sym2Group sym2Swap) := by
  refine ⟨split2.nontrivial, split2.grading.one_mem, ?_, split2.not_homog rfl ?_⟩
  · rw [split2_basisSum]
    exact split2.j_homog
  · intro h
    have hI := congrFun h sym2Id
    exact (by decide : false ≠ true) hI

private theorem split3_results :
    IsNontrivialGrading split3.grading ∧
    split3.grading.isHomog 0
      (B3.add (groupBasis f2Ring sym3Group sym3Id)
        (B3.add (groupBasis f2Ring sym3Group sym3C) (groupBasis f2Ring sym3Group sym3C2))) ∧
    split3.grading.isHomog 2 J3 ∧ J3 ≠ B3.zero ∧
    ¬ IsHomogeneous split3.grading (groupBasis f2Ring sym3Group sym3S1) := by
  refine ⟨split3.nontrivial, ?_, split3.j_homog, split3.j_ne_zero, split3.not_homog rfl ?_⟩
  · exact (split3.hom0 _).mpr rfl
  · intro h
    have hI := congrFun h sym3Id
    exact (by decide : false ≠ true) hI

private abbrev C2 := groupAlg f3Ring sym2Group

private theorem cube2 (x : C2.Carrier) : C2.mul (C2.mul x x) x = x := by
  change (Perm 2 → ZMod 3) at x
  apply ext2 (R := f3Ring)
  · erw [mul2I (R := f3Ring) (C2.mul x x) x]
    erw [mul2I (R := f3Ring) x x, mul2S (R := f3Ring) x x]
    simp only [add3_as, mul3_as, show f3Ring.zero = (0 : ZMod 3) from rfl, add_zero]
    change @Eq (ZMod 3) _ _
    ring_nf
    simp only [show (3 : ZMod 3) = 0 by decide, mul_zero, zero_add, add_zero,
      show ∀ a : ZMod 3, a ^ 3 = a by decide]
  · erw [mul2S (R := f3Ring) (C2.mul x x) x]
    erw [mul2I (R := f3Ring) x x, mul2S (R := f3Ring) x x]
    simp only [add3_as, mul3_as, show f3Ring.zero = (0 : ZMod 3) from rfl, add_zero]
    change @Eq (ZMod 3) _ _
    ring_nf
    simp only [show (3 : ZMod 3) = 0 by decide, mul_zero, zero_add, add_zero,
      show ∀ a : ZMod 3, a ^ 3 = a by decide]

private theorem c2_trivial (G : ZGrading C2) : ¬ IsNontrivialGrading G := by
  rintro ⟨d, x, hd, hx, hn⟩
  have hsq := G.mul_mem d d x x hx hx
  have hcub := G.mul_mem (d + d) d (C2.mul x x) x hsq hx
  rw [cube2] at hcub
  have hdeg : d ≠ d + d + d := by omega
  exact hn ((G.decomp_homog_eq d x hx).symm.trans
    (G.decomp_homog_ne (d + d + d) d x hcub hdeg))

end OMA.Mo390888

open OMA.Mo390888 in
theorem OMA.solution : type_of% @OMA.S_mo_390888.main := by
  exact ⟨⟨split2.grading, split2_results⟩, ⟨split3.grading, split3_results⟩,
    ⟨grading3, grading3_results⟩, c2_trivial⟩
