import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Octian Ring, E_8 Lattice, and Leech Lattice (MO 353486)

Formalization of David Harden's octian ring `𝕆 ⊂ ℍ_{ℚ(√2)}` (the `ℤ`-span of
the binary octahedral group `2O < SU(2)` of order 48), its identification with
the `E_8` lattice, the Baez–Egan unit quaternion rotation `β`, and the
construction of the 24-dimensional Leech lattice `Λ_24` as a free rank-3 right
`𝕆`-module:
1. `𝕆` is a noncommutative unital subring of `ℍ_{ℚ(√2)}` whose elements all
   have quaternion norms in `ℤ[√2]`.
2. Equipped with `⟨x, y⟩ = EN(QN(x + y)) - EN(QN(x)) - EN(QN(y))`, the basis
   `v_1, …, v_8` has the exact `E_8` Gram matrix, `⟨·, ·⟩` is positive definite,
   even, and unimodular (both via an integer inverse of the Gram matrix and via
   exact self-duality `𝕆* = 𝕆`), and every minimal vector (`⟨x, x⟩ = 2`) has
   quaternion norm in `{1, 2 - √2, 3 - 2√2}`, with multiplication by `√2 - 1`
   giving a bijection between norms `1` and `3 - 2√2`.
3. Left and right multiplication by unit quaternions (`QN(q) = 1`) are
   isometries of `⟨·, ·⟩`; the explicit Baez–Egan unit quaternion `β` satisfies
   `√2 · β, √2 · β⁻¹ ∈ 𝕆` and `⟨√2 · β u, u⟩ = ⟨√2 · β⁻¹ u, u⟩ = 1` for every
   minimal vector `u` of `𝕆`.
4. The free rank-3 right `𝕆`-module
   `Λ_24 = {(2x + b y + b̄ z, b y + z, z) | x, y, z ∈ 𝕆}` (with `b = √2 · β`
   and scaled inner product `(⟨u_1, v_1⟩ + ⟨u_2, v_2⟩ + ⟨u_3, v_3⟩) / 2`) is a
   positive-definite, even, self-dual (unimodular) lattice with no roots
   (`∀ w ∈ Λ_24 \ {0}, 4 ≤ ⟨w, w⟩`, attained at norm `4`).
-/

namespace OMA.S_mo_353486

/-- Elements `a + b√2` of `ℚ(√2)`. -/
structure QSqrt2 where
  a : ℚ
  b : ℚ

instance : AddCommGroup QSqrt2 where
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.a, -x.b⟩
  sub x y := ⟨x.a - y.a, x.b - y.b⟩
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul n x := ⟨n • x.a, n • x.b⟩
  add_assoc _ _ _ := congrArg₂ QSqrt2.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := congrArg₂ QSqrt2.mk (zero_add _) (zero_add _)
  add_zero _ := congrArg₂ QSqrt2.mk (add_zero _) (add_zero _)
  add_comm _ _ := congrArg₂ QSqrt2.mk (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := congrArg₂ QSqrt2.mk (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg₂ QSqrt2.mk (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg₂ QSqrt2.mk (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := congrArg₂ QSqrt2.mk (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := congrArg₂ QSqrt2.mk (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := congrArg₂ QSqrt2.mk
    (SubNegMonoid.zsmul_succ' n x.a) (SubNegMonoid.zsmul_succ' n x.b)
  zsmul_neg' n x := congrArg₂ QSqrt2.mk
    (SubNegMonoid.zsmul_neg' n x.a) (SubNegMonoid.zsmul_neg' n x.b)

instance : CommRing QSqrt2 where
  mul x y := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
  one := ⟨1, 0⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => congrArg₂ QSqrt2.mk
    (show (a1 * a2 + 2 * b1 * b2) * a3 + 2 * (a1 * b2 + b1 * a2) * b3 =
      a1 * (a2 * a3 + 2 * b2 * b3) + 2 * b1 * (a2 * b3 + b2 * a3) by ring)
    (show (a1 * a2 + 2 * b1 * b2) * b3 + (a1 * b2 + b1 * a2) * a3 =
      a1 * (a2 * b3 + b2 * a3) + b1 * (a2 * a3 + 2 * b2 * b3) by ring)
  one_mul := fun ⟨a1, b1⟩ => congrArg₂ QSqrt2.mk
    (show 1 * a1 + 2 * 0 * b1 = a1 by ring)
    (show 1 * b1 + 0 * a1 = b1 by ring)
  mul_one := fun ⟨a1, b1⟩ => congrArg₂ QSqrt2.mk
    (show a1 * 1 + 2 * b1 * 0 = a1 by ring)
    (show a1 * 0 + b1 * 1 = b1 by ring)
  left_distrib := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => congrArg₂ QSqrt2.mk
    (show a1 * (a2 + a3) + 2 * b1 * (b2 + b3) =
      (a1 * a2 + 2 * b1 * b2) + (a1 * a3 + 2 * b1 * b3) by ring)
    (show a1 * (b2 + b3) + b1 * (a2 + a3) =
      (a1 * b2 + b1 * a2) + (a1 * b3 + b1 * a3) by ring)
  right_distrib := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => congrArg₂ QSqrt2.mk
    (show (a1 + a2) * a3 + 2 * (b1 + b2) * b3 =
      (a1 * a3 + 2 * b1 * b3) + (a2 * a3 + 2 * b2 * b3) by ring)
    (show (a1 + a2) * b3 + (b1 + b2) * a3 =
      (a1 * b3 + b1 * a3) + (a2 * b3 + b2 * a3) by ring)
  zero_mul := fun ⟨a1, b1⟩ => congrArg₂ QSqrt2.mk
    (show 0 * a1 + 2 * 0 * b1 = 0 by ring)
    (show 0 * b1 + 0 * a1 = 0 by ring)
  mul_zero := fun ⟨a1, b1⟩ => congrArg₂ QSqrt2.mk
    (show a1 * 0 + 2 * b1 * 0 = 0 by ring)
    (show a1 * 0 + b1 * 0 = 0 by ring)
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => congrArg₂ QSqrt2.mk
    (show a1 * a2 + 2 * b1 * b2 = a2 * a1 + 2 * b2 * b1 by ring)
    (show a1 * b2 + b1 * a2 = a2 * b1 + b2 * a1 by ring)
  natCast_zero := rfl
  natCast_succ n := congrArg₂ QSqrt2.mk (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat _ := rfl
  intCast_negSucc n := congrArg₂ QSqrt2.mk (Int.cast_negSucc n) neg_zero.symm

/-- The Euclidean norm functional `EN(a + b√2) = a + b` on `ℚ(√2)`. -/
def EN (x : QSqrt2) : ℚ := x.a + x.b

/-- Membership in the ring of integers `ℤ[√2] ⊂ ℚ(√2)`. -/
def isIntQSqrt2 (x : QSqrt2) : Prop := (∃ u : ℤ, x.a = u) ∧ (∃ v : ℤ, x.b = v)

/-- Quaternions `c0 + c1 i + c2 j + c3 k` over `ℚ(√2)`. -/
structure Quat where
  c0 : QSqrt2
  c1 : QSqrt2
  c2 : QSqrt2
  c3 : QSqrt2

instance : AddCommGroup Quat where
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
  zero := ⟨0, 0, 0, 0⟩
  neg x := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3⟩
  zsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3⟩
  add_assoc x y z := by
    cases x; cases y; cases z
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact add_assoc _ _ _
  zero_add x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact zero_add _
  add_zero x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact add_zero _
  add_comm x y := by
    cases x; cases y
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact add_comm _ _
  neg_add_cancel x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by
    cases x; cases y
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact sub_eq_add_neg _ _
  nsmul_zero x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact zero_nsmul _
  nsmul_succ n x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact succ_nsmul _ _
  zsmul_zero' x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact zero_zsmul _
  zsmul_succ' n x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by
    cases x
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1 <;> exact SubNegMonoid.zsmul_neg' n _

instance : Ring Quat where
  mul x y :=
    ⟨x.c0 * y.c0 - x.c1 * y.c1 - x.c2 * y.c2 - x.c3 * y.c3,
     x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 - x.c3 * y.c2,
     x.c0 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 + x.c3 * y.c1,
     x.c0 * y.c3 + x.c1 * y.c2 - x.c2 * y.c1 + x.c3 * y.c0⟩
  one := ⟨1, 0, 0, 0⟩
  natCast n := ⟨n, 0, 0, 0⟩
  intCast n := ⟨n, 0, 0, 0⟩
  mul_assoc := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩ => by
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    have h0 : (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * c0 -
        (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * c1 -
        (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * c2 -
        (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * c3 =
        a0 * (b0 * c0 - b1 * c1 - b2 * c2 - b3 * c3) -
        a1 * (b0 * c1 + b1 * c0 + b2 * c3 - b3 * c2) -
        a2 * (b0 * c2 - b1 * c3 + b2 * c0 + b3 * c1) -
        a3 * (b0 * c3 + b1 * c2 - b2 * c1 + b3 * c0) := by ring
    have h1 : (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * c1 +
        (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * c0 +
        (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * c3 -
        (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * c2 =
        a0 * (b0 * c1 + b1 * c0 + b2 * c3 - b3 * c2) +
        a1 * (b0 * c0 - b1 * c1 - b2 * c2 - b3 * c3) +
        a2 * (b0 * c3 + b1 * c2 - b2 * c1 + b3 * c0) -
        a3 * (b0 * c2 - b1 * c3 + b2 * c0 + b3 * c1) := by ring
    have h2 : (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * c2 -
        (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * c3 +
        (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * c0 +
        (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * c1 =
        a0 * (b0 * c2 - b1 * c3 + b2 * c0 + b3 * c1) -
        a1 * (b0 * c3 + b1 * c2 - b2 * c1 + b3 * c0) +
        a2 * (b0 * c0 - b1 * c1 - b2 * c2 - b3 * c3) +
        a3 * (b0 * c1 + b1 * c0 + b2 * c3 - b3 * c2) := by ring
    have h3 : (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * c3 +
        (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * c2 -
        (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * c1 +
        (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * c0 =
        a0 * (b0 * c3 + b1 * c2 - b2 * c1 + b3 * c0) +
        a1 * (b0 * c2 - b1 * c3 + b2 * c0 + b3 * c1) -
        a2 * (b0 * c1 + b1 * c0 + b2 * c3 - b3 * c2) +
        a3 * (b0 * c0 - b1 * c1 - b2 * c2 - b3 * c3) := by ring
    exact congr (congr (congr (congrArg Quat.mk h0) h1) h2) h3
  one_mul := fun ⟨a0, a1, a2, a3⟩ =>
    congr (congr (congr (congrArg Quat.mk
      (show 1 * a0 - 0 * a1 - 0 * a2 - 0 * a3 = a0 by ring))
      (show 1 * a1 + 0 * a0 + 0 * a3 - 0 * a2 = a1 by ring))
      (show 1 * a2 - 0 * a3 + 0 * a0 + 0 * a1 = a2 by ring))
      (show 1 * a3 + 0 * a2 - 0 * a1 + 0 * a0 = a3 by ring)
  mul_one := fun ⟨a0, a1, a2, a3⟩ =>
    congr (congr (congr (congrArg Quat.mk
      (show a0 * 1 - a1 * 0 - a2 * 0 - a3 * 0 = a0 by ring))
      (show a0 * 0 + a1 * 1 + a2 * 0 - a3 * 0 = a1 by ring))
      (show a0 * 0 - a1 * 0 + a2 * 1 + a3 * 0 = a2 by ring))
      (show a0 * 0 + a1 * 0 - a2 * 0 + a3 * 1 = a3 by ring)
  left_distrib := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩ => by
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    exact congr (congr (congr (congrArg Quat.mk
      (show a0 * (b0 + c0) - a1 * (b1 + c1) - a2 * (b2 + c2) - a3 * (b3 + c3) =
        (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) +
        (a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3) by ring))
      (show a0 * (b1 + c1) + a1 * (b0 + c0) + a2 * (b3 + c3) - a3 * (b2 + c2) =
        (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) +
        (a0 * c1 + a1 * c0 + a2 * c3 - a3 * c2) by ring))
      (show a0 * (b2 + c2) - a1 * (b3 + c3) + a2 * (b0 + c0) + a3 * (b1 + c1) =
        (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) +
        (a0 * c2 - a1 * c3 + a2 * c0 + a3 * c1) by ring))
      (show a0 * (b3 + c3) + a1 * (b2 + c2) - a2 * (b1 + c1) + a3 * (b0 + c0) =
        (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) +
        (a0 * c3 + a1 * c2 - a2 * c1 + a3 * c0) by ring)
  right_distrib := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩ => by
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    exact congr (congr (congr (congrArg Quat.mk
      (show (a0 + b0) * c0 - (a1 + b1) * c1 - (a2 + b2) * c2 - (a3 + b3) * c3 =
        (a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3) +
        (b0 * c0 - b1 * c1 - b2 * c2 - b3 * c3) by ring))
      (show (a0 + b0) * c1 + (a1 + b1) * c0 + (a2 + b2) * c3 - (a3 + b3) * c2 =
        (a0 * c1 + a1 * c0 + a2 * c3 - a3 * c2) +
        (b0 * c1 + b1 * c0 + b2 * c3 - b3 * c2) by ring))
      (show (a0 + b0) * c2 - (a1 + b1) * c3 + (a2 + b2) * c0 + (a3 + b3) * c1 =
        (a0 * c2 - a1 * c3 + a2 * c0 + a3 * c1) +
        (b0 * c2 - b1 * c3 + b2 * c0 + b3 * c1) by ring))
      (show (a0 + b0) * c3 + (a1 + b1) * c2 - (a2 + b2) * c1 + (a3 + b3) * c0 =
        (a0 * c3 + a1 * c2 - a2 * c1 + a3 * c0) +
        (b0 * c3 + b1 * c2 - b2 * c1 + b3 * c0) by ring)
  zero_mul := fun ⟨a0, a1, a2, a3⟩ =>
    congr (congr (congr (congrArg Quat.mk
      (show 0 * a0 - 0 * a1 - 0 * a2 - 0 * a3 = 0 by ring))
      (show 0 * a1 + 0 * a0 + 0 * a3 - 0 * a2 = 0 by ring))
      (show 0 * a2 - 0 * a3 + 0 * a0 + 0 * a1 = 0 by ring))
      (show 0 * a3 + 0 * a2 - 0 * a1 + 0 * a0 = 0 by ring)
  mul_zero := fun ⟨a0, a1, a2, a3⟩ =>
    congr (congr (congr (congrArg Quat.mk
      (show a0 * 0 - a1 * 0 - a2 * 0 - a3 * 0 = 0 by ring))
      (show a0 * 0 + a1 * 0 + a2 * 0 - a3 * 0 = 0 by ring))
      (show a0 * 0 - a1 * 0 + a2 * 0 + a3 * 0 = 0 by ring))
      (show a0 * 0 + a1 * 0 - a2 * 0 + a3 * 0 = 0 by ring)
  natCast_zero := rfl
  natCast_succ n := by
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1
    · exact Nat.cast_succ n
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
  intCast_ofNat _ := rfl
  intCast_negSucc _ := by
    change Quat.mk _ _ _ _ = Quat.mk _ _ _ _
    congr 1

/-- Quaternion conjugation. -/
def qConj (q : Quat) : Quat := ⟨q.c0, -q.c1, -q.c2, -q.c3⟩

/-- Quaternion norm `QN(c0 + c1 i + c2 j + c3 k) = c0^2 + c1^2 + c2^2 + c3^2`. -/
def QN (q : Quat) : QSqrt2 :=
  q.c0 * q.c0 + q.c1 * q.c1 + q.c2 * q.c2 + q.c3 * q.c3

/-- The Euclidean inner product `⟨x, y⟩ = EN(QN(x + y)) - EN(QN(x)) - EN(QN(y))`. -/
def octInner (x y : Quat) : ℚ := EN (QN (x + y)) - EN (QN x) - EN (QN y)

/-- The integral basis `v_1, …, v_8` of the octian ring `𝕆`. -/
def octBasis : Fin 8 → Quat
  | ⟨0, _⟩ => ⟨⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩⟩
  | ⟨1, _⟩ => ⟨⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨3, _⟩ => ⟨0, ⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩, 0⟩
  | ⟨4, _⟩ => ⟨0, 0, 1, 0⟩
  | ⟨5, _⟩ => ⟨0, 0, ⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩⟩
  | ⟨6, _⟩ => ⟨0, 0, 0, 1⟩
  | ⟨7, _⟩ => ⟨0, 0, 0, ⟨0, 1⟩⟩

/-- Membership in the octian ring `𝕆 = ℤ v_1 + ⋯ + ℤ v_8`. -/
def inOctian (x : Quat) : Prop :=
  ∃ c : Fin 8 → ℤ, x = ∑ i : Fin 8, c i • octBasis i

/-- The `8 × 8` Gram matrix of `octBasis` from the problem statement. -/
def octGram : Fin 8 → Fin 8 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 1 | ⟨1, _⟩, _ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 2
  | ⟨2, _⟩, ⟨3, _⟩ => 1 | ⟨2, _⟩, _ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨1, _⟩ => 1 | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 2 | ⟨3, _⟩, ⟨4, _⟩ => 1 | ⟨3, _⟩, ⟨5, _⟩ => 1 | ⟨3, _⟩, _ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => 1 | ⟨4, _⟩, ⟨3, _⟩ => 1 | ⟨4, _⟩, ⟨4, _⟩ => 2
  | ⟨4, _⟩, ⟨5, _⟩ => 1 | ⟨4, _⟩, _ => 0
  | ⟨5, _⟩, ⟨0, _⟩ => 1 | ⟨5, _⟩, ⟨3, _⟩ => 1 | ⟨5, _⟩, ⟨4, _⟩ => 1
  | ⟨5, _⟩, ⟨5, _⟩ => 2 | ⟨5, _⟩, ⟨6, _⟩ => 1 | ⟨5, _⟩, ⟨7, _⟩ => 2 | ⟨5, _⟩, _ => 0
  | ⟨6, _⟩, ⟨0, _⟩ => 1 | ⟨6, _⟩, ⟨5, _⟩ => 1 | ⟨6, _⟩, ⟨6, _⟩ => 2
  | ⟨6, _⟩, ⟨7, _⟩ => 2 | ⟨6, _⟩, _ => 0
  | ⟨7, _⟩, ⟨0, _⟩ => 1 | ⟨7, _⟩, ⟨5, _⟩ => 2 | ⟨7, _⟩, ⟨6, _⟩ => 2
  | ⟨7, _⟩, ⟨7, _⟩ => 4 | ⟨7, _⟩, _ => 0

/-- The Baez–Egan unit quaternion
`β = 1/√8 + (1/2 + 1/√8)i + (1/2 - 1/√8)j + (1/√8)k`. -/
def beta : Quat :=
  ⟨⟨0, 1 / 4⟩, ⟨1 / 2, 1 / 4⟩, ⟨1 / 2, -1 / 4⟩, ⟨0, 1 / 4⟩⟩

/-- The scaled octian element `b = √2 · β ∈ 𝕆`. -/
def bOct : Quat := ⟨⟨0, 1⟩, 0, 0, 0⟩ * beta

/-- The 24-dimensional Leech lattice constructed as a free rank-3 right `𝕆`-module. -/
def inLeech (w : Quat × Quat × Quat) : Prop :=
  ∃ x y z : Quat, inOctian x ∧ inOctian y ∧ inOctian z ∧
    w = (2 * x + bOct * y + qConj bOct * z, bOct * y + z, z)

/-- The scaled Euclidean inner product on `(ℍ_{ℚ(√2)})^3`. -/
def leechInner (u v : Quat × Quat × Quat) : ℚ :=
  (octInner u.1 v.1 + octInner u.2.1 v.2.1 + octInner u.2.2 v.2.2) / 2

theorem main :
    (inOctian 1 ∧
      (∀ x y : Quat, inOctian x → inOctian y → inOctian (x + y)) ∧
      (∀ x : Quat, inOctian x → inOctian (-x)) ∧
      (∀ x y : Quat, inOctian x → inOctian y → inOctian (x * y)) ∧
      (∃ x y : Quat, inOctian x ∧ inOctian y ∧ x * y ≠ y * x) ∧
      (∀ x : Quat, inOctian x → isIntQSqrt2 (QN x))) ∧
    ((∀ i j : Fin 8, octInner (octBasis i) (octBasis j) = (octGram i j : ℚ)) ∧
      (∀ x : Quat, x ≠ 0 → 0 < octInner x x) ∧
      (∀ x y : Quat, inOctian x → inOctian y → ∃ k : ℤ, octInner x y = k) ∧
      (∀ x : Quat, inOctian x → ∃ k : ℤ, octInner x x = 2 * k) ∧
      (∃ Ginv : Fin 8 → Fin 8 → ℤ,
        ∀ i j : Fin 8, ∑ k : Fin 8, octGram i k * Ginv k j = if i = j then 1 else 0) ∧
      (∀ w : Quat, (∀ u : Quat, inOctian u → ∃ k : ℤ, octInner w u = k) ↔ inOctian w) ∧
      (∀ x : Quat, inOctian x → octInner x x = 2 →
        QN x = ⟨1, 0⟩ ∨ QN x = ⟨2, -1⟩ ∨ QN x = ⟨3, -2⟩) ∧
      (∀ x : Quat, (inOctian x ∧ QN x = ⟨1, 0⟩) ↔
        (inOctian (⟨⟨-1, 1⟩, 0, 0, 0⟩ * x) ∧ QN (⟨⟨-1, 1⟩, 0, 0, 0⟩ * x) = ⟨3, -2⟩))) ∧
    ((∀ q : Quat, QN q = 1 → ∀ u v : Quat,
        octInner (q * u) (q * v) = octInner u v ∧ octInner (u * q) (v * q) = octInner u v) ∧
      QN beta = 1 ∧
      inOctian bOct ∧
      inOctian (qConj bOct) ∧
      (∀ u : Quat, octInner u u = 2 →
        octInner (bOct * u) u = 1 ∧ octInner (qConj bOct * u) u = 1)) ∧
    ((∀ u v : Quat × Quat × Quat, inLeech u → inLeech v → inLeech (u + v)) ∧
      (∀ u : Quat × Quat × Quat, inLeech u → inLeech (-u)) ∧
      (∀ u : Quat × Quat × Quat, ∀ a : Quat, inLeech u → inOctian a →
        inLeech (u.1 * a, u.2.1 * a, u.2.2 * a)) ∧
      (∀ x1 y1 z1 x2 y2 z2 : Quat,
        (2 * x1 + bOct * y1 + qConj bOct * z1, bOct * y1 + z1, z1) =
        (2 * x2 + bOct * y2 + qConj bOct * z2, bOct * y2 + z2, z2) →
        x1 = x2 ∧ y1 = y2 ∧ z1 = z2) ∧
      (∀ w : Quat × Quat × Quat, w ≠ 0 → 0 < leechInner w w) ∧
      (∀ u v : Quat × Quat × Quat, inLeech u → inLeech v → ∃ k : ℤ, leechInner u v = k) ∧
      (∀ u : Quat × Quat × Quat, inLeech u → ∃ k : ℤ, leechInner u u = 2 * k) ∧
      (∀ w : Quat × Quat × Quat,
        (∀ u : Quat × Quat × Quat, inLeech u → ∃ k : ℤ, leechInner w u = k) ↔ inLeech w) ∧
      (∀ w : Quat × Quat × Quat, inLeech w → w ≠ 0 → 4 ≤ leechInner w w) ∧
      (∃ w : Quat × Quat × Quat, inLeech w ∧ leechInner w w = 4)) := by
  sorry

end OMA.S_mo_353486
