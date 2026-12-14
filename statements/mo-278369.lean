import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Dimension of Affine Springer Fibers: Bezrukavnikov's Two Equalities

This file formalizes the mathematical content of MathOverflow question 278369
on Bezrukavnikov's dimension formula for affine Springer fibers in
*The dimension of the fixed point set on affine flag manifolds*:

  dim(Z(N) / (Z(N) cap G(O))) = dim(M / (M cap g(O)))
                              = (1/2) * (v_F(det(k|_{M cap g(O)})) - v_F(det(k|_M)))

where F = C((t)) has discrete valuation v_F with v_F(t) = 1, O = C[[t]],
N in g(O) is a regular semisimple element, Z(N) and z(N) are its centralizers
in G(F) and g(F), M is the lattice of integral elements in z(N), and k is the
Killing form.

We establish:
1. Part 1 (General rank-r lattice determinant-valuation formula, the second equality):
   For any field F with a discrete valuation v (with uniformizer t, v(t) = 1) and
   any nondegenerate bilinear form with Gram matrix G_M in M_r(F):
   - Gram determinant square law: det(A^T G_M A) = det(A)^2 det(G_M) and
     v(det(A^T G_M A)) - v(det(G_M)) = 2 v(det(A)).
   - Basis-choice invariance: for any U in GL_r(O), v(det(U)) = 0 and
     v(det(U^T G_M U)) = v(det(G_M)).
   - Smith elementary divisor formula: if A = U * diag(t^{a_i}) * V with U, V in GL_r(O),
     then v(det(A^T G_M A)) - v(det(G_M)) = 2 * sum_i a_i, giving
     dim(M / L) = sum_i a_i = (1/2) * (v(det(k|_L)) - v(det(k|_M))).
   - Additivity along a chain of lattices L_1 subset L_2 subset M.
2. Part 2 (Explicit first-principles verification of both equalities for G = SL_2(F)):
   For any d >= 1 and regular semisimple N_d = [[0, t^d], [1, 0]] in sl_2(O)
   (with char F != 2, v(2) = 0), setting m = d / 2:
   - z(N_d) = F * N_d; M = {c N_d : c = 0 or v(c) >= -m};
     M cap sl_2(O) = O * N_d = t^m M (quotient dimension m = floor(d/2)).
   - Killing form k(X, Y) = 4 tr(XY) satisfies v(k(N_d, N_d)) = d and
     v(k(t^{-m} N_d, t^{-m} N_d)) = d - 2m, so the valuation difference is 2m.
   - Group centralizer Z(N_d) in SL_2(F) consists of [[x, z t^d], [z, x]] with
     x^2 - z^2 t^d = 1:
     * Elliptic case (d = 2m + 1): ultrametricity forces v(x) = 0 and
       (z = 0 or v(z) >= -m) for ALL g in Z(N_d) (no discrete quotient), and
       g in Z(N_d) cap SL_2(O) iff z in O (quotient dimension m).
     * Split case (d = 2m): lambda = x + z t^m gives a group isomorphism
       Z(N_{2m}) ~= F^x with bounded subgroup O^x (discrete quotient F^x / O^x ~= Z),
       and g in Z(N_{2m}) cap SL_2(O) iff v(lambda) = 0 and (lambda - lambda^{-1})/(2 t^m) in O.
-/

namespace OMA.S_mo_278369

/-- A field `F` equipped with a discrete valuation `v : F → ℤ` and uniformizer `t`. -/
structure DiscreteValField (F : Type*) [Field F] where
  v : F → ℤ
  t : F
  t_ne_zero : t ≠ 0
  v_t : v t = 1
  v_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  v_neg : ∀ x : F, x ≠ 0 → v (-x) = v x
  v_add_ge : ∀ x y : F, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (v x) (v y) ≤ v (x + y)

/-- Valuation ring `O = {x ∈ F : x = 0 ∨ 0 ≤ v(x)}`. -/
def isInt {F : Type*} [Field F] (D : DiscreteValField F) (x : F) : Prop :=
  x = 0 ∨ 0 ≤ D.v x

/-- Matrix with entries in the valuation ring `O`. -/
def isIntMat {F : Type*} [Field F] (D : DiscreteValField F) {r : ℕ}
    (A : Matrix (Fin r) (Fin r) F) : Prop :=
  ∀ i j : Fin r, isInt D (A i j)

/-- Concrete `2 × 2` matrices over `F`. -/
structure Mat2 (F : Type*) where
  a : F
  b : F
  c : F
  d : F

/-- Matrix multiplication in `Mat2 F`. -/
def mul2 {F : Type*} [Field F] (X Y : Mat2 F) : Mat2 F :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- Scalar multiplication in `Mat2 F`. -/
def smul2 {F : Type*} [Field F] (s : F) (X : Mat2 F) : Mat2 F :=
  ⟨s * X.a, s * X.b, s * X.c, s * X.d⟩

/-- Trace of a `2 × 2` matrix. -/
def tr2 {F : Type*} [Field F] (X : Mat2 F) : F :=
  X.a + X.d

/-- Determinant of a `2 × 2` matrix. -/
def det2 {F : Type*} [Field F] (X : Mat2 F) : F :=
  X.a * X.d - X.b * X.c

/-- Killing form `k(X, Y) = 4 tr(XY)` on `sl_2(F)`. -/
def sl2Killing {F : Type*} [Field F] (X Y : Mat2 F) : F :=
  4 * tr2 (mul2 X Y)

/-- Integrality of a `2 × 2` matrix (`X ∈ M_2(O)`). -/
def isIntMat2 {F : Type*} [Field F] (D : DiscreteValField F) (X : Mat2 F) : Prop :=
  isInt D X.a ∧ isInt D X.b ∧ isInt D X.c ∧ isInt D X.d

/-- Regular semisimple element `N_d = [[0, t^d], [1, 0]] ∈ sl_2(O)`. -/
def regElem {F : Type*} [Field F] (D : DiscreteValField F) (d : ℕ) : Mat2 F :=
  ⟨0, D.t ^ d, 1, 0⟩

/-- Part 1: General rank-`r` lattice Gram-determinant valuation formula
(Bezrukavnikov's second equality). -/
def Part1 : Prop :=
  ∀ {F : Type*} [Field F] (D : DiscreteValField F) (r : ℕ)
    (GM : Matrix (Fin r) (Fin r) F), GM.det ≠ 0 →
    (∀ A : Matrix (Fin r) (Fin r) F, A.det ≠ 0 →
      (A.transpose * GM * A).det = A.det ^ 2 * GM.det ∧
      (A.transpose * GM * A).det ≠ 0 ∧
      D.v (A.transpose * GM * A).det - D.v GM.det = 2 * D.v A.det) ∧
    (∀ U Uinv : Matrix (Fin r) (Fin r) F,
      isIntMat D U → isIntMat D Uinv → U * Uinv = 1 →
      U.det ≠ 0 ∧ D.v U.det = 0 ∧
      D.v (U.transpose * GM * U).det = D.v GM.det) ∧
    (∀ (A U Uinv V Vinv : Matrix (Fin r) (Fin r) F) (a : Fin r → ℕ),
      isIntMat D U → isIntMat D Uinv → U * Uinv = 1 →
      isIntMat D V → isIntMat D Vinv → V * Vinv = 1 →
      A = U * Matrix.diagonal (fun i => D.t ^ a i) * V →
      A.det ≠ 0 ∧
      D.v (A.transpose * GM * A).det - D.v GM.det = 2 * ∑ i : Fin r, (a i : ℤ)) ∧
    (∀ A B : Matrix (Fin r) (Fin r) F, A.det ≠ 0 → B.det ≠ 0 →
      D.v ((A * B).transpose * GM * (A * B)).det - D.v GM.det =
        (D.v ((A * B).transpose * GM * (A * B)).det - D.v (A.transpose * GM * A).det) +
        (D.v (A.transpose * GM * A).det - D.v GM.det))

/-- Part 2: First-principles verification of both equalities for `G = SL_2(F)` and
`N_d = [[0, t^d], [1, 0]]`, covering both elliptic (`d = 2m + 1`) and split (`d = 2m`) tori. -/
def Part2 : Prop :=
  ∀ {F : Type*} [Field F] (D : DiscreteValField F),
    (2 : F) ≠ 0 → D.v 2 = 0 →
    (∀ (d : ℕ), 1 ≤ d →
      let m := d / 2
      let N := regElem D d
      let eM := smul2 (D.t ^ m)⁻¹ N
      (∀ X : Mat2 F,
        (tr2 X = 0 ∧ mul2 X N = mul2 N X) ↔ ∃ c : F, X = smul2 c N) ∧
      (∀ c : F,
        isInt D (-det2 (smul2 c N)) ↔ (c = 0 ∨ -(m : ℤ) ≤ D.v c)) ∧
      (∀ c : F,
        isIntMat2 D (smul2 c N) ↔ isInt D c) ∧
      (sl2Killing N N ≠ 0 ∧
       sl2Killing eM eM ≠ 0 ∧
       D.v (sl2Killing N N) = (d : ℤ) ∧
       D.v (sl2Killing eM eM) = (d : ℤ) - 2 * (m : ℤ) ∧
       D.v (sl2Killing N N) - D.v (sl2Killing eM eM) = 2 * (m : ℤ))) ∧
    (∀ (d : ℕ) (g : Mat2 F), 1 ≤ d →
      ((det2 g = 1 ∧ mul2 g (regElem D d) = mul2 (regElem D d) g) ↔
      ∃ x z : F, g = ⟨x, z * D.t ^ d, z, x⟩ ∧ x ^ 2 - z ^ 2 * D.t ^ d = 1)) ∧
    (∀ (m : ℕ) (x z : F),
      x ^ 2 - z ^ 2 * D.t ^ (2 * m + 1) = 1 →
      x ≠ 0 ∧ D.v x = 0 ∧ (z = 0 ∨ -(m : ℤ) ≤ D.v z) ∧
      (isIntMat2 D ⟨x, z * D.t ^ (2 * m + 1), z, x⟩ ↔ isInt D z)) ∧
    (∀ (m : ℕ) (x z : F),
      x ^ 2 - z ^ 2 * D.t ^ (2 * m) = 1 →
      let lam := x + z * D.t ^ m
      lam ≠ 0 ∧
      x - z * D.t ^ m = lam⁻¹ ∧
      x = (lam + lam⁻¹) / 2 ∧
      z * D.t ^ m = (lam - lam⁻¹) / 2 ∧
      (isIntMat2 D ⟨x, z * D.t ^ (2 * m), z, x⟩ ↔
        D.v lam = 0 ∧ isInt D ((lam - lam⁻¹) / (2 * D.t ^ m))))

theorem main : Part1 ∧ Part2 := by
  sorry

end OMA.S_mo_278369
