import Mathlib.Logic.Basic
import Mathlib.Tactic.Ring

/-!
# MathOverflow 263970: Computing Conjugacy Classes of Matrices over ℤ

Formalizes the Latimer–MacDuffee / Gauss correspondence for `2 × 2` integer matrices,
the Gauss reduction algorithm for positive-definite binary quadratic forms, and exact
conjugacy class counts for concrete irreducible characteristic polynomials over `ℤ`:

1. **Latimer–MacDuffee / Gauss Bijection & `GL₂(ℤ)`-Equivariance**:
   Matrices `A ∈ M₂(ℤ)` with trace `t` and determinant `d` are in exact bijection with
   binary quadratic forms `Q = (a, b, c)` of discriminant `Δ = b² - 4ac = t² - 4d`,
   equivariantly under `GL₂(ℤ)`-conjugation `A ↦ U A U⁻¹` vs signed substitution
   `Q ↦ det(U) · (Q ∘ U⁻¹)` (and exact `SL₂(ℤ)`-equivariance when `det(U) = 1`).
2. **Gauss Reduction Theorem & Finiteness Bound**:
   Every positive-definite binary quadratic form (`a > 0`, `Δ < 0`) is `SL₂(ℤ)`-equivalent
   to a reduced form (`0 < a ≤ c`, `-a < b ≤ a`, `a = c → 0 ≤ b`) of the same discriminant,
   and every reduced form satisfies `3a² ≤ -Δ`, yielding a finite decision procedure.
3. **Class Number 1 (`f(X) = X² + 1`, `Δ = -4`)**:
   Every `A ∈ M₂(ℤ)` with `tr(A) = 0, det(A) = 1` is `GL₂(ℤ)`-conjugate to `((0, -1), (1, 0))`.
4. **Class Number 2 (`f(X) = X² + 5`, `Δ = -20`)**:
   Every `A ∈ M₂(ℤ)` with `tr(A) = 0, det(A) = 5` is `GL₂(ℤ)`-conjugate to either
   `A₁ = ((0, -5), (1, 0))` or `A₂ = ((-1, -3), (2, 1))`, and `A₁, A₂` are NOT `GL₂(ℤ)`-conjugate.
-/

namespace OMA.S_mo_263970

/-- `2 × 2` integer matrix `(p, q, r, s)` representing `[[p, q], [r, s]]`. -/
abbrev Mat2 := Int × Int × Int × Int

/-- Integral binary quadratic form `(a, b, c)` representing `a x² + b x y + c y²`. -/
abbrev Form2 := Int × Int × Int

def mMul (A B : Mat2) : Mat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

def mDet (A : Mat2) : Int := A.1 * A.2.2.2 - A.2.1 * A.2.2.1
def mTr (A : Mat2) : Int := A.1 + A.2.2.2

/-- Exact inverse of `U ∈ GL₂(ℤ)` (`mDet U = ±1`). -/
def mInv (U : Mat2) : Mat2 :=
  let e := mDet U
  (e * U.2.2.2, -(e * U.2.1), -(e * U.2.2.1), e * U.1)

def IsGL2 (U : Mat2) : Prop := mDet U = 1 ∨ mDet U = -1
def IsSL2 (U : Mat2) : Prop := mDet U = 1

def GL2Conj (A B : Mat2) : Prop :=
  ∃ U : Mat2, IsGL2 U ∧ mMul (mMul U A) (mInv U) = B

/-- Discriminant `b² - 4ac` of a binary quadratic form. -/
def formDisc (Q : Form2) : Int := Q.2.1 * Q.2.1 - 4 * Q.1 * Q.2.2

/-- Right action of `U = [[a, b], [c, d]]` on `Q` via `(x, y) ↦ (ax + by, cx + dy)`. -/
def qAct (U : Mat2) (Q : Form2) : Form2 :=
  (Q.1 * U.1 * U.1 + Q.2.1 * U.1 * U.2.2.1 + Q.2.2 * U.2.2.1 * U.2.2.1,
   2 * Q.1 * U.1 * U.2.1 + Q.2.1 * (U.1 * U.2.2.2 + U.2.1 * U.2.2.1) +
     2 * Q.2.2 * U.2.2.1 * U.2.2.2,
   Q.1 * U.2.1 * U.2.1 + Q.2.1 * U.2.1 * U.2.2.2 + Q.2.2 * U.2.2.2 * U.2.2.2)

/-- Latimer–MacDuffee / Gauss map `A ↦ Q_A(x, y) = r x² + (s - p) x y - q y²`. -/
def matToForm (A : Mat2) : Form2 := (A.2.2.1, A.2.2.2 - A.1, -A.2.1)

/-- Inverse map `(t, (a, b, c)) ↦ [[(t - b)/2, -c], [a, (t + b)/2]]`. -/
def formToMat (t : Int) (Q : Form2) : Mat2 :=
  ((t - Q.2.1) / 2, -Q.2.2, Q.1, (t + Q.2.1) / 2)

/-- Gauss-reduced positive-definite binary quadratic form. -/
def IsReduced (Q : Form2) : Prop :=
  0 < Q.1 ∧ Q.1 ≤ Q.2.2 ∧ -Q.1 < Q.2.1 ∧ Q.2.1 ≤ Q.1 ∧ (Q.1 = Q.2.2 → 0 ≤ Q.2.1)

theorem main :
    -- 1. Latimer–MacDuffee / Gauss bijection & GL₂(ℤ)-equivariance
    ((∀ A : Mat2, formDisc (matToForm A) = mTr A * mTr A - 4 * mDet A) ∧
     (∀ A : Mat2, formToMat (mTr A) (matToForm A) = A) ∧
     (∀ (t d : Int) (Q : Form2), formDisc Q = t * t - 4 * d →
       mTr (formToMat t Q) = t ∧ mDet (formToMat t Q) = d ∧ matToForm (formToMat t Q) = Q) ∧
     (∀ U A : Mat2, IsGL2 U →
       let Q' := qAct (mInv U) (matToForm A)
       matToForm (mMul (mMul U A) (mInv U)) =
         (mDet U * Q'.1, mDet U * Q'.2.1, mDet U * Q'.2.2))) ∧
    -- 2. Gauss reduction theorem & finiteness bound 3a² ≤ -Δ
    ((∀ Q : Form2, 0 < Q.1 → formDisc Q < 0 →
       ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q) ∧
     (∀ Q : Form2, IsReduced Q → 3 * Q.1 * Q.1 ≤ -formDisc Q)) ∧
    -- 3. Class number 1 for f(X) = X² + 1 (Δ = -4)
    (∀ A : Mat2, mTr A = 0 → mDet A = 1 → GL2Conj A (0, -1, 1, 0)) ∧
    -- 4. Class number 2 for f(X) = X² + 5 (Δ = -20)
    ((∀ A : Mat2, mTr A = 0 → mDet A = 5 →
       GL2Conj A (0, -5, 1, 0) ∨ GL2Conj A (-1, -3, 2, 1)) ∧
     ¬ GL2Conj (0, -5, 1, 0) (-1, -3, 2, 1)) := by
  sorry

end OMA.S_mo_263970
