import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Frobenius

/-!
# Classification of Reducible 2-Dimensional Mod-p Galois Representations via Etale Phi-Modules (mo-165115)

Over a field `E` of prime characteristic `p` with Frobenius endomorphism `φ(a) = a^p`,
a reducible 2-dimensional mod-`p` Galois representation (normalized by a twist so that
one 1-dimensional constituent is trivial) corresponds via Fontaine's equivalence to a
rank-2 etale `φ`-module represented by an upper-triangular matrix
`redMat x y = [[x, y], [0, 1]]` with `x ≠ 0`.

Two matrices `X, Y ∈ GL_2(E)` define isomorphic etale `φ`-modules iff there exists
`A ∈ GL_2(E)` with `A * X * φ(A)^(-1) = Y` (equivalently `X = A * Y * φ(A)^(-1)`).

## Main Results (`main`)
1. **Unipotent gauge formula and twisted Artin-Schreier classification**:
   `unipMat a * redMat x y * φ(unipMat a)^(-1) = redMat x (y - a^p * x + a)`;
   the twisted Artin-Schreier map `twistedAS p x a = a - x * a^p` is additive and
   `F_p`-linear; and `UnipEquiv p x y y' ↔ ∃ a, y' - y = twistedAS p x a` (reducing to
   classical Artin-Schreier theory at `x = 1`).
2. **Full `GL_2(E)` classification**:
   For all `x, x' ≠ 0`, `GL2Equiv p x y x' y'` holds iff `BorelEquiv p x y x' y'` holds,
   iff there exist `u ≠ 0`, `v ≠ 0` with `v^p = v`, and `a ∈ E` such that
   `x' * u^p = u * x` (Kummer character class `[x] ∈ E^× / (E^×)^(p-1)`) and
   `v * y' = u * y + twistedAS p x' a` (projective class in `{0} ∪ P_{F_p}(E / im(twistedAS p x'))`).
3. **Splitting criterion and upper-triangular rigidity**:
   `redMat x y` splits in `GL_2(E)` iff `y ∈ im(twistedAS p x)`; moreover, if `redMat x y`
   is not `GL_2(E)`-equivalent to the trivial module `redMat 1 0`, then every `GL_2(E)`
   isomorphism from `redMat x y` to any `redMat x' y'` is necessarily upper-triangular (`A.c = 0`).
4. **Explicit complete classification over any prime field `F_p` (`∀ a, a^p = a`)**:
   `redMat 1 1` is non-split; every `redMat 1 y` (`y ≠ 0`) is equivalent to `redMat 1 1`;
   every `redMat x y` (`x ≠ 0, x ≠ 1`) splits; and the split modules `redMat x 0` (`x ≠ 0`)
   together with `redMat 1 1` form a complete irredundant set of representatives.
-/

namespace OMA.S_mo_165115

/-- Concrete `2 × 2` matrices over a field `E`. -/
structure Mat2 (E : Type*) where
  a : E
  b : E
  c : E
  d : E

/-- Matrix multiplication for `2 × 2` matrices. -/
def Mat2.mul {E : Type*} [Field E] (A B : Mat2 E) : Mat2 E :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

/-- Determinant of a `2 × 2` matrix. -/
def Mat2.det {E : Type*} [Field E] (A : Mat2 E) : E :=
  A.a * A.d - A.b * A.c

/-- Inverse of a `2 × 2` matrix (valid whenever `A.det ≠ 0`). -/
def Mat2.inv {E : Type*} [Field E] (A : Mat2 E) : Mat2 E :=
  let Δ := A.det
  ⟨A.d / Δ, -A.b / Δ, -A.c / Δ, A.a / Δ⟩

/-- Entrywise Frobenius map `φ(A)` raising each entry to the `p`-th power. -/
def Mat2.frob {E : Type*} [Field E] (p : ℕ) (A : Mat2 E) : Mat2 E :=
  ⟨A.a ^ p, A.b ^ p, A.c ^ p, A.d ^ p⟩

/-- Upper-triangular reducible rank-2 etale `φ`-module matrix `[[x, y], [0, 1]]`. -/
def redMat {E : Type*} [Field E] (x y : E) : Mat2 E :=
  ⟨x, y, 0, 1⟩

/-- Unipotent gauge matrix `[[1, a], [0, 1]]`. -/
def unipMat {E : Type*} [Field E] (a : E) : Mat2 E :=
  ⟨1, a, 0, 1⟩

/-- Upper-triangular Borel gauge matrix `[[u, a], [0, v]]`. -/
def borelMat {E : Type*} [Field E] (u v a : E) : Mat2 E :=
  ⟨u, a, 0, v⟩

/-- Twisted Artin-Schreier operator `a ↦ a - x * a^p`. -/
def twistedAS {E : Type*} [Field E] (p : ℕ) (x a : E) : E :=
  a - x * a ^ p

/-- Elements of the prime subfield `F_p ⊆ E` fixed by Frobenius `a^p = a`. -/
def IsFrobFixed {E : Type*} [Field E] (p : ℕ) (v : E) : Prop :=
  v ^ p = v

/-- Unipotent equivalence of two rank-2 extensions with the same diagonal character `x`. -/
def UnipEquiv {E : Type*} [Field E] (p : ℕ) (x y y' : E) : Prop :=
  ∃ a : E, Mat2.mul (Mat2.mul (unipMat a) (redMat x y)) (Mat2.inv (Mat2.frob p (unipMat a))) =
    redMat x y'

/-- Upper-triangular (Borel) `φ`-module equivalence of two reducible matrices. -/
def BorelEquiv {E : Type*} [Field E] (p : ℕ) (x y x' y' : E) : Prop :=
  ∃ u v a : E, u ≠ 0 ∧ v ≠ 0 ∧
    Mat2.mul (Mat2.mul (borelMat u v a) (redMat x y)) (Mat2.inv (Mat2.frob p (borelMat u v a))) =
      redMat x' y'

/-- Full `GL_2(E)` etale `φ`-module equivalence of two reducible matrices. -/
def GL2Equiv {E : Type*} [Field E] (p : ℕ) (x y x' y' : E) : Prop :=
  ∃ A : Mat2 E, A.det ≠ 0 ∧
    Mat2.mul (Mat2.mul A (redMat x y)) (Mat2.inv (Mat2.frob p A)) = redMat x' y'

theorem main :
    ∀ (E : Type*) [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p],
      ((∀ x y a : E,
          Mat2.mul (Mat2.mul (unipMat a) (redMat x y)) (Mat2.inv (Mat2.frob p (unipMat a))) =
            redMat x (y - a ^ p * x + a)) ∧
        (∀ x a b : E, twistedAS p x (a + b) = twistedAS p x a + twistedAS p x b) ∧
        (∀ x c a : E, IsFrobFixed p c → twistedAS p x (c * a) = c * twistedAS p x a) ∧
        (∀ x y y' : E, UnipEquiv p x y y' ↔ ∃ a : E, y' - y = twistedAS p x a)) ∧
      (∀ x x' y y' : E, x ≠ 0 → x' ≠ 0 →
        (GL2Equiv p x y x' y' ↔ BorelEquiv p x y x' y') ∧
        (GL2Equiv p x y x' y' ↔
          ∃ u v a : E, u ≠ 0 ∧ v ≠ 0 ∧ IsFrobFixed p v ∧
            x' * u ^ p = u * x ∧ v * y' = u * y + twistedAS p x' a)) ∧
      (∀ x y : E, x ≠ 0 →
        (GL2Equiv p x y x 0 ↔ ∃ a : E, y = twistedAS p x a) ∧
        (¬ GL2Equiv p x y 1 0 → ∀ x' y' : E, x' ≠ 0 → ∀ A : Mat2 E, A.det ≠ 0 →
          Mat2.mul (Mat2.mul A (redMat x y)) (Mat2.inv (Mat2.frob p A)) = redMat x' y' →
          A.c = 0)) ∧
      ((∀ a : E, IsFrobFixed p a) →
        ¬ GL2Equiv p (1 : E) 1 1 0 ∧
        (∀ y : E, y ≠ 0 → GL2Equiv p (1 : E) y 1 1) ∧
        (∀ x y : E, x ≠ 0 → x ≠ 1 → GL2Equiv p x y x 0) ∧
        (∀ x x' : E, x ≠ 0 → x' ≠ 0 → (GL2Equiv p x 0 x' 0 ↔ x = x')) ∧
        (∀ x y : E, x ≠ 0 → GL2Equiv p x y x 0 ∨ (x = 1 ∧ GL2Equiv p x y 1 1))) := by
  sorry

end OMA.S_mo_165115
