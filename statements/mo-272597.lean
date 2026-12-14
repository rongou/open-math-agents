import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul

namespace OMA.S_mo_272597

/-- An invertible complex n x n matrix representing an element of GL(n, C). -/
structure GLMat (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) ℂ
  inv : Matrix (Fin n) (Fin n) ℂ
  mul_inv : mat * inv = 1
  inv_mul : inv * mat = 1

/-- Entrywise complex conjugation of a complex matrix. -/
def conjMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (starRingEnd ℂ) (M i j)

/-- Conjugate transpose `M^H` of a complex matrix. -/
def conjTransposeMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (conjMat M).transpose

/-- The four fundamental actions of GL(n, C) on C^n:
standard `V`, dual `V^*`, conjugate `Vbar`, and conjugate dual `Vbar^*`. -/
def stdAct {n : ℕ} (g : GLMat n) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, g.mat i j * v j

def dualAct {n : ℕ} (g : GLMat n) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, g.inv.transpose i j * v j

def conjAct {n : ℕ} (g : GLMat n) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, conjMat g.mat i j * v j

def conjDualAct {n : ℕ} (g : GLMat n) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, (conjMat g.inv).transpose i j * v j

/-- Mixed tensor space `V^{otimes p} otimes (V^*)^{otimes q} otimes Vbar^{otimes r} otimes (Vbar^*)^{otimes s}`. -/
abbrev MixedTensor (n p q r s : ℕ) : Type :=
  (Fin p → Fin n) → (Fin q → Fin n) → (Fin r → Fin n) → (Fin s → Fin n) → ℂ

/-- The canonical action of GL(n, C) on `MixedTensor n p q r s`. -/
def mixedAct {n p q r s : ℕ} (g : GLMat n) (T : MixedTensor n p q r s) : MixedTensor n p q r s :=
  fun ip iq ir is_ =>
    ∑ jp : Fin p → Fin n, ∑ jq : Fin q → Fin n, ∑ jr : Fin r → Fin n, ∑ js : Fin s → Fin n,
      (∏ a : Fin p, g.mat (ip a) (jp a)) *
      (∏ b : Fin q, g.inv.transpose (iq b) (jq b)) *
      (∏ c : Fin r, conjMat g.mat (ir c) (jr c)) *
      (∏ d : Fin s, (conjMat g.inv).transpose (is_ d) (js d)) *
      T jp jq jr js

/-- A C-linear GL(n, C)-equivariant map from a C^n representation to `MixedTensor n p q r s`. -/
def IsEquivMap {n p q r s : ℕ} (act : GLMat n → (Fin n → ℂ) → (Fin n → ℂ))
    (f : (Fin n → ℂ) → MixedTensor n p q r s) : Prop :=
  (∀ (c : ℂ) (v : Fin n → ℂ) ip iq ir is_,
    f (fun i => c * v i) ip iq ir is_ = c * f v ip iq ir is_) ∧
  (∀ (g : GLMat n) (v : Fin n → ℂ) ip iq ir is_,
    f (act g v) ip iq ir is_ = mixedAct g (f v) ip iq ir is_)

/-- Scalar matrix `z * I_n` in GL(n, C) for `z != 0`. -/
noncomputable def scalarGL (n : ℕ) (z : ℂ) (hz : z ≠ 0) : GLMat n where
  mat := z • (1 : Matrix (Fin n) (Fin n) ℂ)
  inv := z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
  mul_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, mul_one]
  inv_mul := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul, mul_one]

/-- Commutator `[A, B] = A * B - B * A` in `gl(n, C)`. -/
def lieBracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * B - B * A

/-- Elements `X otimes 1 + Y otimes i` of the complexification `gl(n, C) otimes_R C`. -/
abbrev ComplexifiedGL (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ

/-- C-scalar multiplication on `gl(n, C) otimes_R C` by `w = u + i v`. -/
def cpxSmul {n : ℕ} (w : ℂ) (P : ComplexifiedGL n) : ComplexifiedGL n :=
  ((w.re : ℂ) • P.1 - (w.im : ℂ) • P.2, (w.im : ℂ) • P.1 + (w.re : ℂ) • P.2)

/-- C-bilinear Lie bracket on `gl(n, C) otimes_R C`. -/
def cpxBracket {n : ℕ} (P Q : ComplexifiedGL n) : ComplexifiedGL n :=
  (lieBracket P.1 Q.1 - lieBracket P.2 Q.2, lieBracket P.1 Q.2 + lieBracket P.2 Q.1)

/-- Canonical splitting map `gl(n, C) otimes_R C -> gl(n, C) x gl(n, C)`. -/
def cpxSplit {n : ℕ} (P : ComplexifiedGL n) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (P.1 + Complex.I • P.2, conjMat P.1 + Complex.I • conjMat P.2)

theorem main :
    -- 1. All four building blocks V, V^*, Vbar, Vbar^* are strictly indispensable for GL(n, C)
    (∀ (n : ℕ), 0 < n →
      (∀ (p q s : ℕ) (f : (Fin n → ℂ) → MixedTensor n p q 0 s),
        IsEquivMap conjAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0) ∧
      (∀ (p q r : ℕ) (f : (Fin n → ℂ) → MixedTensor n p q r 0),
        IsEquivMap conjDualAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0) ∧
      (∀ (p r s : ℕ) (f : (Fin n → ℂ) → MixedTensor n p 0 r s),
        IsEquivMap dualAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0) ∧
      (∀ (q r s : ℕ) (f : (Fin n → ℂ) → MixedTensor n 0 q r s),
        IsEquivMap stdAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0)) ∧
    -- 2. Central bidegree character z^a * conj(z)^b uniquely determines (a, b) in Z x Z,
    --    and every bidegree is realized by MixedTensor n p q r s
    ((∀ (a b : ℤ), (∀ z : ℂ, z ≠ 0 → z ^ a * (starRingEnd ℂ z) ^ b = 1) → a = 0 ∧ b = 0) ∧
     (∀ (n : ℕ) (a b : ℤ), ∃ p q r s : ℕ, (p : ℤ) - (q : ℤ) = a ∧ (r : ℤ) - (s : ℤ) = b ∧
       ∀ (z : ℂ) (hz : z ≠ 0) (T : MixedTensor n p q r s) ip iq ir is_,
         mixedAct (scalarGL n z hz) T ip iq ir is_ =
           z ^ a * (starRingEnd ℂ z) ^ b * T ip iq ir is_)) ∧
    -- 3. Explicit C-Lie algebra isomorphism gl(n, C) otimes_R C ~= gl(n, C) x gl(n, C)
    (∀ n : ℕ,
      (∀ (w : ℂ) (P : ComplexifiedGL n),
        cpxSplit (cpxSmul w P) = (w • (cpxSplit P).1, w • (cpxSplit P).2)) ∧
      (∀ P Q : ComplexifiedGL n,
        cpxSplit (cpxBracket P Q) =
          (lieBracket (cpxSplit P).1 (cpxSplit Q).1,
           lieBracket (cpxSplit P).2 (cpxSplit Q).2)) ∧
      Function.Bijective (@cpxSplit n)) ∧
    -- 4. Collapse on U(n) (Vbar = V^*, Vbar^* = V) and O(n, R) (all four coincide)
    (∀ (n : ℕ) (g : GLMat n),
      (conjTransposeMat g.mat = g.inv →
        (∀ v, conjAct g v = dualAct g v) ∧
        (∀ v, conjDualAct g v = stdAct g v)) ∧
      (conjMat g.mat = g.mat → g.mat.transpose = g.inv →
        (∀ v, dualAct g v = stdAct g v) ∧
        (∀ v, conjAct g v = stdAct g v) ∧
        (∀ v, conjDualAct g v = stdAct g v))) := by
  sorry

end OMA.S_mo_272597
