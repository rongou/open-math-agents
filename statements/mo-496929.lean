import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

/-!
# Integrating the Square of the First Chern Form on an Almost Complex 4-Manifold

This file formalizes the Chern-Weil form algebra and Atiyah-Patodi-Singer (APS) boundary
obstruction for `\int_M c_1(\nabla)^2` on a compact almost complex 4-manifold `(M, J, h, \nabla)`:

1. **Pointwise Chern-Weil identities for `u(2) -> so(4)`**:
   For any skew-Hermitian `2 x 2` curvature matrix `Omega in u(2)` (with entries in any
   commutative ring `A`, e.g. the even exterior algebra `Lambda^{even} T^* M`), its realification
   `Omega_R in so(4)` in the `g`-orthonormal frame `(s_1, i s_1, s_2, i s_2)` satisfies:
   - `c_2(Omega) = Pf(Omega_R)` (exact pointwise equality `c_2(\nabla) = e(\nabla)` of forms),
   - `2 * (c_1(Omega)^2 - 2 * c_2(Omega)) = -tr(Omega_R^2)` (and over any `Q`-algebra or field of
     char != 2, `c_1(Omega)^2 = p_1(Omega_R) + 2 * Pf(Omega_R)`).
2. **`U(2)` gauge invariance**:
   Under any unitary change of frame `U in U(2)` (`U^* U = U U^* = I_2`), the conjugate curvature
   `U Omega U^*` remains skew-Hermitian and leaves `c_1`, `c_2`, `Pf(Omega_R)`, and `-tr(Omega_R^2)`
   strictly invariant.
3. **APS boundary formula, gluing cancellation, and non-integrality obstruction**:
   Combining the pointwise identity `c_1^2 = p_1 + 2 e` with Chern-Gauss-Bonnet (`\int_M e = chi(M)`)
   and the Atiyah-Patodi-Singer signature theorem (`\int_M p_1 = 3 sigma(M) + 3 eta(\partial M)` for
   a product metric near `\partial M`) gives `\int_M c_1^2 = 3 sigma(M) + 2 chi(M) + 3 eta(\partial M)`.
   - When `\partial M` has an orientation-reversing isometry (`eta(\partial M) = 0`), `\int_M c_1^2`
     equals the topological integer `3 sigma(M) + 2 chi(M)`.
   - Gluing two manifolds along a common boundary with opposite orientations cancels `eta` and
     recovers the closed-manifold formula `3 (sigma_1 + sigma_2) + 2 (chi_1 + chi_2)`.
   - In general, `\int_M c_1(\nabla)^2` is NOT a topological invariant or even an integer: for a
     lens-space boundary `L(3, 1)` with `eta(L(3, 1)) = -2/9`, `3 sigma + 2 chi + 3 eta` is never
     an integer for any integers `sigma, chi`.
-/

namespace OMA.S_mo_496929

/-- Formal complexification `A[i]` of a commutative ring `A` (representing `Lambda^{even} T^* M tensor C`). -/
structure Cx (A : Type) where
  re : A
  im : A

/-- Addition in `A[i]`. -/
def cxAdd {A : Type} [Add A] (z w : Cx A) : Cx A :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Multiplication in `A[i]`. -/
def cxMul {A : Type} [CommRing A] (z w : Cx A) : Cx A :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Complex conjugation in `A[i]`. -/
def cxConj {A : Type} [Neg A] (z : Cx A) : Cx A :=
  ⟨z.re, -z.im⟩

/-- A `2 x 2` matrix over `A[i]`. -/
structure Mat2Cx (A : Type) where
  m00 : Cx A
  m01 : Cx A
  m10 : Cx A
  m11 : Cx A

/-- Identity `2 x 2` matrix over `A[i]`. -/
def mat2One {A : Type} [CommRing A] : Mat2Cx A :=
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

/-- Matrix multiplication of `2 x 2` matrices over `A[i]`. -/
def mat2Mul {A : Type} [CommRing A] (X Y : Mat2Cx A) : Mat2Cx A :=
  ⟨cxAdd (cxMul X.m00 Y.m00) (cxMul X.m01 Y.m10),
   cxAdd (cxMul X.m00 Y.m01) (cxMul X.m01 Y.m11),
   cxAdd (cxMul X.m10 Y.m00) (cxMul X.m11 Y.m10),
   cxAdd (cxMul X.m10 Y.m01) (cxMul X.m11 Y.m11)⟩

/-- Conjugate transpose `X^*` of a `2 x 2` matrix over `A[i]`. -/
def mat2Adj {A : Type} [Neg A] (X : Mat2Cx A) : Mat2Cx A :=
  ⟨cxConj X.m00, cxConj X.m10, cxConj X.m01, cxConj X.m11⟩

/-- Unitarity predicate `U^* U = I_2` and `U U^* = I_2`. -/
def IsUnitary2 {A : Type} [CommRing A] (U : Mat2Cx A) : Prop :=
  mat2Mul (mat2Adj U) U = mat2One ∧ mat2Mul U (mat2Adj U) = mat2One

/-- A skew-Hermitian `2 x 2` curvature matrix `Omega in u(2)` with entries in `A`:
`Omega = [[i a, c + i d], [-c + i d, i b]]`. -/
structure SkewHerm2 (A : Type) where
  a : A
  b : A
  c : A
  d : A

/-- Embed `Omega in u(2)` into `Mat2Cx A`. -/
def skewHerm2ToMat {A : Type} [CommRing A] (Ω : SkewHerm2 A) : Mat2Cx A :=
  ⟨⟨0, Ω.a⟩, ⟨Ω.c, Ω.d⟩, ⟨-Ω.c, Ω.d⟩, ⟨0, Ω.b⟩⟩

/-- Conjugate `Omega in u(2)` by a unitary frame change `U`, extracting the `u(2)` coordinates
of `U Omega U^*`. -/
def conjU2 {A : Type} [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A) : SkewHerm2 A :=
  let M := mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U)
  ⟨M.m00.im, M.m11.im, M.m01.re, M.m01.im⟩

/-- A `4 x 4` skew-symmetric curvature matrix `X in so(4)` with entries in `A`
(determined by its 6 strictly upper-triangular entries `x_{01}, x_{02}, x_{03}, x_{12}, x_{13}, x_{23}`). -/
structure SkewSym4 (A : Type) where
  x01 : A
  x02 : A
  x03 : A
  x12 : A
  x13 : A
  x23 : A

/-- Realification embedding `u(2) -> so(4)` in the `g`-orthonormal frame `(s_1, i s_1, s_2, i s_2)`. -/
def realifyU2 {A : Type} [Neg A] (Ω : SkewHerm2 A) : SkewSym4 A :=
  ⟨-Ω.a, Ω.c, -Ω.d, Ω.d, Ω.c, -Ω.b⟩

/-- Polynomial first Chern form `C_1(Omega) = i tr(Omega) = -(a + b)` (up to `(2 pi)^{-1}`). -/
def c1Form {A : Type} [CommRing A] (Ω : SkewHerm2 A) : A :=
  -(Ω.a + Ω.b)

/-- Polynomial second Chern form `C_2(Omega) = det(i Omega) = a b - c^2 - d^2` (up to `(2 pi)^{-2}`). -/
def c2Form {A : Type} [CommRing A] (Ω : SkewHerm2 A) : A :=
  Ω.a * Ω.b - Ω.c * Ω.c - Ω.d * Ω.d

/-- Pfaffian (Euler form) `Pf(X) = x_{01} x_{23} - x_{02} x_{13} + x_{03} x_{12}` on `so(4)`. -/
def pfaffian4 {A : Type} [CommRing A] (X : SkewSym4 A) : A :=
  X.x01 * X.x23 - X.x02 * X.x13 + X.x03 * X.x12

/-- `-tr(X^2) = 2 * sum_{j < k} x_{jk}^2` on `so(4)` (so `p_1(X) = -(1/2) tr(X^2)`). -/
def negTraceSq4 {A : Type} [CommRing A] (X : SkewSym4 A) : A :=
  2 * (X.x01 * X.x01 + X.x02 * X.x02 + X.x03 * X.x03 +
       X.x12 * X.x12 + X.x13 * X.x13 + X.x23 * X.x23)

/-- First Pontryagin form `p_1(X) = -(1/2) tr(X^2)` over a field `K` (or `Q`-algebra). -/
def p1Form {K : Type} [Field K] (X : SkewSym4 K) : K :=
  X.x01 * X.x01 + X.x02 * X.x02 + X.x03 * X.x03 +
  X.x12 * X.x12 + X.x13 * X.x13 + X.x23 * X.x23

/-- APS evaluation of `\int_M c_1^2` from `I(e) = chi` and `I(p_1) = 3 sigma + 3 eta`. -/
def apsC1Sq (σ χ : ℤ) (η : ℚ) : ℚ :=
  3 * (σ : ℚ) + 2 * (χ : ℚ) + 3 * η

/-- Main theorem establishing:
1. Exact pointwise Chern-Weil identities `c_2(Omega) = Pf(Omega_R)` and
   `2 * (c_1(Omega)^2 - 2 * c_2(Omega)) = -tr(Omega_R^2)` over any commutative ring `A`, and
   `c_1(Omega)^2 = p_1(Omega_R) + 2 * Pf(Omega_R)` over any field `K` with `char K != 2`.
2. `U(2)` gauge invariance of `c_1`, `c_2`, `Pf o realifyU2`, and `-tr(·^2) o realifyU2`,
   together with skew-Hermiticity preservation `skewHerm2ToMat (conjU2 U Omega) = U Omega U^*`.
3. APS boundary formula consequences:
   - for symmetric boundary (`eta = -eta`), `apsC1Sq sigma chi eta = 3 sigma + 2 chi`;
   - gluing along a common boundary with opposite orientations (`eta_1 + eta_2 = 0`) cancels `eta`;
   - for lens-space boundary `L(3, 1)` (`eta = -2/9`), `apsC1Sq sigma chi (-2/9)` is never an integer
     for any `sigma, chi : Z`, showing `\int_M c_1(\nabla)^2` is not a topological integer invariant. -/
theorem main :
    (∀ (A : Type) [CommRing A] (Ω : SkewHerm2 A),
      c2Form Ω = pfaffian4 (realifyU2 Ω) ∧
      2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) = negTraceSq4 (realifyU2 Ω)) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ Ω : SkewHerm2 K,
      c1Form Ω * c1Form Ω = p1Form (realifyU2 Ω) + 2 * pfaffian4 (realifyU2 Ω)) ∧
    (∀ (A : Type) [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A),
      IsUnitary2 U →
      skewHerm2ToMat (conjU2 U Ω) = mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U) ∧
      c1Form (conjU2 U Ω) = c1Form Ω ∧
      c2Form (conjU2 U Ω) = c2Form Ω ∧
      pfaffian4 (realifyU2 (conjU2 U Ω)) = pfaffian4 (realifyU2 Ω) ∧
      negTraceSq4 (realifyU2 (conjU2 U Ω)) = negTraceSq4 (realifyU2 Ω)) ∧
    ((∀ (σ χ : ℤ) (η : ℚ), η = -η → apsC1Sq σ χ η = ((3 * σ + 2 * χ : ℤ) : ℚ)) ∧
     (∀ (σ₁ σ₂ χ₁ χ₂ : ℤ) (η₁ η₂ : ℚ), η₁ + η₂ = 0 →
       apsC1Sq σ₁ χ₁ η₁ + apsC1Sq σ₂ χ₂ η₂ = ((3 * (σ₁ + σ₂) + 2 * (χ₁ + χ₂) : ℤ) : ℚ)) ∧
     (∀ (σ χ n : ℤ), apsC1Sq σ χ (-2 / 9 : ℚ) ≠ (n : ℚ))) := by
  sorry

end OMA.S_mo_496929
