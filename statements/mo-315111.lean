import Mathlib.Tactic.Ring

namespace OMA.S_mo_315111

/-- Cohomology dimensions `(h⁰, h¹, h²)` of a line bundle `O_E(d)` on an elliptic curve `E`
(`g = 1`) for `d ≥ 1`: by Serre duality `h¹ = h⁰(O_E(-d)) = 0` and by Riemann–Roch `h⁰ = d`. -/
def ellipticCohom (d : ℕ) : ℕ × ℕ :=
  (d, 0)

/-- Künneth formula on `E × E` for the product line bundle `p₁* O_E(m) ⊗ p₂* O_E(n)`
(`D_{m,n} = m ({a} × E) + n (E × {b})`), returning `(h⁰, h¹, h²)`. -/
def kunnethProduct (m n : ℕ) : ℕ × ℕ × ℕ :=
  let (a0, a1) := ellipticCohom m
  let (b0, b1) := ellipticCohom n
  (a0 * b0, a0 * b1 + a1 * b0, a1 * b1)

/-- Self-intersection `D_{m,n}²` of `m F₁ + n F₂` on `E × E` (`F₁² = F₂² = 0, F₁ · F₂ = 1`). -/
def productSelfInter (m n : ℕ) : ℤ :=
  2 * (m : ℤ) * (n : ℤ)

/-- Euler characteristic `χ(E × E, O(D_{m,n})) = h⁰ - h¹ + h²`. -/
def eulerChar (h : ℕ × ℕ × ℕ) : ℤ :=
  (h.1 : ℤ) - (h.2.1 : ℤ) + (h.2.2 : ℤ)

/-- Quadratic imaginary integer ring `O = ℤ[√-5]`, represented as `re + im · √-5`. -/
structure ZSqrtNeg5 where
  re : ℤ
  im : ℤ
  deriving DecidableEq

/-- Addition in `ℤ[√-5]`. -/
def zAdd (x y : ZSqrtNeg5) : ZSqrtNeg5 :=
  ⟨x.re + y.re, x.im + y.im⟩

/-- Negation in `ℤ[√-5]`. -/
def zNeg (x : ZSqrtNeg5) : ZSqrtNeg5 :=
  ⟨-x.re, -x.im⟩

/-- Multiplication in `ℤ[√-5]` (`(√-5)² = -5`). -/
def zMul (x y : ZSqrtNeg5) : ZSqrtNeg5 :=
  ⟨x.re * y.re - 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Complex conjugation `x₁ + x₂ √-5 ↦ x₁ - x₂ √-5` on `ℤ[√-5]`. -/
def zConj (x : ZSqrtNeg5) : ZSqrtNeg5 :=
  ⟨x.re, -x.im⟩

/-- Norm `N(x₁ + x₂ √-5) = x₁² + 5 x₂²`. -/
def zNorm (x : ZSqrtNeg5) : ℤ :=
  x.re ^ 2 + 5 * x.im ^ 2

/-- `2 × 2` Hermitian matrix `[[a, β], [β̄, c]]` over `ℤ[√-5]`, parameterizing the
Néron–Severi group `NS(E × E)` for the CM elliptic curve `E = ℂ / ℤ[√-5]`. -/
structure Herm2 where
  a : ℤ
  beta : ZSqrtNeg5
  c : ℤ

/-- `2 × 2` matrix over `ℤ[√-5]`, representing an endomorphism `g ∈ End(E × E) ≅ M₂(ℤ[√-5])`. -/
structure Mat2 where
  m11 : ZSqrtNeg5
  m12 : ZSqrtNeg5
  m21 : ZSqrtNeg5
  m22 : ZSqrtNeg5

/-- Determinant `det(H) = a c - N(β)` of a `2 × 2` Hermitian matrix `H`
(giving self-intersection `H² = 2 det(H)` and `h⁰ = det(H)` for ample `H`). -/
def hermDet (H : Herm2) : ℤ :=
  H.a * H.c - zNorm H.beta

/-- Hermitian quadratic form `Q_H(x, y) = a N(x) + 2 Re(β x̄ y) + c N(y) ∈ ℤ`
for `(x, y) ∈ ℤ[√-5]²` (the integer value `v* H v`). -/
def hermEval (H : Herm2) (x y : ZSqrtNeg5) : ℤ :=
  H.a * zNorm x + 2 * (zMul (zMul H.beta (zConj x)) y).re + H.c * zNorm y

/-- Action of `g ∈ M₂(ℤ[√-5])` on a column vector `(x, y) ∈ ℤ[√-5]²`. -/
def matAct (g : Mat2) (x y : ZSqrtNeg5) : ZSqrtNeg5 × ZSqrtNeg5 :=
  (zAdd (zMul g.m11 x) (zMul g.m12 y), zAdd (zMul g.m21 x) (zMul g.m22 y))

/-- Pullback (congruence) `g* H g` of a Hermitian polarization `H ∈ NS(E × E)` along
an endomorphism `g ∈ End(E × E) ≅ M₂(ℤ[√-5])`. -/
def hermPullback (g : Mat2) (H : Herm2) : Herm2 :=
  let a' := hermEval H g.m11 g.m21
  let c' := hermEval H g.m12 g.m22
  let t1 := zMul (⟨H.a, 0⟩) (zMul (zConj g.m11) g.m12)
  let t2 := zMul H.beta (zMul (zConj g.m11) g.m22)
  let t3 := zMul (zConj H.beta) (zMul (zConj g.m21) g.m12)
  let t4 := zMul (⟨H.c, 0⟩) (zMul (zConj g.m21) g.m22)
  ⟨a', zAdd (zAdd t1 t2) (zAdd t3 t4), c'⟩

/-- Determinant `m₁₁ m₂₂ - m₁₂ m₂₁ ∈ ℤ[√-5]` of `g ∈ M₂(ℤ[√-5])`. -/
def matDet (g : Mat2) : ZSqrtNeg5 :=
  zAdd (zMul g.m11 g.m22) (zNeg (zMul g.m12 g.m21))

/-- Product principal polarization `H_D = [[1, 0], [0, 1]]` corresponding to
`D = {a} × E + E × {b}` on `E × E`. -/
def prodPol : Herm2 :=
  ⟨1, ⟨0, 0⟩, 1⟩

/-- Hayashida–Nishi irreducible genus-2 principal polarization `H_C = [[2, √-5], [-√-5, 3]]`
on `E × E` for `E = ℂ / ℤ[√-5]`. -/
def irredPol : Herm2 :=
  ⟨2, ⟨0, 1⟩, 3⟩

/-- Polarization of the Jacobian in Torelli's theorem on `E × E` (`mo-315111`).

1. **Question 1 (`h⁰(E × E, O(D)) = 1`)**: By the Künneth formula and Riemann–Roch on `E`,
   for `D_{m,n} = m ({a} × E) + n (E × {b})` (`m, n ≥ 1`), `h⁰ = m n`, `h¹ = h² = 0`,
   matching abelian-surface Riemann–Roch `χ(D_{m,n}) = D_{m,n}² / 2 = m n`. Thus `D_{m,n}`
   is a principal polarization (`h⁰ = 1`, `D_{m,n}² = 2`) iff `m = 1 ∧ n = 1`; in particular
   `D = {a} × E + E × {b}` has `h⁰(D) = 1`, `h¹(D) = h²(D) = 0`, and `D² = 2`.
2. **Question 2 (Why `(E × E, [C]) ≇ (E × E, [D])` as PPAVs — Congruence & Explicit
   CM Realization)**:
   - Pullback along any `g ∈ End(E × E) ≅ M₂(ℤ[√-5])` satisfies `Q_{g* H g}(v) = Q_H(g v)`
     and `det(g* H g) = N(det g) · det(H)`.
   - The product polarization `H_D = I₂` is positive definite with `det(H_D) = 1`
     (`H_D² = 2`, principal) and represents `1` (`Q_{H_D}(1, 0) = 1`, reflecting the
     reducible theta divisor `D = {a} × E + E × {b}`).
   - The Hayashida–Nishi polarization `H_C = [[2, √-5], [-√-5, 3]]` on `E × E`
     (`E = ℂ / ℤ[√-5]`) is positive definite with `det(H_C) = 1` (`H_C² = 2`, principal),
     yet NEVER represents `1` (`∀ x y ∈ ℤ[√-5], Q_{H_C}(x, y) ≠ 1`, so its unique theta
     divisor `C` cannot split as two elliptic curves).
   - Consequently, there is NO `g ∈ M₂(ℤ[√-5])` with `g* H_C g = H_D`: `(E × E, H_C)` and
     `(E × E, H_D)` are non-isomorphic as principally polarized abelian varieties despite
     having the exact same underlying abelian surface `E × E`. -/
theorem main :
    -- 1. Question 1: Künneth formula & abelian-surface Riemann-Roch for D_{m,n} and D = D_{1,1}
    ((∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        kunnethProduct m n = (m * n, 0, 0) ∧
        2 * eulerChar (kunnethProduct m n) = productSelfInter m n ∧
        ((kunnethProduct m n).1 = 1 ↔ m = 1 ∧ n = 1) ∧
        (productSelfInter m n = 2 ↔ m = 1 ∧ n = 1)) ∧
     (kunnethProduct 1 1 = (1, 0, 0) ∧ productSelfInter 1 1 = 2)) ∧
    -- 2. Pullback functoriality Q_{g* H g}(v) = Q_H(g v) and det(g* H g) = N(det g) * det(H)
    ((∀ (g : Mat2) (H : Herm2) (x y : ZSqrtNeg5),
        hermEval (hermPullback g H) x y = hermEval H (matAct g x y).1 (matAct g x y).2) ∧
     (∀ (g : Mat2) (H : Herm2),
        hermDet (hermPullback g H) = zNorm (matDet g) * hermDet H)) ∧
    -- 3. Product polarization H_D vs Hayashida-Nishi irreducible polarization H_C on E x E
    (hermDet prodPol = 1 ∧
     (∀ x y : ZSqrtNeg5, 0 ≤ hermEval prodPol x y ∧
       (hermEval prodPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩)) ∧
     hermEval prodPol ⟨1, 0⟩ ⟨0, 0⟩ = 1 ∧
     hermDet irredPol = 1 ∧
     (∀ x y : ZSqrtNeg5, 0 ≤ hermEval irredPol x y ∧
       (hermEval irredPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩)) ∧
     (∀ x y : ZSqrtNeg5, hermEval irredPol x y ≠ 1) ∧
     (¬ ∃ g : Mat2, hermPullback g irredPol = prodPol)) := by
  sorry

end OMA.S_mo_315111
