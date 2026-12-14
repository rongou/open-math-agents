import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Unusual skein relation in HOMFLY polynomial (MathOverflow 361586)

For the HOMFLY-PT polynomial $P(L) \in \mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$ defined by
$P(U_1) = 1$ and the skein relation
$$l\, P(L_+) + l^{-1}\, P(L_-) + m\, P(L_0) = 0,$$
any two oriented links $L_1, L_2$ with the same number of components satisfy
$$(l^4 + 2l^2 + 1 - l^2 m^2) \mid (P(L_1) - P(L_2))$$
in $\mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. In particular, every crossing-change difference
$P(L_+) - P(L_-)$ is divisible by $l^4 + 2l^2 + 1 - l^2 m^2$.

This holds because evaluating $m \mapsto l + l^{-1}$ sends $P(L)$ to $(-1)^{c(L)-1}$,
evaluating $m \mapsto -(l + l^{-1})$ sends $P(L)$ to $1$, and $P(L)$ has pure $m$-parity
matching $c(L) - 1 \pmod 2$. Over $\mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$, a Laurent polynomial
of pure $m$-parity vanishes at $m = l + l^{-1}$ if and only if it is divisible by
$l^4 + 2l^2 + 1 - l^2 m^2 = -l^2 (m^2 - (l + l^{-1})^2)$.
-/

namespace OMA.S_mo_361586

/-- The univariate Laurent polynomial ring $\mathbb{Z}[l^{\pm 1}]$. -/
abbrev LPoly : Type := LaurentPolynomial ℤ

/-- The bivariate Laurent polynomial ring $\mathbb{Z}[l^{\pm 1}][m^{\pm 1}]$. -/
abbrev HomflyRing : Type := LaurentPolynomial LPoly

/-- The element $l + l^{-1} \in \mathbb{Z}[l^{\pm 1}]$. -/
noncomputable def lAddInv : LPoly :=
  LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)

/-- The localization $\mathbb{Z}[l^{\pm 1}][(l + l^{-1})^{-1}]$, where $m \mapsto \pm(l + l^{-1})$
extends to an algebra homomorphism on $\mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
abbrev EvalRing : Type := Localization.Away lAddInv

/-- Evaluation homomorphism $m \mapsto l + l^{-1}$ on $\mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
noncomputable def evalPlus : HomflyRing →ₐ[LPoly] EvalRing :=
  AddMonoidAlgebra.lift LPoly EvalRing ℤ
    ((Units.coeHom EvalRing).comp
      (zpowersHom EvalRingˣ (IsLocalization.Away.algebraMap_isUnit (S := EvalRing) lAddInv).unit))

/-- Evaluation homomorphism $m \mapsto -(l + l^{-1})$ on $\mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
noncomputable def evalMinus : HomflyRing →ₐ[LPoly] EvalRing :=
  AddMonoidAlgebra.lift LPoly EvalRing ℤ
    ((Units.coeHom EvalRing).comp
      (zpowersHom EvalRingˣ (-(IsLocalization.Away.algebraMap_isUnit (S := EvalRing) lAddInv).unit)))

/-- The variable $l \in \mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
noncomputable def varL : HomflyRing := LaurentPolynomial.C (LaurentPolynomial.T 1)

/-- The variable $l^{-1} \in \mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
noncomputable def varLinv : HomflyRing := LaurentPolynomial.C (LaurentPolynomial.T (-1))

/-- The variable $m \in \mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
noncomputable def varM : HomflyRing := LaurentPolynomial.T 1

/-- The variable $m^{-1} \in \mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
noncomputable def varMinv : HomflyRing := LaurentPolynomial.T (-1)

/-- The universal skein-difference factor $l^4 + 2l^2 + 1 - l^2 m^2 \in \mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$. -/
noncomputable def deltaFactor : HomflyRing :=
  LaurentPolynomial.C (LaurentPolynomial.T 4 + 2 * LaurentPolynomial.T 2 + 1) -
    LaurentPolynomial.C (LaurentPolynomial.T 2) * LaurentPolynomial.T 2

/-- Pure $m$-parity: every nonzero $m^k$ coefficient of $f$ has $k \equiv p \pmod 2$. -/
def HasMParity (f : HomflyRing) (p : ℕ) : Prop :=
  ∀ k : ℤ, f.coeff k ≠ 0 → Even (k - (p : ℤ))

/-- Inductive skein resolution trees for oriented links with $n + 1$ components. -/
inductive SkeinLink : ℕ → Type where
  /-- The $(n + 1)$-component unlink $U_{n+1}$. -/
  | unlink (n : ℕ) : SkeinLink n
  /-- Positive crossing whose smoothing splits one component into two ($c(L_0) = c(L_+) + 1$). -/
  | posSplit {n : ℕ} (L_neg : SkeinLink n) (L_zero : SkeinLink (n + 1)) : SkeinLink n
  /-- Positive crossing whose smoothing merges two components into one ($c(L_0) = c(L_+) - 1$). -/
  | posMerge {n : ℕ} (L_neg : SkeinLink (n + 1)) (L_zero : SkeinLink n) : SkeinLink (n + 1)
  /-- Negative crossing whose smoothing splits one component into two ($c(L_0) = c(L_-) + 1$). -/
  | negSplit {n : ℕ} (L_pos : SkeinLink n) (L_zero : SkeinLink (n + 1)) : SkeinLink n
  /-- Negative crossing whose smoothing merges two components into one ($c(L_0) = c(L_-) - 1$). -/
  | negMerge {n : ℕ} (L_pos : SkeinLink (n + 1)) (L_zero : SkeinLink n) : SkeinLink (n + 1)
  /-- Disjoint (split) union $L_1 \sqcup L_2$ with $(n_1 + 1) + (n_2 + 1)$ components. -/
  | splitUnion {n₁ n₂ : ℕ} (L₁ : SkeinLink n₁) (L₂ : SkeinLink n₂) : SkeinLink (n₁ + n₂ + 1)
  /-- Connected sum $L_1 \# L_2$ with $(n_1 + 1) + (n_2 + 1) - 1$ components. -/
  | connSum {n₁ n₂ : ℕ} (L₁ : SkeinLink n₁) (L₂ : SkeinLink n₂) : SkeinLink (n₁ + n₂)

/-- The HOMFLY-PT polynomial $P(L) \in \mathbb{Z}[l^{\pm 1}, m^{\pm 1}]$ evaluated recursively
along a skein resolution tree. -/
noncomputable def homfly : {n : ℕ} → SkeinLink n → HomflyRing
  | _, .unlink n => (-(LaurentPolynomial.C lAddInv) * varMinv) ^ n
  | _, .posSplit L_neg L_zero =>
      -(varLinv ^ 2) * homfly L_neg - varLinv * varM * homfly L_zero
  | _, .posMerge L_neg L_zero =>
      -(varLinv ^ 2) * homfly L_neg - varLinv * varM * homfly L_zero
  | _, .negSplit L_pos L_zero =>
      -(varL ^ 2) * homfly L_pos - varL * varM * homfly L_zero
  | _, .negMerge L_pos L_zero =>
      -(varL ^ 2) * homfly L_pos - varL * varM * homfly L_zero
  | _, .splitUnion L₁ L₂ =>
      -(LaurentPolynomial.C lAddInv) * varMinv * homfly L₁ * homfly L₂
  | _, .connSum L₁ L₂ =>
      homfly L₁ * homfly L₂

/-- Positive Hopf link $H_+$ (2 components). -/
def hopfPos : SkeinLink 1 := .posMerge (.unlink 1) (.unlink 0)

/-- Negative Hopf link $H_-$ (2 components). -/
def hopfNeg : SkeinLink 1 := .negMerge (.unlink 1) (.unlink 0)

/-- Right-handed trefoil knot $3_1$ (1 component). -/
def trefoilR : SkeinLink 0 := .posSplit (.unlink 0) hopfPos

/-- Left-handed trefoil knot $\overline{3_1}$ (1 component). -/
def trefoilL : SkeinLink 0 := .negSplit (.unlink 0) hopfNeg

/-- Figure-eight knot $4_1$ (1 component). -/
def figureEight : SkeinLink 0 := .negSplit (.unlink 0) hopfPos

theorem main :
    -- 1. Unknot normalization, skein relations, and split-union/connected-sum relation
    (homfly (.unlink 0) = 1) ∧
    (∀ {n : ℕ} (L_neg : SkeinLink n) (L_zero : SkeinLink (n + 1)),
      varL * homfly (.posSplit L_neg L_zero) + varLinv * homfly L_neg +
        varM * homfly L_zero = 0) ∧
    (∀ {n : ℕ} (L_neg : SkeinLink (n + 1)) (L_zero : SkeinLink n),
      varL * homfly (.posMerge L_neg L_zero) + varLinv * homfly L_neg +
        varM * homfly L_zero = 0) ∧
    (∀ {n : ℕ} (L_pos : SkeinLink n) (L_zero : SkeinLink (n + 1)),
      varL * homfly L_pos + varLinv * homfly (.negSplit L_pos L_zero) +
        varM * homfly L_zero = 0) ∧
    (∀ {n : ℕ} (L_pos : SkeinLink (n + 1)) (L_zero : SkeinLink n),
      varL * homfly L_pos + varLinv * homfly (.negMerge L_pos L_zero) +
        varM * homfly L_zero = 0) ∧
    (∀ {n₁ n₂ : ℕ} (L₁ : SkeinLink n₁) (L₂ : SkeinLink n₂),
      varM * homfly (.splitUnion L₁ L₂) = -(varL + varLinv) * homfly (.connSum L₁ L₂)) ∧
    -- 2. Exact specializations at m = ±(l + l⁻¹) and pure m-parity
    (∀ {n : ℕ} (L : SkeinLink n),
      evalPlus (homfly L) = (-1 : EvalRing) ^ n ∧
      evalMinus (homfly L) = 1 ∧
      HasMParity (homfly L) n) ∧
    -- 3. Exact divisibility characterization in ℤ[l±¹, m±¹]
    (∀ (f : HomflyRing) (p : ℕ), HasMParity f p → (deltaFactor ∣ f ↔ evalPlus f = 0)) ∧
    (∀ f : HomflyRing, deltaFactor ∣ f → evalPlus f = 0 ∧ evalMinus f = 0) ∧
    -- 4. Main HOMFLY-PT divisibility theorem for any two links with equal component count
    (∀ {n : ℕ} (L₁ L₂ : SkeinLink n), deltaFactor ∣ (homfly L₁ - homfly L₂)) ∧
    -- 5. Concrete knot/link quotients and non-divisibility when component parity differs
    (homfly hopfPos - homfly (.unlink 1) =
      deltaFactor * (LaurentPolynomial.C (LaurentPolynomial.T (-3) : LPoly) * varMinv)) ∧
    (homfly trefoilR - homfly (.unlink 0) =
      deltaFactor * (-LaurentPolynomial.C (LaurentPolynomial.T (-4) : LPoly))) ∧
    (homfly trefoilL - homfly (.unlink 0) = deltaFactor * (-1)) ∧
    (homfly figureEight - homfly (.unlink 0) =
      deltaFactor * (-LaurentPolynomial.C (LaurentPolynomial.T (-2) : LPoly))) ∧
    ¬ (deltaFactor ∣ (homfly (.unlink 1) - homfly (.unlink 0))) := by
  sorry

end OMA.S_mo_361586
