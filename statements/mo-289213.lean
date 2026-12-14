import Mathlib.Algebra.Field.Rat

namespace OMA.S_mo_289213

/-!
# MathOverflow 289213: Galois-Theoretic Lines in the Upper Half-Plane and Quadratic Extensions

Let $E = K(\sqrt{d})$ be a quadratic Galois extension of a field $K$ with $\operatorname{char} K \ne 2$
and $d \in K \setminus (K^\times)^2$, with Galois conjugation $\sigma(x + y\sqrt{d}) = x - y\sqrt{d}$.

The Galois-invariant norm-trace map
$$
  \Phi : \mathbb{P}^1(E) / \operatorname{Gal}(E/K) \hookrightarrow \mathbb{P}^2(K), \qquad
  [u : v] \mapsto \bigl[N(u) : \operatorname{Tr}(u \bar{v}) : N(v)\bigr]
$$
(affinely $\phi(z) = [z\bar{z} : z + \bar{z} : 1]$ and $\Phi([1:0]) = [1:0:0]$) separates
$\operatorname{Gal}(E/K)$-orbits, sends the horizon $\mathbb{P}^1(K)$ onto the conic
$Q : Y^2 - 4 X Z = 0$, and sends $\mathbb{P}^1(E) \setminus \mathbb{P}^1(K)$ onto the exact
square-class locus $\{[X:Y:Z] \in \mathbb{P}^2(K) \mid Y^2 - 4XZ \in d \cdot (K^\times)^2\}$.

Conceptually, the shuffled Galois expression
$$
  (z - p)(\bar{z} - q) + (\bar{z} - p)(z - q) = 2 z \bar{z} - (p + q)(z + \bar{z}) + 2 p q
$$
is precisely the pullback along $\phi$ of the unique straight projective secant line
$2 X - (p + q) Y + 2 p q Z = 0$ in $\mathbb{P}^2(K)$ joining $\phi(p)$ and $\phi(q)$ on $Q$
(while vertical lines $\operatorname{Tr}(z) = 2b$ are pullbacks of lines through $\Phi(\infty) = [1:0:0]$).
Moreover, $\operatorname{GL}_2(K)$ Möbius transformations on $\mathbb{P}^1(E)$ intertwine via $\Phi$
with linear collineations in $\operatorname{GL}_3(K)$ scaling $Q$ by $(\det g)^2$, hence preserving
straight lines and every quadratic-extension plane.

Over $\mathbb{Q}$, unlike $\mathbb{R}$, the negative-discriminant region $Y^2 - 4XZ < 0$ is not a
single Galois plane: distinct square-classes $d_1, d_2$ yield disjoint Galois planes in
$\mathbb{P}^2(K)$, witnessed over $\mathbb{Q}$ by $[1:0:2]$ (discriminant $-8 < 0$), which lies in
the $\mathbb{Q}(\sqrt{-2})/\mathbb{Q}$ plane but not in the $\mathbb{Q}(i)/\mathbb{Q}$ plane.
-/

/-- Elements $x + y\sqrt{d}$ of the quadratic extension $E = K(\sqrt{d})$. -/
structure QuadExt (K : Type*) (d : K) where
  re : K
  im : K

/-- Addition in $K(\sqrt{d})$. -/
def qAdd {K : Type*} [Add K] {d : K} (z w : QuadExt K d) : QuadExt K d :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Subtraction in $K(\sqrt{d})$. -/
def qSub {K : Type*} [Sub K] {d : K} (z w : QuadExt K d) : QuadExt K d :=
  ⟨z.re - w.re, z.im - w.im⟩

/-- Multiplication in $K(\sqrt{d})$ with $(\sqrt{d})^2 = d$. -/
def qMul {K : Type*} [CommRing K] {d : K} (z w : QuadExt K d) : QuadExt K d :=
  ⟨z.re * w.re + d * z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Scalar multiplication by $c \in K$ on $K(\sqrt{d})$. -/
def qSmul {K : Type*} [Mul K] {d : K} (c : K) (z : QuadExt K d) : QuadExt K d :=
  ⟨c * z.re, c * z.im⟩

/-- Galois conjugation $\overline{x + y\sqrt{d}} = x - y\sqrt{d}$. -/
def qConj {K : Type*} [Neg K] {d : K} (z : QuadExt K d) : QuadExt K d :=
  ⟨z.re, -z.im⟩

/-- Base-field embedding $p \mapsto p + 0\sqrt{d}$. -/
def qOfBase {K : Type*} [Zero K] {d : K} (p : K) : QuadExt K d :=
  ⟨p, 0⟩

/-- Field norm $N(x + y\sqrt{d}) = x^2 - d y^2$. -/
def qNorm {K : Type*} [CommRing K] {d : K} (z : QuadExt K d) : K :=
  z.re ^ 2 - d * z.im ^ 2

/-- Field trace $\operatorname{Tr}(x + y\sqrt{d}) = 2x$. -/
def qTrace {K : Type*} [CommRing K] {d : K} (z : QuadExt K d) : K :=
  2 * z.re

/-- Homogeneous projective equivalence in $\mathbb{P}^2(K)$. -/
def ProjEq {K : Type*} [Field K] (P Q : K × K × K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ Q = (c * P.1, c * P.2.1, c * P.2.2)

/-- The horizon conic quadratic form $Q(X, Y, Z) = Y^2 - 4 X Z$ on $\mathbb{P}^2(K)$. -/
def discForm {K : Type*} [CommRing K] (P : K × K × K) : K :=
  P.2.1 ^ 2 - 4 * P.1 * P.2.2

/-- Affine Galois-quotient embedding $\phi(z) = (N(z), \operatorname{Tr}(z), 1)$ into $\mathbb{P}^2(K)$. -/
def phiAff {K : Type*} [CommRing K] {d : K} (z : QuadExt K d) : K × K × K :=
  (qNorm z, qTrace z, 1)

/-- Homogeneous Galois-quotient embedding $\Phi([u : v]) = (N(u), \operatorname{Tr}(u\bar{v}), N(v))$. -/
def phiHom {K : Type*} [CommRing K] {d : K} (u v : QuadExt K d) : K × K × K :=
  (qNorm u, (qAdd (qMul u (qConj v)) (qMul (qConj u) v)).re, qNorm v)

/-- The Galois-shuffled quadratic expression $(z - p)(\bar{z} - q) + (\bar{z} - p)(z - q)$ in $K(\sqrt{d})$. -/
def shuffledExpr {K : Type*} [CommRing K] {d : K} (p q : K) (z : QuadExt K d) : QuadExt K d :=
  qAdd (qMul (qSub z (qOfBase p)) (qSub (qConj z) (qOfBase q)))
       (qMul (qSub (qConj z) (qOfBase p)) (qSub z (qOfBase q)))

/-- The projective secant line $2 X - (p + q) Y + 2 p q Z = 0$ in $\mathbb{P}^2(K)$. -/
def secantLine {K : Type*} [CommRing K] (p q : K) (P : K × K × K) : K :=
  2 * P.1 - (p + q) * P.2.1 + 2 * p * q * P.2.2

/-- Action of $\begin{pmatrix} a & b \\ c & e \end{pmatrix} \in \operatorname{GL}_2(K)$ on $\mathbb{P}^1(E)$. -/
def mobiusAct {K : Type*} [CommRing K] {d : K} (a b c e : K)
    (u v : QuadExt K d) : QuadExt K d × QuadExt K d :=
  (qAdd (qSmul a u) (qSmul b v), qAdd (qSmul c u) (qSmul e v))

/-- Induced linear collineation $\rho(g) \in \operatorname{GL}_3(K)$ on $\mathbb{P}^2(K)$. -/
def pgl3Act {K : Type*} [CommRing K] (a b c e : K) (P : K × K × K) : K × K × K :=
  (a ^ 2 * P.1 + a * b * P.2.1 + b ^ 2 * P.2.2,
   2 * a * c * P.1 + (a * e + b * c) * P.2.1 + 2 * b * e * P.2.2,
   c ^ 2 * P.1 + c * e * P.2.1 + e ^ 2 * P.2.2)

theorem main :
    -- Part 1: Galois-quotient embedding $\phi : E / \operatorname{Gal}(E/K) \hookrightarrow \mathbb{P}^2(K)$
    (∀ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) {d : K} (_hd : ∀ s : K, s ^ 2 ≠ d),
      -- (1a) Galois invariance and exact $\operatorname{Gal}(E/K)$-orbit separation
      (∀ z : QuadExt K d, phiAff (qConj z) = phiAff z) ∧
      (∀ z₁ z₂ : QuadExt K d, phiAff z₁ = phiAff z₂ ↔ z₂ = z₁ ∨ z₂ = qConj z₁) ∧
      -- (1b) Horizon conic $Q : Y^2 - 4XZ = 0$ and discriminant formula
      (∀ z : QuadExt K d,
        discForm (phiAff z) = 4 * d * z.im ^ 2 ∧
        (discForm (phiAff z) = 0 ↔ z.im = 0)) ∧
      -- (1c) Exact image characterization of $\phi(E \setminus K)$ as the square-class locus
      (∀ P : K × K × K, P.2.2 ≠ 0 →
        ((∃ z : QuadExt K d, z.im ≠ 0 ∧ ProjEq P (phiAff z)) ↔
         (∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2)))) ∧
    -- Part 2: Shuffled Galois equation = pullback of the unique projective secant line in $\mathbb{P}^2(K)$
    (∀ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) {d : K},
      -- (2a) Exact pullback identity and vanishing of imaginary part
      (∀ (p q : K) (z : QuadExt K d),
        (shuffledExpr p q z).re = secantLine p q (phiAff z) ∧
        (shuffledExpr p q z).im = 0) ∧
      -- (2b) Unique projective secant line through $\phi(p)$ and $\phi(q)$ for $p \ne q$
      (∀ p q : K, p ≠ q →
        secantLine p q (phiAff (qOfBase (d := d) p)) = 0 ∧
        secantLine p q (phiAff (qOfBase (d := d) q)) = 0 ∧
        ∀ α β γ : K,
          α * (phiAff (qOfBase (d := d) p)).1 + β * (phiAff (qOfBase (d := d) p)).2.1 + γ = 0 →
          α * (phiAff (qOfBase (d := d) q)).1 + β * (phiAff (qOfBase (d := d) q)).2.1 + γ = 0 →
          ∃ lam : K, α = 2 * lam ∧ β = -(p + q) * lam ∧ γ = 2 * p * q * lam) ∧
      -- (2c) Vertical lines = pullbacks of lines through $\Phi(\infty) = [1 : 0 : 0]$
      (∀ α β γ : K,
        (α * (phiHom (qOfBase (d := d) 1) (qOfBase (d := d) 0)).1 +
         β * (phiHom (qOfBase (d := d) 1) (qOfBase (d := d) 0)).2.1 +
         γ * (phiHom (qOfBase (d := d) 1) (qOfBase (d := d) 0)).2.2 = 0 ↔ α = 0) ∧
        (α = 0 → ∀ z : QuadExt K d,
          α * (phiAff z).1 + β * (phiAff z).2.1 + γ * (phiAff z).2.2 = β * qTrace z + γ))) ∧
    -- Part 3: $\operatorname{GL}_2(K) \to \operatorname{GO}(Q) \subset \operatorname{GL}_3(K)$ equivariance
    (∀ {K : Type*} [Field K] {d : K} (a b c e : K),
      (∀ u v : QuadExt K d,
        phiHom (mobiusAct a b c e u v).1 (mobiusAct a b c e u v).2 =
        pgl3Act a b c e (phiHom u v)) ∧
      (∀ P : K × K × K,
        discForm (pgl3Act a b c e P) = (a * e - b * c) ^ 2 * discForm P)) ∧
    -- Part 4: General quadratic extensions & arithmetic splitting over $\mathbb{Q}$
    ((∀ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) {d₁ d₂ : K}
      (_hd₁ : ∀ s : K, s ^ 2 ≠ d₁) (_hd₂ : ∀ s : K, s ^ 2 ≠ d₂)
      (_hsep : ∀ s : K, s ^ 2 * d₁ ≠ d₂) (P : K × K × K),
      ¬ ((∃ z₁ : QuadExt K d₁, z₁.im ≠ 0 ∧ ProjEq P (phiAff z₁)) ∧
         (∃ z₂ : QuadExt K d₂, z₂.im ≠ 0 ∧ ProjEq P (phiAff z₂)))) ∧
    ((∀ s : ℚ, s ^ 2 ≠ -1) ∧
     (∀ s : ℚ, s ^ 2 ≠ -2) ∧
     discForm ((1 : ℚ), (0 : ℚ), (2 : ℚ)) = -8 ∧
     (∃ z : QuadExt ℚ (-2), z.im ≠ 0 ∧ ProjEq ((1 : ℚ), (0 : ℚ), (2 : ℚ)) (phiAff z)) ∧
     ¬ (∃ z : QuadExt ℚ (-1), z.im ≠ 0 ∧ ProjEq ((1 : ℚ), (0 : ℚ), (2 : ℚ)) (phiAff z)))) := by
  sorry

end OMA.S_mo_289213
