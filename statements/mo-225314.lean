import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_225314

/-!
# MathOverflow 225314: Quotient of the Second Symmetric Product of a Hyperelliptic Curve

Let $C$ be a hyperelliptic curve of genus $g \ge 2$ over a field $K$ with $\operatorname{char} K \ne 2$,
given in affine coordinates by $y^2 = f_a(x) = \prod_{i=1}^{2g+2} (x - a_i)$ with $2g+2$ distinct
branch points $a_i \in K$, and hyperelliptic involution $\sigma(x,y) = (x,-y)$.

The Abel-Jacobi map $\mu : C^{(2)} \to JC$, $p + q \mapsto [p + q - g_2^1]$, contracts the rational
$g_2^1$-curve $R = \{p + \sigma(p)\} \subset C^{(2)}$ to $0 \in JC$. The sign-change involution
$x \mapsto -x$ on $S = \mu(C^{(2)})$ lifts to $\iota = \sigma \times \sigma$ on $C^{(2)}$.
Consequently, the surface $Y = C^{(2)} / \langle \iota \rangle = (C \times C) / V_4$ is realized
as the double cover of $\operatorname{Sym}^2(\mathbb{P}^1) \cong \mathbb{P}^2$ branched along the
$2g+2$ lines $L_i : v - a_i u + a_i^2 = 0$ tangent to the discriminant conic $\Delta : u^2 - 4v = 0$,
and $K = S / \langle -1 \rangle$ is obtained from $Y$ by contracting the anti-diagonal component
$D_-$ of the preimage of $\Delta$.

For $g = 2$, $\widetilde{Y}$ is a K3 surface ($K^2 = 0$, $p_g = 1$, $e = 24$) with $\binom{6}{2} = 15$
nodes and $D_-^2 = -2$, yielding the 16-nodal Kummer surface $K = JC / \langle -1 \rangle$.
For $g \ge 3$, the minimal resolution $\widetilde{K} = \widetilde{Y}$ is a minimal surface of general
type with $K^2 = 2(g-2)^2 > 0$, $p_g = \binom{g}{2} \ge 3$, $q = 0$, $e = 4g^2 + 2g + 4$,
$\binom{2g+2}{2}$ ordinary double points, and $D_-^2 = 2 - 2g \le -4$ (so contracting $D_-$ produces
a non-Du-Val cyclic quotient singularity).
-/

/-- The hyperelliptic branch polynomial $f_a(x) = \prod_{i} (x - a_i)$ of degree $2g + 2$. -/
def branchPoly {K : Type*} [CommRing K] {g : ℕ} (a : Fin (2 * g + 2) → K) (x : K) : K :=
  ∏ i : Fin (2 * g + 2), (x - a i)

/-- An affine point on the hyperelliptic curve $C_a : y^2 = f_a(x)$. -/
def OnCurve {K : Type*} [CommRing K] {g : ℕ} (a : Fin (2 * g + 2) → K) (p : K × K) : Prop :=
  p.2 ^ 2 = branchPoly a p.1

/-- The hyperelliptic involution $\sigma(x, y) = (x, -y)$. -/
def hypInv {K : Type*} [Ring K] (p : K × K) : K × K :=
  (p.1, -p.2)

/-- The Klein four-group $V_4 = \langle \tau, \sigma \times \sigma \rangle$ orbit relation on
pairs of points $(p_1, q_1)$ and $(p_2, q_2)$ of $C_a \times C_a$. -/
def SameV4Orbit {K : Type*} [Ring K] (p₁ q₁ p₂ q₂ : K × K) : Prop :=
  (p₂ = p₁ ∧ q₂ = q₁) ∨
  (p₂ = hypInv p₁ ∧ q₂ = hypInv q₁) ∨
  (p₂ = q₁ ∧ q₂ = p₁) ∨
  (p₂ = hypInv q₁ ∧ q₂ = hypInv p₁)

/-- The $i$-th branch line $L_i(u, v) = v - a_i u + a_i^2$ in $\operatorname{Sym}^2(\mathbb{A}^1)$. -/
def branchLine {K : Type*} [CommRing K] {g : ℕ} (a : Fin (2 * g + 2) → K)
    (i : Fin (2 * g + 2)) (u v : K) : K :=
  v - a i * u + a i ^ 2

/-- The branch curve polynomial $F_a(u, v) = \prod_{i} L_i(u, v)$ of degree $2g + 2$ on $\mathbb{A}^2$. -/
def branchSurfacePoly {K : Type*} [CommRing K] {g : ℕ} (a : Fin (2 * g + 2) → K) (u v : K) : K :=
  ∏ i : Fin (2 * g + 2), branchLine a i u v

/-- A point $(u, v, z) \in K^3$ lies on the affine double plane $Y_a : z^2 = F_a(u, v)$. -/
def OnDoublePlane {K : Type*} [CommRing K] {g : ℕ} (a : Fin (2 * g + 2) → K)
    (q : K × K × K) : Prop :=
  q.2.2 ^ 2 = branchSurfacePoly a q.1 q.2.1

/-- The $V_4$-quotient morphism $\Phi((x_1, y_1), (x_2, y_2)) = (x_1 + x_2, x_1 x_2, y_1 y_2)$. -/
def quotientMap {K : Type*} [CommRing K] (p q : K × K) : K × K × K :=
  (p.1 + q.1, p.1 * q.1, p.2 * q.2)

/-- The discriminant conic $\Delta : u^2 - 4v = 0$ in $\operatorname{Sym}^2(\mathbb{A}^1)$. -/
def OnDiscConic {K : Type*} [CommRing K] (u v : K) : Prop :=
  u ^ 2 - 4 * v = 0

/-- The pairwise intersection point $P_{ij} = (a_i + a_j, a_i a_j)$ of lines $L_i$ and $L_j$. -/
def nodePoint {K : Type*} [CommRing K] {g : ℕ} (a : Fin (2 * g + 2) → K)
    (i j : Fin (2 * g + 2)) : K × K :=
  (a i + a j, a i * a j)

/-- Exact number of unordered pairs from $m$ items, $\binom{m}{2} = m(m-1)/2$. -/
def pairCount (m : ℕ) : ℕ :=
  m * (m - 1) / 2

/-- Numerical invariants of the minimal resolution $\widetilde{K} = \widetilde{Y}$ of the double
plane branched along $2g + 2$ lines in general position, together with the contracted $g_2^1$-curve
$D_-$. -/
def nodeCount (g : ℕ) : ℕ := pairCount (2 * g + 2)
def g21SelfInt (g : ℕ) : ℤ := 1 - (g : ℤ)
def contractedSelfInt (g : ℕ) : ℤ := 2 - 2 * (g : ℤ)
def canonicalSquare (g : ℕ) : ℤ := 2 * ((g : ℤ) - 2) ^ 2
def geometricGenus (g : ℕ) : ℤ := (pairCount g : ℤ)
def holEulerChar (g : ℕ) : ℤ := 1 + geometricGenus g
def topEulerChar (g : ℕ) : ℤ :=
  (6 - 4 * ((g : ℤ) + 1) + (nodeCount g : ℤ)) + (nodeCount g : ℤ)

theorem main :
    -- Part 1: Exact $V_4$-quotient realization $C_a^{(2)} / \langle \sigma \times \sigma \rangle \hookrightarrow Y_a$
    (∀ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) {g : ℕ} (a : Fin (2 * g + 2) → K),
      -- (1a) Well-definedness into $Y_a$ and $V_4$-invariance
      (∀ p q : K × K, OnCurve a p → OnCurve a q →
        OnDoublePlane a (quotientMap p q) ∧
        quotientMap q p = quotientMap p q ∧
        quotientMap (hypInv p) (hypInv q) = quotientMap p q) ∧
      -- (1b) Exact $V_4$-orbit separation on $C_a \times C_a$ (unconditionally, including Weierstrass points)
      (∀ p₁ q₁ p₂ q₂ : K × K, OnCurve a p₁ → OnCurve a q₁ → OnCurve a p₂ → OnCurve a q₂ →
        (quotientMap p₁ q₁ = quotientMap p₂ q₂ ↔ SameV4Orbit p₁ q₁ p₂ q₂))) ∧
    -- Part 2: Branch line configuration, nodes, splitting of $\Delta$, and $\iota$-fixed locus
    (∀ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) {g : ℕ} (a : Fin (2 * g + 2) → K)
      (_hinj : Function.Injective a),
      -- (2a) Every branch line $L_i$ is tangent to the discriminant conic $\Delta$ at $(2 a_i, a_i^2)$
      (∀ (i : Fin (2 * g + 2)) (t : K),
        OnDiscConic (2 * t) (t ^ 2) ∧
        branchLine a i (2 * t) (t ^ 2) = (t - a i) ^ 2) ∧
      -- (2b) General position of the $2g + 2$ lines: unique pairwise intersection $P_{ij}$ off $\Delta$,
      -- no triple concurrency, and exact bijection with unordered pairs (count = $\binom{2g+2}{2}$)
      (∀ i j : Fin (2 * g + 2), i ≠ j →
        (∀ u v : K, (branchLine a i u v = 0 ∧ branchLine a j u v = 0) ↔
          (u, v) = nodePoint a i j) ∧
        ¬ OnDiscConic (nodePoint a i j).1 (nodePoint a i j).2 ∧
        (∀ k : Fin (2 * g + 2), k ≠ i → k ≠ j →
          branchLine a k (nodePoint a i j).1 (nodePoint a i j).2 ≠ 0) ∧
        (∀ i' j' : Fin (2 * g + 2), i' ≠ j' →
          (nodePoint a i j = nodePoint a i' j' ↔ (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))) ∧
      ((Finset.univ.filter (fun p : Fin (2 * g + 2) × Fin (2 * g + 2) => p.1 < p.2)).card =
        nodeCount g) ∧
      -- (2c) Splitting of $\Delta$ into diagonal $D_+$ ($z = f_a(t)$) and $g_2^1$-curve $D_-$ ($z = -f_a(t)$)
      (∀ (t z : K),
        (OnDoublePlane a (2 * t, t ^ 2, z) ↔ z = branchPoly a t ∨ z = -branchPoly a t) ∧
        (branchPoly a t = -branchPoly a t ↔ ∃ i : Fin (2 * g + 2), t = a i)) ∧
      (∀ p : K × K, OnCurve a p →
        quotientMap p p = (2 * p.1, p.1 ^ 2, branchPoly a p.1) ∧
        quotientMap p (hypInv p) = (2 * p.1, p.1 ^ 2, -branchPoly a p.1)) ∧
      -- (2d) Fixed locus of $\iota = \sigma \times \sigma$ on $C_a^{(2)}$: either $q = \sigma(p)$ ($g_2^1$-curve)
      -- or both $p, q$ are Weierstrass points
      (∀ p q : K × K,
        ((hypInv p = p ∧ hypInv q = q) ∨ (hypInv p = q ∧ hypInv q = p)) ↔
        (q = hypInv p ∨ (p.2 = 0 ∧ q.2 = 0)))) ∧
    -- Part 3: Birational invariants of $\widetilde{K} = \widetilde{Y}$ and the $g = 2$ vs. $g \ge 3$ dichotomy
    ((∀ g : ℕ, 2 ≤ g →
      nodeCount g = (g + 1) * (2 * g + 1) ∧
      contractedSelfInt g = 2 * g21SelfInt g ∧
      topEulerChar g = 4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4 ∧
      12 * holEulerChar g = canonicalSquare g + topEulerChar g ∧
      canonicalSquare g < 3 * topEulerChar g) ∧
    -- (3a) $g = 2$ Kummer K3 specialization: 15 nodes + 1 contracted $(-2)$-curve = 16 $A_1$-nodes
    (nodeCount 2 = 15 ∧ contractedSelfInt 2 = -2 ∧
      canonicalSquare 2 = 0 ∧ geometricGenus 2 = 1 ∧ holEulerChar 2 = 2 ∧ topEulerChar 2 = 24) ∧
    -- (3b) $g \ge 3$ minimal surface of general type with non-Du-Val contracted curve $D_-$
    (∀ g : ℕ, 3 ≤ g →
      0 < canonicalSquare g ∧ 3 ≤ geometricGenus g ∧ contractedSelfInt g ≤ -4)) := by
  sorry

end OMA.S_mo_225314
