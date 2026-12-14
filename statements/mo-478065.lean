import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Regular Covers of Seifert Fibered Spaces with 3 Exceptional Fibers (mo-478065)

Let $M = M(e_0; (p, 1), (q, 1), (r, 1))$ be a Seifert fibered 3-manifold over the 2-orbifold
$S^2(p, q, r)$ with three exceptional fibers whose multiplicities $p, q, r \ge 2$ are pairwise
coprime (for $e_0 = 0$, this is $M(1/p, 1/q, 1/r)$).

We formalize the complete classification of regular fiber-preserving finite covers of $M$ that are
again Seifert fibered 3-manifolds over $S^2$ with three exceptional fibers, together with the
explicit covering degree formula:
1. **Arithmetic trichotomy and non-vanishing invariants**: For pairwise coprime $p, q, r \ge 2$,
   the base orbifold Euler characteristic $\chi_{\mathrm{orb}}(p, q, r) = 1/p + 1/q + 1/r - 1$ is
   never zero (with $(2, 3, 5)$ the unique spherical triple), and the Seifert rational Euler number
   $e(M) = -(e_0 + 1/p + 1/q + 1/r)$ is never zero, with homology order
   $N = e_0 p q r + p q + q r + r p$ nonzero and coprime to $p q r$.
2. **Base orbifold cover rigidity**: Any nontrivial regular orbifold cover of $S^2(p, q, r)$
   (corresponding to a finite quotient $\Delta(p, q, r) \twoheadrightarrow G$ with $|G| = m > 1$)
   has branch orders $d_1, d_2, d_3 \ge 2$ with $d_1 d_2 d_3 \mid m$, so its total number of
   exceptional fibers is either $0$ or at least $6$ (never $3$). Thus any regular fiber-preserving
   cover over $S^2$ with three exceptional fibers must have base degree $m = 1$.
3. **Complete classification of regular pure-fiber covers and explicit degree formula**:
   A regular pure-fiber cover of degree $\ell \ge 1$ exists (and is unique as a cyclic quotient of
   $\pi_1(M)$) if and only if $\ell \mid (e_0 p q r + p q + q r + r p)$ (for $M(1/p, 1/q, 1/r)$,
   $\ell \mid (p q + q r + r p)$). Each such divisor realizes a Seifert space $M'$ over the same
   base $S^2(p, q, r)$ with Seifert numerators $\beta_1', \beta_2', \beta_3'$ inverting $\ell$
   modulo $p, q, r$ and explicit covering degree $\ell = e(M) / e(M')$. More generally, any
   fiber-preserving cover of base degree $m$ and fiber degree $\ell$ has total degree
   $D = m \ell = (\chi_{\mathrm{orb}}(M') / \chi_{\mathrm{orb}}(M))^2 \cdot (e(M) / e(M'))$.
4. **Sharpness without pairwise coprimality**: For the hyperbolic non-coprime triple $(2, 5, 10)$,
   there exists a nontrivial degree-$2$ regular orbifold cover $S^2(5, 5, 5) \to S^2(2, 5, 10)$
   having exactly $3$ exceptional fibers.
-/

namespace OMA.S_mo_478065

/-- Pairwise coprimality of three natural numbers. -/
def PairwiseCoprime (p q r : ℕ) : Prop :=
  Nat.Coprime p q ∧ Nat.Coprime q r ∧ Nat.Coprime r p

/-- A Seifert fibered 3-manifold over $S^2$ with three exceptional fibers of multiplicities
`p, q, r ≥ 2`, Seifert orbit numerators `b1, b2, b3` coprime to `p, q, r`, and Euler parameter
`e0`. -/
structure SeifertSpace where
  e0 : ℤ
  p : ℕ
  q : ℕ
  r : ℕ
  b1 : ℤ
  b2 : ℤ
  b3 : ℤ
  hp : 2 ≤ p
  hq : 2 ≤ q
  hr : 2 ≤ r
  hcop1 : Int.gcd b1 p = 1
  hcop2 : Int.gcd b2 q = 1
  hcop3 : Int.gcd b3 r = 1

/-- The standard Seifert fibered space $M(e_0; (p, 1), (q, 1), (r, 1))$ (for `e0 = 0`, this is
$M(1/p, 1/q, 1/r)$). -/
def standardSeifert (e0 : ℤ) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    SeifertSpace where
  e0 := e0
  p := p
  q := q
  r := r
  b1 := 1
  b2 := 1
  b3 := 1
  hp := hp
  hq := hq
  hr := hr
  hcop1 := Nat.gcd_one_left p
  hcop2 := Nat.gcd_one_left q
  hcop3 := Nat.gcd_one_left r

/-- The orbifold Euler characteristic $\chi_{\mathrm{orb}}(S^2(p, q, r)) = 1/p + 1/q + 1/r - 1$. -/
def orbifoldEulerChar (p q r : ℕ) : ℚ :=
  1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) - 1

/-- The rational Euler number of a Seifert fibered space over $S^2$ with three exceptional fibers:
$e(M) = -(e_0 + \beta_1/p + \beta_2/q + \beta_3/r)$. -/
def seifertEulerNumber (M : SeifertSpace) : ℚ :=
  -((M.e0 : ℚ) + (M.b1 : ℚ) / (M.p : ℚ) + (M.b2 : ℚ) / (M.q : ℚ) + (M.b3 : ℚ) / (M.r : ℚ))

/-- The signed homology order $e_0 p q r + p q + q r + r p$ of $M(e_0; (p, 1), (q, 1), (r, 1))$. -/
def homologyOrder (e0 : ℤ) (p q r : ℕ) : ℤ :=
  e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) + (p : ℤ) * (q : ℤ) + (q : ℤ) * (r : ℤ) + (r : ℤ) * (p : ℤ)

/-- A finite regular orbifold covering of $S^2(p, q, r)$ with finite deck group `G`, given by a
surjective homomorphism from the triangle group $\Delta(p, q, r)$ onto `G`. -/
structure RegularOrbifoldCover (p q r : ℕ) (G : Type*) [Group G] [Fintype G] where
  g1 : G
  g2 : G
  g3 : G
  hprod : g1 * g2 * g3 = 1
  hp : g1 ^ p = 1
  hq : g2 ^ q = 1
  hr : g3 ^ r = 1
  hgen : Subgroup.closure ({g1, g2, g3} : Set G) = ⊤

/-- The covering degree $m = |G|$ of a regular orbifold cover. -/
def RegularOrbifoldCover.degree {p q r : ℕ} {G : Type*} [Group G] [Fintype G]
    (_ : RegularOrbifoldCover p q r G) : ℕ :=
  Fintype.card G

/-- The total number of exceptional fibers (cone points of order $\ge 2$) in the regular orbifold
cover: over a cone point of order $n_i$ with branch order $d_i = \operatorname{ord}(g_i) \mid n_i$,
there are $m / d_i$ preimages of order $n_i / d_i$, which are singular iff $d_i < n_i$. -/
noncomputable def RegularOrbifoldCover.numExceptionalFibers {p q r : ℕ} {G : Type*}
    [Group G] [Fintype G] (C : RegularOrbifoldCover p q r G) : ℕ :=
  (if orderOf C.g1 < p then Fintype.card G / orderOf C.g1 else 0) +
  (if orderOf C.g2 < q then Fintype.card G / orderOf C.g2 else 0) +
  (if orderOf C.g3 < r then Fintype.card G / orderOf C.g3 else 0)

/-- A cyclic pure-fiber quotient $\phi : \pi_1(M(e_0; (p,1), (q,1), (r,1))) \twoheadrightarrow
\mathbb{Z}/\ell\mathbb{Z}$ sending the regular fiber generator $h$ to $1 \pmod \ell$. -/
structure PureFiberQuotient (e0 : ℤ) (p q r ℓ : ℕ) where
  fa : ZMod ℓ
  fb : ZMod ℓ
  fc : ZMod ℓ
  ha : (p : ZMod ℓ) * fa + 1 = 0
  hb : (q : ZMod ℓ) * fb + 1 = 0
  hc : (r : ZMod ℓ) * fc + 1 = 0
  habc : fa + fb + fc = (e0 : ZMod ℓ)

/-- Invariant transformation laws for a fiber-preserving regular covering $M' \to M$ of base
orbifold degree `m ≥ 1` and fiber degree `ℓ ≥ 1` (total degree `m * ℓ`). -/
def IsFiberCoverData (M M' : SeifertSpace) (m ℓ : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ ℓ ∧
  orbifoldEulerChar M'.p M'.q M'.r = (m : ℚ) * orbifoldEulerChar M.p M.q M.r ∧
  seifertEulerNumber M' = ((m : ℚ) / (ℓ : ℚ)) * seifertEulerNumber M

/-- Complete classification of regular 3-exceptional-fiber covers of $M(e_0; (p,1), (q,1), (r,1))$
with pairwise coprime $p, q, r \ge 2$, explicit covering degree formulas, and sharpness of the
coprimality hypothesis. -/
theorem main :
    -- Part 1: Arithmetic trichotomy and non-vanishing invariants for pairwise coprime triples
    (∀ (p q r : ℕ), 2 ≤ p → 2 ≤ q → 2 ≤ r → PairwiseCoprime p q r →
      orbifoldEulerChar p q r ≠ 0 ∧
      ((p < q ∧ q < r) → (0 < orbifoldEulerChar p q r ↔ p = 2 ∧ q = 3 ∧ r = 5)) ∧
      ∀ (e0 : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r),
        seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 ∧
        homologyOrder e0 p q r ≠ 0 ∧
        Int.gcd (homologyOrder e0 p q r) (p * q * r) = 1) ∧
    -- Part 2: Rigidity of regular base orbifold covers (no nontrivial cover has 3 cone points)
    (∀ (p q r : ℕ), 2 ≤ p → 2 ≤ q → 2 ≤ r → PairwiseCoprime p q r →
      ∀ (G : Type) [Group G] [Fintype G] (C : RegularOrbifoldCover p q r G),
        orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ C.degree ∧
        (1 < C.degree →
          2 ≤ orderOf C.g1 ∧ 2 ≤ orderOf C.g2 ∧ 2 ≤ orderOf C.g3 ∧
          (C.numExceptionalFibers = 0 ∨ 6 ≤ C.numExceptionalFibers) ∧
          C.numExceptionalFibers ≠ 3)) ∧
    -- Part 3: Complete classification of regular pure-fiber covers and explicit degree formulas
    (∀ (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r), PairwiseCoprime p q r →
      ∀ (e0 : ℤ),
        (∀ (ℓ : ℕ), 1 ≤ ℓ →
          (Nonempty (PureFiberQuotient e0 p q r ℓ) ↔ (ℓ : ℤ) ∣ homologyOrder e0 p q r) ∧
          (∀ φ ψ : PureFiberQuotient e0 p q r ℓ, φ = ψ) ∧
          ((ℓ : ℤ) ∣ homologyOrder e0 p q r →
            ∃ M' : SeifertSpace,
              M'.p = p ∧ M'.q = q ∧ M'.r = r ∧
              ((ℓ : ℤ) * M'.b1 - 1) % (p : ℤ) = 0 ∧
              ((ℓ : ℤ) * M'.b2 - 1) % (q : ℤ) = 0 ∧
              ((ℓ : ℤ) * M'.b3 - 1) % (r : ℤ) = 0 ∧
              IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' 1 ℓ ∧
              (ℓ : ℚ) = seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
                seifertEulerNumber M')) ∧
        (∀ (M' : SeifertSpace) (m ℓ : ℕ),
          IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' m ℓ →
          (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r ∧
          (ℓ : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) *
            (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
              seifertEulerNumber M') ∧
          ((m * ℓ : ℕ) : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) ^ 2 *
            (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
              seifertEulerNumber M'))) ∧
    -- Part 4: Sharpness without pairwise coprimality: S^2(5,5,5) -> S^2(2,5,10) of degree 2
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (C : RegularOrbifoldCover 2 5 10 G),
      C.degree = 2 ∧
      C.numExceptionalFibers = 3 ∧
      orbifoldEulerChar 5 5 5 = 2 * orbifoldEulerChar 2 5 10) := by
  sorry

end OMA.S_mo_478065
