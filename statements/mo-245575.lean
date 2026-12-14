import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# The Jacobian surface of an elliptic surface (MO-245575)

Given an elliptic surface $\mathcal{X} \to \mathbb{P}^1$ without a section and an
elliptic surface $\mathcal{J} \to \mathbb{P}^1$ with a section such that there is a
birational isomorphism $\varphi : \mathcal{X} \times_{\mathbb{P}^1} C \dashrightarrow
\mathcal{J} \times_{\mathbb{P}^1} C$ over a cover $C \to \mathbb{P}^1$, the question
asks whether $\mathcal{J}$ must be the Jacobian of $\mathcal{X}$, motivated by a
characteristic-$2$ example over $C : s^2 = t$ where $\mathcal{X}$ is rational yet
$\mathcal{J}$ has a K3 Kodaira–Néron model.

The answer is **no**: base-changing along $C \to \mathbb{P}^1$ only forces
$\mathcal{J}$ to be a **twist** of $\operatorname{Jac}(\mathcal{X})$ split by $C$,
not isomorphic to $\operatorname{Jac}(\mathcal{X})$ over $\mathbb{P}^1$, and twists
can change the minimal Weierstrass degree (for example from a rational elliptic
surface to a K3 surface).

We formalize all four components:
1. **Exact verification of the MO char-$2$ birational isomorphism**: over any field
   of characteristic $2$ with $t = s^2 \neq 0$, the explicit rational map $\varphi$
   and its inverse $\varphi^{-1}$ give an exact bijection between the fibers of
   $\mathcal{J} \times_{\mathbb{P}^1} C$ and $\mathcal{X} \times_{\mathbb{P}^1} C$.
2. **Weierstrass reduction and non-rationality obstruction for $\mathcal{J}$**: under
   $x_2 = x + (t^3 + t)$ in characteristic $2$, $\mathcal{J}$ reduces to
   $y_2^2 + t^2 y_2 = x^3 + (t^4 + t^2 + t) x + (t^9 + t^7)$, and no polynomial shift
   $y_2 \mapsto y_2 + w(t)$ with $\deg w \le 4$ can lower $\deg a_6$ below $9$ (so
   $\mathcal{J}$ cannot be reduced to a rational Weierstrass model $\deg a_6 \le 6$).
3. **Counterexample to $\mathcal{J} \cong \operatorname{Jac}(\mathcal{X})$ via
   quadratic twists**: for any Weierstrass curve $E_{a,b} : y^2 = x^3 + a x + b$
   ($a, b \neq 0$) over a field $K$ of characteristic $\neq 2, 3$ and any non-square
   $d \in K^\times$, the quadratic twist $E_{a,b}^{(d)} : Y^2 = X^3 + a d^2 X + b d^3$
   becomes isomorphic to $E_{a,b}$ over $L = K(s)$ ($s^2 = d$), yet admits **no**
   admissible Weierstrass isomorphism to $E_{a,b}$ over $K$.
4. **Discriminant scaling and $j$-invariant preservation under quadratic twists**:
   $\Delta(E_{a,b}^{(d)}) = d^6 \Delta(E_{a,b})$ while the $j$-invariant is preserved.
-/

namespace OMA.S_mo_245575

/-- The affine elliptic surface $\mathcal{X} = Q_1 \cap Q_2$ from MO-245575 (with $x' = x^2$
substituted into $Q_1$) over a base parameter $t$. -/
def moSurfaceX {K : Type*} [CommRing K] (t : K) (p : K × K) : Prop :=
  let x := p.1
  let y := p.2
  let xp := x ^ 2
  y ^ 2 + y = t * ((xp ^ 2 + x * xp * t + xp * t ^ 2 + x * t ^ 3 + t ^ 4) +
    (xp + x * t + t ^ 2))

/-- The elliptic surface $\mathcal{J}$ with a section from MO-245575 over a base parameter $t$. -/
def moSurfaceJ {K : Type*} [CommRing K] (t : K) (p : K × K) : Prop :=
  let x2 := p.1
  let y2 := p.2
  y2 ^ 2 + t ^ 2 * y2 = x2 ^ 3 + t * (t ^ 2 + 1) * x2 ^ 2 +
    t * (t ^ 5 + t ^ 3 + 1) * x2 + t ^ 2 * (t ^ 5 + t ^ 3 + t ^ 2 + 1)

/-- The explicit birational map $\varphi : \mathcal{J} \times_{\mathbb{P}^1} C \dashrightarrow
\mathcal{X} \times_{\mathbb{P}^1} C$ over $C : s^2 = t$ from MO-245575. -/
def moPhi {K : Type*} [Field K] (s : K) (p : K × K) : K × K :=
  let t := s ^ 2
  let x := (p.1 + s) / t ^ 2
  let y := p.2 / t ^ 2 + (t ^ 2 + 1 + x ^ 2) * s
  (x, y)

/-- The explicit inverse birational map $\varphi^{-1} : \mathcal{X} \times_{\mathbb{P}^1} C
\dashrightarrow \mathcal{J} \times_{\mathbb{P}^1} C$ in characteristic $2$. -/
def moPhiInv {K : Type*} [CommRing K] (s : K) (p : K × K) : K × K :=
  let t := s ^ 2
  (t ^ 2 * p.1 + s, t ^ 2 * (p.2 + (t ^ 2 + 1 + p.1 ^ 2) * s))

/-- The simplified short Weierstrass equation of $\mathcal{J}$ after $x_2 = x + t^3 + t$. -/
def moSurfaceJReduced {K : Type*} [CommRing K] (t : K) (p : K × K) : Prop :=
  p.2 ^ 2 + t ^ 2 * p.2 = p.1 ^ 3 + (t ^ 4 + t ^ 2 + t) * p.1 + (t ^ 9 + t ^ 7)

/-- Short Weierstrass curve $E_{a, b} : y^2 = x^3 + a x + b$. -/
def weierstrassCurve {K : Type*} [CommRing K] (a b : K) (p : K × K) : Prop :=
  p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b

/-- Admissible Weierstrass change of variables $(x, y) \mapsto (u^2 x + r, u^3 y + s u^2 x + w)$
between short Weierstrass curves $E_{a_1, b_1}$ and $E_{a_2, b_2}$. -/
def IsWeierstrassIso {K : Type*} [CommRing K] (a1 b1 a2 b2 : K) : Prop :=
  ∃ u r s w : K, u ≠ 0 ∧
    ∀ x y : K,
      (u ^ 3 * y + s * u ^ 2 * x + w) ^ 2 -
        ((u ^ 2 * x + r) ^ 3 + a2 * (u ^ 2 * x + r) + b2) =
      u ^ 6 * (y ^ 2 - (x ^ 3 + a1 * x + b1))

/-- The Weierstrass discriminant $\Delta(a, b) = -16 (4 a^3 + 27 b^2)$. -/
def weierstrassDisc {K : Type*} [CommRing K] (a b : K) : K :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

theorem main :
    -- 1. Exact verification of the MO-245575 char-2 birational isomorphism over s^2 = t
    (∀ (K : Type*) [Field K], (2 : K) = 0 → ∀ (s : K), s ≠ 0 →
      (∀ p : K × K, moPhi s (moPhiInv s p) = p) ∧
      (∀ p : K × K, moPhiInv s (moPhi s p) = p) ∧
      (∀ p : K × K, moSurfaceX (s ^ 2) (moPhi s p) ↔ moSurfaceJ (s ^ 2) p)) ∧
    -- 2. Weierstrass reduction of J and degree-9 obstruction to rational Weierstrass reduction
    (∀ (K : Type*) [Field K], (2 : K) = 0 →
      (∀ (t x y2 : K), moSurfaceJ t (x + t ^ 3 + t, y2) ↔ moSurfaceJReduced t (x, y2)) ∧
      (∀ (w : Polynomial K), w.natDegree ≤ 4 →
        9 ≤ (w ^ 2 + Polynomial.X ^ 2 * w + (Polynomial.X ^ 9 + Polynomial.X ^ 7)).natDegree)) ∧
    -- 3. Negative answer to the general question: quadratic twists become isomorphic over s^2 = d
    --    yet are non-isomorphic over K
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∀ (a b d : K), a ≠ 0 → b ≠ 0 → (∀ u : K, u ^ 2 ≠ d) →
        ¬ IsWeierstrassIso a b (a * d ^ 2) (b * d ^ 3)) ∧
    (∀ (L : Type*) [Field L] (a b s : L), s ≠ 0 →
      ∀ x y : L,
        weierstrassCurve a b (x, y) ↔
          weierstrassCurve (a * (s ^ 2) ^ 2) (b * (s ^ 2) ^ 3) (s ^ 2 * x, s ^ 3 * y)) ∧
    -- 4. Discriminant scaling and j-invariant preservation under quadratic twists
    (∀ (K : Type*) [CommRing K] (a b d : K),
      weierstrassDisc (a * d ^ 2) (b * d ^ 3) = d ^ 6 * weierstrassDisc a b ∧
      (4 * (a * d ^ 2) ^ 3) * (4 * a ^ 3 + 27 * b ^ 2) =
        (4 * (a * d ^ 2) ^ 3 + 27 * (b * d ^ 3) ^ 2) * (4 * a ^ 3)) := by
  sorry

end OMA.S_mo_245575
