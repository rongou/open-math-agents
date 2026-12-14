import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivative

/-!
# About the Inverse Function Theorem in the Etale Topology (MO 414229)

Why does the naive statement "if `df_p` is an isomorphism then `X x_S V -> V` is an isomorphism
for some etale neighborhood `V -> S`" fail, and what is the true etale inverse function theorem?

We formalize four complementary results over arbitrary rings and fields:
1. **Failure of the naive statement & no Zariski section**: For `f(x) = x^2` on `G_m` in
   `char != 2`, `f'(x) = 2x != 0`, yet every base change `X x_S V -> V` over a point mapping to
   `y^2 != 0` still has two distinct points `(y, v) != (-y, v)` in its fiber (never an
   isomorphism), and there is no rational section `P^2 = X * Q^2` in `K[X]`.
2. **True Etale IFT (Clopen Diagonal Splitting)**: For any polynomial `P` over a domain `R`,
   the difference quotient `diffQuot P x y` satisfies `P(x) - P(y) = (x - y) * diffQuot P x y`
   and `diffQuot P y y = P'(y)`. On the etale locus `U = {x | P'(x) != 0}`, the fiber product
   `U x_S U = {(x, y) | P(x) = P(y)}` splits as a disjoint union of the diagonal `Delta = {x = y}`
   (isomorphic to `U`) and the off-diagonal locus `W = {diffQuot P x y = 0}`.
3. **Formal Etaleness (Unique Infinitesimal Lifting)**: Evaluation of `P` on the dual numbers
   `R[eps]/(eps^2)` is a ring homomorphism, and whenever `P'(a) != 0` over a field `K`, every
   tangent vector lifts uniquely.
4. **Henselian / Newton Quadratic Lifting**: Exact 2nd-order Taylor expansion of any polynomial
   `P`, yielding quadratic convergence `m^2 | P(a_1)` and `m^2 | (1 - P'(a_1) u_1)` for the
   Newton step `a_1 = a - u * P(a)` whenever `m | P(a)` and `m | (1 - P'(a) u)`.
-/

namespace OMA.S_mo_414229

/-- Explicit difference quotient `(P(x) - P(y)) / (x - y)` of a polynomial `P`, defined as
`sum_{k} coeff_k * sum_{j < k} x^j y^(k - 1 - j)`. -/
def diffQuot {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) : R :=
  P.sum fun k c => c * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)

/-- Dual-number evaluation `P(a + eps * b) = (P(a), P'(a) * b)` in `R[eps]/(eps^2)`. -/
noncomputable def evalDual {R : Type*} [CommRing R] (P : Polynomial R) (a b : R) : R × R :=
  (P.eval a, (Polynomial.derivative P).eval a * b)

/-- Addition in the dual numbers `R[eps]/(eps^2)`. -/
def dualAdd {R : Type*} [CommRing R] (u v : R × R) : R × R :=
  (u.1 + v.1, u.2 + v.2)

/-- Multiplication in the dual numbers `R[eps]/(eps^2)`. -/
def dualMul {R : Type*} [CommRing R] (u v : R × R) : R × R :=
  (u.1 * v.1, u.1 * v.2 + u.2 * v.1)

/-- One Newton-Hensel step `a - u * P(a)`. -/
def newtonStep {R : Type*} [CommRing R] (P : Polynomial R) (a u : R) : R :=
  a - u * P.eval a

/-- One Newton-Schulz inverse-Jacobian step `u * (2 - P'(a1) * u)`. -/
noncomputable def newtonInvStep {R : Type*} [CommRing R] (P : Polynomial R) (a1 u : R) : R :=
  u * (2 - (Polynomial.derivative P).eval a1 * u)

theorem main :
    -- 1. Failure of the naive etale IFT statement and non-existence of a Zariski-open section
    --    for f(x) = x^2 on G_m in char != 2.
    ((∀ {K : Type*} [Field K], (2 : K) ≠ 0 →
        ∀ {V : Type*} (φ : V → K) (v : V) (y : K), y ≠ 0 → φ v = y ^ 2 →
          ∃ p1 p2 : {p : K × V // p.1 ^ 2 = φ p.2},
            p1.1.2 = v ∧ p2.1.2 = v ∧ p1 ≠ p2) ∧
     (∀ {K : Type*} [Field K] (P Q : Polynomial K), Q ≠ 0 →
        P ^ 2 ≠ Polynomial.X * Q ^ 2)) ∧
    -- 2. True Etale IFT (Clopen Diagonal Splitting of U x_S U):
    --    P(x) - P(y) = (x - y) * diffQuot P x y, diffQuot P y y = P'(y), and on U = {P' != 0},
    --    the diagonal {x = y} and off-diagonal {diffQuot P x y = 0} are disjoint and cover U x_S U.
    ((∀ {R : Type*} [CommRing R] (P : Polynomial R) (x y : R),
        P.eval x - P.eval y = (x - y) * diffQuot P x y ∧
        diffQuot P y y = (Polynomial.derivative P).eval y) ∧
     (∀ {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R) (x y : R),
        (Polynomial.derivative P).eval y ≠ 0 →
        (P.eval x = P.eval y ↔ x = y ∨ diffQuot P x y = 0) ∧
        ¬ (x = y ∧ diffQuot P x y = 0))) ∧
    -- 3. Formal Etaleness (Unique Infinitesimal Lifting over R[eps]/(eps^2)):
    --    evalDual is a ring homomorphism, and whenever P'(a) != 0, every tangent vector lifts uniquely.
    ((∀ {R : Type*} [CommRing R] (P Q : Polynomial R) (a b : R),
        evalDual (P + Q) a b = dualAdd (evalDual P a b) (evalDual Q a b) ∧
        evalDual (P * Q) a b = dualMul (evalDual P a b) (evalDual Q a b)) ∧
     (∀ {K : Type*} [Field K] (P : Polynomial K) (a w : K),
        (Polynomial.derivative P).eval a ≠ 0 →
        ∃! b : K, evalDual P a b = (P.eval a, w))) ∧
    -- 4. Hensel-Newton Quadratic Lifting: exact 2nd-order Taylor remainder and quadratic convergence
    --    of both the root and the approximate inverse derivative.
    ((∀ {R : Type*} [CommRing R] (P : Polynomial R) (a h : R),
        ∃ r : R, P.eval (a + h) = P.eval a + (Polynomial.derivative P).eval a * h + h ^ 2 * r) ∧
     (∀ {R : Type*} [CommRing R] (P : Polynomial R) (a u m : R),
        m ∣ P.eval a → m ∣ (1 - (Polynomial.derivative P).eval a * u) →
        let a1 := newtonStep P a u
        let u1 := newtonInvStep P a1 u
        m ∣ (a1 - a) ∧
        m ^ 2 ∣ P.eval a1 ∧
        m ^ 2 ∣ (1 - (Polynomial.derivative P).eval a1 * u1))) := by
  sorry

end OMA.S_mo_414229
