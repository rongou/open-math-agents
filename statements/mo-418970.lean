import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_418970

/-- Normal-ordered element sum_{i,j} w(i,j) t^i d_t^j of the first Weyl algebra A_1(Q). -/
abbrev WeylPoly := Nat → Nat → ℚ

/-- Right multiplication by d_t on A_1(Q): (t^i d_t^j) * d_t = t^i d_t^{j+1}. -/
def mulD (w : WeylPoly) : WeylPoly :=
  fun i j => match j with
    | 0 => 0
    | j' + 1 => w i j'

/-- Right multiplication by t on A_1(Q) via the Weyl commutation d_t^j * t = t * d_t^j + j * d_t^{j-1}. -/
def mulT (w : WeylPoly) : WeylPoly :=
  fun i j =>
    (match i with | 0 => 0 | i' + 1 => w i' j) + ((j + 1 : Nat) : ℚ) * w i (j + 1)

/-- Right ideal t * D inside A_1(Q) (elements with zero t^0-component). -/
def inLeftIdealT (w : WeylPoly) : Prop :=
  ∀ j : Nat, w 0 j = 0

/-- Polynomial in d_t representing an element of the transfer bimodule D_{{0}->A^1} = D / t*D = Q[d_t]. -/
abbrev PolyD := Nat → ℚ

/-- Quotient projection D -> D / t*D = Q[d_t] extracting the t^0-coefficients. -/
def modT (w : WeylPoly) : PolyD :=
  fun j => w 0 j

/-- Finite-support predicate for polynomials in Q[d_t]. -/
def FinSupp (p : PolyD) : Prop :=
  ∃ N : Nat, ∀ j : Nat, N ≤ j → p j = 0

/-- Induced right action of d_t on D / t*D = Q[d_t]: d_t^n |-> d_t^{n+1}. -/
def actD (p : PolyD) : PolyD :=
  fun j => match j with
    | 0 => 0
    | j' + 1 => p j'

/-- Induced right action of t on D / t*D = Q[d_t]: d_t^n |-> n * d_t^{n-1}. -/
def actT (p : PolyD) : PolyD :=
  fun j => ((j + 1 : Nat) : ℚ) * p (j + 1)

/-- Right action of d_t * t on Q[d_t] (the presentation differential of Li*(D / D*(d_t * t))). -/
def actDT (p : PolyD) : PolyD :=
  actT (actD p)

/-- Right action of t * d_t on Q[d_t] (the presentation differential of Li*(D / D*(t * d_t))). -/
def actTD (p : PolyD) : PolyD :=
  actD (actT p)

/-- Constant polynomial c * 1 in Q[d_t]. -/
def constPoly (c : ℚ) : PolyD :=
  fun j => if j = 0 then c else 0

/-- Zero polynomial in Q[d_t]. -/
def zeroPoly : PolyD :=
  fun _ => 0

/-- Pointwise addition of polynomials in Q[d_t]. -/
def addPoly (p q : PolyD) : PolyD :=
  fun j => p j + q j

/-- Laurent polynomial sum_{k in Z} f(k) t^k in Q[t, t^{-1}]. -/
abbrev Laurent := Int → ℚ

/-- Finite-support predicate for Laurent polynomials in Q[t, t^{-1}]. -/
def FinSuppZ (f : Laurent) : Prop :=
  ∃ N : Int, ∀ k : Int, k ≤ -N ∨ N ≤ k → f k = 0

/-- Multiplication by t on Q[t, t^{-1}]: t^k |-> t^{k+1}. -/
def laurentMulT (f : Laurent) : Laurent :=
  fun k => f (k - 1)

/-- Main theorem for mo-418970 (Concrete pullback of the D-module Q[t, t^{-1}] to {0}):
    1. Concrete Weyl algebra A_1(Q) and transfer bimodule D / t*D = Q[d_t]:
       (a) exact Weyl commutator [d_t, t] = 1: w * (d_t * t) - w * (t * d_t) = w for all w in A_1(Q);
       (b) the right ideal t*D is preserved by right multiplication by d_t and t, and modT
           intertwines (mulD, mulT) with (actD, actT) on Q[d_t].
    2. Confirmation that Li*(j_* O_{G_m}) = Li*(D / D*(d_t * t)) = 0 (matching i^! Rj_* Q_{G_m} = 0):
       (a) actDT acts diagonally as (actDT p)(n) = (n + 1) * p(n);
       (b) actDT is a bijection on finite-support polynomials Q[d_t] (ker = 0 and coker = 0);
       (c) independently, in the Koszul complex Q[t, t^{-1}] --(*t)--> Q[t, t^{-1}],
           laurentMulT is a bijection on finite-support Laurent polynomials (confirming Li* = 0).
    3. Resolution of the Riemann-Hilbert paradox via the dual D-module j_! O_{G_m} = D / D*(t * d_t):
       (a) actTD acts diagonally as (actTD p)(n) = n * p(n);
       (b) ker(actTD) on Q[d_t] is 1-dimensional, equal to {constPoly c | c in Q} (with constPoly
           injective and constPoly 1 != zeroPoly);
       (c) im(actTD) on Q[d_t] is the exact codimension-1 hyperplane {q | q 0 = 0}, so
           constPoly 1 is not in im(actTD) and every q in Q[d_t] splits uniquely as
           q = constPoly (q 0) + actTD p (giving 1-dimensional cohomology in both degrees,
           matching i^{-1} Rj_* C_{C^*}). -/
theorem main :
    ((∀ (w : WeylPoly) (i j : Nat), mulT (mulD w) i j - mulD (mulT w) i j = w i j) ∧
      (∀ w : WeylPoly, inLeftIdealT w → inLeftIdealT (mulD w) ∧ inLeftIdealT (mulT w)) ∧
      (∀ (w : WeylPoly) (j : Nat),
        modT (mulD w) j = actD (modT w) j ∧ modT (mulT w) j = actT (modT w) j)) ∧
    ((∀ (p : PolyD) (n : Nat), actDT p n = ((n + 1 : Nat) : ℚ) * p n) ∧
      (∀ p : PolyD, FinSupp p → FinSupp (actDT p)) ∧
      (∀ p : PolyD, actDT p = zeroPoly → p = zeroPoly) ∧
      (∀ q : PolyD, FinSupp q → ∃ p : PolyD, FinSupp p ∧ actDT p = q) ∧
      (∀ f : Laurent, FinSuppZ f → FinSuppZ (laurentMulT f)) ∧
      (∀ f g : Laurent, laurentMulT f = laurentMulT g → f = g) ∧
      (∀ g : Laurent, FinSuppZ g → ∃ f : Laurent, FinSuppZ f ∧ laurentMulT f = g)) ∧
    ((∀ (p : PolyD) (n : Nat), actTD p n = ((n : Nat) : ℚ) * p n) ∧
      (∀ p : PolyD, FinSupp p → FinSupp (actTD p)) ∧
      (∀ p : PolyD, (FinSupp p ∧ actTD p = zeroPoly) ↔ ∃ c : ℚ, p = constPoly c) ∧
      (∀ c1 c2 : ℚ, constPoly c1 = constPoly c2 → c1 = c2) ∧
      constPoly 1 ≠ zeroPoly ∧
      (∀ q : PolyD, FinSupp q → ((∃ p : PolyD, FinSupp p ∧ actTD p = q) ↔ q 0 = 0)) ∧
      (¬ ∃ p : PolyD, FinSupp p ∧ actTD p = constPoly 1) ∧
      (∀ q : PolyD, FinSupp q →
        ∃ p : PolyD, FinSupp p ∧ q = addPoly (constPoly (q 0)) (actTD p))) := by
  sorry

end OMA.S_mo_418970
