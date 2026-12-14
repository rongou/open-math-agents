import Mathlib.Tactic.Ring

/-!
# Number of Secondary Invariants for Finite & Cyclic Groups (MO 394469)

Formalization of Derksen–Kemper Theorem 3.9.1 (`|G| * s = ∏ deg(f_i)`) and
character-dependent bounds for finite cyclic group representations
`β : ℤ/mℤ → GL(V)` with character weights `w_1, ..., w_n`:
1. General Hilbert/Molien series proof of `|G| * s = ∏ d_i` via the cleared-
   denominator polynomial identity evaluated at `t = 1`.
2. Concrete monomial free-module decomposition of `k[x_1, ..., x_n]^G` over
   `A = k[x_1^{d_1}, ..., x_n^{d_n}]` (with `m ∣ d_i * w_i`) and exact kernel
   count `|ker β| = gcd(m, w_1, ..., w_n)`.
3. Exact constructive fiber-counting theorem
   `(m / gcd(m, w_1, ..., w_n)) * s = ∏ d_i`, minimal pure-power primary degrees
   `d_i = m / gcd(m, w_i)`, and sharp upper bound `s ≤ m^(n - 1)` for faithful
   cyclic representations (with equality when every `gcd(m, w_i) = 1`).
4. Concrete cyclic examples for `G = ℤ/6ℤ` in dimension `n = 2`: weights `[2, 3]`
   giving `s = 1` (polynomial ring) vs. weights `[1, 1]` giving `s = 6` (sharp bound).
-/

namespace OMA.S_mo_394469

/-- Product of a list of natural numbers. -/
def listProd : List ℕ → ℕ
  | [] => 1
  | d :: ds => d * listProd ds

/-- Cyclotomic-style quotient polynomial `Φ_d(t) = ∑_{k=0}^{d-1} t^k` evaluated at `t : ℤ`. -/
def phiEval : ℕ → ℤ → ℤ
  | 0, _ => 0
  | d + 1, t => phiEval d t + t ^ d

/-- Product `∏_{d ∈ ds} Φ_d(t)` evaluated at `t : ℤ`. -/
def prodPhiEval : List ℕ → ℤ → ℤ
  | [], _ => 1
  | d :: ds, t => phiEval d t * prodPhiEval ds t

/-- Numerator `∑_{e ∈ es} t^e` of the Hilbert series of secondary invariants at `t : ℤ`. -/
def secNumEval : List ℕ → ℤ → ℤ
  | [], _ => 0
  | e :: es, t => t ^ e + secNumEval es t

/-- Weighted sum `∑_i w_i * a_i` for a list of weights `ws` and exponents `as`. -/
def weightSum : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, a :: as => w * a + weightSum ws as

/-- Greatest common divisor `gcd(m, w_1, ..., w_n)` controlling `|ker β|`. -/
def listGcd (m : ℕ) : List ℕ → ℕ
  | [] => m
  | w :: ws => Nat.gcd w (listGcd m ws)

/-- Number of elements `r ∈ {0, ..., m - 1}` in `ker β = {r | ∀ w ∈ ws, m ∣ r * w}`. -/
def kernelCount (m : ℕ) (ws : List ℕ) : ℕ :=
  ((List.range m).filter (fun r => ws.all (fun w => decide (r * w % m = 0)))).length

/-- All remainder exponent tuples `r ∈ ∏_i {0, ..., d_i - 1}`. -/
def allTuples : List ℕ → List (List ℕ)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap (fun r => (allTuples ds).map (fun rs => r :: rs))

/-- Number of secondary monomial invariants `x^r` (`r_i < d_i`, `∑ w_i r_i ≡ 0 (mod m)`). -/
def secondaryCount (m : ℕ) (ws ds : List ℕ) : ℕ :=
  ((allTuples ds).filter (fun rs => decide (weightSum ws rs % m = 0))).length

/-- Componentwise quotient-and-remainder decomposition `a_i = q_i * d_i + r_i`. -/
def decompTuple : List ℕ → List ℕ → List ℕ × List ℕ
  | [], _ => ([], [])
  | _, [] => ([], [])
  | d :: ds, a :: as =>
    let (qs, rs) := decompTuple ds as
    (a / d :: qs, a % d :: rs)

/-- Componentwise reconstruction `q_i * d_i + r_i`. -/
def recombTuple : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | d :: ds, q :: qs, r :: rs => (q * d + r) :: recombTuple ds qs rs

/-- Validity of pure-power primary degrees `ds` for cyclic weights `ws` modulo `m`:
same length, every `d_i > 0`, and every `m ∣ d_i * w_i` (so `x_i^{d_i}` is `G`-invariant). -/
def ValidPrimaryDegs (m : ℕ) : List ℕ → List ℕ → Prop
  | [], [] => True
  | w :: ws, d :: ds => 0 < d ∧ m ∣ d * w ∧ ValidPrimaryDegs m ws ds
  | _, _ => False

/-- Minimal pure-power primary degrees `d_i = m / gcd(m, w_i)` for weights `ws` mod `m`. -/
def minPrimaryDegs (m : ℕ) (ws : List ℕ) : List ℕ :=
  ws.map (fun w => m / Nat.gcd m w)

/-- Pointwise remainder bound `r_i < d_i` for all coordinates. -/
def TupleBounded : List ℕ → List ℕ → Prop
  | [], [] => True
  | d :: ds, r :: rs => r < d ∧ TupleBounded ds rs
  | _, _ => False

/-- Part 1 (General Derksen–Kemper Theorem 3.9.1 via Hilbert/Molien Series):
Whenever the cleared-denominator Hilbert/Molien polynomial identity holds with
`Q(1) ≠ 0`, evaluating at `t = 1` forces `|G| * s = ∏ d_i`. -/
def Part1 : Prop :=
  ∀ (gOrd : ℕ) (ds es : List ℕ) (Q R : ℤ → ℤ),
    Q 1 ≠ 0 →
    (∀ t : ℤ,
      (gOrd : ℤ) * secNumEval es t * Q t =
        prodPhiEval ds t * (Q t + (1 - t) * R t)) →
    gOrd * es.length = listProd ds

/-- Part 2 (Concrete Cyclic Group Monomial Decomposition & Kernel Size):
For any `m > 0`, weights `ws`, and valid primary degrees `ds`:
(a) every exponent tuple `a` of length `ds.length` decomposes uniquely into
`(q, r)` with `r_i < d_i` and `recombTuple ds q r = a`;
(b) `a` is `G`-invariant (`weightSum ws a % m = 0`) iff its remainder `r` is
`G`-invariant (`weightSum ws r % m = 0`);
(c) the kernel of `β : ℤ/mℤ → GL(V)` has exact cardinality `gcd(m, w_1, ..., w_n)`. -/
def Part2 : Prop :=
  ∀ (m : ℕ) (ws ds : List ℕ), 0 < m → ValidPrimaryDegs m ws ds →
    (∀ a : List ℕ, a.length = ds.length →
      let p := decompTuple ds a
      TupleBounded ds p.2 ∧
      recombTuple ds p.1 p.2 = a ∧
      (weightSum ws a % m = 0 ↔ weightSum ws p.2 % m = 0) ∧
      ∀ q' r' : List ℕ, q'.length = ds.length → TupleBounded ds r' →
        recombTuple ds q' r' = a → q' = p.1 ∧ r' = p.2) ∧
    kernelCount m ws = listGcd m ws

/-- Part 3 (Exact Constructive Fiber Count & Character-Dependent Upper Bound):
(a) `(m / gcd(m, w_1, ..., w_n)) * secondaryCount m ws ds = listProd ds`;
(b) `minPrimaryDegs m ws` is valid for every `m > 0`;
(c) for any faithful cyclic representation (`listGcd m ws = 1`) of dimension
`n = ws.length ≥ 1`, `secondaryCount m ws (minPrimaryDegs m ws) ≤ m ^ (n - 1)`,
with equality whenever `∀ w ∈ ws, Nat.gcd m w = 1`. -/
def Part3 : Prop :=
  (∀ (m : ℕ) (ws ds : List ℕ), 0 < m → ValidPrimaryDegs m ws ds →
    (m / listGcd m ws) * secondaryCount m ws ds = listProd ds) ∧
  (∀ (m : ℕ) (ws : List ℕ), 0 < m → ValidPrimaryDegs m ws (minPrimaryDegs m ws)) ∧
  (∀ (m : ℕ) (ws : List ℕ), 0 < m → 0 < ws.length → listGcd m ws = 1 →
    secondaryCount m ws (minPrimaryDegs m ws) ≤ m ^ (ws.length - 1) ∧
    ((∀ w ∈ ws, Nat.gcd m w = 1) →
      secondaryCount m ws (minPrimaryDegs m ws) = m ^ (ws.length - 1)))

/-- Part 4 (Concrete `ℤ/6ℤ` Dimension-2 Examples):
Weights `[2, 3]` give a faithful representation with `s = 1` (polynomial ring
`k[x_1^3, x_2^2]`), while weights `[1, 1]` give a faithful representation
attaining the sharp bound `s = 6 = 6^(2 - 1)`. -/
def Part4 : Prop :=
  listGcd 6 [2, 3] = 1 ∧
  minPrimaryDegs 6 [2, 3] = [3, 2] ∧
  secondaryCount 6 [2, 3] (minPrimaryDegs 6 [2, 3]) = 1 ∧
  listGcd 6 [1, 1] = 1 ∧
  minPrimaryDegs 6 [1, 1] = [6, 6] ∧
  secondaryCount 6 [1, 1] (minPrimaryDegs 6 [1, 1]) = 6

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_394469
