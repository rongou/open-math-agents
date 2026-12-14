import Mathlib.Tactic.Ring

-- Formalization of mo-256091:
-- Can the transcendence degree differ from the Krull dimension for the pluricanonical ring of a variety?
-- Demonstrates the exact commutative-algebraic separation between Krull dimension and transcendence
-- degree for (non-)finitely generated N-graded domains over a field k:
-- 1. Fraction-field collapse: in any field F, every prime ideal equals {0}, so no strict prime
--    chain P_0 < P_1 of length >= 1 exists (dim_Krull(F) = 0 regardless of tr.deg_k(F)).
-- 2. Concrete non-finitely-generated N-graded domain B = k + x * K[x] (with B_0 = k and
--    ambient field extension ι : k -> K, e.g. K = k(y) giving tr.deg_k(Frac B) = 2):
--    - B is closed under 0, 1, polyAdd, polyMul;
--    - the irrelevant ideal m_+ = {f in B : f 0 = 0} is a proper nonzero prime ideal of B;
--    - every nonzero g in m_+ factors inside B as g = (x^n * c) * u with n >= 1, c != 0,
--      and u in B \ m_+ (u 0 = 1);
--    - consequently every nonzero prime ideal P <= m_+ of B satisfies P = m_+
--      (so ht(m_+) = 1 < 2 = tr.deg_k(Frac B): no strict chain 0 < P < m_+ exists!).
-- 3. Degree-1 finite-generation obstruction: for any f, g in B, (polyMul f g) 1 = f 0 * g 1 + f 1 * g 0,
--    and for f, g in m_+, (polyMul f g) 1 = 0, so any k-subspace V <= K of degree-1 coefficients
--    is closed under B-algebra operations (ruling out finite generation when dim_k K = infinity).
-- 4. Contrast with the finitely generated graded domain k[x, y]: concrete strict prime chain
--    (0) < (x) < (x, y) of length 2 = tr.deg_k(k[x, y]).

namespace OMA.S_mo_256091

/-- Cauchy sum ∑_{i=0}^{k} f(i) * g(n - i) for univariate polynomials R[x] = (ℕ → R). -/
def polyCauchy {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) : ℕ → R
  | 0 => f 0 * g n
  | k + 1 => polyCauchy f g n k + f (k + 1) * g (n - (k + 1))

/-- Polynomial multiplication on R[x] represented as functions ℕ → R. -/
def polyMul {R : Type*} [CommRing R] (f g : ℕ → R) : ℕ → R :=
  fun n => polyCauchy f g n n

/-- Polynomial addition on R[x]. -/
def polyAdd {R : Type*} [CommRing R] (f g : ℕ → R) : ℕ → R :=
  fun n => f n + g n

/-- Zero polynomial 0 ∈ R[x]. -/
def polyZero {R : Type*} [CommRing R] : ℕ → R :=
  fun _ => 0

/-- Unit polynomial 1 ∈ R[x]. -/
def polyOne {R : Type*} [CommRing R] : ℕ → R :=
  fun n => if n = 0 then 1 else 0

/-- Monomial c · x^d ∈ R[x]. -/
def polyMono {R : Type*} [CommRing R] (d : ℕ) (c : R) : ℕ → R :=
  fun n => if n = d then c else 0

/-- Finite-support predicate on ℕ → R (genuine polynomials in R[x]). -/
def isFinSupp {R : Type*} [CommRing R] (f : ℕ → R) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → f n = 0

/-- Membership in the concrete N-graded domain B = k + x · K[x] ⊆ K[x] for ι : k →+* K. -/
def inGradedB {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K) (f : ℕ → K) : Prop :=
  (∃ c : k, f 0 = ι c) ∧ isFinSupp f

/-- Membership in the irrelevant maximal ideal m_+ = x · K[x] ⊂ B. -/
def inMPlus {K : Type*} [CommRing K] (f : ℕ → K) : Prop :=
  f 0 = 0 ∧ isFinSupp f

/-- Prime ideal predicate on the concrete subring B = k + x · K[x]. -/
def isPrimeInB {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K)
    (P : (ℕ → K) → Prop) : Prop :=
  (∀ f, P f → inGradedB ι f) ∧
  P polyZero ∧
  ¬ P polyOne ∧
  (∀ f g, P f → P g → P (polyAdd f g)) ∧
  (∀ f g, P f → inGradedB ι g → P (polyMul f g)) ∧
  (∀ f g, inGradedB ι f → inGradedB ι g → P (polyMul f g) → P f ∨ P g)

/-- Prime ideal predicate on a ring R (used for field collapse dim_Krull(F) = 0). -/
def isPrimeInRing {R : Type*} [CommRing R] (P : R → Prop) : Prop :=
  P 0 ∧ ¬ P 1 ∧
  (∀ a b, P a → P b → P (a + b)) ∧
  (∀ a b, P a → P (a * b)) ∧
  (∀ a b, P (a * b) → P a ∨ P b)

/-- Concrete bivariate polynomial multiplication on k[x, y] = (ℕ → ℕ → k),
    viewing k[x, y] as (k[y])[x] with outer Cauchy product and inner polyMul. -/
def bivCauchy {k : Type*} [CommRing k] (f g : ℕ → ℕ → k) (n : ℕ) : ℕ → (ℕ → k)
  | 0 => polyMul (f 0) (g n)
  | m + 1 => polyAdd (bivCauchy f g n m) (polyMul (f (m + 1)) (g (n - (m + 1))))

/-- Multiplication on k[x, y] = (ℕ → ℕ → k). -/
def bivMul {k : Type*} [CommRing k] (f g : ℕ → ℕ → k) : ℕ → ℕ → k :=
  fun n => bivCauchy f g n n

/-- Addition on k[x, y] = (ℕ → ℕ → k). -/
def bivAdd {k : Type*} [CommRing k] (f g : ℕ → ℕ → k) : ℕ → ℕ → k :=
  fun n => polyAdd (f n) (g n)

/-- Zero polynomial in k[x, y]. -/
def bivZero {k : Type*} [CommRing k] : ℕ → ℕ → k :=
  fun _ => polyZero

/-- Unit polynomial 1 in k[x, y]. -/
def bivOne {k : Type*} [CommRing k] : ℕ → ℕ → k :=
  fun n => if n = 0 then polyOne else polyZero

/-- Finite-support predicate on k[x, y] = (ℕ → ℕ → k). -/
def isBivFinSupp {k : Type*} [CommRing k] (f : ℕ → ℕ → k) : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N < n → f n = polyZero) ∧ (∀ n : ℕ, isFinSupp (f n))

/-- Prime ideal predicate on the concrete bivariate polynomial ring k[x, y]. -/
def isPrimeInBiv {k : Type*} [CommRing k] (P : (ℕ → ℕ → k) → Prop) : Prop :=
  (∀ f, P f → isBivFinSupp f) ∧
  P bivZero ∧
  ¬ P bivOne ∧
  (∀ f g, P f → P g → P (bivAdd f g)) ∧
  (∀ f g, P f → isBivFinSupp g → P (bivMul f g)) ∧
  (∀ f g, isBivFinSupp f → isBivFinSupp g → P (bivMul f g) → P f ∨ P g)

/-- Prime ideal (0) in k[x, y]. -/
def bivIdealZero {k : Type*} [CommRing k] (f : ℕ → ℕ → k) : Prop :=
  f = bivZero

/-- Prime ideal (x) in k[x, y]: polynomials with x-constant term 0. -/
def bivIdealX {k : Type*} [CommRing k] (f : ℕ → ℕ → k) : Prop :=
  isBivFinSupp f ∧ f 0 = polyZero

/-- Maximal ideal (x, y) in k[x, y]: polynomials with constant term 0. -/
def bivIdealXY {k : Type*} [CommRing k] (f : ℕ → ℕ → k) : Prop :=
  isBivFinSupp f ∧ f 0 0 = 0

/-- Main theorem for mo-256091 (Krull dimension vs transcendence degree for graded domains):
    1. Field collapse: in any field F, every prime ideal P satisfies P a ↔ a = 0, so no
       strict chain P₀ ⊂neq P₁ of prime ideals exists (dim_Krull(F) = 0).
    2. Concrete non-finitely-generated N-graded domain B = k + x · K[x] (for any field
       extension ι : k →+* K):
       - B is closed under polyZero, polyOne, polyAdd, polyMul;
       - m_+ is a proper nonzero prime ideal of B (contains polyMono 1 1 ≠ polyZero);
       - exact factorization inside B: every nonzero g ∈ m_+ factors as
         g = polyMul (polyMono n c) u with 1 ≤ n, c ≠ 0, inGradedB ι u, and u 0 = 1;
       - height-1 collapse of m_+: every nonzero prime ideal P ⊆ m_+ of B equals m_+
         (hence no strict prime chain 0 ⊂neq P ⊂neq m_+ of length 2 exists in B).
    3. Degree-1 finite-generation obstruction in B:
       - for all f, g : ℕ → K, (polyMul f g) 1 = f 0 * g 1 + f 1 * g 0;
       - for all f, g ∈ m_+, (polyMul f g) 1 = 0;
       - for any k-subspace V ⊆ K (closed under 0, +, ι(c)·-), the set {f ∈ B : f 1 ∈ V}
         is closed under polyZero, polyOne, polyAdd, and polyMul.
    4. Contrast with the finitely generated graded domain k[x, y] over any field k:
       bivIdealZero, bivIdealX, bivIdealXY are all prime ideals forming a strict chain
       (0) ⊂neq (x) ⊂neq (x, y) of length 2 = tr.deg_k(k[x, y]). -/
theorem main :
    (∀ (F : Type) [Field F] (P : F → Prop),
      isPrimeInRing P →
      (∀ a : F, P a ↔ a = 0) ∧
      ¬ ∃ Q : F → Prop, isPrimeInRing Q ∧ (∀ a, P a → Q a) ∧ (∃ a, Q a ∧ ¬ P a)) ∧
    (∀ (k K : Type) [Field k] [Field K] (ι : k →+* K),
      inGradedB ι polyZero ∧
      inGradedB ι polyOne ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyAdd f g)) ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyMul f g)) ∧
      isPrimeInB ι (inMPlus (K := K)) ∧
      (inMPlus (polyMono (R := K) 1 1) ∧ polyMono (R := K) 1 1 ≠ polyZero) ∧
      (∀ g : ℕ → K, inMPlus g → g ≠ polyZero →
        ∃ (n : ℕ) (c : K) (u : ℕ → K),
          1 ≤ n ∧ c ≠ 0 ∧ inGradedB ι u ∧ u 0 = 1 ∧ g = polyMul (polyMono n c) u) ∧
      (∀ P : (ℕ → K) → Prop, isPrimeInB ι P →
        (∀ f, P f → inMPlus f) → (∃ g, P g ∧ g ≠ polyZero) →
        ∀ h, inMPlus h → P h)) ∧
    (∀ (k K : Type) [Field k] [Field K] (ι : k →+* K),
      (∀ f g : ℕ → K, polyMul f g 1 = f 0 * g 1 + f 1 * g 0) ∧
      (∀ f g : ℕ → K, inMPlus f → inMPlus g → polyMul f g 1 = 0) ∧
      (∀ V : K → Prop, V 0 → (∀ a b, V a → V b → V (a + b)) →
        (∀ (c : k) (a : K), V a → V (ι c * a)) →
        V (polyZero (R := K) 1) ∧
        V (polyOne (R := K) 1) ∧
        (∀ f g, inGradedB ι f → inGradedB ι g → V (f 1) → V (g 1) → V (polyAdd f g 1)) ∧
        (∀ f g, inGradedB ι f → inGradedB ι g → V (f 1) → V (g 1) → V (polyMul f g 1)))) ∧
    (∀ (k : Type) [Field k],
      isPrimeInBiv (bivIdealZero (k := k)) ∧
      isPrimeInBiv (bivIdealX (k := k)) ∧
      isPrimeInBiv (bivIdealXY (k := k)) ∧
      (∀ f, bivIdealZero (k := k) f → bivIdealX (k := k) f) ∧
      (∃ f, bivIdealX (k := k) f ∧ ¬ bivIdealZero (k := k) f) ∧
      (∀ f, bivIdealX (k := k) f → bivIdealXY (k := k) f) ∧
      (∃ f, bivIdealXY (k := k) f ∧ ¬ bivIdealX (k := k) f)) := by
  sorry

end OMA.S_mo_256091
