import Mathlib.Tactic.Ring

namespace OMA.S_mo_406342

/-!
# Existence of Genus 0 Solutions for First-Order Linear ODEs (`mo-406342`)

Consider a first-order linear ODE with polynomial coefficients
`a(x) y'(x) + b(x) y(x) = 0`.
An algebraic solution of cyclic (Kummer) type `y^m = c * ∏_i (x - r_i)^{k_i}`
corresponds to `b(x)/a(x) = -(1/m) * ∑_i k_i / (x - r_i)`.

We formalize:
1. **Riemann–Hurwitz Genus & Exact Necessary-and-Sufficient Genus-0 Criterion**:
   For any irreducible cyclic Kummer cover of degree `m ≥ 1` with finite exponents
   `ks : List ℤ` (and exponent `-ks.sum` at `∞`), we prove `twoGenus m ks ≥ 0`,
   `branchCount m ks ≠ 1`, and the exact classification
   `twoGenus m ks = 0 ↔ branchCount m ks ≤ 2`.
2. **Concrete Verification of All Three Examples**:
   - Example 1: `(1 - 4x)(1 - x) y'(x) = -2 y(x)` (genus 0, `m = 3`, 2 branch points,
     explicit rational parametrizations in `t` and `z = 1/t`).
   - Example 2: `(1 - 4x) x y'(x) = -2 y(x)` (genus 0, `m = 1`, 0 branch points,
     explicit rational solution `y(x) = (4x - 1)^2 / x^2`).
   - Example 3: `2(1 - x)(x + 1) y'(x) + x y(x) = 0` (genus 1, `m = 4`, 3 branch points).
3. **Pullback Coordinate Change & Zeros of `Q(z)` vs. Zeros of `x'(z)`**:
   - Universal rational parametrization of 2-branch-point genus-0 Kummer covers
     `x(z) = (r₂ z^m - r₁)/(z^m - 1)`, `y(z) = z^(-d)` showing exact coincidence of
     the finite zeros of `Q(z)` and `x'(z)` for `m ≥ 2` (and failure for `m = 1`
     via Example 2).
   - General polynomial pole-singularity theorem: if `y(z) = P(z)/Q(z)` with
     `Q(z) = (z - z₀)^d Q₁(z)` (`d ≥ 1`, `P(z₀) ≠ 0`, `Q₁(z₀) ≠ 0`) solves the
     cleared-denominator pullback ODE
     `A(z) (P'(z) Q(z) - P(z) Q'(z)) + B(z) P(z) Q(z) X'(z) = 0`,
     then necessarily `A(z₀) = 0`.
-/

/-- Ramification degree contribution `m - gcd(m, |k|)` at a point with exponent `k`. -/
def ramContrib (m : ℕ) (k : ℤ) : ℕ :=
  m - Nat.gcd m k.natAbs

/-- Total ramification degree of the cyclic cover `y^m = ∏ (x - r_i)^{k_i}` over `ℙ¹`,
including the point at infinity with exponent `-ks.sum`. -/
def totalRam (m : ℕ) (ks : List ℤ) : ℕ :=
  (ks.map (ramContrib m)).sum + ramContrib m (-ks.sum)

/-- Number of branch points in `ℙ¹ = 𝔸¹ ∪ {∞}` (points where `m ∤ k`). -/
def branchCount (m : ℕ) (ks : List ℤ) : ℕ :=
  (ks.filter (fun k => decide (¬ (m ∣ k.natAbs)))).length +
    if m ∣ (-ks.sum).natAbs then 0 else 1

/-- Irreducibility condition for `y^m = c ∏ (x - r_i)^{k_i}`: `m ≥ 1` and
`gcd(m, k₁, ..., k_s) = 1`. -/
def isIrreducibleKummer (m : ℕ) (ks : List ℤ) : Prop :=
  1 ≤ m ∧ ks.foldl (fun g k => Nat.gcd g k.natAbs) m = 1

/-- `2g` given by the Riemann–Hurwitz formula `2g - 2 = -2m + totalRam m ks`. -/
def twoGenus (m : ℕ) (ks : List ℤ) : ℤ :=
  2 - 2 * (m : ℤ) + (totalRam m ks : ℤ)

/-- Rational parametrization `(x₁(t), y₁(t))` of Example 1, with derivatives. -/
def ex1X (t : ℚ) : ℚ := (t ^ 3 - 1) / (t ^ 3 - 4)
def ex1Y (t : ℚ) : ℚ := t ^ 2
def ex1XDeriv (t : ℚ) : ℚ := (-9 * t ^ 2) / (t ^ 3 - 4) ^ 2
def ex1YDeriv (t : ℚ) : ℚ := 2 * t

/-- Inverted rational parametrization `(x₁b(z), y₁b(z))` of Example 1 (`z = 1/t`),
where the finite zero set of `Q(z) = z^2` coincides with that of `x₁b'(z)`. -/
def ex1bX (z : ℚ) : ℚ := (1 - z ^ 3) / (1 - 4 * z ^ 3)
def ex1bY (z : ℚ) : ℚ := 1 / z ^ 2
def ex1bXDeriv (z : ℚ) : ℚ := (9 * z ^ 2) / (1 - 4 * z ^ 3) ^ 2
def ex1bYDeriv (z : ℚ) : ℚ := -2 / z ^ 3

/-- Explicit rational solution `y₂(x) = (4x - 1)^2 / x^2` of Example 2 and its derivative. -/
def ex2Y (x : ℚ) : ℚ := (4 * x - 1) ^ 2 / x ^ 2
def ex2YDeriv (x : ℚ) : ℚ := 2 * (4 * x - 1) / x ^ 3

/-- Universal rational parametrization `x(z) = (r₂ z^m - r₁)/(z^m - 1)` of a 2-branch-point
genus-0 Kummer cover with branch points `r₁ ≠ r₂`, and its derivative. -/
def kummerX (r₁ r₂ : ℚ) (m : ℕ) (z : ℚ) : ℚ :=
  (r₂ * z ^ m - r₁) / (z ^ m - 1)

def kummerXDeriv (r₁ r₂ : ℚ) (m : ℕ) (z : ℚ) : ℚ :=
  ((m : ℚ) * (r₁ - r₂) * z ^ (m - 1)) / (z ^ m - 1) ^ 2

/-- Evaluation of a univariate polynomial in `ℚ[z]` represented by its coefficient list
(constant term first). -/
def evalPoly : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, z => c + z * evalPoly cs z

/-- Formal derivative of a polynomial in `ℚ[z]`. -/
def derivPolyAux (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => ((k : ℚ) * c) :: derivPolyAux (k + 1) cs

def derivPoly : List ℚ → List ℚ
  | [] => []
  | _ :: cs => derivPolyAux 1 cs

/-- Addition and multiplication of polynomials in `ℚ[z]`. -/
def polyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

/-- Main theorem establishing the exact necessary and sufficient genus-0 criterion
for first-order linear ODEs with Kummer algebraic solutions, verifying Examples 1–3,
and characterizing the zeros of `Q(z)` vs. `x'(z)` under rational reparametrization. -/
theorem main :
    -- Part 1: Exact Riemann–Hurwitz genus-0 classification for all irreducible cyclic covers
    (∀ m : ℕ, ∀ ks : List ℤ, isIrreducibleKummer m ks →
      0 ≤ twoGenus m ks ∧
      branchCount m ks ≠ 1 ∧
      (twoGenus m ks = 0 ↔ branchCount m ks ≤ 2)) ∧
    -- Part 2: Example 1 ((1 - 4x)(1 - x) y'(x) = -2 y(x), genus 0)
    ((∀ x : ℚ, x ≠ 1 / 4 → x ≠ 1 →
        (-2 : ℚ) / ((1 - 4 * x) * (1 - x)) =
          (2 / 3) / (x - 1 / 4) - (2 / 3) / (x - 1)) ∧
      isIrreducibleKummer 3 [2, -2] ∧
      branchCount 3 [2, -2] = 2 ∧
      twoGenus 3 [2, -2] = 0 ∧
      (∀ t : ℚ, t ^ 3 ≠ 4 →
        (ex1X t - 1) ^ 2 * (ex1Y t) ^ 3 = (4 * ex1X t - 1) ^ 2 ∧
        (1 - 4 * ex1X t) * (1 - ex1X t) * ex1YDeriv t + 2 * ex1Y t * ex1XDeriv t = 0) ∧
      (∀ z : ℚ, z ≠ 0 → 4 * z ^ 3 ≠ 1 →
        (ex1bX z - 1) ^ 2 * (ex1bY z) ^ 3 = (4 * ex1bX z - 1) ^ 2 ∧
        (1 - 4 * ex1bX z) * (1 - ex1bX z) * ex1bYDeriv z + 2 * ex1bY z * ex1bXDeriv z = 0) ∧
      (∀ z : ℚ, 4 * z ^ 3 ≠ 1 → (z ^ 2 = 0 ↔ ex1bXDeriv z = 0))) ∧
    -- Part 3: Example 2 ((1 - 4x) x y'(x) = -2 y(x), genus 0 rational solution)
    ((∀ x : ℚ, x ≠ 1 / 4 → x ≠ 0 →
        (-2 : ℚ) / ((1 - 4 * x) * x) = 2 / (x - 1 / 4) - 2 / x) ∧
      isIrreducibleKummer 1 [2, -2] ∧
      branchCount 1 [2, -2] = 0 ∧
      twoGenus 1 [2, -2] = 0 ∧
      (∀ x : ℚ, x ≠ 0 →
        ex2Y x = 16 - 8 / x + 1 / x ^ 2 ∧
        (1 - 4 * x) * x * ex2YDeriv x + 2 * ex2Y x = 0)) ∧
    -- Part 4: Example 3 (2(1 - x)(x + 1) y'(x) + x y(x) = 0, genus 1)
    ((∀ x : ℚ, x ≠ 1 → x ≠ -1 →
        -x / (2 * (1 - x) * (x + 1)) = (1 / 4) / (x - 1) + (1 / 4) / (x + 1)) ∧
      isIrreducibleKummer 4 [1, 1] ∧
      branchCount 4 [1, 1] = 3 ∧
      twoGenus 4 [1, 1] = 2 ∧
      (∀ x y y' : ℚ, y ≠ 0 → y ^ 4 = x ^ 2 - 1 → 4 * y ^ 3 * y' = 2 * x →
        2 * (1 - x) * (x + 1) * y' + x * y = 0)) ∧
    -- Part 5: Coordinate change & zeros of Q(z) vs. zeros of x'(z)
    ((∀ r₁ r₂ : ℚ, ∀ m d : ℕ, r₁ ≠ r₂ → 2 ≤ m → 1 ≤ d →
        ∀ z : ℚ, z ^ m ≠ 1 →
          (z ≠ 0 → (kummerX r₁ r₂ m z - r₁) / (kummerX r₁ r₂ m z - r₂) = z ^ m) ∧
          (z ^ d = 0 ↔ kummerXDeriv r₁ r₂ m z = 0)) ∧
      (∀ A B P Q₁ X' : List ℚ, ∀ z₀ : ℚ, ∀ d : ℕ, 1 ≤ d →
        evalPoly P z₀ ≠ 0 → evalPoly Q₁ z₀ ≠ 0 →
        let Q := polyMul (polyPow [-z₀, 1] d) Q₁
        (∀ z : ℚ,
          evalPoly A z * (evalPoly (derivPoly P) z * evalPoly Q z -
            evalPoly P z * evalPoly (derivPoly Q) z) +
          evalPoly B z * evalPoly P z * evalPoly Q z * evalPoly X' z = 0) →
        evalPoly A z₀ = 0)) := by
  sorry

end OMA.S_mo_406342
