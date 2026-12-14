import Mathlib.Init

namespace OMA.S_mo_423536

/-- An element of the Hurwitz maximal order `H ⊂ (-1, -1 / ℚ)` in the integral
    `ℤ`-basis `{1, i, j, ω}` where `ω = (1 + i + j + k) / 2`. -/
structure Hurwitz where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

/-- Additive zero `0 ∈ H`. -/
def hZero : Hurwitz := ⟨0, 0, 0, 0⟩

/-- Multiplicative identity `1 ∈ H`. -/
def hOne : Hurwitz := ⟨1, 0, 0, 0⟩

/-- The unique (up to units) ramified prime `π = 1 + i ∈ H` of reduced norm `2`. -/
def hPi : Hurwitz := ⟨1, 1, 0, 0⟩

/-- Exact multiplication in the Hurwitz maximal order `H` in the `{1, i, j, ω}` basis. -/
def hmul (p q : Hurwitz) : Hurwitz :=
  ⟨p.x0 * q.x0 - p.x1 * q.x1 - p.x1 * q.x2 - p.x1 * q.x3 +
      p.x2 * q.x1 - p.x2 * q.x2 - p.x3 * q.x2 - p.x3 * q.x3,
   p.x0 * q.x1 + p.x1 * q.x0 - p.x1 * q.x2 + p.x2 * q.x1 +
      p.x2 * q.x3 + p.x3 * q.x1 - p.x3 * q.x2,
   p.x0 * q.x2 - p.x1 * q.x2 - p.x1 * q.x3 + p.x2 * q.x0 +
      p.x2 * q.x1 + p.x2 * q.x3 + p.x3 * q.x1,
   p.x0 * q.x3 + 2 * p.x1 * q.x2 + p.x1 * q.x3 - 2 * p.x2 * q.x1 -
      p.x2 * q.x3 + p.x3 * q.x0 - p.x3 * q.x1 + p.x3 * q.x2 + p.x3 * q.x3⟩

/-- Quaternion conjugation in the `{1, i, j, ω}` basis. -/
def hconj (q : Hurwitz) : Hurwitz :=
  ⟨q.x0 + q.x3, -q.x1, -q.x2, -q.x3⟩

/-- Reduced norm `nrd(q) = q * q̄` in the `{1, i, j, ω}` basis. -/
def nrd (q : Hurwitz) : Int :=
  q.x0 * q.x0 + q.x1 * q.x1 + q.x2 * q.x2 + q.x3 * q.x3 +
    (q.x0 + q.x1 + q.x2) * q.x3

/-- Explicit list of all 24 units in `H^(1)` (the binary tetrahedral group `2T`). -/
def hurwitzUnits : List Hurwitz :=
  [ ⟨-1, -1, -1, 1⟩, ⟨-1, -1, -1, 2⟩, ⟨-1, -1, 0, 1⟩, ⟨-1, 0, -1, 1⟩,
    ⟨-1, 0, 0, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨0, -1, -1, 1⟩, ⟨0, -1, 0, 0⟩,
    ⟨0, -1, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, 0, -1⟩,
    ⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, -1⟩,
    ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, -1⟩, ⟨1, 0, 0, -1⟩, ⟨1, 0, 0, 0⟩,
    ⟨1, 0, 1, -1⟩, ⟨1, 1, 0, -1⟩, ⟨1, 1, 1, -2⟩, ⟨1, 1, 1, -1⟩ ]

/-- Explicit complete set of 4 left `H^(1)`-coset representatives for `H^(3)`:
    `1 + i + j`, `1 + i - j`, `1 - i + j`, `1 - i - j`. -/
def norm3Reps : List Hurwitz :=
  [ ⟨1, 1, 1, 0⟩, ⟨1, 1, -1, 0⟩, ⟨1, -1, 1, 0⟩, ⟨1, -1, -1, 0⟩ ]

/-- Auxiliary divisor sum `∑_{1 ≤ d ≤ k, d ∣ n} f d`. -/
def sumDivsAux (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumDivsAux n f k + if n % (k + 1) = 0 then f (k + 1) else 0

/-- Sum of `f d` over all positive divisors `d ∣ n`. -/
def sumDivs (n : Nat) (f : Nat → Nat) : Nat :=
  sumDivsAux n f n

/-- Sum-of-divisors function `σ₁(n) = ∑_{d ∣ n} d` (Dirichlet coefficients of `ζ(s)ζ(s - 1)`). -/
def sigma1 (n : Nat) : Nat :=
  sumDivs n (fun d => d)

/-- Sum of odd divisors `σ₁^{odd}(n) = ∑_{d ∣ n, 2 ∤ d} d`, the closed formula for
    `a_n = b_n = |H^(1) \ H^(n)|` with Dirichlet series `(1 - 2^(1 - s)) ζ(s) ζ(s - 1)`. -/
def sigma1Odd (n : Nat) : Nat :=
  sumDivs n (fun d => if d % 2 = 1 then d else 0)

/-- Main theorem for `mo-423536` (Number of cosets by quaternion order):
    1. `H` is an associative unital ring with multiplicative, positive-definite reduced norm
       (hence `H^(-n) = ∅` and `b_n = a_n` for `n ≥ 1`) and free left action of `H^(1)` on `H^(n)`.
    2. `H^(1)` consists of exactly the 24 pairwise distinct units in `hurwitzUnits`.
    3. Right multiplication by `π = 1 + i` (`nrd π = 2`) induces an `H^(1)`-equivariant
       bijection `H^(n) ≃ H^(2n)` for all `n ≥ 1`, proving `a_{2n} = a_n` directly on `H`.
    4. `H^(3)` decomposes uniquely into `4 = σ₁^{odd}(3)` disjoint left `H^(1)`-orbits.
    5. The closed formula `a_n = σ₁^{odd}(n)` satisfies the exact Dirichlet series identity
       `(1 - 2^(1 - s)) ζ(s) ζ(s - 1)` (`σ₁^{odd}(2m) + 2 σ₁(m) = σ₁(2m)`, `σ₁^{odd}(2m) = σ₁^{odd}(m)`,
       `σ₁^{odd}(2m + 1) = σ₁(2m + 1)`), `σ₁^{odd}(2^k) = 1`, and multiplicativity on coprime inputs. -/
theorem main :
    (∀ p q r : Hurwitz, hmul (hmul p q) r = hmul p (hmul q r)) ∧
    (∀ q : Hurwitz, hmul hOne q = q ∧ hmul q hOne = q) ∧
    (∀ q : Hurwitz, hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧ hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩) ∧
    (∀ p q : Hurwitz, nrd (hmul p q) = nrd p * nrd q) ∧
    (∀ q : Hurwitz, 0 ≤ nrd q ∧ (nrd q = 0 ↔ q = hZero)) ∧
    (∀ q u v : Hurwitz, 0 < nrd q → hmul u q = hmul v q → u = v) ∧
    (hurwitzUnits.length = 24 ∧ hurwitzUnits.Nodup ∧
      ∀ q : Hurwitz, nrd q = 1 ↔ q ∈ hurwitzUnits) ∧
    (nrd hPi = 2 ∧ ∀ q : Hurwitz, nrd q % 2 = 0 ↔ ∃ q' : Hurwitz, q = hmul q' hPi) ∧
    (norm3Reps.length = sigma1Odd 3 ∧
      (∀ q : Hurwitz, nrd q = 3 ↔ ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ q = hmul u r) ∧
      (∀ u₁ u₂ r₁ r₂ : Hurwitz,
        u₁ ∈ hurwitzUnits → u₂ ∈ hurwitzUnits → r₁ ∈ norm3Reps → r₂ ∈ norm3Reps →
        hmul u₁ r₁ = hmul u₂ r₂ → u₁ = u₂ ∧ r₁ = r₂)) ∧
    (∀ m : Nat, 1 ≤ m → sigma1Odd (2 * m) = sigma1Odd m) ∧
    (∀ n : Nat, n % 2 = 1 → sigma1Odd n = sigma1 n) ∧
    (∀ m : Nat, 1 ≤ m → sigma1Odd (2 * m) + 2 * sigma1 m = sigma1 (2 * m)) ∧
    (∀ k : Nat, sigma1Odd (2 ^ k) = 1) ∧
    (∀ m n : Nat, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 →
      sigma1Odd (m * n) = sigma1Odd m * sigma1Odd n) := by
  sorry

end OMA.S_mo_423536
