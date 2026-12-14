import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace OMA.S_mo_486496

/-!
# Factoring Integers by Counting Prime Factors in Number Fields (MO-486496)

Given an oracle `Ω_K(n)` counting prime-ideal factors (with multiplicity) of an integer `n`
in the ring of integers `O_K` of a number field `K`, we formalize how sequences of quadratic
and multiquadratic number fields recover exact congruence conditions on the prime factors of `n`
and separate/factor semiprimes `n = p * q`:

1. **Gaussian integers `ℚ(i)` (mod-4 recovery)**: for any odd integer with prime-factor list `L`,
   `Ω_{ℚ(i)}(L)` and `Ω_ℚ(L)` determine the exact counts of prime factors `≡ 1 (mod 4)` and
   `≡ 3 (mod 4)`.
2. **Subfields of `ℚ(ζ_8)` (mod-8 recovery)**: the three quadratic fields `ℚ(i)`, `ℚ(√2)`,
   `ℚ(√(-2))` determine the exact counts of prime factors in all four odd residue classes
   `1, 3, 5, 7 (mod 8)` via an explicit invertible linear system.
3. **Multiquadratic Walsh–Hadamard inversion & Quadratic Reciprocity**: for any `k` discriminants
   `d_1, ..., d_k`, the `2^k` quadratic fields `ℚ(√(∏_{j ∈ S} d_j))` (`S ⊆ Fin k`) recover
   the exact count of prime factors matching every simultaneous quadratic-character pattern
   `ε ∈ {±1}^k`; combined with Quadratic Reciprocity for `d = (-1)^(ℓ/2) * ℓ`, larger
   discriminants suffer zero information loss and give exact residue-class conditions mod `ℓ`.
4. **Semiprime separation & square-root GCD factorization**: for any distinct odd primes `p ≠ q`,
   there exists a quadratic field `ℚ(√d)` separating `p` and `q` (`Ω_{ℚ(√d)}([p, q]) = 3`), and
   whenever `Ω_{ℚ(√a)}([p, q]) = 4` (with `p ∤ a`, `q ∤ a`), `a` admits nontrivial square roots
   `x, y (mod p * q)` whose difference and sum directly recover `p` and `q` via `Int.gcd`.
-/

/-- Decidable quadratic-residue predicate: `d` is a square modulo `p`. -/
abbrev isQuadResMod (d : ℤ) (p : ℕ) : Prop :=
  ∃ x : Fin p, ((x.val : ℤ) * (x.val : ℤ) - d) % (p : ℤ) = 0

/-- Number of prime ideals of `O_{ℚ(√d)}` lying above an unramified odd prime `p`:
`2` if `d` is a quadratic residue mod `p` (split), `1` otherwise (inert). -/
def quadSplitCount (d : ℤ) (p : ℕ) : ℕ :=
  if isQuadResMod d p then 2 else 1

/-- Total number of rational prime factors (with multiplicity) of a prime-factor list `L`. -/
def omegaQ (L : List ℕ) : ℕ :=
  L.length

/-- Total number of prime-ideal factors (with multiplicity) in `O_{ℚ(√d)}` above a list `L`
of unramified odd primes. -/
def omegaQuad (d : ℤ) (L : List ℕ) : ℕ :=
  (L.map (quadSplitCount d)).sum

/-- Quadratic character sign `±1` associated to `isQuadResMod d p`. -/
def quadCharSign (d : ℤ) (p : ℕ) : ℤ :=
  if isQuadResMod d p then 1 else -1

/-- Fundamental prime discriminant `ℓ* = (-1)^(ℓ/2) * ℓ` for an odd prime `ℓ`. -/
def primeDisc (ℓ : ℕ) : ℤ :=
  (-1 : ℤ) ^ (ℓ / 2) * (ℓ : ℤ)

theorem main :
    -- Part 1: Terence Tao's Gaussian integers ℚ(i) exact mod-4 recovery
    (∀ (L : List ℕ), (∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) →
      (L.filter (fun p => p % 4 == 1)).length = omegaQuad (-1) L - omegaQ L ∧
      (L.filter (fun p => p % 4 == 3)).length = 2 * omegaQ L - omegaQuad (-1) L) ∧
    -- Part 2: Exact mod-8 residue-class recovery from ℚ(i), ℚ(√2), ℚ(√(-2))
    (∀ (L : List ℕ), (∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) →
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 1)).length : ℤ) =
        (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) + (omegaQuad (-2) L : ℤ) -
          4 * (omegaQ L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 3)).length : ℤ) =
        2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) +
          (omegaQuad (-2) L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 5)).length : ℤ) =
        2 * (omegaQ L : ℤ) + (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) -
          (omegaQuad (-2) L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 7)).length : ℤ) =
        2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) -
          (omegaQuad (-2) L : ℤ)) ∧
    -- Part 3: General 2^k multiquadratic Walsh-Hadamard inversion & Quadratic Reciprocity
    ((∀ (k : ℕ) (d ε : Fin k → ℤ) (L : List ℕ),
        (∀ j, ε j = 1 ∨ ε j = -1) →
        (∀ p ∈ L, Nat.Prime p ∧ ∀ j, ¬ ((p : ℤ) ∣ d j)) →
        (2 : ℤ) ^ k * ((L.filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length : ℤ) =
          ∑ S : Finset (Fin k),
            (∏ j ∈ S, ε j) * (2 * (omegaQuad (∏ j ∈ S, d j) L : ℤ) - 3 * (omegaQ L : ℤ))) ∧
     (∀ (p ℓ : ℕ), Nat.Prime p → p ≠ 2 → Nat.Prime ℓ → ℓ ≠ 2 → p ≠ ℓ →
        (quadSplitCount (primeDisc ℓ) p = 2 ↔ isQuadResMod (p : ℤ) ℓ))) ∧
    -- Part 4: Semiprime separation & quadratic-residuosity square-root GCD factorization
    (∀ (p q : ℕ), Nat.Prime p → p ≠ 2 → Nat.Prime q → q ≠ 2 → p ≠ q →
      (∃ d : ℤ, ¬ ((p : ℤ) ∣ d) ∧ ¬ ((q : ℤ) ∣ d) ∧ omegaQuad d [p, q] = 3) ∧
      (∀ a : ℤ, ¬ ((p : ℤ) ∣ a) → ¬ ((q : ℤ) ∣ a) → omegaQuad a [p, q] = 4 →
        ∃ x y : ℤ,
          ((p * q : ℕ) : ℤ) ∣ (x * x - a) ∧
          ((p * q : ℕ) : ℤ) ∣ (y * y - a) ∧
          ¬ (((p * q : ℕ) : ℤ) ∣ (x - y)) ∧
          ¬ (((p * q : ℕ) : ℤ) ∣ (x + y)) ∧
          Int.gcd (x - y) ((p * q : ℕ) : ℤ) = p ∧
          Int.gcd (x + y) ((p * q : ℕ) : ℤ) = q)) := by
  sorry

end OMA.S_mo_486496
