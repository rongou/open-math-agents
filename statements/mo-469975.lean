import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Additive Combinatorics and W-Trick Reduction for 3-APs of Primes in APs

This file formalizes the core additive-combinatorial structure of MathOverflow 469975
("Roth's theorem for primes in a given arithmetic progression to a large modulus"):

1. **Combinatorial bounds and common-difference divisibility**: For any finite `A ⊆ ℕ`,
   `#A ≤ #(threeAPSet A) ≤ (#A)²` and `#(threeAPSet A) - #A` is even. For
   `A = primesInAP a q X`, every 3-AP `(x, y, z)` with `x ≤ y` satisfies `q ∣ (y - x)`
   and `q ∣ (z - y)`, and if `2 < x` then `Nat.lcm 2 q ∣ (y - x)`.
2. **W-trick affine compression bijection**: For `q > 0`, the affine map
   `m ↦ q * m + (a % q)` induces exact bijections preserving both the 3-AP count
   `#(threeAPSet (primesInAP a q X)) = #(threeAPSet (compressedPrimes a q X))` and
   the additive energy `additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X)`.
3. **Convolution identity in `ZMod N`**: For any `N > 0` and `A ⊆ ℕ` with
   `∀ x ∈ A, 2 * x < N`, the 3-AP count equals the sum-convolution evaluation
   `(#(threeAPSet A) : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N))`,
   and the additive energy equals `∑ s : ZMod N, (sumConv N A s) ^ 2`.
4. **Cauchy-Schwarz additive-energy upper bound**: For any `N > 0` and `A ⊆ ℕ` with
   `∀ x ∈ A, 2 * x < N`,
   `((threeAPSet A).card : ℤ) ^ 2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ)`.
-/

namespace OMA.S_mo_469975

/-- Primes in `[1, X]` congruent to `a` modulo `q`. -/
def primesInAP (a q X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % q = a % q)

/-- W-trick compressed index set `{m ≤ X | q * m + (a % q) ∈ primesInAP a q X}`. -/
def compressedPrimes (a q X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun m => q * m + a % q ∈ primesInAP a q X)

/-- Set of ordered 3-term arithmetic progressions `(x, y, z) ∈ A³` with `x + z = 2 * y`. -/
def threeAPSet (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.2 = 2 * t.2.1)

/-- Additive energy `E_+(A) = |{(a, b, c, d) ∈ A⁴ | a + b = c + d}|`. -/
def additiveEnergy (A : Finset ℕ) : ℕ :=
  ((A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)).card

/-- Number of representations of `s ∈ ZMod N` as `x + z` with `x, z ∈ A`. -/
def sumConv (N : ℕ) (A : Finset ℕ) (s : ZMod N) : ℤ :=
  (((A ×ˢ A).filter (fun p => ((p.1 + p.2 : ℕ) : ZMod N) = s)).card : ℤ)

/-- Core theorem for MathOverflow 469975:
(1) Bounds, parity of nontrivial 3-APs, and common-difference divisibility by `q` and `lcm(2, q)`;
(2) Exact W-trick compression bijections preserving both `threeAPSet` cardinality and `additiveEnergy`;
(3) Exact `ZMod N` convolution identities for `threeAPSet` and `additiveEnergy`;
(4) Cauchy-Schwarz additive-energy bound `#(threeAPSet A)² ≤ #A * additiveEnergy A`. -/
theorem main :
    ((∀ A : Finset ℕ,
        A.card ≤ (threeAPSet A).card ∧
        (threeAPSet A).card ≤ A.card ^ 2 ∧
        Even ((threeAPSet A).card - A.card)) ∧
     (∀ a q X x y z : ℕ,
        (x, y, z) ∈ threeAPSet (primesInAP a q X) → x ≤ y →
          q ∣ (y - x) ∧ q ∣ (z - y) ∧ (2 < x → Nat.lcm 2 q ∣ (y - x)))) ∧
    (∀ a q X : ℕ, 0 < q →
      (threeAPSet (primesInAP a q X)).card = (threeAPSet (compressedPrimes a q X)).card ∧
      additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X)) ∧
    (∀ (N : ℕ) [NeZero N] (A : Finset ℕ), (∀ x ∈ A, 2 * x < N) →
      ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) ∧
      (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2) ∧
    (∀ (N : ℕ) [NeZero N] (A : Finset ℕ), (∀ x ∈ A, 2 * x < N) →
      ((threeAPSet A).card : ℤ) ^ 2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ)) := by
  sorry

end OMA.S_mo_469975
