import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Two modular obstructions to the squarefree fixed-point cycle

The first condition places the two factors of three together or in adjacent
positions and gives the exclusions 123, 159 and 177. The second condition
uses a long neutral arc in a cycle of length three times a prime and gives
the exclusions 519 and 681 without their complete factorizations. The proofs
apply to every count satisfying either condition.

The 141-factor count is a separate finite certificate. The remaining
hypothesis treats the counts outside these three cases.

See research notes #878012, #878893, #879322, #880209 #884052 and #885914.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3

/-- The two modular conditions exclude the corresponding squarefree counts. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 6 < n.primeFactors.card →
    (
      (∃ m t e : ℕ, ∃ L : List ℕ,
      m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧
      t + 2 ≤ n.primeFactors.card ∧
      2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧
      2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧
      (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧
      (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧
      e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨
      (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧
      IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧
      ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3)) →
    OeisA245211.a n ≠ n

/-- Exclude the squarefree case with exactly 141 distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 141 → OeisA245211.a n ≠ n

/-- Exclude the remaining counts outside the two modular conditions. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 →
    (¬ (
      (∃ m t e : ℕ, ∃ L : List ℕ,
      m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧
      t + 2 ≤ n.primeFactors.card ∧
      2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧
      2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧
      (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧
      (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧
      e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨
      (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧
      IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧
      ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 n hs h99 hodd hpow hex h115 h133 h161 h185 h187 h205 h295
  by_cases h141 : n.primeFactors.card = 141
  · exact h2 n hs h141
  by_cases h : (
      (∃ m t e : ℕ, ∃ L : List ℕ,
      m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧
      t + 2 ≤ n.primeFactors.card ∧
      2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧
      2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧
      (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧
      (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧
      e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨
      (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧
      IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧
      ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))
  · exact h1 n hs (by omega) h
  · exact h3 n hs h99 hodd hpow hex h115 h133 h161 h185 h187 h205 h295 h141 h

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3
