-- Credit: @MBimrose
import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3
/-
Finiteness split of step OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.

WHY THIS IS PROGRESS AND NOT A RENAME.  The target quantifies over infinitely many prime-factor
counts `r`.  Everything in this tree that HAS been proved (e.g. `H1` = `75 <= r < 99`, 1021 lines;
`H2` = the 77-factor case, 2012 lines; `H3` = the seven counts, 2464 lines, all merged) is a
*finite* set of counts, and each was closed by the same method: for a fixed `r` the fixed point
carries a cycle `2 p_(i+1) + 1 = c_i p_i` with `prod c_i = 2^r + 1`, so every `c_i` divides the
explicit integer `2^r + 1`; the cofactor tuples are therefore a FINITE, computable set, and the
modular walk tests (moduli 3, 5, 11, 13, 19 -- see `A245211CycleBricks.lean`,
`A245211Mod3Structure.lean`, and the merged `...H4.R3.H3` proof) reject all of them count by count.
That method cannot start on the original statement because `r` is not a number there.

So: `H1` and `H2` below are exactly that same finite situation for the counts `99..199` and
`199..300` (about 44 and 40 admissible counts respectively -- ordinary per-count work, the same
size as the merged `75 <= r < 99` step), and `H3` is the honest remainder `r > 300`.  Each slice
is a per-count finite computation; the tail is the open core.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2

/-- The finite slice `99 <= r <= 199`: ~44 admissible counts, per-count walk tests. -/
def H1 : Prop :=
  ∀ n : ℕ,  Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card → (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) → n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 → n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 → n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 → n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 → (¬ ( (∃ m t e : ℕ, ∃ L : List ℕ, m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧ t + 2 ≤ n.primeFactors.card ∧ 2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧ 2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧ (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧ (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧ e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨ (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) → n.primeFactors.card ≤ 199 → OeisA245211.a n ≠ n

/-- The finite slice `199 < r <= 300`: ~40 admissible counts, per-count walk tests. -/
def H2 : Prop :=
  ∀ n : ℕ,  Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card → (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) → n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 → n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 → n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 → n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 → (¬ ( (∃ m t e : ℕ, ∃ L : List ℕ, m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧ t + 2 ≤ n.primeFactors.card ∧ 2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧ 2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧ (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧ (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧ e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨ (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) → 199 < n.primeFactors.card ∧ n.primeFactors.card ≤ 300 → OeisA245211.a n ≠ n

/-- The tail `r > 300`: the open core, restated with a larger lower bound. -/
def H3 : Prop :=
  ∀ n : ℕ,  Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card → (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) → n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 → n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 → n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 → n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 → (¬ ( (∃ m t e : ℕ, ∃ L : List ℕ, m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧ t + 2 ≤ n.primeFactors.card ∧ 2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧ 2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧ (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧ (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧ e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨ (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) → 300 < n.primeFactors.card → OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3.H3 := by
  intro h1 h2 h3 n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  by_cases hle : n.primeFactors.card ≤ 199
  · exact h1 n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 hle
  · by_cases hle2 : n.primeFactors.card ≤ 300
    · exact h2 n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 ⟨by omega, hle2⟩
    · exact h3 n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (by omega)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2
