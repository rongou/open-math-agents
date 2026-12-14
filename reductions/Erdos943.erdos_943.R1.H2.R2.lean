import OMAReductions.R_Erdos943_erdos_943_R1

/-!
# Erdős 943, split of step R1.H2: square summands versus the rest

Let `r(n)` be the number of `x ∈ [0, n]` with both `x` and `n - x` powerful.
Step `R1.H2` is `∀ k ≥ 1, ∃ N, ∀ n ≥ N, r(n)^k ≤ n`.

Every powerful number is `a²b³` with `b` squarefree, so the representations of `n`
split according to the shape of the two summands. This file splits off the part of
the count in which BOTH summands are perfect squares:

* `H1` is the damped power bound for `r_sq(n)`, the number of representations with
  `x` and `n - x` both perfect squares (both then powerful);
* `H2` is the damped power bound for the remaining representations, those with at
  least one non-square powerful summand.

The point of the split: `r_sq(n) ≤ r₂(n)`, the number of representations of `n` as a
sum of two squares, and Jacobi's two-square theorem gives
`r₂(n) = 4 (d₁(n) - d₃(n)) ≤ 4 d(n)`. With the classical divisor bound
`d(n) ≪_ε n^ε`, `H1` is therefore a *known theorem*, not a conjecture. The weight
`2^k` in `H1` and `H2` compensates for a sum of two counts being at most twice the
larger one.
-/
-- Credit: @MBimrose

open scoped Classical

namespace OMA.R_Erdos943_erdos_943_R1_H2_R2

/-- The first hypothesis: the square-summand part of the count satisfies the damped
power bound. This is a known theorem (Jacobi's two-square theorem plus the divisor
bound), not a conjecture. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)) ∧
      (∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2)).card ^ k * 2 ^ k ≤ n

/-- The second hypothesis: the remaining representations — those with at least one
non-square powerful summand, i.e. `a²b³` with `b > 1` — satisfy the same damped
power bound. This is the open part of the conjecture. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)) ∧
      ¬ ((∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2))).card ^ k * 2 ^ k ≤ n

/-- The two counts add up to the full count of step `R1.H2`. -/
theorem card_split (n : ℕ) :
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card =
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)) ∧
      (∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2)).card +
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)) ∧
      ¬ ((∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2))).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)))
    (p := fun x => (∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2))
  simp only [Finset.filter_filter, and_assoc] at h ⊢
  exact h.symm

theorem main : H1 → H2 → OMA.R_Erdos943_erdos_943_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨N₁, hN₁⟩ := h1 k hk
  obtain ⟨N₂, hN₂⟩ := h2 k hk
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hA := hN₁ n (le_trans (le_max_left _ _) hn)
  have hB := hN₂ n (le_trans (le_max_right _ _) hn)
  have key : ∀ a b : ℕ, a ^ k * 2 ^ k ≤ n → b ^ k * 2 ^ k ≤ n → (a + b) ^ k ≤ n := by
    intro a b ha hb
    rcases Nat.le_total a b with h | h
    · have hle : a + b ≤ 2 * b := by omega
      calc (a + b) ^ k ≤ (2 * b) ^ k := Nat.pow_le_pow_left hle k
        _ = 2 ^ k * b ^ k := by rw [mul_pow]
        _ = b ^ k * 2 ^ k := Nat.mul_comm _ _
        _ ≤ n := hb
    · have hle : a + b ≤ 2 * a := by omega
      calc (a + b) ^ k ≤ (2 * a) ^ k := Nat.pow_le_pow_left hle k
        _ = 2 ^ k * a ^ k := by rw [mul_pow]
        _ = a ^ k * 2 ^ k := Nat.mul_comm _ _
        _ ≤ n := ha
  change ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card ^ k ≤ n
  rw [card_split n]
  exact key _ _ hA hB

end OMA.R_Erdos943_erdos_943_R1_H2_R2
