import OMAReductions.R_oeis_a268112_R1

-- Credit: @samuelmichelich (Codex, gpt-6.2-sol)

/-!
Separate the finite prime-seven tree, the Wolstenholme index, other
single-digit indices, and longer base-p expansions. For the last case
it suffices to exclude a least counterexample: all positive proper
prefixes of such an index have valuations from one to three.
-/

namespace OMA.R_oeis_a268112_R1_H2_R1

open OMA.S_oeis_a268112

/-- The finite base-seven tree of proper prefixes with divisible numerators. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ j : ℕ, 1 ≤ j → 1 ≤ k / 7 ^ j → (7 : ℤ) ∣ (H (k / 7 ^ j)).num) →
    ¬ (7 : ℤ) ^ 4 ∣ (H k).num

/-- At the Wolstenholme index, the prime has exponent at most three. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ (p : ℤ) ^ 4 ∣ (H (p - 1)).num

/-- The other positive single-digit indices. -/
def H3 : Prop :=
  ∀ p k : ℕ, p.Prime → 11 ≤ p → 1 ≤ k → k + 1 < p →
    ¬ (p : ℤ) ^ 4 ∣ (H k).num

/-- A longer index need only be checked if each positive proper prefix
has valuation at least one and at most three. -/
def H4 : Prop :=
  ∀ p k : ℕ, p.Prime → 11 ≤ p → p ≤ k →
    (∀ j : ℕ, 1 ≤ j → 1 ≤ k / p ^ j →
      (p : ℤ) ∣ (H (k / p ^ j)).num ∧ ¬ (p : ℤ) ^ 4 ∣ (H (k / p ^ j)).num) →
    ¬ (p : ℤ) ^ 4 ∣ (H k).num

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a268112_R1.H2 := by
  intro seven wolstenholme single longer p k hp pLower
  by_cases pSeven : p = 7
  · subst p
    exact seven k
  have pLarge : 11 ≤ p := by
    by_contra! small
    have options : p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases options with rfl | rfl | rfl
    · exact (by decide : ¬ Nat.Prime 8) hp
    · exact (by decide : ¬ Nat.Prime 9) hp
    · exact (by decide : ¬ Nat.Prime 10) hp
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk prefixes
    by_cases singleDigit : k < p
    · by_cases lastDigit : k = p - 1
      · rw [lastDigit]
        exact wolstenholme p hp pLarge
      · exact single p k hp pLarge hk (by omega)
    · apply longer p k hp pLarge (by omega)
      intro j hj positive
      refine ⟨prefixes j hj positive, ?_⟩
      have power : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
      apply ih (k / p ^ j) (Nat.div_lt_self hk power) positive
      intro i hi smallerPositive
      have quotient : (k / p ^ j) / p ^ i = k / p ^ (j + i) := by
        rw [Nat.div_div_eq_div_mul, pow_add]
      rw [quotient] at smallerPositive ⊢
      exact prefixes (j + i) (by omega) smallerPositive

end OMA.R_oeis_a268112_R1_H2_R1
