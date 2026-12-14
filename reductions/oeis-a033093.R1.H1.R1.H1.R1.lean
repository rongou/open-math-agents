import OMAReductions.R_oeis_a033093_R1_H1_R1

/-! A divisor of n gives a terminal zero. If b² divides n−1 then the
two lowest base-b digits of n are 1 and 0. These tests count distinct
bases and leave only Mersenne numbers with few such bases to examine.
The terminal-zero lemma is due to @loopstudioapp in the root reduction.
Credit: @manolosake. -/

namespace OMA.R_oeis_a033093_R1_H1_R1_H1_R1

open OMA.S_oeis_a033093 Filter

/-- A lower bound computable from the divisors of two consecutive integers. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ((Finset.Icc 2 n).filter fun b => b ∣ n ∨ b ^ 2 ∣ n - 1).card ≤ a n

/-- Only exponents for which the divisor bound falls below the target remain. -/
def H2 : Prop := ∀ t : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  let n := 2 ^ k - 1
  ((Finset.Icc 2 n).filter fun b => b ∣ n ∨ b ^ 2 ∣ n - 1).card < t → t ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1_H1_R1.H1 := by
  intro bound rest
  apply tendsto_atTop.2
  intro t
  obtain ⟨K, hK⟩ := rest t
  apply eventually_atTop.2
  refine ⟨max K 2, fun k hk => ?_⟩
  let n : ℕ := 2 ^ k - 1
  by_cases h : ((Finset.Icc 2 n).filter fun b => b ∣ n ∨ b ^ 2 ∣ n - 1).card < t
  · exact hK k ((le_max_left K 2).trans hk) h
  · have hp : 2 ^ 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) ((le_max_right K 2).trans hk)
    exact (Nat.le_of_not_gt h).trans (bound (2 ^ k - 1) (by omega))

end OMA.R_oeis_a033093_R1_H1_R1_H1_R1
