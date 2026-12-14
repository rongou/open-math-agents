import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3

/-! Transfer a quantitative cyclic progression bound to dyadic interval density loss. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1

open Filter Erdos142

/-- Embedding the interval in a cycle of twice its length preserves progression
avoidance. Consecutive differences of points in the embedded interval have
unique signed representatives of magnitude strictly less than half the modulus. -/
def H1 : Prop :=
  ∀ k j : ℕ, 3 ≤ k →
    ∃ A : Finset (ZMod (2 ^ (j+1))), r k (2 ^ j) ≤ A.card ∧
      ¬ ∃ a d : ZMod (2 ^ (j+1)), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

/-- Quantitative cyclic Szemerédi at power-of-two moduli for even lengths. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∀ c : ℝ, 0 < c →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset (ZMod (2 ^ (j+1))),
      c / (j : ℝ) < (A.card : ℝ) / 2 ^ (j+1) →
      ∃ a d : ZMod (2 ^ (j+1)), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3.H2 := by
  intro embed force k hk he ε hε
  filter_upwards [force k hk he (ε/2) (by positivity)] with j hj
  obtain ⟨A, hcard, hfree⟩ := embed k j hk
  have hb := le_of_not_gt (fun h => hfree (hj A h))
  have hc : (r k (2 ^ j) : ℝ) ≤ A.card := by exact_mod_cast hcard
  have hsmall := div_le_div_of_nonneg_right hc (show 0 ≤ (2 : ℝ)^j by positivity)
  rw [pow_succ (2 : ℝ), div_mul_eq_div_div] at hb
  have hn : 0 ≤ (r k (2 ^ (2*j)) : ℝ) / 2 ^ (2*j) := by positivity
  linarith [show ε / 2 / (j : ℝ) = (ε / j) / 2 by ring]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1
