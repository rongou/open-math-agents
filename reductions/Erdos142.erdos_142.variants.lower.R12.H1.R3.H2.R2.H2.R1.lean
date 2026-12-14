import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R1

open Erdos142 Filter Real

/-- The quantitative progression bound restricted to powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, Nat.Prime k → 3 ≤ k → ∀ᶠ j : ℕ in atTop,
    2 * log ((2 : ℝ) ^ j) ^ 4 * (r k (2 ^ j) : ℝ) < (2 : ℝ) ^ j

/-- Enlarge the ambient interval to the next dyadic length. -/
def H2 : Prop :=
  ∀ k N : ℕ, 0 < N → ∃ j : ℕ,
    N ≤ 2 ^ j ∧ 2 ^ j ≤ 2 * N ∧ r k N ≤ r k (2 ^ j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2.H2 := by
  intro hd hi k hp hk
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hd k hp hk)
  filter_upwards [eventually_ge_atTop (2 ^ J : ℕ)] with N hN
  have hpos : 0 < N := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) J) hN
  obtain ⟨j, hlo, hhi, hr⟩ := hi k N hpos
  have hj : J ≤ j := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) h).not_ge (hN.trans hlo)
  have hlow : (N : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hlo
  have hhigh : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast hhi
  have hlog := Real.log_le_log (by exact_mod_cast hpos) hlow
  have hnlog : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
  have hm := mul_le_mul (pow_le_pow_left₀ hnlog hlog 4)
    (show (r k N : ℝ) ≤ r k (2 ^ j) by exact_mod_cast hr)
    (Nat.cast_nonneg _) (by positivity)
  linarith [hJ j hj]

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R1
