import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1

open Erdos142 Filter Real

/-- An extremal estimate for a single progression-free subset of the interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) * log (N : ℝ) ^ 4 < N

/-- Summing the extremal bound over the fibres of a proper colouring of
the progression hypergraph bounds the number of covered vertices. -/
def H2 : Prop :=
  ∀ k N q : ℕ, 3 ≤ k → ∀ c : ℕ → Fin q,
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
      ∃ i < k, c (a + i * d) ≠ c a) → N ≤ r k N * q

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3.H1 := by
  intro hDensity hCount k hk hOdd
  filter_upwards [hDensity k hk hOdd] with N hN
  intro q hq c
  by_contra h
  push_neg at h
  have hCover := hCount k N q hk c h
  have hReal : (N : ℝ) ≤ (r k N : ℝ) * (q : ℝ) := by exact_mod_cast hCover
  exact (not_lt_of_ge (hReal.trans
    (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))) hN

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1
