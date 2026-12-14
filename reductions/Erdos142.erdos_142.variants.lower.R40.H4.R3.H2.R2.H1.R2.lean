import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- A stretched exponential lower bound for the chromatic number of the
progression hypergraph. This is the quantitative Ramsey input. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
    ∀ t : ℕ → ℕ, (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) ≤
      Real.exp ((j : ℝ) ^ a) →
      ∃ c : ℕ, ¬ ((↑((Finset.Icc 1 (4 ^ j)).filter fun x => t x = c) :
        Set ℕ).IsAPOfLengthFree k)

/-- Covering the interval by translates of a nonempty set costs a logarithmic
factor. Assigning each point a covering translate preserves progression freeness. -/
def H2 : Prop :=
  ∀ k j : ℕ, 6 ≤ k → 1 ≤ j → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) →
    S.Nonempty → (S : Set ℕ).IsAPOfLengthFree k → ∃ t : ℕ → ℕ,
      (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) * S.card ≤
        8 * (j : ℝ) * (4 : ℝ) ^ j ∧
      ∀ c : ℕ, (↑((Finset.Icc 1 (4 ^ j)).filter fun x => t x = c) :
        Set ℕ).IsAPOfLengthFree k

/-- Shrinking the exponent absorbs the cost of the covering. -/
def H3 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ j : ℕ in atTop,
    8 * (j : ℝ) * Real.exp ((j : ℝ) ^ (a / 2)) ≤ Real.exp ((j : ℝ) ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2.H1 := by
  intro ramsey cover absorb k hk
  obtain ⟨a, ha, hmono⟩ := ramsey k hk
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [hmono, absorb a ha, eventually_ge_atTop 1] with j monochrome budget hj
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (by omega : 1 < k) (4 ^ j)
  rw [hcard]
  by_contra! hd
  have hpos : 0 < (S.card : ℝ) := lt_trans (by positivity) hd
  obtain ⟨t, cost, free⟩ := cover k j hk hj S hS
    (Finset.card_pos.mp (by exact_mod_cast hpos)) hf
  have mass := (div_lt_iff₀ (Real.exp_pos _)).mp hd
  have hbound : (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) ≤
      8 * (j : ℝ) * Real.exp ((j : ℝ) ^ (a / 2)) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ 8 * (j : ℝ) * (4 : ℝ) ^ j := cost
      _ ≤ _ := by
        calc
          _ ≤ 8 * (j : ℝ) * ((S.card : ℝ) * Real.exp ((j : ℝ) ^ (a / 2))) :=
            mul_le_mul_of_nonneg_left mass.le (by positivity)
          _ = _ := by ring
  obtain ⟨c, hc⟩ := monochrome t (hbound.trans budget)
  exact hc (free c)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2
