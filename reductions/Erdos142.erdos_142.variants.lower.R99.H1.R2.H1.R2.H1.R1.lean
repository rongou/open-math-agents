import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1

open Real Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
    ∀ j : ℕ, ((B.filter (fun n => n < 2 ^ (j + 1))).card : ℝ) ≤
      C * (2 ^ j * exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)))

def H2 : Prop :=
  ∀ c η : ℝ, 0 < c → 0 < η → ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
    exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)) ≤ M / ((j : ℝ) + 1) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2.H1 := by
  intro h a k hk hm
  obtain ⟨c, η, hc, he, C, hC, hb⟩ := h k hk hm
  obtain ⟨M, hM, hd⟩ := a c η hc he
  refine ⟨C * M, mul_nonneg hC hM, ?_⟩
  intro B hf j
  have hs : B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) ⊆
      B.filter (fun n => n < 2 ^ (j + 1)) := by
    intro n hn
    obtain ⟨hnB, _, hnlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnB, hnlt⟩
  calc
    _ ≤ ((B.filter (fun n => n < 2 ^ (j + 1))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hs
    _ ≤ _ := hb B hf j
    _ ≤ C * (2 ^ j * (M / ((j : ℝ) + 1) ^ 4)) := by
      gcongr
      exact hd j
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1
