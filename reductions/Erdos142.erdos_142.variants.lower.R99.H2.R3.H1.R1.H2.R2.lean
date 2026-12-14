import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1_H2_R2

open Erdos142 Real Filter
open scoped BigOperators

-- Pack translates of dense short pieces into separated geometric intervals.
def H1 : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ m ∈ Finset.Icc (Nat.sqrt N + 1) N, ∀ B : Finset ℕ,
      B ⊆ Finset.Icc m (2 * m) → (B : Set ℕ).IsAPOfLengthFree k →
      ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
        B.card / (m : ℝ) * log (N : ℝ) ^ (1 + s) ≤
          C * ∑ a ∈ A, log (a : ℝ) ^ s / a

-- Uniform weighted reciprocal mass over all finite progression-free sets.
def H2 : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∃ M : ℝ,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      (∑ a ∈ A, log (a : ℝ) ^ s / a) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1.H2 := by
  rintro pack ⟨s, hs, mass⟩
  have hh := half_pos hs
  refine ⟨s / 2, hh, ?_⟩
  intro k hk hmod d hd
  obtain ⟨C, hC, hp⟩ := pack s hs k hk
  obtain ⟨M, hM⟩ := mass k hk hmod
  have hl : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (s / 2)) atTop atTop :=
    (tendsto_rpow_atTop hh).comp hl
  filter_upwards [hp, hl.eventually_gt_atTop 0, ht.eventually_ge_atTop (C * M / d)]
    with N hp hL hlarge
  change 0 < log (N : ℝ) at hL
  change C * M / d ≤ log (N : ℝ) ^ (s / 2) at hlarge
  intro m hm B hB hf
  obtain ⟨A, ha, hb⟩ := hp m hm B hB hf
  have hpow := rpow_pos_of_pos hL (s / 2)
  apply (le_div_iff₀ (mul_pos hpow hL)).mpr
  apply le_of_mul_le_mul_right _ hpow
  calc
    _ = B.card / (m : ℝ) * log (N : ℝ) ^ (1 + s) := by
      have he : 1 + s = s / 2 + s / 2 + 1 := by ring
      rw [he, rpow_add hL, rpow_add hL, rpow_one]
      ring
    _ ≤ C * M := hb.trans (mul_le_mul_of_nonneg_left (hM A ha) hC.le)
    _ ≤ _ := by simpa [mul_comm] using (div_le_iff₀ hd).mp hlarge

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1_H2_R2
