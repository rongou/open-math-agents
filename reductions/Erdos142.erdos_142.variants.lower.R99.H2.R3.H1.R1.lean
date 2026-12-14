import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1

open Erdos142 Filter Real
open scoped BigOperators

-- Partition the window into doubling intervals starting just above its lower endpoint.
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc (Nat.sqrt N + 1) N →
    ∃ m ∈ Finset.Icc (Nat.sqrt N + 1) N,
      (∑ a ∈ A, (a : ℝ)⁻¹) ≤ (4 * log (N : ℝ)) *
        (((A ∩ Finset.Icc m (2 * m)).card : ℝ) / m)

-- Unweighted sparsity on each individual doubling interval.
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∀ d : ℝ, 0 < d →
    ∀ᶠ N : ℕ in atTop, ∀ m ∈ Finset.Icc (Nat.sqrt N + 1) N, ∀ B : Finset ℕ,
      B ⊆ Finset.Icc m (2 * m) → (B : Set ℕ).IsAPOfLengthFree k →
      (B.card : ℝ) / m ≤ d / ((log (N : ℝ)) ^ ε * log (N : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3.H1 := by
  rintro hscale ⟨ε, hε, hd⟩
  refine ⟨ε, hε, ?_⟩
  intro k hk hmod c hc
  filter_upwards [hscale, hd k hk hmod (c / 4) (by positivity),
    eventually_gt_atTop (1 : ℕ)] with N hs hb hN
  intro A hA hf
  obtain ⟨m, hm, hmass⟩ := hs A hA
  have hsub : ((A ∩ Finset.Icc m (2 * m) : Finset ℕ) : Set ℕ) ⊆ A :=
    fun _ ha => (Finset.mem_inter.mp ha).1
  have hcount := hb m hm _ Finset.inter_subset_right (fun _ hB => hf _ (hB.trans hsub))
  have hlog := Real.log_pos (show 1 < (N : ℝ) by exact_mod_cast hN)
  apply hmass.trans
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by field_simp [ne_of_gt hlog, ne_of_gt (Real.rpow_pos_of_pos hlog ε)] <;> ring

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1
