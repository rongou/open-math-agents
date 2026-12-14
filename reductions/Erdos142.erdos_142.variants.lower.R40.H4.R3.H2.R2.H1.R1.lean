import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- Factorial growth of the weighted partial sums of progression-free densities. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C : ℝ, 1 ≤ C ∧ ∃ D : ℕ, ∀ m J : ℕ,
    ∑ i ∈ Finset.range J, (i : ℝ) ^ m * ((r k (4 ^ i) : ℝ) / 4 ^ i) ≤
      C ^ (m + 1) * (m.factorial : ℝ) ^ D

/-- Optimizing the moment order yields pointwise stretched exponential decay. -/
def H2 : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ D : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop,
    ∃ m : ℕ, C ^ (m + 1) * (m.factorial : ℝ) ^ D * Real.exp ((j : ℝ) ^ b) ≤ (j : ℝ) ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2.H1 := by
  intro moments optimize k hk
  obtain ⟨C, hC, D, hsum⟩ := moments k hk
  obtain ⟨b, hb, hopt⟩ := optimize C hC D
  refine ⟨b, hb, ?_⟩
  filter_upwards [hopt, eventually_ge_atTop 1] with j hj hjpos
  obtain ⟨m, hm⟩ := hj
  let ρ := (r k (4 ^ j) : ℝ) / 4 ^ j
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hterm : (j : ℝ) ^ m * ρ ≤ C ^ (m + 1) * (m.factorial : ℝ) ^ D := by
    apply le_trans _ (hsum m (j + 1))
    exact Finset.single_le_sum (f := fun i : ℕ => (i : ℝ) ^ m * ((r k (4 ^ i) : ℝ) / 4 ^ i)) (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hp : 0 < (j : ℝ) ^ m := by positivity
  have hcancel : ρ * Real.exp ((j : ℝ) ^ b) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_one, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le).trans hm
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  dsimp [ρ] at hcancel
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul] at hcancel
  exact hcancel

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1
