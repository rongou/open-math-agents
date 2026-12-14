import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2

/-! Bound the extremal density by comparing two estimates for the number of colours. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1

open Erdos142 Filter Real

/-- Random translates of a maximum progression-free set cover the interval
with logarithmic overhead. Assign each point the first translate covering it. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ q : ℕ, (q : ℝ) * ((r k N : ℝ) / N) ≤ 8 * log (N : ℝ) ∧
      ∃ f : ℕ → Fin q, ¬ ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
        ∀ i < k, f (a + i * d) = f a

/-- A quantitative multicolour van der Waerden estimate in inverse form.
The constant in the colour threshold may depend on the length. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      ∀ q : ℕ, (q : ℝ) < b * log (N : ℝ) ^ 3 → ∀ f : ℕ → Fin q,
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
          ∀ i < k, f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2.H2 := by
  intro hcover hmono
  refine ⟨1, by norm_num, ?_⟩
  intro k hk hmod
  obtain ⟨b, hb, hthreshold⟩ := hmono k hk hmod
  refine ⟨8 / b, by positivity, ?_⟩
  filter_upwards [hcover k hk, hthreshold, eventually_gt_atTop (1 : ℕ)] with N hc ht hN
  obtain ⟨q, hq, f, hf⟩ := hc
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hcolors : b * log (N : ℝ) ^ 3 ≤ q :=
    le_of_not_gt fun h ↦ hf (ht q h f)
  have h := (mul_le_mul_of_nonneg_right hcolors
    (show 0 ≤ (r k N : ℝ) / N by positivity)).trans hq
  apply le_trans (sub_le_self _ (by positivity))
  norm_num
  apply (le_div_iff₀ (sq_pos_of_pos hl)).2
  apply (le_div_iff₀ hb).2
  apply (le_of_mul_le_mul_right (a := log (N : ℝ)) _ hl)
  calc
    _ = (b * log (N : ℝ) ^ 3) * ((r k N : ℝ) / N) := by ring
    _ ≤ _ := h

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1
