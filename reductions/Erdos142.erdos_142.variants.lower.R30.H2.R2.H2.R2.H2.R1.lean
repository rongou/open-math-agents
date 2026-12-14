import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ N q : ℕ, 0 < N → ∀ f : ℕ → Fin q,
    ∃ c : Fin q, ∃ A : Finset ℕ, A ⊆ Finset.range N ∧
      (∀ x ∈ A, f x = c) ∧ N ≤ q * A.card

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.range N →
        C * (N : ℝ) < (A.card : ℝ) * log (N : ℝ) ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2.H2 := by
  intro hp hd k hk hm
  obtain ⟨C, hC, h⟩ := hd k hk hm
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  intro q hq f
  obtain ⟨c, A, hsub, hc, hcard⟩ := hp N q hpos f
  have ha : 0 < A.card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcard
    omega
  have hq' : C * (q : ℝ) < log (N : ℝ) ^ 3 := by
    calc
      _ < C * (C⁻¹ * log (N : ℝ) ^ 3) := mul_lt_mul_of_pos_left hq hC
      _ = _ := by field_simp
  have hn : (N : ℝ) ≤ (q : ℝ) * A.card := by exact_mod_cast hcard
  have hdens : C * (N : ℝ) < (A.card : ℝ) * log (N : ℝ) ^ 3 := by
    have hsmall := mul_lt_mul_of_pos_right hq' (show (0 : ℝ) < A.card by exact_mod_cast ha)
    linarith [mul_le_mul_of_nonneg_left hn hC.le]
  obtain ⟨a, d, hdpos, hall⟩ := hN A hsub hdens
  refine ⟨a, d, hdpos, Finset.mem_range.mp (hsub (hall (k-1) (by omega))), ?_⟩
  intro i hi
  exact (hc _ (hall i hi)).trans (by simpa using (hc _ (hall 0 (by omega))).symm)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1
