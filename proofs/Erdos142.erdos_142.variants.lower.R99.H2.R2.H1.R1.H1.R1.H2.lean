import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R1.H2 := by
  intro p C u hp hC hrec j
  obtain ⟨M, hM⟩ : ∃ M, M = max (u 0) (2 * C) := ⟨_, rfl⟩
  rw [← hM]
  have h2C : 2 * C ≤ M := by rw [hM]; exact le_max_right _ _
  have hu0 : u 0 ≤ M := by rw [hM]; exact le_max_left _ _
  have hM0 : 0 ≤ M := le_trans (by linarith) h2C
  have h2p : (2 : ℝ) ^ (1 + p) = 2 * (2 : ℝ) ^ p := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  have hT : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      exact hu0
    · have hi := ih (j / 2) (Nat.div_lt_self hj one_lt_two)
      have hX : 0 < ((j : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
      have hY : 0 < (((j / 2 : ℕ) : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
      have hji : ((j : ℝ) + 1) ≤ 2 * (((j / 2 : ℕ) : ℝ) + 1) := by
        have h : j + 1 ≤ 2 * (j / 2 + 1) := by omega
        exact_mod_cast h
      have hkey : ((j : ℝ) + 1) ^ p ≤ (2 : ℝ) ^ p * (((j / 2 : ℕ) : ℝ) + 1) ^ p := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
          (by positivity : (0:ℝ) ≤ ((j / 2 : ℕ) : ℝ) + 1)]
        exact Real.rpow_le_rpow (by positivity) hji hp.le
      have hrj := hrec j hj
      rw [h2p] at hrj
      have A : u (j / 2) / (2 * (2 : ℝ) ^ p) ≤ M / ((j : ℝ) + 1) ^ p / 2 := by
        calc u (j / 2) / (2 * (2 : ℝ) ^ p)
            ≤ (M / (((j / 2 : ℕ) : ℝ) + 1) ^ p) / (2 * (2 : ℝ) ^ p) :=
              div_le_div_of_nonneg_right hi (by positivity)
          _ = M / ((((j / 2 : ℕ) : ℝ) + 1) ^ p * (2 * (2 : ℝ) ^ p)) := by rw [div_div]
          _ ≤ M / (((j : ℝ) + 1) ^ p * 2) :=
              div_le_div_of_nonneg_left hM0 (by positivity) (by nlinarith [hkey])
          _ = M / ((j : ℝ) + 1) ^ p / 2 := by rw [div_mul_eq_div_div]
      have B : C / ((j : ℝ) + 1) ^ p ≤ M / ((j : ℝ) + 1) ^ p / 2 := by
        rw [div_div, div_le_div_iff₀ hX (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h2C hX.le]
      have E := add_halves (M / ((j : ℝ) + 1) ^ p)
      linarith
