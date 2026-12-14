import OMAStatements.S_mo_283730

open OMA.S_mo_283730

theorem OMA.solution : type_of% @OMA.S_mo_283730.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ S hS c a b p hp hopt
    refine ⟨fun _ x hx _ => hopt x hx, ?_⟩
    intro hb x hx hax
    have hden : 0 < a p - a x := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (b - a x) / (a p - a x) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := by
      rw [ht]
      exact (div_le_one hden).mpr (by linarith)
    have hmul : t * (a p - a x) = b - a x := by
      rw [ht]
      exact div_mul_cancel₀ _ hden.ne'
    refine ⟨t, ht0, ht1, ?_⟩
    intro z
    refine ⟨?_, ?_, ?_⟩
    · exact hS hx hp (by linarith) ht0 (by ring)
    · show a ((1 - t) • x + t • p) = b
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination hmul
    · show c x ≤ c ((1 - t) • x + t • p)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr (hopt x hx))]
  · intro S c a p q d
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (0:ℝ) ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 ∧ (0:ℝ) ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1
      norm_num
    · rintro ⟨x1, x2⟩ ⟨h1, h2, h3, h4⟩
      show 2 * x1 + x2 ≤ 2 * (1:ℝ) + 1
      simp only at h1 h2 h3 h4
      linarith
    · show (1:ℝ) < (1:ℝ) + 1
      norm_num
    · show (0:ℝ) ≤ (1 / 2:ℝ) ∧ (1 / 2:ℝ) ≤ 1 ∧ (0:ℝ) ≤ (1 / 2:ℝ) ∧ (1 / 2:ℝ) ≤ 1
      norm_num
    · show (1 / 2:ℝ) + 1 / 2 = 1
      norm_num
    · rintro ⟨x1, x2⟩ hx
      have hx' : x1 + x2 = 1 := hx
      show ((1 / 2:ℝ) - 1) ^ 2 + ((1 / 2:ℝ) - 1) ^ 2 ≤ (x1 - 1) ^ 2 + (x2 - 1) ^ 2
      nlinarith [sq_nonneg (x1 - x2)]
    · refine ⟨(1, 0), ?_, ?_, ?_⟩
      · show (0:ℝ) ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 ∧ (0:ℝ) ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1
        norm_num
      · show (1:ℝ) + 0 ≤ 1
        norm_num
      · show 2 * (1 / 2:ℝ) + 1 / 2 < 2 * (1:ℝ) + 0
        norm_num
