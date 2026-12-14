import OMAStatements.S_mo_29691
import Mathlib

open OMA.S_mo_29691 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_29691.main := by
  have hvol : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc (0 : ℝ) 1 →
      volume (hatA A) = volume A * (1 - volume A) := by
    intro A hA hsub
    have e : hatA A = A ×ˢ (Icc (0 : ℝ) 1 \ A) := by
      ext ⟨x, y⟩
      simp only [hatA, mem_setOf_eq, mem_prod, mem_diff]
      constructor
      · rintro ⟨-, h2, h3, h4⟩; exact ⟨h3, h2, h4⟩
      · rintro ⟨h3, h2, h4⟩; exact ⟨hsub h3, h2, h3, h4⟩
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, measure_diff hsub hA.nullMeasurableSet
      (measure_ne_top_of_subset hsub (by simp)), Real.volume_Icc]
    simp
  have hle : ∀ m : ENNReal, m ≤ 1 → m * (1 - m) ≤ 1 / 4 := by
    intro m hm
    have hmt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
    rw [← ENNReal.ofReal_toReal hmt]
    have h0 : 0 ≤ m.toReal := ENNReal.toReal_nonneg
    have h1 : m.toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hm; simpa using this
    rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ h0,
      ← ENNReal.ofReal_mul h0, show (ENNReal.ofReal 1 / 4) = ENNReal.ofReal (1 / 4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (m.toReal - 1 / 2)]
  apply le_antisymm
  · apply iSup_le; intro A; apply iSup_le; intro hA; apply iSup_le; intro hsub
    rw [hvol A hA hsub]
    apply hle
    calc volume A ≤ volume (Icc (0 : ℝ) 1) := measure_mono hsub
      _ = 1 := by simp
  · have hA : MeasurableSet (Icc (0 : ℝ) (1 / 2)) := measurableSet_Icc
    have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
    refine le_trans ?_ (le_iSup_of_le (Icc (0 : ℝ) (1 / 2)) (le_iSup_of_le hA (le_iSup_of_le hsub le_rfl)))
    rw [hvol _ hA hsub, Real.volume_Icc]
    rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.div_eq_inv_mul]
    norm_num
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
