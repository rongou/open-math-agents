import OMAStatements.S_mo_247220
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_247220

lemma levy_le_one (μ ν : Measure ℝ) : levy μ ν ≤ 1 := by
  apply sSup_le
  rintro _ ⟨w, ⟨hw, _, x, y, h⟩, rfl⟩
  obtain ⟨hl, hu⟩ := h (x+w/2) (by constructor <;> linarith)
  rw [ENNReal.ofReal_le_one]
  linarith [le_trans (le_min (cdf_nonneg μ _) (cdf_nonneg ν _)) hl,
    le_trans hu (max_le (cdf_le_one μ _) (cdf_le_one ν _))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247220.main) := by
  intro h
  let μ := Measure.dirac (0 : ℝ)
  let ν := Measure.dirac (4 : ℝ)
  have hr : rectangle μ ν 3 1 := by
    refine ⟨by norm_num, by norm_num, 0, 0, ?_⟩
    intro t ht
    have h₀ : (0 : ℝ) ∈ Set.Iic t := ht.1.le
    have h₄ : (4 : ℝ) ∉ Set.Iic t := by
      change ¬ 4 ≤ t
      linarith [ht.2]
    simp [μ, ν, cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      h₀, h₄]
  have := (le_sSup ⟨3,1,hr,rfl⟩ : ENNReal.ofReal 3 * ENNReal.ofReal 1 ≤ area μ ν).trans ((h μ ν).1.trans (levy_le_one μ ν))
  norm_num at this
