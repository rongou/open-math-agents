import OMAStatements.S_mo_110972

open MeasureTheory Set OMA.S_mo_110972
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_110972.main := by
  classical
  intro X m N A _hA hsub hwitness
  choose ν hν using hwitness
  let w (i : ℕ) : ℝ≥0∞ := 2 ^ (-1 - (i : ℤ))
  have hw (i : ℕ) : w i ≠ 0 := by
    exact (ENNReal.zpow_pos (by norm_num) (by simp) _).ne'
  let μ := Measure.sum (fun i => w i • ν i)
  have hnull (E : Set X) : μ E = 0 ↔ ∀ i, ν i E = 0 := by
    simp [μ, Measure.smul_apply, smul_eq_mul, hw]
  refine ⟨μ, ⟨?_⟩, ?_, ?_⟩
  · have hprob (i : ℕ) : ν i univ = 1 := (hν i).1.measure_univ
    simpa only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      smul_eq_mul, hprob, mul_one, w] using ENNReal.tsum_two_zpow_neg_add_one
  · intro E hE hpos
    obtain ⟨i, hi⟩ : ∃ i, ν i E ≠ 0 := by
      by_contra! hall
      exact hpos ((hnull E).2 hall)
    obtain ⟨F, hFE, hF, hFpos, hdiff⟩ := (hν i).2.1 E hE hi
    exact ⟨F, hFE, hF, fun h => hFpos ((hnull F).1 h i),
      fun h => hdiff ((hnull (E \ F)).1 h i)⟩
  · intro E hE hzero
    by_contra hEN
    obtain ⟨i, hi⟩ := hsub E hE hEN
    exact (hν i).2.2 (measure_mono_null hi ((hnull E).1 hzero i))

