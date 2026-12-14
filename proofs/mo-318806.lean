import OMAStatements.S_mo_318806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨fun s t i j => if s < 1 ∧ 1 ≤ t then (if j = true then 1 else 0)
    else (if i = j then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    show (0:ℝ) ≤ if s < 1 ∧ 1 ≤ t then (if j = true then 1 else 0)
      else (if i = j then 1 else 0)
    split_ifs <;> norm_num
  · intro s t _ i
    simp only [Fintype.sum_bool]
    by_cases h : s < 1 ∧ 1 ≤ t <;> cases i <;> simp [h]
  · intro t i j
    have h : ¬ (t < 1 ∧ 1 ≤ t) := by
      rintro ⟨h1, h2⟩
      linarith
    simp [h]
  · intro s u t hsu hut i j
    simp only [Fintype.sum_bool]
    by_cases h1 : s < 1 <;> by_cases h2 : 1 ≤ u <;> by_cases h3 : u < 1 <;>
      by_cases h4 : 1 ≤ t <;>
      first
        | (exfalso; linarith)
        | (simp only [h1, h2, h3, h4, and_self, and_true, and_false, true_and, false_and,
            if_true, if_false]
           cases i <;> cases j <;> simp)
  · intro hc
    have hc' : ContinuousAt (fun t : ℝ => if 1 ≤ t then (1:ℝ) else 0) 1 := by
      simpa using hc
    rw [Metric.continuousAt_iff] at hc'
    obtain ⟨δ, hδ, h⟩ := hc' (1/2) (by norm_num)
    have hd : dist (1 - δ/2) (1:ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h2 := h hd
    have h3 : ¬ (1:ℝ) ≤ 1 - δ/2 := by linarith
    simp only [if_neg h3, le_refl, if_true, Real.dist_eq] at h2
    norm_num at h2
