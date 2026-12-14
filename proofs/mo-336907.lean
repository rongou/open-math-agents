import OMAStatements.S_mo_336907
import Mathlib
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn h4 hμ
  have hsq : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hl.le, div_le_iff₀ hn]
    linarith
  have part1 : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω → l / 16 ≤ (s ω) ^ 2 := by
    intro ω hω
    have hs : Real.sqrt l / 4 ≤ s ω := by linarith
    nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg l]
  refine ⟨part1, le_trans (measure_mono ?_) hμ⟩
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra h'
  push Not at h'
  have := part1 ω h'.le
  linarith
