import OMAStatements.S_arxiv_1901_04855
import Mathlib

private lemma bounds (b : ContDiffBump (1/2 : ℝ)) (j : ℕ) : ∃ B : ℝ, ∀ x, |iteratedDeriv j (b : ℝ → ℝ) x| ≤ B := by
  have hc : HasCompactSupport (iteratedDeriv j (b : ℝ → ℝ)) := by
    induction j with
    | zero => simpa using b.hasCompactSupport
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact hc.exists_bound_of_continuous (ContDiff.continuous_iteratedDeriv j (b.contDiff (n := (j : ℕ∞))) (by simp))

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hd hu
  let p : ContDiffBump (1/2 : ℝ) := ⟨1/2, 1/2+δ, by norm_num, by linarith⟩
  let m : ContDiffBump (1/2 : ℝ) := ⟨1/2-δ/2, 1/2, by linarith, by linarith⟩
  refine ⟨p, m, fun n => p.contDiff (n := (n : ℕ∞)), fun n => m.contDiff (n := (n : ℕ∞)), p.hasCompactSupport, m.hasCompactSupport, bounds p, bounds m, ?_⟩
  intro x
  constructor
  · by_cases h : x ∈ Set.Icc δ (1-δ)
    · simp [Set.indicator, h]
      apply le_of_eq (Eq.symm (m.one_of_mem_closedBall ?_))
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      obtain ⟨a,b⟩ := h
      dsimp [m]
      constructor <;> linarith
    · simp [Set.indicator, h]
      exact m.nonneg
  constructor
  · by_cases h : x ∈ Set.Icc 0 1
    · simp [Set.indicator, h]
      exact m.le_one
    · simp [Set.indicator, h]
      apply le_of_eq (m.zero_of_le_dist ?_)
      rw [Real.dist_eq, le_abs']
      dsimp [m]
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      rcases h with h|h <;> (first | left; linarith | right; linarith)
  constructor
  · by_cases h : x ∈ Set.Icc 0 1
    · simp [Set.indicator, h]
      apply le_of_eq (Eq.symm (p.one_of_mem_closedBall ?_))
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      obtain ⟨a,b⟩ := h
      dsimp [p]
      constructor <;> linarith
    · simp [Set.indicator, h]
      exact p.nonneg
  · by_cases h : x ∈ Set.Icc (-δ) (1+δ)
    · simp [Set.indicator, h]
      exact p.le_one
    · simp [Set.indicator, h]
      apply le_of_eq (p.zero_of_le_dist ?_)
      rw [Real.dist_eq, le_abs']
      dsimp [p]
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      rcases h with h|h <;> (first | left; linarith | right; linarith)
