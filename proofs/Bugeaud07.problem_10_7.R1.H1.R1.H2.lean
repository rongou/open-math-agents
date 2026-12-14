import OMAReductions.R_Bugeaud07_problem_10_7_R1_H1_R1

-- Step Bugeaud07.problem_10_7.R1.H1.R1.H2
-- Credit: @shingokmg
-- Method: Pisot numbers are algebraic integers, hence form a countable set, while [a, b] with a < b
-- has the cardinality of the continuum.

theorem OMA.solution : OMA.R_Bugeaud07_problem_10_7_R1_H1_R1.H2 := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  have hsub : Set.Icc a b ⊆ {x : ℝ | IsAlgebraic ℤ x} := fun x hx => (hcon x hx).2.1.isAlgebraic
  have hc : (Set.Icc a b).Countable := (Algebraic.countable ℤ ℝ).mono hsub
  have h1 : Cardinal.mk (Set.Icc a b) ≤ Cardinal.aleph0 := by
    rw [Cardinal.mk_le_aleph0_iff]; exact hc.to_subtype
  rw [Cardinal.mk_Icc_real hab] at h1
  exact absurd h1 (not_le.mpr Cardinal.aleph0_lt_continuum)
