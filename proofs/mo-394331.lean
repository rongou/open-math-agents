import OMAStatements.S_mo_394331
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394331.main) := by
  intro h
  have key : ∀ a : ℝ, ‖(EuclideanSpace.single (0 : Fin 1) a : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
    intro a; simp
  have dsub : ∀ a b : ℝ, dist (EuclideanSpace.single (0 : Fin 1) a : EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) b) = |a - b| := by
    intro a b
    rw [dist_eq_norm, ← key]
    congr 1
    ext i; fin_cases i; simp
  set v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
  have hfr : frontier ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = {0} := by
    rw [frontier_compl, frontier, closure_singleton, interior_singleton, Set.sdiff_empty]
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin 1))) ({0}ᶜᶜ) = 0 := by
    rw [compl_compl]; exact measure_singleton 0
  obtain ⟨d, hd⟩ := h 1 1 one_pos {0}ᶜ (Metric.ball v 1) 0 isOpen_compl_singleton
    Metric.isOpen_ball ⟨v, Metric.mem_ball_self one_pos⟩
    (by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      rw [Metric.mem_ball, dist_comm, dist_zero_right] at hx
      simp [v, key] at hx
      try norm_num at hx
      )
    (by
      intro x _
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr hnull]
      exact integrable_zero_measure)
    (by
      intro x _
      rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure])
  rw [hfr, frontier_ball v one_ne_zero] at hd
  have h4 := hd (EuclideanSpace.single 0 4) (by
    rw [Metric.mem_sphere, dsub]; norm_num)
  have h2 := hd (EuclideanSpace.single 0 2) (by
    rw [Metric.mem_sphere, dsub]; norm_num)
  rw [Metric.infDist_singleton, dist_zero_right, key] at h4 h2
  norm_num at h4 h2
  linarith
