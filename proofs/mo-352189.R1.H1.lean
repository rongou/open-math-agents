import OMAReductions.R_mo_352189_R1

-- Step mo-352189.R1.H1: concentric Euclidean exhaustion.
-- Credit: @charlesbreeze

open scoped Manifold ContDiff
open Set

private theorem round_union_live {n : ℕ} (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) :
    (⋃ i, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) = univ ∨
    ∃ R > 0, (⋃ i, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) = Metric.ball 0 R := by
  by_cases h : BddAbove (range r)
  · right
    refine ⟨sSup (range r), (hr 0).trans_le (le_csSup h (mem_range_self 0)), ?_⟩
    ext x
    simp only [mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.trans_le (le_csSup h (mem_range_self i))
    · intro hx
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge (csSup_le (range_nonempty r) (by rintro _ ⟨i, rfl⟩; exact hn i))) hx
  · left
    apply eq_univ_of_forall
    intro x
    rw [mem_iUnion]
    by_contra hn
    push Not at hn
    exact h ⟨dist x 0, by
      rintro _ ⟨i, rfl⟩
      exact le_of_not_gt (fun hi => hn i (Metric.mem_ball.mpr hi))⟩

theorem OMA.solution : OMA.R_mo_352189_R1.H1 := by
  intro n r hr
  rcases round_union_live (n := n) r hr with hall | ⟨R, hR, hball⟩
  · exact ⟨OpenPartialHomeomorph.refl _, rfl, hall.symm, contMDiff_id,
      contMDiff_id.contMDiffOn⟩
  · let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) R
    have hbt : b.target = Metric.ball 0 R := OpenPartialHomeomorph.univBall_target _ hR
    refine ⟨b, OpenPartialHomeomorph.univBall_source _ _, hbt.trans hball.symm,
      ContDiff.contMDiff OpenPartialHomeomorph.contDiff_univBall, ?_⟩
    rw [hbt]
    exact ContDiffOn.contMDiffOn OpenPartialHomeomorph.contDiffOn_univBall_symm
