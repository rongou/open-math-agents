import OMAStatements.S_mo_220857
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_220857.main := by
  intro n N K center p r R
  have hdisj : ∀ i j, Disjoint (Metric.closedBall (center i) (r:ℝ))
      (Metric.closedBall (center j) (r:ℝ)) ↔ 2 * (r:ℝ) < dist (center i) (center j) := by
    intro i j
    have := disjoint_closedBall_closedBall_iff (x := center i) (y := center j) r.2 r.2
    exact this.trans ⟨fun h => by rw [two_mul]; exact h, fun h => by rw [← two_mul]; exact h⟩
  constructor
  · rintro ⟨T, hcard, hpw, hsup⟩
    refine ⟨T, hcard.ge, ?_, ?_⟩
    · intro i hi j hj hij hadj
      have := (hdisj i j).mp (hpw hi hj hij)
      exact absurd hadj.2 (not_le.mpr this)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.sup_le_iff.mp hsup) i hi
  · rintro ⟨U, hcard, hind, hsub⟩
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨T, hTcard, ?_, ?_⟩
    · intro i hi j hj hij
      rw [hdisj]
      by_contra hle
      exact hind (hTU hi) (hTU hj) hij ⟨hij, not_lt.mp hle⟩
    · rw [Finset.sup_le_iff]
      intro i hi
      have := hsub (hTU hi)
      simpa using this
