import OMAStatements.S_mo_77072
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_77072.solution_aux (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 < n) :
    ¬ ∃ f : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]),
      ContinuousOn f (Metric.closedBall (0 : Fin n → ℚ_[p]) 1) ∧
      f '' (Metric.closedBall (0 : Fin n → ℚ_[p]) 1) =
        Metric.closedBall (0 : Fin n → ℚ_[p]) 1 \ {0} := by
  rintro ⟨f, hf, himg⟩
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℚ_[p]) 1) := isCompact_closedBall _ _
  have hc := (hK.image_of_continuousOn hf).isClosed
  rw [himg] at hc
  have h0 : (0 : Fin n → ℚ_[p]) ∈ closure (Metric.closedBall (0 : Fin n → ℚ_[p]) 1 \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt ℚ_[p] (lt_min hε one_pos)
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun _ => x, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_const]
      exact le_of_lt (lt_of_lt_of_le hx (min_le_right _ _))
    · intro h
      have := congrFun (Set.mem_singleton_iff.mp h) ⟨0, by omega⟩
      simp at this
      rw [this, norm_zero] at hx0
      exact lt_irrefl _ hx0
    · rw [dist_zero_left, pi_norm_const]
      exact lt_of_lt_of_le hx (min_le_left _ _)
  rw [hc.closure_eq] at h0
  exact h0.2 rfl

theorem OMA.solution : type_of% @OMA.S_mo_77072.main :=
  fun p _ n hn => OMA.S_mo_77072.solution_aux p n hn
