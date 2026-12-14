import OMAStatements.S_mo_197878

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  constructor
  · intro x hx
    obtain ⟨hx0, hxL⟩ := hx
    have key : ∃ y, r ≤ y ∧ y ≤ L - r ∧ |x - y| ≤ r := by
      rcases le_total x r with h | h
      · exact ⟨r, le_rfl, by linarith, by rw [abs_le]; constructor <;> linarith⟩
      · rcases le_total x (L - r) with h' | h'
        · exact ⟨x, h, h', by simp [hr]⟩
        · exact ⟨L - r, by linarith, le_rfl, by rw [abs_le]; constructor <;> linarith⟩
    obtain ⟨y, h1, h2, h3⟩ := key
    refine ⟨y, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro z hz
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rw [Real.dist_eq]; exact h3
  · intro y hy hsub
    have hmem : y - r ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, Real.dist_eq, show y - r - y = -r by ring, abs_neg,
        abs_of_nonneg hr]
    have h := (hsub hmem).1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
