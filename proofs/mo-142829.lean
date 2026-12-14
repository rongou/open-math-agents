import OMAStatements.S_mo_142829

open OMA.S_mo_142829

theorem OMA.solution : type_of% @OMA.S_mo_142829.main := by
  intro n hn b
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl <;>
    · funext v
      rcases v with ⟨s0, t0⟩ | ⟨i, t⟩
      · cases s0 <;> cases t0 <;> simp [A, u] <;> norm_num
      · cases b <;> simp [A, u]
  · intro r x hr hx hA
    have h : ∀ v, A n b x v = r * x v := fun v => by
      have := congrFun hA v
      simpa [Pi.smul_apply, smul_eq_mul] using this
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hr; linarith
    have hr2 : 1 < r ^ 2 := by
      have := sq_abs r
      nlinarith [abs_nonneg r]
    have key : ∀ i t, x (.inr (i, t)) = 0 := by
      intro i t
      have e1 := h (.inr (i, t))
      have e2 := h (.inr (i, !t))
      cases b
      · simp only [A, Bool.false_eq_true, ↓reduceIte] at e1
        rcases mul_eq_zero.mp e1.symm with h1 | h1
        · exact absurd h1 hr0
        · exact h1
      · simp only [A, Bool.not_not, ↓reduceIte] at e1 e2
        have h3 : (r ^ 2 - 1) * x (.inr (i, t)) = 0 := by
          linear_combination (-r) * e1 - e2
        rcases mul_eq_zero.mp h3 with h4 | h4
        · nlinarith
        · exact h4
    have e00 := h (.inl (false, false))
    have e01 := h (.inl (false, true))
    have e10 := h (.inl (true, false))
    have e11 := h (.inl (true, true))
    simp only [A, Bool.not_false, Bool.not_true] at e00 e01 e10 e11
    have ha : x (.inl (false, true)) = x (.inl (false, false)) := by
      apply mul_left_cancel₀ hr0; linarith
    have hb : x (.inl (true, true)) = x (.inl (true, false)) := by
      apply mul_left_cancel₀ hr0; linarith
    have hne : x (.inl (false, false)) ≠ 0 := by
      intro h0
      apply hx
      have hb0 : x (.inl (true, false)) = 0 := by
        have : 2 * x (.inl (true, false)) = 0 := by rw [h0] at e00; linarith
        linarith
      funext v
      rcases v with ⟨s0, t0⟩ | ⟨i, t⟩
      · cases s0 <;> cases t0 <;> simp [ha, hb, h0, hb0]
      · simp [key]
    have hsq : (r ^ 2 - 4) * x (.inl (false, false)) = 0 := by
      rw [ha] at e10; rw [hb] at e00
      linear_combination (-r) * e00 - 2 * e10
    have hr4 : r ^ 2 = 4 := by
      rcases mul_eq_zero.mp hsq with h4 | h4
      · linarith
      · exact absurd h4 hne
    refine ⟨r / 2, ?_, by ring, x (.inl (false, false)), ?_⟩
    · have : (r - 2) * (r + 2) = 0 := by linear_combination hr4
      rcases mul_eq_zero.mp this with h5 | h5
      · left; linarith
      · right; linarith
    · funext v
      rcases v with ⟨s0, t0⟩ | ⟨i, t⟩
      · rw [hb] at e00
        cases s0 <;> cases t0 <;> simp [u, ha, hb] <;> linarith
      · simp [u, key]
  · let v0 : V n := .inr (⟨0, hn⟩, false)
    let v1 : V n := .inr (⟨0, hn⟩, true)
    refine ⟨Pi.single v0 1, ?_, ?_⟩
    · rw [Finset.sum_eq_single v0]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ v0) h
    · have hv : v1 ≠ v0 := by simp [v0, v1]
      calc (1:ℝ) / 4 ≤ (A n b (Pi.single v0 1) v1
              - (A n false (Pi.single v0 1) v1 + A n true (Pi.single v0 1) v1) / 2) ^ 2 := by
            cases b <;> simp [A, v0, v1] <;> norm_num
        _ ≤ _ := Finset.single_le_sum (f := fun v => (A n b (Pi.single v0 1) v
              - (A n false (Pi.single v0 1) v + A n true (Pi.single v0 1) v) / 2) ^ 2)
              (fun v _ => sq_nonneg _) (Finset.mem_univ v1)
