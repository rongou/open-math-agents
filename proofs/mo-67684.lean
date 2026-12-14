import OMAStatements.S_mo_67684

theorem OMA.solution : type_of% @OMA.S_mo_67684.main := by
  dsimp only
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) c(t) = (t, 0) avoids P for t ∈ [0, 3π/2)
    intro t ht0 ht1 ⟨k, hk⟩
    have hx : t = -Real.pi / 2 + 2 * Real.pi * (k : ℝ) := (Prod.mk.inj hk).1
    have hk0 : (0 : ℤ) < k := by
      by_contra h
      push_neg at h
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    nlinarith
  · -- (2) c|_{[0, t]} is minimizing for t ∈ [0, π]
    intro t ht0 ht1 k
    by_cases hk : (0 : ℤ) ≤ k
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · push_neg at hk
      have hk' : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
  · -- (3) c stops being minimizing for t ∈ (π, 3π/2)
    intro t ht0 ht1
    refine ⟨(t - Real.pi) / 2, by linarith, ?_, ?_⟩
    · intro s hs0 hs1
      constructor
      · rintro ⟨k, hk⟩
        have hy : s * ((t - Real.pi) / 2) = 0 := (Prod.mk.inj hk).2
        have hs : s = 0 := by
          rcases mul_eq_zero.mp hy with h | h
          · exact h
          · linarith
        subst hs
        have hx : (0 : ℝ) = -Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by
          simpa using (Prod.mk.inj hk).1
        have h4k : (4 * k : ℤ) = 1 := by
          have : (4 * (k : ℝ)) = 1 := by nlinarith
          exact_mod_cast this
        omega
      · rintro ⟨k, hk⟩
        have hy : (1 - s) * ((t - Real.pi) / 2) = 0 := (Prod.mk.inj hk).2
        have hs : s = 1 := by
          rcases mul_eq_zero.mp hy with h | h
          · linarith
          · linarith
        subst hs
        have hx : t - 2 * Real.pi = -Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by
          simpa using (Prod.mk.inj hk).1
        have hk0 : (-1 : ℤ) < k := by
          by_contra h
          push_neg at h
          have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast h
          nlinarith
        have hk1 : (0 : ℝ) ≤ (k : ℝ) := by
          have : (0 : ℤ) ≤ k := by omega
          exact_mod_cast this
        nlinarith
    · have hsq : 4 * (((t - 2 * Real.pi) / 2) ^ 2 + ((t - Real.pi) / 2) ^ 2) < t ^ 2 := by
        nlinarith
      have hnonneg : 0 ≤ ((t - 2 * Real.pi) / 2) ^ 2 + ((t - Real.pi) / 2) ^ 2 := by positivity
      have hsqrt : Real.sqrt (((t - 2 * Real.pi) / 2) ^ 2 + ((t - Real.pi) / 2) ^ 2) < t / 2 := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith
      linarith
  · -- (4) No other unit-speed geodesic of length π in ℝ² \ P from (0,0) to (π + 2πk, 0)
    intro θ k havoid hend
    have hx : Real.pi * Real.cos θ = Real.pi + 2 * Real.pi * (k : ℝ) := (Prod.mk.inj hend).1
    have hy : Real.pi * Real.sin θ = 0 := (Prod.mk.inj hend).2
    have hsin : Real.sin θ = 0 := by
      rcases mul_eq_zero.mp hy with h | h
      · linarith
      · exact h
    have hcos : Real.cos θ = 1 + 2 * (k : ℝ) := by nlinarith
    have hbound1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hbound2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hk_le : k ≤ 0 := by
      have : (k : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have hk_ge : -1 ≤ k := by
      have : (-1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hcases : k = 0 ∨ k = -1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨by simpa using hcos, hsin⟩
    · exfalso
      have hcos_neg : Real.cos θ = -1 := by norm_num at hcos; exact hcos
      have hhit := havoid (Real.pi / 2) (by linarith) (by linarith)
      apply hhit
      refine ⟨0, ?_⟩
      simp [hcos_neg, hsin]
      ring
