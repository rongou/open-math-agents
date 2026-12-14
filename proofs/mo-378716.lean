import OMAStatements.S_mo_378716

open OMA.S_mo_378716

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_378716.main := by
  intro E _ _ L Λ d dStar D DStar η h1 h2 h3 h4 h5 h6 h7 h8
  have e1 : d (Λ η) = Complex.I • DStar η := by
    have h := h5 η
    rw [h6, map_zero, zero_sub] at h
    simpa using h
  have key : ⟪Λ η, Λ η⟫_ℂ = -(1 / (2 * (Real.pi : ℂ))) * ⟪DStar η, DStar η⟫_ℂ := by
    rw [← h1, h8, inner_smul_right, inner_add_right, h3, h2 η (D (Λ η)), h7, inner_zero_left,
      add_zero, e1, inner_smul_right]
    linear_combination (⟪DStar η, DStar η⟫_ℂ / (2 * (Real.pi : ℂ))) * Complex.I_mul_I
  have n1 : ⟪Λ η, Λ η⟫_ℂ = ((‖Λ η‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (Λ η)
  have n2 : ⟪DStar η, DStar η⟫_ℂ = ((‖DStar η‖ : ℝ) : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K (DStar η)
  rw [n1, n2] at key
  have hr : ‖Λ η‖ ^ 2 = -(1 / (2 * Real.pi)) * ‖DStar η‖ ^ 2 := by exact_mod_cast key
  have hp : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hnn : 0 ≤ (1 / (2 * Real.pi)) * ‖DStar η‖ ^ 2 := mul_nonneg hp.le (sq_nonneg _)
  have ha : ‖Λ η‖ ^ 2 = 0 := by
    have := sq_nonneg ‖Λ η‖
    linarith
  have hb : ‖DStar η‖ ^ 2 = 0 := by
    have h0 : (1 / (2 * Real.pi)) * ‖DStar η‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hp.ne'
    · exact h
  have h2' : ∀ x y, ⟪d y, x⟫_ℂ = ⟪y, dStar x⟫_ℂ := by
    intro x y
    rw [← inner_conj_symm, h2 x y]
    exact inner_conj_symm _ _
  have adj : ∀ x, dStar (L x) = L (dStar x) + Complex.I • D x := by
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [inner_add_right, inner_smul_right, h1 y (dStar x), h3 y x, ← h2' (L x) y,
      ← h2' x (Λ y), h1 (d y) x]
    have e : Λ (d y) = -Complex.I • DStar y + d (Λ y) := sub_eq_iff_eq_add.mp (h5 y)
    rw [e, inner_add_left, inner_smul_left, map_neg, Complex.conj_I, neg_neg, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · simpa using ha
  · simpa using hb
  · rw [adj η, h7, h4 η, h6]
    simp
