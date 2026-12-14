import OMAStatements.S_arxiv_2406_06733
/- References:
Wai Yeung Lam, Space of circle patterns on tori and its symplectic form, Corollary 4.2 (2024), https://arxiv.org/abs/2406.06733
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06733.main := by
  intro E _ _ _ J H energy
  have decrease (a : E) (ha : a ≠ 0) : ‖H a‖ < ‖a‖ := by
    have bound := (energy a ha).trans_le (real_inner_le_norm a (-J (H a)))
    rw [norm_neg, J.norm_map, pow_two] at bound
    by_contra! h
    exact bound.not_ge (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  refine ⟨decrease, ?_⟩
  intro square
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have twice : H (H a) = -a := DFunLike.congr_fun square a
  have hHa : H a ≠ 0 := by
    intro h
    apply ha
    simpa [h] using twice.symm
  have smaller := (decrease (H a) hHa).trans (decrease a ha)
  rw [twice, norm_neg] at smaller
  exact (lt_irrefl _ smaller)
