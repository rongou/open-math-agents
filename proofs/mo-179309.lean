import OMAStatements.S_mo_179309

open OMA.S_mo_179309

theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  refine ⟨?_, ?_⟩
  · intro n ε hε0 hε1
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hs : ∑ _j : Fin (n + 1), (ε / (2 * ((n:ℝ) + 1))) = ε / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    refine ⟨(Fin.cons (1 - ε / 2) (fun _ => ε / (2 * ((n:ℝ) + 1))) : Fin (n + 2) → ℝ),
      ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]; linarith
      · intro j; simp only [Fin.cons_succ]; positivity
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hs]; ring
    · rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, Fin.succ_ne_zero, Fin.cons_succ]
      rw [hs]; linarith
  · intro n err ε h
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn]
    calc ∑ i, err i ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum (fun i _ => h i)
      _ = ε * ((n:ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
