import OMAStatements.S_mo_440864
open Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440864.main) := by
  intro h
  have key := h 1 one_pos (-3) 1 1 (by norm_num) (by norm_num)
    (by
      have : sqrt (1 - (-3 : ℝ)) = 2 := by norm_num
      rw [this]; norm_num) one_pos
    (fun x => exp (x 0))
    (contDiff_exp.comp (contDiff_apply ℝ ℝ (0 : Fin 1)))
    (by
      intro x
      simp only [Fin.sum_univ_one, one_mul]
      exact exp_le_exp.mpr (le_abs_self _))
    (by
      intro x
      have a : ∀ t : ℝ, (x + Pi.single (0 : Fin 1) t : Fin 1 → ℝ) 0 = x 0 + t := by
        intro t; simp
      have b : (fun t : ℝ => exp ((x + Pi.single (0 : Fin 1) t : Fin 1 → ℝ) 0))
          = fun t : ℝ => exp (x 0 + t) := by
        funext t; rw [a]
      have c : deriv (fun t : ℝ => exp (x 0 + t)) = fun t : ℝ => exp (x 0 + t) := by
        funext t
        have : HasDerivAt (fun t : ℝ => exp (x 0 + t)) (exp (x 0 + t) * (0 + 1)) t :=
          ((hasDerivAt_const t (x 0)).add (hasDerivAt_id t)).exp
        simpa using this.deriv
      simp only [OMA.S_mo_440864.laplacian, Fin.sum_univ_one]
      rw [b, c, c]
      simp)
    (fun _ => 0)
  have := exp_pos (0 : ℝ)
  simp only at key
  linarith
