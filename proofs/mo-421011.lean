import OMAStatements.S_mo_421011

open OMA.S_mo_421011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421011.main) := by
  intro h
  obtain ⟨x₀, hx₀⟩ := h (fun k => Real.exp (-1 * k ^ 2))
    (fun x => Real.sqrt Real.pi * Real.exp (-x ^ 2 / 4))
    (fun k => Real.exp_pos _) (integrable_exp_neg_mul_sq one_pos) (by
      intro x
      have hg := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (x : ℂ)
      have e1 : (∫ k : ℝ, ((Real.exp (-1 * k ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
          ∫ k : ℝ, Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) *
            Complex.exp (-1 * (k : ℂ) ^ 2) := by
        congr 1
        ext k
        rw [mul_comm]
        push_cast
        ring_nf
      rw [e1, hg]
      have hs : ((Real.sqrt Real.pi : ℝ) : ℂ) = ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) := by
        rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
        push_cast
        ring_nf
      push_cast
      rw [hs]
      congr 2
      ring)
  have h1 := hx₀ (|x₀| + 1)
  have hsq : x₀ ^ 2 < (|x₀| + 1) ^ 2 := by
    have : x₀ ^ 2 = |x₀| ^ 2 := (sq_abs x₀).symm
    nlinarith [abs_nonneg x₀]
  have hlt : Real.exp (-(|x₀| + 1) ^ 2 / 4) < Real.exp (-x₀ ^ 2 / 4) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have := mul_lt_mul_of_pos_left hlt hpi
  linarith
