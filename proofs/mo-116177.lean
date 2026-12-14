import OMAStatements.S_mo_116177

namespace OMA.P_mo_116177

/-- One summand: the real part of the logarithm is the logarithm of the norm, and the norm of
`exp(ξ + iθ)^k + (k-1)` is at most `exp(ξ)^k + (k-1)` (triangle inequality), which is the norm of
the summand at `θ = 0`. -/
lemma term_le (ξ θ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Real.log ‖Complex.exp ((ξ : ℂ) + (θ : ℂ) * Complex.I) ^ k + ((k - 1 : ℕ) : ℂ)‖ ≤
      Real.log ‖Complex.exp (ξ : ℂ) ^ k + ((k - 1 : ℕ) : ℂ)‖ := by
  have hb : ‖Complex.exp (ξ : ℂ) ^ k + ((k - 1 : ℕ) : ℂ)‖ = Real.exp ξ ^ k + ((k - 1 : ℕ) : ℝ) := by
    have e : Complex.exp (ξ : ℂ) ^ k + ((k - 1 : ℕ) : ℂ) =
        ((Real.exp ξ ^ k + ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hnorm : ‖Complex.exp ((ξ : ℂ) + (θ : ℂ) * Complex.I) ^ k‖ = Real.exp ξ ^ k := by
    rw [norm_pow, Complex.norm_exp]
    simp
  have ha : ‖Complex.exp ((ξ : ℂ) + (θ : ℂ) * Complex.I) ^ k + ((k - 1 : ℕ) : ℂ)‖ ≤
      Real.exp ξ ^ k + ((k - 1 : ℕ) : ℝ) := by
    calc _ ≤ ‖Complex.exp ((ξ : ℂ) + (θ : ℂ) * Complex.I) ^ k‖ + ‖((k - 1 : ℕ) : ℂ)‖ :=
          norm_add_le _ _
      _ = Real.exp ξ ^ k + ((k - 1 : ℕ) : ℝ) := by
          rw [hnorm, Complex.norm_natCast]
  rw [hb]
  rcases (norm_nonneg (Complex.exp ((ξ : ℂ) + (θ : ℂ) * Complex.I) ^ k + ((k - 1 : ℕ) : ℂ))).eq_or_lt
    with h0 | hpos
  · rw [← h0, Real.log_zero]
    apply Real.log_nonneg
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · exfalso
      have k1 : k = 1 := by omega
      subst k1
      have : ‖Complex.exp ((ξ : ℂ) + (θ : ℂ) * Complex.I) ^ 1 + ((1 - 1 : ℕ) : ℂ)‖ = Real.exp ξ := by
        simpa using hnorm
      rw [this] at h0
      exact (Real.exp_pos ξ).ne' h0.symm
    · have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ k - 1 := by omega
        exact_mod_cast this
      have h2 : 0 ≤ Real.exp ξ ^ k := by positivity
      linarith
  · exact Real.log_le_log hpos ha

end OMA.P_mo_116177

theorem OMA.solution : type_of% @OMA.S_mo_116177.main := by
  intro y _ alpha _
  refine Filter.Eventually.of_forall (fun n theta => ?_)
  unfold OMA.S_mo_116177.H
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  rw [Complex.log_re, Complex.log_re]
  exact OMA.P_mo_116177.term_le _ _ k (Finset.mem_Icc.mp hk).1
