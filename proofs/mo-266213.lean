import OMAStatements.S_mo_266213

open OMA.S_mo_266213

namespace OMA.P_mo_266213

lemma radial (a v : ℝ) (ha : 0 < a) (B : Radial a v) (m n : ℕ) (hmn : m ≠ n) :
    ∫ r in (0:ℝ)..a, r * B.R m r * B.R n r = 0 := by
  have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt
      (fun r => r * (deriv (B.R m) r * B.R n r - B.R m r * deriv (B.R n) r))
      ((B.k n ^ 2 - B.k m ^ 2) * (x * B.R m x * B.R n x)) x := by
    intro x hx
    have h1 := B.ode m x hx
    have h2 := B.ode n x hx
    have d1 := (B.smooth m x hx).hasDerivAt
    have d2 := (B.smooth n x hx).hasDerivAt
    have := (h1.mul d2).sub (d1.mul h2)
    have e : (fun r => r * (deriv (B.R m) r * B.R n r - B.R m r * deriv (B.R n) r))
        = ((fun t => t * deriv (B.R m) t) * B.R n - B.R m * fun t => t * deriv (B.R n) t) := by
      funext t; simp only [Pi.mul_apply, Pi.sub_apply]; ring
    rw [e]
    refine this.congr_deriv ?_
    ring
  have hW : ∫ r in (0:ℝ)..a, (B.k n ^ 2 - B.k m ^ 2) * (r * B.R m r * B.R n r)
      = (fun r => r * (deriv (B.R m) r * B.R n r - B.R m r * deriv (B.R n) r)) a
        - (fun r => r * (deriv (B.R m) r * B.R n r - B.R m r * deriv (B.R n) r)) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r => r * (deriv (B.R m) r * B.R n r - B.R m r * deriv (B.R n) r)) ha.le ?_ ?_ ?_
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · rw [← h0]; exact B.flux m n
      rcases eq_or_lt_of_le hx.2 with h1 | h1
      · rw [h1]
        have ca : a ∈ Set.Icc 0 a := ⟨ha.le, le_rfl⟩
        exact continuousWithinAt_id.mul
          (((B.edge m).mul (B.cont n a ca)).sub ((B.cont m a ca).mul (B.edge n)))
      · exact (hderiv x ⟨h0, h1⟩).continuousAt.continuousWithinAt
    · intro x hx; exact hderiv x hx
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ha.le]
      exact continuousOn_const.mul ((continuousOn_id.mul (B.cont m)).mul (B.cont n))
  rw [intervalIntegral.integral_const_mul] at hW
  simp only [B.neumann, zero_mul, mul_zero, sub_self] at hW
  have hk : B.k n ^ 2 - B.k m ^ 2 ≠ 0 := by
    intro h
    have hne : B.k n ≠ B.k m := fun e => hmn (B.inj e).symm
    have pn := B.pos n
    have pm := B.pos m
    apply hne
    nlinarith [sq_nonneg (B.k n - B.k m), sq_nonneg (B.k n + B.k m)]
  rcases mul_eq_zero.mp hW with h | h
  · exact absurd h hk
  · exact h

lemma ang (A C : ℝ) (h1 : A - C ≠ 0) (h2 : A + C ≠ 0)
    (s1 : Real.sin ((A - C) * (2 * Real.pi)) = 0) (s2 : Real.sin ((A + C) * (2 * Real.pi)) = 0) :
    ∫ t in (0:ℝ)..2 * Real.pi, Real.cos (A * t) * Real.cos (C * t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.sin ((A - C) * t) / (2 * (A - C)) + Real.sin ((A + C) * t) / (2 * (A + C)))]
  · simp [s1, s2]
  · intro t _
    have e1 := (((hasDerivAt_id t).const_mul (A - C)).sin).div_const (2 * (A - C))
    have e2 := (((hasDerivAt_id t).const_mul (A + C)).sin).div_const (2 * (A + C))
    convert e1.add e2 using 1
    · rfl
    simp only [id, mul_one]
    rw [show (A - C) * t = A * t - C * t by ring, show (A + C) * t = A * t + C * t by ring,
      Real.cos_sub, Real.cos_add]
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

end OMA.P_mo_266213

theorem OMA.solution : type_of% @OMA.S_mo_266213.main := by
  intro a ha N hN B f i j hij
  obtain ⟨p, m⟩ := i
  obtain ⟨q, n⟩ := j
  simp only [prodDisk, f]
  have key : ∀ r, (∫ t in (0:ℝ)..2 * Real.pi,
      r * ((B p).R m r * Real.cos ((p:ℝ) / 2 * t)) * ((B q).R n r * Real.cos ((q:ℝ) / 2 * t)))
      = (r * (B p).R m r * (B q).R n r) *
        ∫ t in (0:ℝ)..2 * Real.pi, Real.cos ((p:ℝ) / 2 * t) * Real.cos ((q:ℝ) / 2 * t) := by
    intro r
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  simp_rw [key]
  rw [intervalIntegral.integral_mul_const]
  by_cases hpq : p = q
  · subst hpq
    have hmn : m ≠ n := by intro h; exact hij (by rw [h])
    rw [OMA.P_mo_266213.radial a _ ha (B p) m n hmn, zero_mul]
  · have hne : (p:ℝ) ≠ q := by exact_mod_cast hpq
    have hpos : (0:ℝ) < (p:ℝ) + q := by
      have : 0 < p + q := by omega
      exact_mod_cast this
    rw [OMA.P_mo_266213.ang _ _ (by intro h; apply hne; linarith) (by intro h; linarith), mul_zero]
    · have := Real.sin_int_mul_pi ((p:ℤ) - q)
      rw [← this]; congr 1; push_cast; ring
    · have := Real.sin_nat_mul_pi (p + q)
      rw [← this]; congr 1; push_cast; ring
