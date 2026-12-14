import OMAStatements.S_mo_454369

-- Problem: Ratio of theta functions as roots of polynomials, the entry Q_1
-- Upstream: formal-conjectures statements/mo-454369.lean (declaration OMA.S_mo_454369.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. At `q = e^{-π}` both sums are Gaussian sums. Poisson summation in Mathlib's form
`Complex.tsum_exp_neg_quadratic` with `a = 1` and `b = i/2` turns
`∑ (-1)^n e^{-π n²} = ∑ e^{-π n² + π i n}` into `∑ e^{-π (n - 1/2)²}`. Shifting `n` by one
gives `θ₄(e^{-π}) = θ₂(e^{-π})`. The sum `θ₂(e^{-π})` is positive: its terms are positive and
summable, compared with the norms of `jacobiTheta₂_term n (i/2) i`. So the ratio is `1`.
-/

open Real Complex in
theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have hqpos : 0 < Real.exp (-Real.pi * Real.sqrt 1) := Real.exp_pos _
  have hlog : Real.log (Real.exp (-Real.pi * Real.sqrt 1)) = -Real.pi := by
    rw [Real.log_exp]; simp
  have hrpow : ∀ r : ℝ, Real.exp (-Real.pi * Real.sqrt 1) ^ r = Real.exp (-Real.pi * r) := by
    intro r; rw [Real.rpow_def_of_pos hqpos, hlog]
  have h4 : OMA.S_mo_454369.theta4 (Real.exp (-Real.pi * Real.sqrt 1)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2) := by
    unfold OMA.S_mo_454369.theta4
    congr 1; funext n; rw [hrpow]
  have h2 : OMA.S_mo_454369.theta2 (Real.exp (-Real.pi * Real.sqrt 1)) =
      ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) := by
    unfold OMA.S_mo_454369.theta2
    congr 1; funext n; rw [hrpow]
  have hP := Complex.tsum_exp_neg_quadratic (a := 1) (by simp) (I / 2)
  have hL : ∀ n : ℤ, cexp (-π * 1 * n ^ 2 + 2 * π * (I / 2) * n) =
      (((-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hI : cexp (2 * π * (I / 2) * n) = (-1 : ℂ) ^ n := by
      rw [show 2 * (π : ℂ) * (I / 2) * (n : ℂ) = n * (π * I) by ring, Complex.exp_int_mul,
        Complex.exp_pi_mul_I]
    rw [Complex.exp_add, hI]
    push_cast
    ring_nf
  have hR : ∀ n : ℤ, cexp (-π / 1 * (n + I * (I / 2)) ^ 2) =
      ((Real.exp (-Real.pi * (((n - 1 : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
    intro n
    push_cast
    congr 1
    linear_combination (-(π : ℂ) * ((n : ℂ) + (I ^ 2 - 1) / 4)) * I_sq
  have hEq : OMA.S_mo_454369.theta4 (Real.exp (-Real.pi * Real.sqrt 1)) =
      OMA.S_mo_454369.theta2 (Real.exp (-Real.pi * Real.sqrt 1)) := by
    rw [h4, h2, ← Complex.ofReal_inj, Complex.ofReal_tsum, Complex.ofReal_tsum]
    simp_rw [← hL, hP, hR, one_cpow, div_one, one_mul]
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum]
    congr 1
    exact (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun m : ℤ => Real.exp (-Real.pi * ((m : ℝ) + 1 / 2) ^ 2))
  have hs : Summable (fun n : ℤ => Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) := by
    have h := ((summable_jacobiTheta₂_term_iff (I / 2) I).mpr (by simp)).norm
    simp_rw [norm_jacobiTheta₂_term] at h
    refine (h.mul_right (Real.exp (-Real.pi / 4))).congr (fun n => ?_)
    rw [← Real.exp_add]
    congr 1
    simp
    ring
  have hpos : 0 < OMA.S_mo_454369.theta2 (Real.exp (-Real.pi * Real.sqrt 1)) := by
    rw [h2]
    exact hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [hEq, div_self hpos.ne', sub_self]
