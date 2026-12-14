import OMAStatements.S_mo_249457
import Mathlib

/-!
Test the inequality on the polynomials u_k (x) = x^(k+1) - x^(k+2) with k ≥ 1 (analytic, so
ContDiff of every order). They vanish at 0 and 1, u_k' (0) = 0 and u_k' (1) = -1, so the left
side is 1. Integrating the expanded polynomial with an explicit antiderivative gives
sobolevSq u_k = ((k+1)(k+2)(2k+5) + 2k+1) / ((2k+1)(2k+3)(k+2)(2k+5)), which is less than 1/k.
Taking k > |C| contradicts 1 ≤ C * sobolevSq u_k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_249457.main := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk1, hkC⟩ : ∃ k : ℕ, 1 ≤ k ∧ |C| < (k : ℝ) :=
    ⟨⌈|C|⌉₊ + 1, by omega, by push_cast; linarith [Nat.le_ceil |C|]⟩
  have hr0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpow : ∀ (N : ℕ) (c x : ℝ),
      HasDerivAt (fun y : ℝ => c * y ^ (N + 1) / ((N : ℝ) + 1)) (c * x ^ N) x := by
    intro N c x
    have h := ((hasDerivAt_pow (N + 1) x).const_mul c).div_const ((N : ℝ) + 1)
    refine h.congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.cast_succ, div_eq_iff (by positivity)]
    ring
  have hd : ∀ x : ℝ, deriv (fun y : ℝ => y ^ (k + 1) - y ^ (k + 2)) x =
      ((k : ℝ) + 1) * x ^ k - ((k : ℝ) + 2) * x ^ (k + 1) := by
    intro x
    have h : HasDerivAt (fun y : ℝ => y ^ (k + 1) - y ^ (k + 2)) _ x :=
      (hasDerivAt_pow (k + 1) x).sub (hasDerivAt_pow (k + 2) x)
    rw [h.deriv, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl]
    push_cast
    ring
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 5) +
      (2 * (k : ℝ) + 1)) / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * ((k : ℝ) + 2) *
      (2 * (k : ℝ) + 5)) := ⟨_, rfl⟩
  have hS : OMA.S_mo_249457.sobolevSq (fun y : ℝ => y ^ (k + 1) - y ^ (k + 2)) = S := by
    have e : OMA.S_mo_249457.sobolevSq (fun y : ℝ => y ^ (k + 1) - y ^ (k + 2)) =
        intervalIntegral (fun x : ℝ => 1 * x ^ (2 * k + 2) + -2 * x ^ (2 * k + 3) +
          1 * x ^ (2 * k + 4) + ((k : ℝ) + 1) ^ 2 * x ^ (2 * k) +
          -2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * x ^ (2 * k + 1) +
          ((k : ℝ) + 2) ^ 2 * x ^ (2 * k + 2)) 0 1 MeasureTheory.volume := by
      unfold OMA.S_mo_249457.sobolevSq
      congr 1
      funext x
      simp only [hd]
      ring
    have hF := fun x : ℝ => ((((((hpow (2 * k + 2) 1 x).add (hpow (2 * k + 3) (-2) x)).add
      (hpow (2 * k + 4) 1 x)).add (hpow (2 * k) (((k : ℝ) + 1) ^ 2) x)).add
      (hpow (2 * k + 1) (-2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) x)).add
      (hpow (2 * k + 2) (((k : ℝ) + 2) ^ 2) x))
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hSdef]
    norm_num
    field_simp
    ring
  have hsmooth : ContDiff ℝ ⊤ (fun y : ℝ => y ^ (k + 1) - y ^ (k + 2)) :=
    (contDiff_id.pow (k + 1)).sub (contDiff_id.pow (k + 2))
  have key : (1 : ℝ) ≤ C * S := by
    have h := hC (fun y : ℝ => y ^ (k + 1) - y ^ (k + 2)) hsmooth
      (by show (0 : ℝ) ^ (k + 1) - 0 ^ (k + 2) = 0; rw [zero_pow (by omega), zero_pow (by omega),
        sub_zero])
      (by show (1 : ℝ) ^ (k + 1) - 1 ^ (k + 2) = 0; rw [one_pow, one_pow, sub_self])
    rw [hd, hd, hS] at h
    calc (1 : ℝ) = (((k : ℝ) + 1) * 0 ^ k - ((k : ℝ) + 2) * 0 ^ (k + 1)) ^ 2 +
          (((k : ℝ) + 1) * 1 ^ k - ((k : ℝ) + 2) * 1 ^ (k + 1)) ^ 2 := by
          rw [one_pow, one_pow, zero_pow (by omega : k ≠ 0), zero_pow (by omega : k + 1 ≠ 0)]
          ring
      _ ≤ C * S := h
  have hSnn : 0 ≤ S := by rw [hSdef]; positivity
  have h1 : C * S ≤ (k : ℝ) * S :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hSnn
  have h2 : (k : ℝ) * S < 1 := by
    rw [hSdef, mul_div_assoc', div_lt_one (by positivity)]
    nlinarith [pow_nonneg hr0 2, pow_nonneg hr0 3, pow_nonneg hr0 4]
  linarith
