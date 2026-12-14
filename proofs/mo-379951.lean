import OMAStatements.S_mo_379951
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Disproof of `OMA.S_mo_379951.main`: take a smooth compactly supported bump function `f` on `ℝ`
supported in `[-2, 2]` with `f(0) = 1`, and translate `u_a(x) = f(x - a)` for large `a ≥ 3`.
Translation invariance keeps `∫ (u_a x)²` and `∫ (u_a' x)²` equal to positive constants `c0, c1`,
while `∫ (x * u_a x)² ≥ (a - 2)² * c0`, so the left-hand side grows linearly in `a` and exceeds
`C * c0`.
-/

namespace OMA.P_mo_379951

open MeasureTheory

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (bump : ℝ → ℝ) :=
  bump.contDiff

private lemma bump_hasCompactSupport : HasCompactSupport (bump : ℝ → ℝ) :=
  bump.hasCompactSupport

private lemma bump_zero : bump 0 = 1 :=
  bump.one_of_mem_closedBall (by simp [bump])

private lemma bump_support_le {x : ℝ} (hx : bump x ≠ 0) : |x| ≤ 2 := by
  have hmem : x ∈ tsupport (bump : ℝ → ℝ) := subset_tsupport _ hx
  rw [bump.tsupport_eq] at hmem
  simpa [bump, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hmem

private lemma hasCompactSupport_sq {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x : ℝ => (f x) ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun _ hx =>
    subset_tsupport _ (by simpa [Function.mem_support] using hx)

private lemma bump_sq_integrable : Integrable (fun x : ℝ => (bump x) ^ 2) :=
  (bump.continuous.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_sq bump_hasCompactSupport)

private lemma bump_sq_integral_pos : 0 < ∫ x : ℝ, (bump x) ^ 2 :=
  integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) (bump.continuous.pow 2)
    bump_sq_integrable (fun x => sq_nonneg _) (by simp [bump_zero])

private lemma deriv_bump_cont : Continuous (deriv (bump : ℝ → ℝ)) :=
  bump_contDiff.continuous_deriv (by simp)

private lemma deriv_bump_hasCompactSupport : HasCompactSupport (deriv (bump : ℝ → ℝ)) :=
  bump_hasCompactSupport.deriv

private lemma deriv_bump_sq_integrable : Integrable (fun x : ℝ => (deriv (bump : ℝ → ℝ) x) ^ 2) :=
  (deriv_bump_cont.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_sq deriv_bump_hasCompactSupport)

private lemma exists_deriv_bump_ne_zero : ∃ x₀ : ℝ, deriv (bump : ℝ → ℝ) x₀ ≠ 0 := by
  by_contra h
  push Not at h
  have hconst : bump 3 = bump 0 :=
    is_const_of_deriv_eq_zero (bump_contDiff.differentiable (by simp)) h 3 0
  have h3 : bump 3 = 0 := by
    by_contra hne
    have := bump_support_le hne
    norm_num at this
  rw [h3, bump_zero] at hconst
  norm_num at hconst

private lemma deriv_bump_sq_integral_pos : 0 < ∫ x : ℝ, (deriv (bump : ℝ → ℝ) x) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_deriv_bump_ne_zero
  exact integral_pos_of_integrable_nonneg_nonzero (x := x₀) (deriv_bump_cont.pow 2)
    deriv_bump_sq_integrable (fun x => sq_nonneg _) (pow_ne_zero 2 hx₀)

private lemma trans_contDiff (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => bump (x - a)) :=
  bump_contDiff.comp (contDiff_id.sub contDiff_const)

private lemma trans_hasCompactSupport (a : ℝ) : HasCompactSupport (fun x : ℝ => bump (x - a)) :=
  bump_hasCompactSupport.comp_homeomorph (Homeomorph.subRight a)

private lemma deriv_trans (a x : ℝ) :
    deriv (fun t : ℝ => bump (t - a)) x = deriv (bump : ℝ → ℝ) (x - a) := by
  have hd : HasDerivAt (bump : ℝ → ℝ) (deriv (bump : ℝ → ℝ) (x - a)) (x - a) :=
    (bump_contDiff.differentiable (by simp) (x - a)).hasDerivAt
  have hsub : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
  have hcomp := hd.comp x hsub
  have heq : ((bump : ℝ → ℝ) ∘ fun t : ℝ => t - a) = fun t : ℝ => bump (t - a) := rfl
  rw [heq] at hcomp
  simpa using hcomp.deriv

end OMA.P_mo_379951

open MeasureTheory OMA.S_mo_379951 OMA.P_mo_379951 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379951.main) := by
  rintro ⟨C, hC⟩
  set c0 : ℝ := ∫ x : ℝ, (bump x) ^ 2
  set c1 : ℝ := ∫ x : ℝ, (deriv (bump : ℝ → ℝ) x) ^ 2
  have hc0 : 0 < c0 := bump_sq_integral_pos
  have hc1 : 0 < c1 := deriv_bump_sq_integral_pos
  have hprod : 0 < Real.sqrt c1 * Real.sqrt c0 :=
    mul_pos (Real.sqrt_pos.mpr hc1) (Real.sqrt_pos.mpr hc0)
  set a : ℝ := max 3 (C * c0 / (Real.sqrt c1 * Real.sqrt c0) + 3)
  have ha3 : 3 ≤ a := le_max_left _ _
  have ha2 : 0 ≤ a - 2 := by linarith
  have hspec := hC (fun x => bump (x - a)) (trans_contDiff a) (trans_hasCompactSupport a)
  have hu0 : (∫ x : ℝ, (bump (x - a)) ^ 2) = c0 :=
    integral_sub_right_eq_self (fun x : ℝ => (bump x) ^ 2) a
  have hu1 : (∫ x : ℝ, (deriv (fun t : ℝ => bump (t - a)) x) ^ 2) = c1 := by
    have heq : (fun x : ℝ => (deriv (fun t : ℝ => bump (t - a)) x) ^ 2) =
        fun x : ℝ => (deriv (bump : ℝ → ℝ) (x - a)) ^ 2 := by
      funext x; rw [deriv_trans]
    rw [heq]
    exact integral_sub_right_eq_self (fun x : ℝ => (deriv (bump : ℝ → ℝ) x) ^ 2) a
  have hint_x : Integrable (fun x : ℝ => (x * bump (x - a)) ^ 2) := by
    have hcont : Continuous (fun x : ℝ => (x * bump (x - a)) ^ 2) :=
      (continuous_id.mul (bump.continuous.comp (continuous_id.sub continuous_const))).pow 2
    have hsupp : HasCompactSupport (fun x : ℝ => (x * bump (x - a)) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (trans_hasCompactSupport a).isCompact
        fun _ hx => by
          simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, mul_eq_zero, not_or] at hx
          exact subset_tsupport _ hx.2
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint_lo : Integrable (fun x : ℝ => (a - 2) ^ 2 * (bump (x - a)) ^ 2) :=
    (bump_sq_integrable.comp_sub_right a).const_mul ((a - 2) ^ 2)
  have hpw : ∀ x : ℝ, (a - 2) ^ 2 * (bump (x - a)) ^ 2 ≤ (x * bump (x - a)) ^ 2 := by
    intro x
    by_cases hx : bump (x - a) = 0
    · simp [hx]
    · have hle : |x - a| ≤ 2 := bump_support_le hx
      have hxge : a - 2 ≤ x := by linarith [(abs_le.mp hle).1]
      have hsq : (a - 2) ^ 2 ≤ x ^ 2 := by nlinarith
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hux : (a - 2) ^ 2 * c0 ≤ ∫ x : ℝ, (x * bump (x - a)) ^ 2 := by
    calc (a - 2) ^ 2 * c0
        = (a - 2) ^ 2 * ∫ x : ℝ, (bump (x - a)) ^ 2 := by rw [hu0]
      _ = ∫ x : ℝ, (a - 2) ^ 2 * (bump (x - a)) ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x : ℝ, (x * bump (x - a)) ^ 2 := integral_mono hint_lo hint_x hpw
  have hsqrt_x : (a - 2) * Real.sqrt c0 ≤ Real.sqrt (∫ x : ℝ, (x * bump (x - a)) ^ 2) := by
    calc (a - 2) * Real.sqrt c0
        = Real.sqrt ((a - 2) ^ 2) * Real.sqrt c0 := by rw [Real.sqrt_sq ha2]
      _ = Real.sqrt ((a - 2) ^ 2 * c0) := (Real.sqrt_mul (sq_nonneg _) c0).symm
      _ ≤ Real.sqrt (∫ x : ℝ, (x * bump (x - a)) ^ 2) := Real.sqrt_le_sqrt hux
  rw [hu0, hu1] at hspec
  have hbound : (a - 2) * (Real.sqrt c1 * Real.sqrt c0) ≤ C * c0 := by
    calc (a - 2) * (Real.sqrt c1 * Real.sqrt c0)
        = Real.sqrt c1 * ((a - 2) * Real.sqrt c0) := by ring
      _ ≤ Real.sqrt c1 * Real.sqrt (∫ x : ℝ, (x * bump (x - a)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_x (Real.sqrt_nonneg _)
      _ ≤ C * c0 := hspec
  have hdiv : C * c0 / (Real.sqrt c1 * Real.sqrt c0) + 1 ≤ a - 2 := by
    have : C * c0 / (Real.sqrt c1 * Real.sqrt c0) + 3 ≤ a := le_max_right _ _
    linarith
  have hmul : C * c0 + Real.sqrt c1 * Real.sqrt c0 ≤ (a - 2) * (Real.sqrt c1 * Real.sqrt c0) := by
    have := mul_le_mul_of_nonneg_right hdiv hprod.le
    rw [add_mul, div_mul_cancel₀ _ hprod.ne', one_mul] at this
    exact this
  linarith
