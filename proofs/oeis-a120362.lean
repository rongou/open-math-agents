import OMAStatements.S_oeis_a120362
import Mathlib

open OMA.S_oeis_a120362
open scoped Topology

theorem fundamental (m x : ℝ) :
    deriv (elliptic m) x = Real.sqrt (1 - m * (Real.sin x)^2) := by
  have h : Continuous (fun y : ℝ => Real.sqrt (1 - m * (Real.sin y)^2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).deriv

noncomputable def falling : ℕ → ℝ
  | 0 => 1
  | s+1 => falling s * ((1/2 : ℝ) - s)

theorem kernel_diff (s : ℕ) (z m : ℝ) (hm : 0 < 1 - m*z) :
    iteratedDeriv s (fun u : ℝ => Real.sqrt (1-u*z)) m =
    falling s * (-z)^s * (1-m*z)^((1/2 : ℝ)-s) := by
  induction s generalizing m with
  | zero => simp [falling, Real.sqrt_eq_rpow]
  | succ s ih =>
    have hlocal : iteratedDeriv s (fun u : ℝ => Real.sqrt (1-u*z)) =ᶠ[𝓝 m]
        (fun u => falling s * (-z)^s * (1-u*z)^((1/2 : ℝ)-s)) := by
      have hnear : ∀ᶠ u in 𝓝 m, 0 < 1-u*z :=
        continuousAt_const.eventually_lt (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt hm
      filter_upwards [hnear] with u hu using ih u hu
    have hbase : HasDerivAt (fun u : ℝ => 1-u*z) (-z) m := by
      simpa [Pi.sub_def] using (hasDerivAt_const m (1:ℝ)).sub ((hasDerivAt_id m).mul_const z)
    have hp := (hbase.rpow_const (p := (1/2 : ℝ)-s) (Or.inl hm.ne')).const_mul (falling s * (-z)^s)
    rw [iteratedDeriv_succ, hlocal.deriv_eq, hp.deriv, falling, pow_succ, Nat.cast_succ]
    rw [show (1/2 : ℝ) - (s+1) = 1/2 - s - 1 by ring]
    ring

noncomputable def c (s : ℕ) : ℝ := falling s * (-1)^s / (s.factorial : ℝ)

theorem column_formula (s : ℕ) :
    column s = (fun x => c s * (Real.sin x)^(2*s)) := by
  funext x
  simp only [column, fundamental]
  rw [kernel_diff s ((Real.sin x)^2) 0 (by simp)]
  simp only [zero_mul, sub_zero, Real.one_rpow, mul_one]
  rw [show -(Real.sin x)^2 = (-1) * (Real.sin x)^2 by ring, mul_pow, ← pow_mul]
  unfold c
  ring

theorem c_rel (s : ℕ) :
    (2*((s:ℝ)+1)) * c (s+1) = (2*(s:ℝ)-1) * c s := by
  unfold c
  rw [falling, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hf : (s.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hs : (s:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem first_sin (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (Real.sin y)^(k+1))
      (((k:ℝ)+1)*(Real.sin x)^k*Real.cos x) x := by
  simpa [Pi.pow_def] using (Real.hasDerivAt_sin x).pow (k+1)

theorem second_sin (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun y => (Real.sin y)^(k+2)) x =
      (((k:ℝ)+2)*((k:ℝ)+1))*(Real.sin x)^k - ((k:ℝ)+2)^2*(Real.sin x)^(k+2) := by
  have hfirst : deriv (fun y => (Real.sin y)^(k+2)) =
      fun y => (((k:ℝ)+2)*(Real.sin y)^(k+1))*Real.cos y := by
    funext y
    convert (first_sin (k+1) y).deriv using 1
    push_cast
    ring
  have h := (((first_sin k x).const_mul ((k:ℝ)+2)).mul (Real.hasDerivAt_cos x)).deriv
  simp only [Pi.mul_def] at h
  rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ', hfirst, iteratedDeriv_one, h]
  have hc := Real.sin_sq_add_cos_sq x
  simp only [pow_succ (Real.sin x)]
  linear_combination (((k:ℝ)+2)*((k:ℝ)+1)*(Real.sin x)^k) * hc

theorem column_smooth (s : ℕ) (n : ℕ) : ContDiff ℝ n (column s) := by
  rw [column_formula]
  exact contDiff_const.mul (Real.contDiff_sin.pow _)

theorem ode (s : ℕ) :
    deriv (deriv (column (s+1))) =
      fun x => -(4*((s:ℝ)+1)^2) * column (s+1) x +
        (4*(s:ℝ)^2-1) * column s x := by
  funext x
  rw [← iteratedDeriv_one (f := deriv _), ← iteratedDeriv_succ']
  rw [column_formula (s+1), column_formula s]
  simp only [show 2*(s+1) = 2*s+2 by omega, iteratedDeriv_const_mul_field]
  rw [second_sin (2*s) x]
  push_cast
  have h := c_rel s
  linear_combination ((2*(s:ℝ)+1) * (Real.sin x)^(2*s)) * h

theorem angle_rec (j s : ℕ) :
    iteratedDeriv (j+2) (column (s+1)) 0 =
      -(4*((s:ℝ)+1)^2) * iteratedDeriv j (column (s+1)) 0 +
      (4*(s:ℝ)^2-1)*iteratedDeriv j (column s) 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', ode]
  rw [iteratedDeriv_fun_add]
  · simp only [iteratedDeriv_const_mul_field]
  · exact (contDiff_const.mul (column_smooth (s+1) j)).contDiffAt
  · exact (contDiff_const.mul (column_smooth s j)).contDiffAt

theorem adj (r s : ℕ) : t (r+1) (s+1) =
    -(4*((s:ℝ)+1)^2*t r (s+1)) + (4*(s:ℝ)^2-1)*t r s := by
  simpa [t, Nat.mul_add, neg_mul] using angle_rec (2*r) s

theorem col_zero : column 0 = fun _ => 1 := by
  rw [column_formula]
  simp [c, falling]

theorem init (s : ℕ) : t 0 s = if s=0 then 1 else 0 := by
  cases s with
  | zero => simp [t, col_zero]
  | succ s => simp [t, column_formula]

theorem zero (r : ℕ) : t (r+1) 0 = 0 := by
  simp [t,col_zero,iteratedDeriv_const]

theorem odd (r s : ℕ) : iteratedDeriv (2*r+1) (column s) 0 = 0 := by
  induction r generalizing s with
  | zero =>
    cases s with
    | zero => simp [col_zero]
    | succ s =>
      rw [column_formula, show 2*(s+1) = 2*s+1+1 by omega]
      simp only [Nat.mul_zero, zero_add, iteratedDeriv_const_mul_field, iteratedDeriv_one]
      rw [(first_sin (2*s+1) 0).deriv]
      simp
  | succ r ih =>
    cases s with
    | zero => simp [col_zero,iteratedDeriv_const]
    | succ s =>
      rw [show 2*(r+1)+1 = (2*r+1)+2 by omega, angle_rec, ih, ih]
      ring

open Finset

variable (T : ℕ → ℕ → ℝ)
variable (init : ∀ s, T 0 s = if s = 0 then 1 else 0)
variable (zero : ∀ r, T (r+1) 0 = 0)
variable (adj : ∀ r s, T (r+1) (s+1) =
  -(4*((s:ℝ)+1)^2*T r (s+1)) + (4*(s:ℝ)^2-1)*T r s)

include zero adj in
theorem summed (r s : ℕ) :
    T (r+1) (s+1) = -(4*((s:ℝ)+1)^2*T r (s+1) +
      ∑ j ∈ range (s+1), (T r j + T (r+1) j)) := by
  induction s with
  | zero =>
    simpa [zero,add_comm] using adj r 0
  | succ s ih =>
    rw [sum_range_succ]
    have next := adj r (s+1)
    push_cast at next ⊢
    linear_combination next + ih

include init adj in
theorem above {r s : ℕ} (hrs : r < s) : T r s = 0 := by
  induction r generalizing s with
  | zero => rw [init, if_neg (by omega)]
  | succ r ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [adj, ih (by omega : r < k+1), ih (by omega : r < k)]
    ring

include init zero adj in
theorem integral (r s : ℕ) : ∃ z : ℤ, T r s = z := by
  induction r generalizing s with
  | zero =>
    refine ⟨if s=0 then 1 else 0, ?_⟩
    split_ifs <;> simp_all
  | succ r ih =>
    cases s with
    | zero => exact ⟨0, by simp [zero]⟩
    | succ s =>
      obtain ⟨x,hx⟩ := ih (s+1)
      obtain ⟨y,hy⟩ := ih s
      refine ⟨-(4*((s:ℤ)+1)^2*x)+(4*(s:ℤ)^2-1)*y, ?_⟩
      rw [adj,hx,hy]
      push_cast
      ring

include init zero adj in
theorem column_one (r : ℕ) : T (r+1) 1 = -((-4:ℝ)^r) := by
  induction r with
  | zero => norm_num [adj,init]
  | succ r ih =>
    have ha := adj (r+1) 0
    simp only [Nat.cast_zero,zero_add,one_pow,zero_pow (by decide : 2 ≠ 0),
      mul_one,mul_zero,zero_sub,zero,add_zero] at ha
    rw [ha,ih,pow_succ]
    ring

include init zero adj in
theorem column_two (r : ℕ) :
    T (r+1) 2 = ((-16:ℝ)^r-(-4:ℝ)^r)/4 := by
  induction r with
  | zero => norm_num [adj,init]
  | succ r ih =>
    have ha := adj (r+1) 1
    norm_num at ha
    rw [ha,ih,column_one T init zero adj,pow_succ,pow_succ]
    ring

open OMA.S_oeis_a120362

theorem OMA.solution : type_of% @OMA.S_oeis_a120362.main := ⟨adj, summed t zero adj,
    init, zero,
    fun _ _ h => above t init adj h,
    odd,
    column_one t init zero adj,
    column_two t init zero adj,
    integral t init zero adj⟩
