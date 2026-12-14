import OMAStatements.S_mo_228935
import Mathlib
open OMA.S_mo_228935 Set
private noncomputable def F (a : ℝ) := a + (2/3:ℝ) * a ^ (3/2:ℝ)
private theorem hf {a : ℝ} : HasDerivAt F (1 + Real.sqrt a) a := by
  have h := (hasDerivAt_id a).add ((Real.hasDerivAt_rpow_const (x := a) (p := 3/2) (Or.inr (by norm_num))).const_mul (2/3:ℝ))
  rw [show (3/2:ℝ)-1 = 1/2 by norm_num] at h
  rw [Real.sqrt_eq_rpow, show 1 + a^(1/2:ℝ) = 1 + 2/3 * (3/2 * a^(1/2:ℝ)) by ring]
  exact h
private theorem integralF (x : ℝ → ℝ) (hx : ContDiff ℝ 1 x) :
    (∫ t in (0:ℝ)..1, (1+Real.sqrt (x t))*deriv x t) = F (x 1) - F (x 0) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ x)
  · intro t _
    exact hf.comp t ((hx.differentiable (by decide) t).hasDerivAt)
  · apply Continuous.intervalIntegrable
    exact (continuous_const.add (Real.continuous_sqrt.comp hx.continuous)).mul (hx.continuous_deriv le_rfl)
private theorem formula (a b : ℝ) (ha : 0 ≤ a) : D a b = F a := by
  unfold D
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨fun t => t*a, fun _ => b, by fun_prop, by fun_prop, by simp, by simp, rfl, fun t ht => mul_nonneg ht.1 ha, ?_⟩
    have h := integralF (fun t => t*a) (by fun_prop)
    have hz : F 0 = 0 := by norm_num [F]
    rw [one_mul,zero_mul,hz,sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht
    simp [speed, Real.sqrt_sq_eq_abs, abs_of_nonneg ha, abs_of_nonneg (by positivity : 0 ≤ 1 + √(t*a)), abs_mul]
  · rintro L ⟨x,y,hx,hy,h0,h1,_,_,rfl⟩
    have h := integralF x hx
    simp [h1,h0,F] at h
    change a + _ ≤ _
    rw [← h]
    have := hx.continuous_deriv le_rfl
    have := hy.continuous_deriv le_rfl
    have := hx.continuous
    unfold speed
    refine intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable ?_ _ _) (Continuous.intervalIntegrable ?_ _ _) fun t _ => ?_
    any_goals fun_prop
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x t * deriv y t)]))
theorem OMA.solution : type_of% @OMA.S_mo_228935.main := by
  refine ⟨formula, ?_⟩
  intro r hr h
  let s := Icc 0 r
  have hu := uniqueDiffOn_Icc hr
  have hF : ContDiffOn ℝ 2 F s := h.congr fun x hx => (formula x 0 hx.1).symm
  have hG : ContDiffOn ℝ 1 (fun x : ℝ => 1 + Real.sqrt x) s := (hF.derivWithin hu (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).congr fun x hx => (hf.hasDerivWithinAt.derivWithin (hu x hx)).symm
  have hz : (0:ℝ) ∈ s := ⟨le_rfl,hr.le⟩
  have hS : DifferentiableWithinAt ℝ Real.sqrt s 0 := by
    simpa [Pi.sub_def] using ((hG.differentiableOn (by decide) 0 hz).sub (differentiableWithinAt_const (c := (1:ℝ))))
  have hh := hS.hasDerivWithinAt.mul hS.hasDerivWithinAt
  have hi : HasDerivWithinAt id 0 s (0:ℝ) := by
    simpa using hh.congr (f₁ := id) (fun x hx => by simp [Pi.mul_apply, ← sq, Real.sq_sqrt hx.1]) (by simp)
  have he := hi.derivWithin (hu 0 hz)
  rw [(hasDerivAt_id 0).hasDerivWithinAt.derivWithin (hu 0 hz)] at he
  norm_num at he
