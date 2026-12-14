import OMAStatements.S_mo_130289
import Mathlib
open MeasureTheory OMA.S_mo_130289
private theorem realize (d : DataSpace) : ∃ f : PathSpace, obs f = d ∧ area f = simpson d := by
  obtain ⟨a,b,c⟩ := d
  let u := 2*a-4*b+2*c
  let v := -3*a+4*b-c
  let f : PathSpace := ⟨fun t => u*(t:ℝ)^2+v*(t:ℝ)+a, by fun_prop⟩
  refine ⟨f, ?_, ?_⟩
  · apply Prod.ext
    · change u*0^2+v*0+a = a
      ring
    · apply Prod.ext <;> dsimp [obs,f,u,v] <;> ring
  · have h : area f = ∫ t in (0:ℝ)..1, (u*t^2+v*t+a) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      change u*(Set.projIcc 0 1 _ t : ℝ)^2+v*(Set.projIcc 0 1 _ t : ℝ)+a = _
      simp [Set.projIcc_of_mem, ht]
    rw [h, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_id, intervalIntegral.integral_const]
    norm_num [simpson,u,v] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130289.main) := by
  intro h
  letI : BorelSpace PathSpace := ⟨rfl⟩
  obtain ⟨g, _, hle, μ, _, hlt⟩ := h norm (convexOn_norm (convex_univ)) norm_nonneg
  have heq : g = simpson := by
    funext d
    obtain ⟨f,hf,ha⟩ := realize d
    have hd := hle (Measure.dirac f) inferInstance
    simp only [risk, lintegral_dirac, hf, ha, sub_self, norm_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hd
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hd)).symm
  subst g
  exact (lt_irrefl _ hlt)
