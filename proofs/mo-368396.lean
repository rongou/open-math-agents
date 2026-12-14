import OMAStatements.S_mo_368396
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

open OMA.S_mo_368396
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368396.main) := by
  intro h
  let s := Set.Ioo (0 : ℝ) 1
  let E (u : ℝ → ℝ) : ℝ → ℝ := s.indicator u
  have he (u : ℝ → ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : E u x = u x :=
    Set.indicator_of_mem hx u
  have integral_eq (φ : ℝ → ℝ) (hd : Differentiable ℝ φ)
      (hc : Continuous (deriv φ)) :
      (∫ x : ℝ, E (fun _ => 1) x * deriv φ x) = φ 1 - φ 0 := by
    have hind : (fun x : ℝ => E (fun _ => 1) x * deriv φ x) = s.indicator (deriv φ) := by
      funext x
      by_cases hx : x ∈ s
      · simp [E, Set.indicator_of_mem hx]
      · simp [E, Set.indicator_of_notMem hx]
    rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hd x) (hc.intervalIntegrable 0 1)
  have hb : ∃ M : ℝ, ∀ φ : ℝ → ℝ, Differentiable ℝ φ → Continuous (deriv φ) →
      (∀ x : ℝ, |φ x| ≤ 1) → |∫ x : ℝ, E (fun _ => 1) x * deriv φ x| ≤ M := by
    refine ⟨2, ?_⟩
    intro φ hd hc hφ
    rw [integral_eq φ hd hc]
    exact (abs_sub (φ 1) (φ 0)).trans (by linarith [hφ 1, hφ 0])
  have hc : Continuous (deriv Real.sin) := by
    rw [Real.deriv_sin]
    exact Real.continuous_cos
  have hz := h E he hb Real.sin Real.differentiable_sin hc Real.abs_sin_le_one
  rw [integral_eq Real.sin Real.differentiable_sin hc, Real.sin_zero, sub_zero] at hz
  have hp : (0 : ℝ) < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  exact hp.ne' hz
