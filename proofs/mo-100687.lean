import OMAStatements.S_mo_100687
import Mathlib
open scoped Real

open MeasureTheory

lemma stepSplit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : ℝ → ℝ → V)
    (hφ : ∀ y, Continuous (φ y)) :
    (∫ x in -(π/2)..π/2, φ (if x ≤ -(π/4) then 2/π
      else if x ≤ π/4 then 0 else 2/π) x)
    = (∫ x in -(π/2)..-(π/4), φ (2/π) x)
      + (∫ x in -(π/4)..π/4, φ 0 x)
      + ∫ x in π/4..π/2, φ (2/π) x := by
  have hp := Real.pi_pos
  have key : ∀ (y a b : ℝ), a ≤ b → (∀ x ∈ Set.Ioc a b, (if x ≤ -(π/4) then 2/π
      else if x ≤ π/4 then 0 else 2/π) = y) →
      IntervalIntegrable (fun x => φ (if x ≤ -(π/4) then 2/π
        else if x ≤ π/4 then 0 else 2/π) x) volume a b ∧
      (∫ x in a..b, φ (if x ≤ -(π/4) then 2/π
        else if x ≤ π/4 then 0 else 2/π) x) = ∫ x in a..b, φ y x := by
    intro y a b hab e
    have e' : Set.EqOn (φ y) (fun x => φ (if x ≤ -(π/4) then 2/π
        else if x ≤ π/4 then 0 else 2/π) x) (Set.uIoc a b) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      simp only [e x hx]
    refine ⟨?_, intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun x hx => (e' hx).symm)⟩
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.1 ((hφ y).intervalIntegrable a b)).congr_fun e'
      measurableSet_uIoc
  obtain ⟨i1, q1⟩ := key (2/π) (-(π/2)) (-(π/4)) (by linarith)
    (fun x hx => if_pos hx.2)
  obtain ⟨i2, q2⟩ := key 0 (-(π/4)) (π/4) (by linarith)
    (fun x hx => by rw [if_neg (not_le.2 hx.1), if_pos hx.2])
  obtain ⟨i3, q3⟩ := key (2/π) (π/4) (π/2) (by linarith) (fun x hx => by
    have h : ¬ x ≤ -(π/4) := by
      intro h
      linarith [hx.1]
    rw [if_neg h, if_neg (not_le.2 hx.1)])
  rw [← q1, ← q2, ← q3, intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]

lemma expInt (a b : ℝ) : (∫ x in a..b, Complex.exp (-(x : ℂ) * Complex.I))
    = ((Real.sin b - Real.sin a : ℝ) : ℂ) + ((Real.cos b - Real.cos a : ℝ) : ℂ) * Complex.I := by
  have h : ∀ x : ℝ, Complex.exp (-(x : ℂ) * Complex.I)
      = (Real.cos x : ℂ) + ((-Real.sin x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
  simp only [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_neg, integral_cos, integral_sin, neg_sub]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100687.main) := by
  intro H
  have hp := Real.pi_pos
  have hb : (1/2 : ℝ) * π = π/2 := by ring
  let G : ℝ → ℝ := fun x => if x ≤ -(π/4) then 2/π
    else if x ≤ π/4 then 0 else 2/π
  have hG : Measurable G := by
    show Measurable (fun x : ℝ => if x ≤ -(π/4) then 2/π
      else if x ≤ π/4 then 0 else 2/π)
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have h0 : ∀ x, 0 ≤ G x := by
    intro x
    show 0 ≤ (if x ≤ -(π/4) then 2/π
      else if x ≤ π/4 then 0 else 2/π)
    split_ifs <;> positivity
  have h1 : (∫ x in -(π/2)..π/2, G x) = 1 := by
    refine (stepSplit (fun y _ => y) (fun _ => continuous_const)).trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    calc _ = π * π⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hp.ne'
  have r1 : 1/π/(2/π + 1/π) = 1/3 := by
    rw [div_eq_iff (by positivity)]
    ring
  have r2 : 1/π/(0 + 1/π) = 1 := by
    rw [zero_add, div_self (by positivity)]
  have o1 : OMA.S_mo_100687.objective (1/π) (1/2) (fun _ => 1/(2*(1/2)*π))
      = π/2 - 2/π := by
    have rc : ∀ x, OMA.S_mo_100687.response (1/π) (fun _ => 1/(2*(1/2)*π)) x
        = 1/2 := by
      intro x
      unfold OMA.S_mo_100687.response
      show 1/π/(1/(2*(1/2)*π) + 1/π) = 1/2
      rw [div_eq_iff (by positivity)]
      ring
    have F1 : (∫ x in -(π/2)..π/2,
        ((1/2 : ℝ) : ℂ) * Complex.exp (-(x : ℂ) * Complex.I)) = ((1 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, expInt]
      simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, sub_self]
      push_cast
      ring
    unfold OMA.S_mo_100687.objective
    simp only [rc, hb, F1, intervalIntegral.integral_const, smul_eq_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have o2 : OMA.S_mo_100687.objective (1/π) (1/2) G
      = 2*π/3 - ((2 + 2*Real.sqrt 2)/3)^2/(2*π/3) := by
    have hm : (∫ x in -(π/2)..π/2, 1/π/(G x + 1/π))
        = 2*π/3 := by
      refine (stepSplit (fun y _ => 1/π/(y + 1/π))
        (fun _ => continuous_const)).trans ?_
      simp only [r1, r2, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hf : (∫ x in -(π/2)..π/2,
        ((1/π/(G x + 1/π) : ℝ) : ℂ) * Complex.exp (-(x : ℂ) * Complex.I))
        = (((2 + 2*Real.sqrt 2)/3 : ℝ) : ℂ) := by
      refine (stepSplit (fun y x => ((1/π/(y + 1/π) : ℝ) : ℂ)
        * Complex.exp (-(x : ℂ) * Complex.I)) (fun _ => by fun_prop)).trans ?_
      simp only [r1, r2, intervalIntegral.integral_const_mul, expInt, Real.sin_neg,
        Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four,
        Real.cos_pi_div_four]
      push_cast
      ring
    unfold OMA.S_mo_100687.objective OMA.S_mo_100687.response
    simp only [hb, hm, hf]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have key := H (1/π) (1/2) (by positivity) (by norm_num) (by norm_num) G hG h0
    (by rw [hb]; exact h1)
  have s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : ((2 + 2*Real.sqrt 2)/3)^2/(2*π/3)
      = (6 + 4*Real.sqrt 2)/(3*π) := by
    rw [show ((2 + 2*Real.sqrt 2)/3)^2 = (12 + 8*Real.sqrt 2)/9 by
      linear_combination (4/9 : ℝ) * s]
    ring
  have d : 2*π/3 - (6 + 4*Real.sqrt 2)/(3*π) - (π/2 - 2/π)
      = π/6 - (4*Real.sqrt 2/3)/π := by ring
  have hs : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpp : π * π < 3.15 * 3.15 :=
    mul_lt_mul'' Real.pi_lt_d2 Real.pi_lt_d2 hp.le hp.le
  have neg : π/6 < (4*Real.sqrt 2/3)/π := by
    rw [lt_div_iff₀ hp]
    nlinarith
  rw [o1, o2, e] at key
  linarith

