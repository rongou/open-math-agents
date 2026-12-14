import OMAStatements.S_mo_87990
import Mathlib
open MeasureTheory OMA.S_mo_87990

private noncomputable def A := ∫ x : ℝ, Real.exp (-x^2)
private noncomputable def B := ∫ x : ℝ, Real.exp (-(5/4:ℝ)*x^2)

lemma sh (a s t : ℝ) :
    (∫ x : ℝ, Real.exp (t + a*(x+s)^2)) = Real.exp t * ∫ x : ℝ, Real.exp (a*x^2) := by
  simp_rw [Real.exp_add]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun x : ℝ => Real.exp (a*x^2)) s

lemma ic (z : ℝ) :
    (∫ x : ℝ, Real.exp (-(z-x)^2 / 2) * Real.exp (-x^2 / 2)) = Real.exp (-z^2/4) * A := by
  simp_rw [← Real.exp_add]
  have heq : (fun x : ℝ => Real.exp (-(z-x)^2 / 2 + -x^2 / 2)) =ᵐ[volume]
      (fun x : ℝ => Real.exp (-z^2 / 4 + (-1) * (x + -z/2)^2)) := by
    filter_upwards with x
    congr 1
    ring
  rw [integral_congr_ae heq]
  simpa [A] using sh (-1) (-z/2) (-z^2/4)

lemma oc (y : ℝ) :
    marginal 1 [(0,1),(0,1),(0,1)] y = (A*B)*Real.exp (-(4/5:ℝ)*y^2) := by
  simp only [marginal, sub_zero, kernel, mul_one, ic]
  have h (z : ℝ) : Real.exp (-(y-z)^2 / 2) * (Real.exp (-z^2 / 2) * (Real.exp (-z^2/4) * A)) = Real.exp (-(3/10:ℝ)*y^2 + (-(5/4:ℝ))*(z + (-(2/5:ℝ)*y))^2) * A := by
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  simp_rw [h]
  rw [integral_mul_const, sh]
  rw [show -(4/5:ℝ)*y^2 = -y^2/2 + (-(3/10:ℝ)*y^2) by ring, Real.exp_add]
  unfold B
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87990.main) := by
  intro hall
  obtain ⟨c,hc,h⟩ := hall 1 one_pos [(0,1),(0,1),(0,1)] (by decide) (by simp)
  have h0 := h 0
  rw [oc] at h0
  norm_num [proposed,kernel] at h0
  have h1 := h 1
  rw [oc,h0] at h1
  norm_num [proposed,kernel, ← Real.exp_add] at h1
  exact hc.ne' h1

