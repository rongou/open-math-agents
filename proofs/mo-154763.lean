import OMAStatements.S_mo_154763
import Mathlib
open Real
open OMA.S_mo_154763 Set
private lemma ang {x : E} (hx : x ∈ U) (n : ℕ) : 0 < angle x n ∧ angle x n < π / 3 := by
  have h : ‖x‖ < π / 6 := by simpa [U, Metric.mem_ball] using hx
  have hh := x.norm_coe_le_norm n
  rw [norm_eq_abs, abs_le] at hh
  unfold angle
  constructor <;> linarith [hh.1, hh.2]
private lemma flat {x : E} (hx : x ∈ U) (v z : E) (n : ℕ) : (∑ b, dm x v n b * dm x z n b / mass x n b) = 4*w n*v n*z n := by
  have h := ang hx n
  have hs := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos])
  have hc := cos_pos_of_mem_Ioo (show angle x n ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2,Real.pi_pos]⟩)
  have hw : 0 < w n := by unfold w; positivity
  simp [dm, mass]
  field_simp [ne_of_gt hs, ne_of_gt hc, ne_of_gt hw]
  linear_combination (4*v n*z n)*(sin_sq_add_cos_sq (angle x n))
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154763.main) := by
  intro H
  have negU : MapsTo (fun x : E => -x) U U := by intro x hx; simpa [U, Metric.mem_ball] using hx
  obtain ⟨K,hK,_,hk⟩ := H Neg.neg Neg.neg (contDiff_id.neg) (contDiff_id.neg) negU negU (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (by
    intro x hx v z
    have hd := (hasFDerivAt_id (𝕜 := ℝ) x).neg
    unfold fisher
    apply tsum_congr
    intro n
    rw [flat (negU hx), flat hx]
    change 4 * w n * (fderiv ℝ (-id : E → E) x v) n * (fderiv ℝ (-id : E → E) x z) n = _
    rw [hd.fderiv]
    simp)
  let y : E := BoundedContinuousFunction.const ℕ (π/12)
  have hy : y ∈ U := by simp [U,y,Metric.mem_ball,norm_eq_abs,abs_of_pos Real.pi_pos] <;> linarith [Real.pi_pos]
  have ho : (0:E) ∈ U := by simp [U, Real.pi_pos]
  have hw (n) : 0 ≤ w n := by unfold w; positivity
  have hm (n b) : mass 0 n b ≤ 2 * mass y n b := by
    have he : π/6 + π/12 = π/4 := by ring
    cases b <;> simp [mass,angle,y,he,sin_pi_div_four,cos_pi_div_four,sin_pi_div_six,cos_pi_div_six] <;> nlinarith [hw n, congrArg (fun a : ℝ => w n*a) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2)), congrArg (fun a : ℝ => w n*a) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have h : mass (-0) 0 true ≤ 2 * mass (-y) 0 true := by
    apply le_of_tendsto_of_tendsto' (hk 0 ho 0 true) ((hk y hy 0 true).mul_left 2)
    intro s
    apply Finset.sum_le_sum
    intro n _
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hm n b) (hK n b 0 true)
  have he : π/6 - π/12 = π/12 := by ring
  simp [mass,angle,y,w,← sub_eq_add_neg,he,sin_pi_div_six] at h
  have hh := cos_two_mul (π/12)
  rw [show 2*(π/12) = π/6 by ring,cos_pi_div_six] at hh
  have hr : (3/2:ℝ) < sqrt 3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  nlinarith [sin_sq_add_cos_sq (π/12)]

